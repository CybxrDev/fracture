//! Trust boundary: an untrusted value is used as a size, index, copy length
//! or format string, and nothing sufficient bounds it.
//!
//! * Assumptions: the code using the value relies on it being within bounds.
//!   `main` relies on elements of `argv` being there.
//! * Guarantees: comparisons on the way, and what they are worth. A limit
//!   taken from the destination or from the input that is left is sufficient.
//!   An unrelated limit, one that a negative number passes, or one compared
//!   after arithmetic that may wrap is recorded but does not satisfy.
//! * Mismatch: untrusted data reaches the use without a sufficient limit.
//!
//! Data is untrusted if a model says so (`sources`). An integer assembled
//! from the bytes of a buffer is weaker evidence of the same: only external
//! formats need decoding.
//!
//! [`taint`] follows values inside one function and records what passes
//! between functions, by argument, result or structure field. [`trace`] then
//! connects sources to uses, which need not share a call path. [`fields`]
//! knows beforehand which structure fields every store keeps small.
//!
//! Some assumptions about bounds are not about one value but about a shape of
//! code: room for one more element in every round of a loop ([`growth`]), a
//! count that is not 0, a check that comes in time, `sizeof` as a number of
//! elements ([`limits`]). They are found first, and decided in [`shapes`] once
//! it is known what is untrusted.

mod argv;
mod fields;
mod growth;
mod limits;
mod loops;
mod objects;
mod probe;
mod reads;
mod shapes;
mod taint;
mod trace;
mod value;

use super::{FamilyAnalysis, Store};
use crate::contract::*;
use crate::ir::*;
use crate::program::expr::{show, stmt_exprs, strip_casts, term_expr};
use crate::program::models::SinkRole;
use crate::program::*;
use argv::Reached;
use fields::Fields;
use objects::Objects;
use shapes::Shapes;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use taint::{label, node, Check, Near, Node, Shared, Summary, Taint};
use trace::{trace, Reach};
use value::{Bounds, CheckId, Num, Src, Val};

pub struct TrustBoundary;

/// How an untrusted value is used.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// A number of bytes; whether they are written, and whether exactly that
    /// many are read.
    Copy {
        writes: bool,
        reads: bool,
    },
    Index {
        write: bool,
    },
    Alloc,
    Format,
    /// A string copied up to its end.
    Unlimited,
}

struct Use {
    at: Point,
    kind: Kind,
    /// Text of the value, and of the buffer it is used with.
    what: String,
    buffer: String,
    val: Val,
    /// Whether the value is stored next to the buffer.
    beside: bool,
    /// Bytes per element, for indexes.
    element: Num,
    into: Near,
    from: Option<Near>,
}

/// Why a bound does not suffice.
#[derive(Debug, Clone, PartialEq)]
enum Reason {
    Missing,
    Negative,
    Wraps(CheckId),
    TooLarge(CheckId),
    Untrusted(CheckId),
    Unrelated(CheckId),
    Vetted(CheckId),
    /// The allocation size itself wraps.
    SizeWraps,
}

impl Reason {
    fn factor(&self) -> (&'static str, f64) {
        match self {
            Reason::Missing => ("no bound at all", 1.0),
            Reason::Negative => ("only the upper side is checked", 0.85),
            Reason::Wraps(_) => ("the check can wrap", 0.85),
            Reason::TooLarge(_) => ("the limit exceeds the buffer", 0.95),
            Reason::Untrusted(_) => ("the limit is untrusted as well", 0.7),
            Reason::Unrelated(_) => ("compared with something else", 0.5),
            Reason::Vetted(_) => ("tested in a callee", 0.4),
            Reason::SizeWraps => ("the size can wrap", 0.85),
        }
    }

    fn check(&self) -> Option<CheckId> {
        match self {
            Reason::Wraps(c)
            | Reason::TooLarge(c)
            | Reason::Untrusted(c)
            | Reason::Unrelated(c)
            | Reason::Vetted(c) => Some(*c),
            _ => None,
        }
    }
}

/// How certain a copy is wrong, whatever is known about the source, if even the
/// smallest value that gets there is too large for the destination.
const CERTAIN: f64 = 0.6;

struct Verdict {
    source: Node,
    reason: Reason,
    /// The destination is large enough; the input may be shorter.
    over_read: bool,
    factors: Vec<(&'static str, f64)>,
    /// Even the smallest value is too large.
    never_fits: bool,
    confidence: f64,
}

impl FamilyAnalysis for TrustBoundary {
    fn family(&self) -> Family {
        Family::TrustBoundary
    }

    fn run(&self, program: &Program, store: &mut Store) {
        let shared = RefCell::new(Shared::default());
        let built = taint::built(program);
        let tables = taint::tables(program);
        let objects = Objects::new(program);
        let fields = Fields::new(program, &built);
        let mut shapes = Shapes::of(program);
        // A function is analysed again whenever something it uses has changed,
        // so what its last round finds is final, unless a recursion is cut off
        // before it settles.
        let mut found: Vec<Vec<Use>> = vec![];
        found.resize_with(program.len(), Vec::new);
        let summaries = summarize::<Summary>(program, |f, done| {
            let taint = Taint {
                built: built.clone(),
                tables: &tables,
                program,
                summaries: done,
                shared: &shared,
                objects: &objects,
                fields: &fields,
            };
            let uses = &mut found[f.0 as usize];
            uses.clear();
            taint.summarize(f, |at, step, st| {
                shapes.probe.pass(&taint, at, st);
                collect(&taint, at, step, st, uses)
            })
        });
        let uses: Vec<Use> = found.into_iter().flatten().collect();
        let taint = Taint {
            built,
            tables: &tables,
            program,
            summaries: &summaries,
            shared: &shared,
            objects: &objects,
            fields: &fields,
        };
        let names = |u: &Use| -> Vec<Node> {
            let all = u.val.sources().map(|(s, _)| node(u.at.func, s));
            all.collect()
        };
        let used = uses.iter().flat_map(names).chain(shapes.used()).collect();
        let reached = trace(program, &objects, &shared.borrow(), &used);
        let judge = Judge {
            taint: &taint,
            reached: &reached,
        };
        // The same value used with the same buffer again and again is one
        // problem: the most certain place is reported.
        let mut problems: BTreeMap<_, Finding> = BTreeMap::new();
        for u in &uses {
            let Some((source, f)) = judge.settle(u, store) else {
                continue;
            };
            let write = matches!(u.kind, Kind::Index { write: true } | Kind::Copy { .. });
            let key = (u.at.func, source, u.buffer.clone(), f.cwe, write);
            match problems.get_mut(&key) {
                Some(best) => {
                    store.settle(&f.assumption, &f.guarantees, Status::Mismatched);
                    if f.confidence > best.confidence {
                        *best = f;
                    }
                }
                None => {
                    problems.insert(key, f);
                }
            }
        }
        for f in problems.into_values() {
            store.report(f);
        }
        judge.shapes(&shapes, store);
        for (f, func) in program.functions() {
            if argv::is_main(func) {
                for u in argv::check(program, f) {
                    report_argv(program, &u, store);
                }
            }
        }
    }
}

/// Finds everything in a statement that needs a bounded value.
fn collect(t: &Taint, at: Point, step: Step, st: &value::State, uses: &mut Vec<Use>) {
    let f = at.func;
    let mut note = |u: Use| {
        if u.val.has_sources() {
            uses.push(u);
        }
    };
    let beside = |v: &Expr, near: &Near| {
        let p = Place::of(strip_casts(v));
        p.is_some_and(|p| near.companions(&BTreeSet::from([st.aliases.canonical(&p), p])))
    };
    let (exprs, written) = match step {
        Step::Stmt(s) => {
            let dst = match &s.kind {
                StmtKind::Assign { dst, .. } => Some(dst),
                StmtKind::Call { dst, .. } => dst.as_ref(),
                _ => None,
            };
            (stmt_exprs(s), dst)
        }
        Step::Term(t) => (term_expr(t).into_iter().collect(), None),
    };
    for e in exprs {
        let write = written.is_some_and(|w| std::ptr::eq(w, e));
        accesses(e, write, &mut |base, idx, write| {
            // Not integers: `p[q - r]` is fine, `argv` has its own rules.
            let val = t.eval(at, idx, st).val;
            if !val.has_sources() || whole_table(t, f, base, &val) {
                return;
            }
            let mut into = t.near(at, &[base], st);
            let mut element = t.element(f, base).unwrap_or(0);
            let len = t.program.type_of(f, base).and_then(|t| t.len);
            if let (0, Some(n)) = (element, len.filter(|n| *n > 1)) {
                element = 1;
                into.size = Some(Val::plain(n.into(), n.into()));
            }
            note(Use {
                at,
                kind: Kind::Index { write },
                what: label(t.program, at, idx),
                buffer: show(base),
                val,
                beside: beside(idx, &into),
                element: element.max(1),
                into,
                from: None,
            });
        });
    }
    let (Some(call), Some(site)) = (t.program.call(at), t.program.calls().site(at)) else {
        return;
    };
    for target in site.callees() {
        let Some(m) = t.program.model(&target.func) else {
            continue;
        };
        for s in &m.sinks {
            let Some(arg) = call.args.get(s.arg as usize) else {
                continue;
            };
            let a = t.eval(at, arg, st);
            let buffer = s.buffer.and_then(|b| call.args.get(b as usize));
            let source = s.reads.and_then(|b| call.args.get(b as usize));
            let near = |e: Option<&Expr>| t.near(at, &e.into_iter().collect::<Vec<_>>(), st);
            let (kind, val, into, from) = match s.role {
                SinkRole::Size => (
                    Kind::Copy {
                        writes: s.buffer != s.reads,
                        reads: s.reads.is_some(),
                    },
                    a.val,
                    near(buffer),
                    source.map(|e| near(Some(e))),
                ),
                SinkRole::AllocSize => (Kind::Alloc, a.val, Near::default(), None),
                SinkRole::Format => (Kind::Format, a.mem, Near::default(), None),
                SinkRole::UnboundedCopy => {
                    (Kind::Unlimited, a.mem, near(buffer), Some(near(Some(arg))))
                }
                _ => continue,
            };
            let beside = beside(arg, &into) || from.as_ref().is_some_and(|n| beside(arg, n));
            note(Use {
                at,
                kind,
                what: label(t.program, at, arg),
                buffer: buffer.map(show).unwrap_or_default(),
                val,
                beside,
                element: 1,
                into,
                from,
            });
        }
    }
}

/// Whether an index covers a table exactly, starting a constant distance into
/// it: `((uint32_t *)((char *)table + 1))[x >> 24]`. FIR does not show casts
/// between pointers, so the distance may be smaller than an element.
fn whole_table(t: &Taint, f: FnIdx, base: &Expr, val: &Val) -> bool {
    let Expr::Bin { op, l, r } = strip_casts(base) else {
        return false;
    };
    let len = t.program.type_of(f, l).and_then(|t| t.len);
    let (lo, hi) = val.hull();
    op == "+"
        && expr::const_int(r).is_some()
        && lo >= 0
        && len.is_some_and(|n| hi + 1 == Num::from(n))
        && val.sources().all(|(_, b)| !b.neg)
}

/// Calls `f(base, index, written)` for every element really accessed.
fn accesses<'e>(e: &'e Expr, write: bool, f: &mut dyn FnMut(&'e Expr, &'e Expr, bool)) {
    match e {
        Expr::Index { base, idx } => {
            f(base, idx, write);
            accesses(base, false, f);
            accesses(idx, false, f);
        }
        Expr::Deref { e } => {
            if let Expr::Bin { op, l, r } = strip_casts(e) {
                if op == "+" {
                    f(l, r, write);
                }
            }
            accesses(e, false, f);
        }
        Expr::Field { base, .. } => accesses(base, write, f),
        Expr::Addr { e } => {
            // Only what is needed to compute the address.
            let mut inner = &**e;
            while let Expr::Field { base, .. } = inner {
                inner = base;
            }
            match inner {
                Expr::Index { base, idx } => {
                    accesses(base, false, f);
                    accesses(idx, false, f);
                }
                Expr::Deref { e } => accesses(e, false, f),
                _ => {}
            }
        }
        Expr::Un { e, .. } | Expr::Cast { e, .. } => accesses(e, false, f),
        Expr::Bin { l, r, .. } => {
            accesses(l, false, f);
            accesses(r, false, f);
        }
        _ => {}
    }
}

struct Judge<'a> {
    taint: &'a Taint<'a>,
    reached: &'a BTreeMap<Node, Reach>,
}

impl Judge<'_> {
    fn program(&self) -> &Program {
        self.taint.program
    }

    fn check(&self, id: CheckId) -> Check {
        let shared = self.taint.shared.borrow();
        shared
            .checks
            .get(&(id.at, id.side))
            .cloned()
            .unwrap_or_default()
    }

    /// The likeliest way in which untrusted data got under a name.
    fn find(&self, f: FnIdx, s: &Src) -> Option<(Node, &Reach)> {
        let names = trace::aliases(self.taint.objects, &node(f, s));
        let all = names.into_iter().filter_map(|n| {
            let r = self.reached.get(&n)?;
            Some((n, r))
        });
        // The first of equals: the function's own object.
        all.reduce(|a, b| match b.1.confidence > a.1.confidence {
            true => b,
            false => a,
        })
    }

    fn untrusted(&self, f: FnIdx, s: &Src) -> bool {
        self.find(f, s).is_some()
    }

    /// The first check that suffices for a value from `s` near a buffer.
    fn sufficient(&self, s: &Src, b: &Bounds, near: &Near) -> Option<CheckId> {
        b.check(|id| {
            self.taint.good_check(id, s, near)
                && !self
                    .check(*id)
                    .under
                    .iter()
                    .any(|x| self.untrusted(id.at.func, x))
        })
    }

    /// Why the bounds of a value from `s` are not enough.
    fn weakness(&self, u: &Use, s: &Src, b: &Bounds, capacity: Option<Num>) -> Reason {
        let mut out = Reason::Missing;
        for id in b.checks.iter().chain(&b.either) {
            let c = self.check(*id);
            // A check made in another function has that one's names for what
            // its caller passed.
            let same = !s.is_own() || id.at.func == u.at.func;
            if same && c.sources.contains(s) && c.constant.is_none() && !id.wraps {
                // Says only that it is at most itself.
                continue;
            }
            let wraps = id.wraps || c.under.iter().any(|x| self.untrusted(id.at.func, x));
            let reason = if c.callee.is_some() {
                Reason::Vetted(*id)
            } else if wraps {
                Reason::Wraps(*id)
            } else if c.constant.is_some() && capacity.is_some() {
                Reason::TooLarge(*id)
            } else if c.sources.iter().any(|x| self.untrusted(id.at.func, x)) {
                Reason::Untrusted(*id)
            } else {
                Reason::Unrelated(*id)
            };
            if reason.factor().1 < out.factor().1 {
                out = reason;
            }
        }
        out
    }

    /// Decides about the part of the value that comes from `s`. `Err` names
    /// what makes it safe.
    fn judge(&self, u: &Use, s: &Src, b: &Bounds, r: &Reach) -> Result<Verdict, Option<CheckId>> {
        let room = u.into.size.as_ref().map(|v| v.hull().1);
        let never_fits = matches!(u.kind, Kind::Copy { writes: true, .. })
            && !b.wrapped
            && !b.neg
            && room.is_some_and(|n| n > 0 && n < b.lo);
        let verdict = |reason: Reason, over_read, mut factors: Vec<(&'static str, f64)>| {
            factors.insert(0, reason.factor());
            let product: f64 = factors.iter().map(|f| f.1).product();
            // If nothing fits, it is wrong whoever chose the value.
            let never_fits = never_fits && matches!(reason, Reason::TooLarge(_));
            let certain = if never_fits { CERTAIN } else { 0.0 };
            let source_counts = 1.0 - (1.0 - r.confidence) * (1.0 - certain);
            Ok(Verdict {
                source: node(u.at.func, s),
                reason,
                over_read,
                factors,
                never_fits,
                confidence: source_counts * product,
            })
        };
        let (mut lo, mut hi) = (b.lo, b.hi);
        if b.raw {
            (lo, hi) = (lo.max(r.lo), hi.min(r.hi));
        }
        // A sum so large that it overflows is not a negative number read.
        let small = b.wrapped && r.lo >= 0 && r.hi <= 1 << 24;
        let negative = (b.neg || lo < 0 && !b.wrapped) && !(b.raw && r.lo >= 0) && !small;
        let measured = b.measured || r.measured;
        let capacity = u.into.size.as_ref().map(|v| v.hull().0).filter(|n| *n > 0);
        // A size of at least 1 tells nothing.
        let sized = u.into.size.as_ref().is_some_and(|v| {
            let (lo, hi) = v.hull();
            lo > 0 && hi / 64 <= lo
        });
        let covers = |n: &Near| n.size.as_ref().is_some_and(|z| z.0.contains_key(s));

        match u.kind {
            Kind::Format => verdict(Reason::Missing, false, vec![]),
            Kind::Alloc => {
                if b.wrapped {
                    verdict(Reason::SizeWraps, false, vec![])
                } else if b.unchecked() && hi >= 1 << 31 && !r.decoded && !measured {
                    let weak = ("only exhausts memory", 0.4);
                    verdict(Reason::Missing, false, vec![weak])
                } else {
                    Err(b.checks.first().copied())
                }
            }
            Kind::Unlimited => {
                let source = u.from.as_ref().and_then(|n| n.size.as_ref());
                let source = source.map(|v| v.hull().1);
                let fits = capacity.is_some_and(|c| hi < c || source.is_some_and(|s| s <= c));
                if fits || covers(&u.into) {
                    return Err(b.checks.first().copied());
                }
                if let Some(c) = self.sufficient(s, b, &u.into) {
                    return Err(Some(c));
                }
                let mut factors = vec![];
                if !sized {
                    factors.push(("size of the destination unknown", 0.7));
                }
                verdict(self.weakness(u, s, b, capacity), false, factors)
            }
            Kind::Index { .. } => {
                let good = self.sufficient(s, b, &u.into);
                let fits = capacity.is_some_and(|c| hi < c / u.element);
                let narrow = capacity.is_none() && lo >= -128 && hi <= 255;
                // The end of a string, in all likelihood of this one.
                let read = matches!(u.kind, Kind::Index { write: false });
                let narrow = narrow || capacity.is_none() && measured && read;
                if narrow || self.same_call(u, s, measured) || capacity.is_none() && u.beside {
                    return Err(None);
                }
                if fits || good.is_some() || covers(&u.into) {
                    if !negative || covers(&u.into) {
                        return Err(good.or(b.checks.first().copied()));
                    }
                    let mut factors = vec![];
                    if b.unchecked() {
                        factors.push(("limited by its type only", 0.6));
                    }
                    return verdict(Reason::Negative, false, factors);
                }
                let mut factors = vec![];
                if !sized {
                    factors.push(("size of the array unknown", 0.6));
                }
                verdict(self.weakness(u, s, b, capacity), false, factors)
            }
            Kind::Copy { writes, reads } => {
                let good = self
                    .sufficient(s, b, &u.into)
                    .or_else(|| self.sufficient(s, b, u.from.as_ref()?));
                let fits = capacity.is_some_and(|c| hi <= c);
                if good.is_some() || fits {
                    if !negative {
                        return Err(good.or(b.checks.first().copied()));
                    }
                    return verdict(Reason::Negative, !writes, vec![]);
                }
                let mut factors = vec![];
                let room = !writes || covers(&u.into) || capacity.is_none() && u.beside;
                if !room {
                    if !sized {
                        // Room for a string is usually made by measuring it.
                        let doubt = if measured { 0.6 } else { 0.8 };
                        factors.push(("size of the destination unknown", doubt));
                    }
                    return verdict(self.weakness(u, s, b, capacity), false, factors);
                }
                // The destination was made for this length. Is the input
                // that long?
                let from = u.from.as_ref().filter(|_| reads);
                let known = from.is_none_or(|n| {
                    covers(n) || n.size.as_ref().is_some_and(|z| hi <= z.hull().0) || measured
                });
                if known || u.beside {
                    return Err(b.checks.first().copied());
                }
                if !self.same_input(u, s, from) {
                    factors.push(("the length may not belong to this input", 0.7));
                }
                verdict(self.weakness(u, s, b, None), true, factors)
            }
        }
    }

    /// Whether one call filled the buffer and returned the value: it says how
    /// much it wrote.
    fn same_call(&self, u: &Use, s: &Src, measured: bool) -> bool {
        if measured && u.into.content.contains(s) {
            // The length of the very string in there.
            return true;
        }
        if let (Src::Call(at, 1..), true) = (s, measured) {
            // The callee measured it, and hands out both.
            let within = self.taint.stands_for(s);
            let same = |c: &Src| {
                matches!(c, Src::Call(x, 1..) if x == at)
                    && !self.taint.stands_for(c).is_disjoint(&within)
            };
            if u.into.content.iter().any(same) {
                return true;
            }
        }
        let Src::Call(at, 0) = s else { return false };
        let filled = |c: &Src| matches!(c, Src::Call(x, n) if x == at && *n > 0);
        !self.taint.shared.borrow().decoded.contains_key(s) && u.into.content.iter().any(filled)
    }

    /// Whether the length was read from the buffer that is now copied.
    fn same_input(&self, u: &Use, s: &Src, from: Option<&Near>) -> bool {
        let Some(from) = from else { return true };
        let shared = self.taint.shared.borrow();
        let start = node(u.at.func, s);
        let objects = self.taint.objects;
        let mut todo = trace::aliases(objects, &start);
        let mut seen: BTreeSet<Node> = todo.iter().cloned().collect();
        while let Some(n) = todo.pop() {
            if seen.len() > 60 {
                break;
            }
            let lo = (n.clone(), (None, Src::Plain), ZERO);
            let parents = shared.links.range(lo..).take_while(|(k, _)| k.0 == n);
            for ((_, p, _), _) in parents {
                for p in trace::aliases(objects, p) {
                    if seen.insert(p.clone()) {
                        todo.push(p);
                    }
                }
            }
        }
        from.content.iter().any(|c| {
            let names = trace::aliases(objects, &node(u.at.func, c));
            names.iter().any(|n| seen.contains(n))
        })
    }

    /// Records the assumption behind a use and what meets it. If that is not
    /// enough, returns where the value came from and the finding.
    fn settle(&self, u: &Use, store: &mut Store) -> Option<(Node, Finding)> {
        let f = u.at.func;
        let mut worst: Option<Verdict> = None;
        let mut safe: Option<(Node, Option<CheckId>)> = None;
        for (s, b) in u.val.sources() {
            let Some((n, r)) = self.find(f, s) else {
                continue;
            };
            match self.judge(u, s, b, r) {
                Ok(mut v) => {
                    v.source = n;
                    if worst.as_ref().is_none_or(|w| w.confidence < v.confidence) {
                        worst = Some(v);
                    }
                }
                Err(c) => safe = Some((n, c)),
            }
        }
        let Some(source) = worst
            .as_ref()
            .map(|w| w.source.clone())
            .or(safe.as_ref().map(|s| s.0.clone()))
        else {
            return None;
        };
        let over_read = worst.as_ref().is_some_and(|w| w.over_read);
        let func = self.program().func(f);
        let loc = self.program().loc(u.at);
        let (what, buffer) = (&u.what, &u.buffer);
        let assumed = match u.kind {
            Kind::Copy { .. } if over_read => format!("`{what}` bytes of input are there"),
            Kind::Copy { .. } => format!("`{what}` does not exceed the size of `{buffer}`"),
            Kind::Index { .. } => format!("`{what}` is a valid index of `{buffer}`"),
            Kind::Alloc => format!("`{what}` is a sensible size to allocate"),
            Kind::Format => format!("`{what}` is a format string of its own"),
            Kind::Unlimited => format!("the string `{what}` fits into `{buffer}`"),
        };
        let by = match u.kind {
            Kind::Format => None,
            _ => Some(buffer.clone()).filter(|b| !b.is_empty()),
        };
        let mut a = Assumption::new(
            Family::TrustBoundary,
            &func.id,
            Subject::Object {
                func: func.id.clone(),
                path: what.clone(),
            },
            Predicate::Bounded { by },
            format!("`{}` assumes that {assumed}", func.name),
            loc,
        );
        let used = match u.kind {
            Kind::Copy { writes: true, .. } => format!("copies `{what}` bytes into `{buffer}`"),
            Kind::Copy { .. } => format!("reads `{what}` bytes from `{buffer}`"),
            Kind::Index { write: true } => format!("writes `{buffer}[{what}]`"),
            Kind::Index { .. } => format!("reads `{buffer}[{what}]`"),
            Kind::Alloc => format!("allocates `{what}` bytes"),
            Kind::Format => format!("uses `{what}` as a format string"),
            Kind::Unlimited => format!("copies the string `{what}` into `{buffer}`"),
        };
        a.evidence.push(Evidence::new(loc, &func.id, used.clone()));
        let assumption = store.assume(a);

        let (reach, mut path, origin) = self.way(f, &source, store);
        let Some(w) = worst else {
            let mut guarantees = vec![origin];
            if let Some(id) = safe.and_then(|s| s.1) {
                guarantees.push(self.bound(id, what, true, store));
            }
            store.settle(&assumption, &guarantees, Status::Satisfied);
            return None;
        };

        let mut guarantees = vec![origin];
        if let Some(id) = w.reason.check() {
            guarantees.push(self.bound(id, what, false, store));
            path.push(self.check_evidence(id, what));
        }
        path.push(Evidence::new(loc, &func.id, used));
        let input = input_text(&reach.kind);
        let but = match &w.reason {
            Reason::Missing if over_read => {
                " Nothing compares it with the amount of input received.".to_string()
            }
            Reason::Missing => " Nothing limits it on the way.".into(),
            Reason::Negative => {
                " Only its upper side is limited: a negative number passes and becomes a huge \
                 size, or an index before the start."
                    .into()
            }
            Reason::SizeWraps => {
                " The arithmetic can wrap, so that less is allocated than the code goes on to use."
                    .into()
            }
            Reason::Wraps(id) => format!(
                " The comparison with `{}` does not help, because the arithmetic in it can wrap.",
                self.check(*id).text
            ),
            Reason::TooLarge(id) => format!(
                " It is compared with `{}`, which is more than there is room for.",
                self.check(*id).text
            ),
            Reason::Untrusted(id) => format!(
                " It is only compared with `{}`, which is untrusted as well.",
                self.check(*id).text
            ),
            Reason::Unrelated(id) => format!(
                " It is compared with `{}`, which has no visible relation to the memory used.",
                self.check(*id).text
            ),
            Reason::Vetted(id) => {
                format!(" The only limit is {}.", self.check(*id).text)
            }
        };
        let (title, effect, cwe) = match u.kind {
            Kind::Copy { writes: true, .. } if !over_read => (
                format!(
                    "`{}` copies `{what}` bytes, {input}, into `{buffer}`",
                    func.name
                ),
                "The copy can overflow the destination.",
                787,
            ),
            Kind::Copy { .. } => (
                format!(
                    "`{}` reads `{what}` bytes of input, {input}, which may be more than there are",
                    func.name
                ),
                "This is an over-read, not an overflow: the destination has room, but memory \
                 after the input is copied and may be disclosed.",
                125,
            ),
            Kind::Index { write } => (
                format!("`{}` indexes `{buffer}` with `{what}`, {input}", func.name),
                match write {
                    true => "It can write outside the array.",
                    false => "It can read outside the array.",
                },
                if write { 787 } else { 125 },
            ),
            Kind::Alloc => (
                format!("`{}` allocates `{what}` bytes, {input}", func.name),
                "",
                if w.reason == Reason::SizeWraps {
                    190
                } else {
                    789
                },
            ),
            Kind::Format => (
                format!("`{}` uses `{what}`, {input}, as a format string", func.name),
                "Conversions in it read and write memory.",
                134,
            ),
            Kind::Unlimited => (
                format!(
                    "`{}` copies the string `{what}`, {input}, into `{buffer}`",
                    func.name
                ),
                "The copy can overflow the destination.",
                120,
            ),
        };
        let why = format!("`{what}` is {input}.{but} {effect}");
        let mut finding = Finding::new(
            Family::TrustBoundary,
            &assumption,
            guarantees,
            &self.program().func(reach.origin.func).id,
            title,
            why.trim_end(),
        );
        finding.cwe = Some(if w.reason == Reason::Negative && !over_read {
            195
        } else {
            cwe
        });
        finding.path = path;
        let doubt = (1.0 - reach.confidence) * (1.0 - CERTAIN);
        finding.factor(
            match reach.kind.as_str() {
                _ if w.never_fits => "even the smallest value is too large".to_string(),
                "decoded" => "looks like external data, being decoded from bytes".to_string(),
                k if reach.decoded => format!("untrusted: {k}, and decoded from bytes"),
                k => format!("untrusted: {k}"),
            },
            if w.never_fits {
                1.0 - doubt
            } else {
                reach.confidence
            },
        );
        for (name, value) in w.factors {
            finding.factor(name, value);
        }
        Some((source, finding))
    }

    /// How data got from outside to what `f` finds under the name `source`: the
    /// likeliest start, the steps, and who let it in.
    fn way(&self, f: FnIdx, source: &Node, store: &mut Store) -> (Reach, Vec<Evidence>, String) {
        let (mut reach, via) = self.closest(f, source);
        let steps = self.steps(f, source, via);
        if let Some((n, at)) = steps.first() {
            if let Some(r) = self.reached.get(n) {
                reach.text.clone_from(&r.text);
                reach.origin = *at;
            }
        }
        let path = self.path(&steps);
        let origin = self.origin(&reach, path.first(), store);
        (reach, path, origin)
    }

    /// How `n` got its data. A field is shared by all objects of its type; if
    /// the function filled this one itself, that explains more than what some
    /// other function did.
    fn closest(&self, f: FnIdx, n: &Node) -> (Reach, Option<(Node, Point)>) {
        let shared = self.taint.shared.borrow();
        let best = self.reached[n].clone();
        let lo = (n.clone(), (None, Src::Plain), ZERO);
        let own = shared
            .links
            .range(lo..)
            .take_while(|(k, _)| k.0 == *n)
            .filter(|((_, _, at), l)| at.func == f && !l.trusted)
            .filter_map(|((_, from, at), _)| Some((self.reached.get(from)?, from, *at)))
            .max_by(|a, b| a.0.confidence.total_cmp(&b.0.confidence));
        match own {
            Some((r, from, at)) if r.confidence >= best.confidence => {
                let confidence = best.confidence;
                (
                    Reach {
                        confidence,
                        ..r.clone()
                    },
                    Some((from.clone(), at)),
                )
            }
            _ => (best, None),
        }
    }

    /// Records who lets the data in.
    fn origin(&self, r: &Reach, entry: Option<&Evidence>, store: &mut Store) -> String {
        let program = self.program();
        let func = program.func(r.origin.func);
        let kind = match r.kind.as_str() {
            "decoded" => "external data, by the way it is decoded".to_string(),
            k => format!("{k} data"),
        };
        let mut g = Guarantee::new(
            Family::TrustBoundary,
            &func.id,
            Subject::Object {
                func: func.id.clone(),
                path: r.text.clone(),
            },
            Predicate::Untrusted {
                source: r.kind.clone(),
            },
            format!("`{}` lets in {kind} from {}", func.name, r.text),
        );
        g.evidence.extend(entry.cloned());
        g.confidence = r.confidence.min(1.0);
        store.guarantee(g)
    }

    fn bound(&self, id: CheckId, what: &str, enough: bool, store: &mut Store) -> String {
        let func = self.program().func(id.at.func);
        let c = self.check(id);
        let mut g = Guarantee::new(
            Family::TrustBoundary,
            &func.id,
            Subject::Object {
                func: func.id.clone(),
                path: what.into(),
            },
            Predicate::Bounded {
                by: Some(c.text.clone()),
            },
            match enough {
                true => format!("`{}` limits `{what}` by `{}`", func.name, c.text),
                false => format!(
                    "`{}` compares `{what}` with `{}`, which is not enough",
                    func.name, c.text
                ),
            },
        );
        g.evidence.push(self.check_evidence(id, what));
        store.guarantee(g)
    }

    fn check_evidence(&self, id: CheckId, what: &str) -> Evidence {
        let program = self.program();
        let c = self.check(id);
        let note = match (c.callee, id.wraps) {
            (Some(_), _) => format!("`{what}` meets {}", c.text),
            (None, true) => format!("compares `{what}` with `{}` after arithmetic", c.text),
            (None, false) => format!("limits `{what}` by `{}`", c.text),
        };
        Evidence::new(program.loc(id.at), &program.func(id.at.func).id, note)
    }

    /// The names on the way from the source to what `f` finds under `n`.
    fn steps(&self, f: FnIdx, n: &Node, via: Option<(Node, Point)>) -> Vec<(Node, Point)> {
        let shared = self.taint.shared.borrow();
        let (program, objects) = (self.program(), self.taint.objects);
        let way = |n: &Node| trace::path_for(program, objects, &shared, self.reached, n, f);
        match via {
            Some((from, at)) => {
                let mut steps = way(&from);
                steps.push((n.clone(), at));
                steps
            }
            None => way(n),
        }
    }

    /// Those steps, as evidence.
    fn path(&self, steps: &[(Node, Point)]) -> Vec<Evidence> {
        let program = self.program();
        let mut out: Vec<Evidence> = vec![];
        for &((ref owner, ref s), at) in steps {
            let func = program.func(at.func);
            let param = |i: u32| {
                let g = program.func(owner.expect("parameters have owners"));
                let p = g.params.get(i as usize).map_or("", |p| p.name.as_str());
                format!("passes it to `{}` as `{p}`", g.name)
            };
            let note = if out.is_empty() {
                let r = &self.reached[&(*owner, s.clone())];
                match r.kind.as_str() {
                    "decoded" => "assembles an integer from the bytes of a buffer".into(),
                    k => format!("gets {k} data from {}", r.text),
                }
            } else {
                match s {
                    Src::Param(i) | Src::ParamMem(i) => param(*i),
                    Src::ParamField(i, _) | Src::ParamFieldMem(i, _) if *owner != Some(at.func) => {
                        param(*i)
                    }
                    Src::Field(s) | Src::ParamField(_, s) => {
                        format!("stores it in the field `{s}`")
                    }
                    Src::FieldMem(s) | Src::ParamFieldMem(_, s) => {
                        format!("stores it in the buffer `{s}`")
                    }
                    Src::Global(g) | Src::GlobalMem(g) => {
                        format!("stores it in `{}`", expr::short(g))
                    }
                    Src::Read(_) | Src::Part(..) => "reads a value from it".into(),
                    Src::Call(..) => "gets it from a call".into(),
                    Src::Plain | Src::Span => continue,
                }
            };
            let e = Evidence::new(program.loc(at), &func.id, note);
            if out.last() != Some(&e) {
                out.push(e);
            }
        }
        out
    }
}

/// Input of some kind, in words.
fn input_text(kind: &str) -> String {
    match kind {
        "decoded" => "a value decoded from a buffer".to_string(),
        "network" => "a value from the network".to_string(),
        "command line" => "a value from the command line".to_string(),
        kind => format!("a value from {kind} input"),
    }
}

const ZERO: Point = Point {
    func: FnIdx(0),
    block: 0,
    stmt: 0,
};

/// Records what `main` assumes about its arguments.
fn report_argv(program: &Program, u: &argv::Use, store: &mut Store) {
    let func = program.func(u.at.func);
    let loc = program.loc(u.at);
    let what = show(u.expr);
    let argc = &func.params[0].name;
    let mut a = Assumption::new(
        Family::TrustBoundary,
        &func.id,
        Subject::Object {
            func: func.id.clone(),
            path: what.clone(),
        },
        Predicate::Bounded {
            by: Some(argc.to_string()),
        },
        format!("`main` assumes that the argument `{what}` was given"),
        loc,
    );
    let read = Evidence::new(loc, &func.id, format!("reads `{what}`"));
    a.evidence.push(read.clone());
    let id = store.assume(a);
    if u.reached == Reached::Always {
        let g = Guarantee::new(
            Family::TrustBoundary,
            &func.id,
            Subject::Object {
                func: func.id.clone(),
                path: what.clone(),
            },
            Predicate::Bounded {
                by: Some(argc.to_string()),
            },
            format!("`main` has tested `{argc}` before it reads `{what}`"),
        );
        let g = store.guarantee(Guarantee {
            evidence: vec![read],
            ..g
        });
        store.settle(&id, &[g], Status::Satisfied);
        return;
    }
    if u.reached == Reached::Unknown {
        return;
    }
    let entry = Evidence::new(
        &func.loc,
        &func.id,
        format!("the caller of the program chooses `{argc}`, which can be 0"),
    );
    let mut g = Guarantee::new(
        Family::TrustBoundary,
        "execve",
        Subject::Param {
            func: func.id.clone(),
            index: 0,
            name: argc.to_string(),
        },
        Predicate::Untrusted {
            source: "command line".into(),
        },
        format!("whoever starts the program chooses `{argc}`, and may pass no arguments at all"),
    );
    g.evidence.push(entry.clone());
    let g = store.guarantee(g);
    let empty = u.reached == Reached::NotIfEmpty;
    let why = if empty {
        format!(
            "If the program is started with an empty argument list, `{argc}` is 0 and `{what}` \
             lies after the end of the array, where the environment usually starts. A loop or \
             index that starts at 1 does not rule this out."
        )
    } else {
        format!(
            "Nothing on this path shows that `{argc}` is large enough. `{what}` can be NULL, or \
             lie after the end of the array."
        )
    };
    let mut f = Finding::new(
        Family::TrustBoundary,
        &id,
        vec![g],
        "execve",
        format!("`main` reads `{what}` without making sure that `{argc}` covers it"),
        why,
    );
    f.cwe = Some(125);
    f.path = vec![entry, read];
    match u.reached {
        Reached::NotIfEmpty => f.factor("only with an empty argument list", 0.75),
        Reached::Unrelated => f.factor("nothing relates the index to the count", 0.6),
        _ => f.factor("missing arguments are not handled", 0.8),
    }
    store.report(f);
}
