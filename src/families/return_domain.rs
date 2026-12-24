//! Return domains: a caller's test on a result covers only some of the values
//! its callee uses for failure, so the others are taken for success.
//!
//! * Guarantees: for each function, which values it can return and which of
//!   them mean failure ([`Domain`]), inferred bottom-up or from a model.
//! * Assumptions: a test on a result assumes that failure looks a certain way
//!   (`== -1`, `< 0`, zero).
//! * Mismatch: a failure value that no test in the caller tells apart from
//!   success, and that the caller does not hand on to its own caller.
//!
//! A value means failure if it is negative and the function also returns
//! others (orderings excepted), or if it is only returned after something the
//! function called has failed. The tests of a caller split all integers into
//! cells; a failure value is lost if its cell is the open-ended "anything
//! else" one. What the caller itself then returns decides doubtful cases.

mod dropped;
mod text;
mod wanted;

use super::{one_cause, FamilyAnalysis, Store};
use crate::contract::*;
use crate::ir::*;
use crate::program::expr::{const_int, short, stmt_exprs, strip_casts, term_expr, walk};
use crate::program::flow::{self, EdgeKind};
use crate::program::models::NullKind;
use crate::program::place::clobber;
use crate::program::*;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub struct ReturnDomain;

/// A call by (block, statement) inside the function being analysed.
type CallId = (u32, u32);

/// Larger than any code a test would name: a cell containing it is the one
/// for "anything else".
const ANYTHING: i64 = 0x3fff_ffff;

fn negatives() -> Ranges {
    Ranges::new([(i64::MIN, -1)])
}

fn positives() -> Ranges {
    Ranges::new([(1, i64::MAX)])
}

fn non_negatives() -> Ranges {
    Ranges::new([(0, i64::MAX)])
}

fn overlap(a: &Ranges, b: &Ranges) -> bool {
    !a.intersect(b).is_empty()
}

/// One value stands for a set in messages and questions: the one nearest 0.
fn sample(r: &Ranges) -> i64 {
    let near = |&(lo, hi): &(i64, i64)| if hi < 0 { hi } else { lo.max(0) };
    let all = r.as_slice().iter().map(near);
    all.min_by_key(|v| v.unsigned_abs()).unwrap_or(0)
}

/// Where a value came from.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Origin {
    /// A constant named at this point, and whether a failure led to it.
    Const(Point, bool),
    /// The outcome of a comparison made at this point.
    Truth(Point),
    Call(CallId),
    Other,
}

/// Possible values with one origin.
#[derive(Debug, Clone, PartialEq)]
struct Atom {
    from: Origin,
    /// For calls these are values of the *result*, before any conversion.
    vals: Ranges,
    /// For calls: the result was converted to an unsigned type this wide.
    unsigned: Option<u32>,
}

impl Atom {
    fn new(from: Origin, vals: Ranges) -> Atom {
        Atom {
            from,
            vals,
            unsigned: None,
        }
    }

    /// The origin's values for which the converted value is in `set`.
    fn before_conversion(&self, set: &Ranges) -> Ranges {
        let Some(bits) = self.unsigned else {
            return set.clone();
        };
        let (half, full) = (1i64 << (bits - 1), 1i64 << bits);
        let high = set.intersect(&Ranges::new([(half, full - 1)]));
        let wrapped = high.as_slice().iter().map(|(a, b)| (a - full, b - full));
        set.intersect(&Ranges::new([(0, half - 1)]))
            .union(&Ranges::new(wrapped))
    }

    /// The possible values after conversion.
    fn converted(&self) -> Ranges {
        match self.unsigned {
            Some(bits) => to_unsigned(&self.vals, bits),
            None => self.vals.clone(),
        }
    }
}

fn to_unsigned(r: &Ranges, bits: u32) -> Ranges {
    let full = 1i64 << bits;
    let wrapped = r.intersect(&Ranges::new([(-full, -1)]));
    let wrapped = wrapped.as_slice().iter().map(|(a, b)| (a + full, b + full));
    r.intersect(&Ranges::new([(0, full - 1)]))
        .union(&Ranges::new(wrapped))
}

/// Sorts atoms and merges those with the same origin.
fn normalise(mut atoms: Vec<Atom>) -> Vec<Atom> {
    atoms.retain(|a| !a.vals.is_empty());
    atoms.sort_by_key(|a| (a.from, a.unsigned));
    atoms.dedup_by(|b, a| {
        let same = (a.from, a.unsigned) == (b.from, b.unsigned);
        if same {
            a.vals = a.vals.union(&b.vals);
        }
        same
    });
    atoms
}

/// Everything a value may be.
fn all_values(atoms: &[Atom]) -> Ranges {
    let all = atoms.iter().map(Atom::converted);
    all.fold(Ranges::empty(), |all, r| all.union(&r))
}

fn is_unknown(atoms: &[Atom]) -> bool {
    atoms
        .iter()
        .any(|a| a.from == Origin::Other && a.vals.is_all())
}

#[derive(Clone)]
struct State {
    aliases: Aliases,
    /// Absent means nothing is known.
    vals: PlaceMap<Vec<Atom>>,
    /// Something this path called has failed.
    failing: bool,
    /// For watched calls made on this path: the results that lead here.
    known: BTreeMap<CallId, Ranges>,
}

impl flow::Domain for State {
    fn join(&mut self, other: &Self) -> bool {
        let mut changed = self.aliases.join(&other.aliases);
        changed |= self.vals.join_with(&other.vals, |a, b| {
            if a == b {
                return a.cloned();
            }
            let unknown = vec![Atom::new(Origin::Other, Ranges::all())];
            let mut all = a.unwrap_or(&unknown).clone();
            all.extend(b.unwrap_or(&unknown).iter().cloned());
            let all = normalise(all);
            let telling = all.iter().any(|a| a.from != Origin::Other);
            (telling || !is_unknown(&all)).then_some(all)
        });
        if self.failing && !other.failing {
            self.failing = false;
            changed = true;
        }
        for (c, r) in &other.known {
            match self.known.get_mut(c) {
                Some(old) if r.is_subset(old) => continue,
                Some(old) => *old = old.union(r),
                None => {
                    self.known.insert(*c, r.clone());
                }
            }
            changed = true;
        }
        changed
    }

    fn forget(&mut self, var: &Place) {
        self.vals.kill(var);
        self.aliases.kill(var);
    }
}

/// Some values a function returns, all from one place.
#[derive(Debug, Clone, PartialEq)]
struct Item {
    vals: Ranges,
    /// Where the value is chosen: the return, or the assignment of a constant
    /// to the variable returned.
    at: Point,
    /// The return.
    ret: Point,
    /// The callee whose result this is.
    via: Option<FnRef>,
    /// Only returned after something failed.
    error: bool,
    /// Of the whole chain of calls it comes through, as are the next two.
    confidence: f64,
    steps: u32,
    programs: ProgramSet,
    /// Only returned if these parameters, by index, have one of these values.
    given: Given,
}

type Given = BTreeMap<usize, Ranges>;

impl Item {
    /// Whether a call with these arguments can return it. Arguments that are
    /// missing may be anything.
    fn possible(&self, args: &[Ranges]) -> bool {
        let mut given = self.given.iter();
        given.all(|(i, r)| args.get(*i).is_none_or(|a| a.is_empty() || overlap(a, r)))
    }

    /// Also returned under other conditions: only what both need remains.
    fn also_given(&mut self, other: &Given) {
        self.given.retain(|i, r| {
            let both = other.get(i).map(|o| r.union(o));
            *r = both.unwrap_or_else(Ranges::all);
            !r.is_all()
        });
    }
}

/// What a function returns and what it means.
#[derive(Debug, Clone, Default, PartialEq)]
struct Domain {
    /// Empty for library functions.
    items: Vec<Item>,
    fail: Ranges,
    /// Positive values returned after failures by a function that otherwise
    /// uses negative ones. Often a deliberate third outcome.
    odd: Ranges,
    /// Known values that do not mean failure.
    ok: Ranges,
    /// It may return other values too.
    unsure: bool,
    /// Returns less, equal or greater, like `strcmp`.
    ordering: bool,
    /// The normal outcome is 0, so positive values are something special.
    zero_is_normal: bool,
}

impl Domain {
    fn may_succeed_with(&self, set: &Ranges) -> bool {
        overlap(&self.ok, set) || self.unsure && overlap(set, &non_negatives())
    }

    /// Whether it answers yes or no, apart from failures.
    fn is_verdict(&self) -> bool {
        let answers = Ranges::new([(0, 1)]);
        !self.unsure && self.ok.contains(1) && self.ok.is_subset(&answers)
    }

    /// Failure values whose set is open-ended ("some negative number").
    fn is_vague(set: &Ranges) -> bool {
        set.as_slice()
            .iter()
            .any(|(lo, hi)| hi.abs_diff(*lo) > 4096)
    }

    /// The most certain way to return `v` in one of these programs, if called
    /// with these arguments.
    fn item(&self, v: i64, programs: &ProgramSet, args: &[Ranges]) -> Option<&Item> {
        let with = self.items.iter().filter(|i| i.possible(args));
        let with = with.filter(|i| i.vals.contains(v) && i.programs.meets(programs));
        with.reduce(|a, b| {
            let better = (b.error, b.confidence, a.steps)
                .partial_cmp(&(a.error, a.confidence, b.steps))
                .expect("finite");
            if better.is_gt() {
                b
            } else {
                a
            }
        })
    }

    /// Failure values that can come back in one of these programs from a call
    /// with these arguments.
    fn failures_in(&self, programs: &ProgramSet, args: &[Ranges]) -> Ranges {
        let bad = self.fail.union(&self.odd);
        if self.items.is_empty() {
            return bad;
        }
        let here = self.items.iter();
        let here = here.filter(|i| i.programs.meets(programs) && i.possible(args));
        let all = here.fold(Ranges::empty(), |all, i| all.union(&i.vals));
        bad.intersect(&all)
    }
}

struct Values<'a> {
    program: &'a Program,
    domains: &'a Summaries<Domain>,
    watched: BTreeSet<CallId>,
}

impl<'a> Values<'a> {
    fn new(program: &'a Program, domains: &'a Summaries<Domain>) -> Self {
        Values {
            program,
            domains,
            watched: BTreeSet::new(),
        }
    }

    fn domain(&self, f: &FnRef) -> Cow<'a, Domain> {
        let name = match f {
            FnRef::Def(g) => return Cow::Borrowed(self.domains.get(*g)),
            FnRef::Lib(n) => n,
        };
        let mut d = Domain {
            unsure: true,
            ..Domain::default()
        };
        if let Some(m) = self.program.models.get(name) {
            match m.returns_null {
                Some(NullKind::Never) => d.ok = positives(),
                Some(_) => (d.fail, d.ok) = (Ranges::single(0), positives()),
                None if !m.failure.is_empty() => {
                    // "Any negative" is a promise to callers; -1 is what
                    // implementations return.
                    let open = m.failure.contains(-1) && Domain::is_vague(&m.failure);
                    d.fail = if open {
                        Ranges::single(-1)
                    } else {
                        m.failure.clone()
                    };
                    d.ok = if !m.success.is_empty() {
                        m.success.clone()
                    } else if d.fail.is_subset(&negatives()) {
                        non_negatives()
                    } else {
                        d.fail.complement()
                    };
                }
                None => {}
            }
            d.unsure = d.fail.is_empty() && d.ok.is_empty();
            d.zero_is_normal = d.ok == Ranges::single(0);
        }
        Cow::Owned(d)
    }

    /// Whether all these results of a call to `f` mean that it failed.
    fn all_failures(&self, f: &FnRef, vals: &Ranges) -> bool {
        let d = self.domain(f);
        if !d.fail.is_empty() || !d.unsure {
            let rest = vals.minus(&d.fail);
            return overlap(vals, &d.fail) && !overlap(&rest, &d.odd) && !d.may_succeed_with(&rest);
        }
        // Convention, for functions nothing else is known about.
        let described = matches!(f, FnRef::Lib(n) if self.program.models.get(n).is_some());
        let pointer = self
            .program
            .return_type(f)
            .is_some_and(|t| t.kind == TyKind::Ptr);
        !d.ordering && !described && !pointer && vals.is_subset(&negatives())
    }

    fn targets(&self, f: FnIdx, (block, stmt): CallId) -> Vec<&'a Target> {
        let at = Point {
            func: f,
            block,
            stmt,
        };
        let site = self.program.calls().site(at);
        site.map_or(vec![], |s| s.callees().collect())
    }

    /// If `e` is a comparison with a constant: `e` is 1 exactly when the
    /// returned expression is in the set.
    fn truth<'e>(&self, f: FnIdx, e: &'e Expr) -> Option<(&'e Expr, Ranges)> {
        match e {
            Expr::Cast { e, .. } => self.truth(f, e),
            Expr::Un { op, e } if op == "!" => Some(match self.truth(f, e) {
                Some((x, set)) => (x, set.complement()),
                None => (e, Ranges::single(0)),
            }),
            Expr::Bin { op, l, r } => {
                let rel = Rel::parse(op)?;
                if let (Some(0), Rel::Eq | Rel::Ne) = (const_int(r), rel) {
                    if let Some((x, set)) = self.truth(f, l) {
                        let negated = rel == Rel::Eq;
                        return Some((x, if negated { set.complement() } else { set }));
                    }
                }
                let wide = |e| {
                    let t = self.program.type_of(f, e);
                    t.is_some_and(|t| t.kind == TyKind::Int && t.signed == Some(false))
                };
                let test = Test {
                    lhs: l,
                    rel,
                    rhs: r,
                    unsigned: wide(l) || wide(r),
                };
                test.values()
            }
            _ => None,
        }
    }

    fn eval(&self, at: Point, e: &Expr, st: &State) -> Vec<Atom> {
        let constant = |v| vec![Atom::new(Origin::Const(at, st.failing), Ranges::single(v))];
        let other = |r| vec![Atom::new(Origin::Other, r)];
        if self.truth(at.func, e).is_some() {
            return vec![Atom::new(Origin::Truth(at), Ranges::new([(0, 1)]))];
        }
        match e {
            Expr::Int { v } => constant(*v),
            Expr::Null => constant(0),
            Expr::Str { .. } | Expr::Func { .. } | Expr::Addr { .. } => other(positives()),
            Expr::Cast { ty, e } => {
                let mut atoms = self.eval(at, e, st);
                let (TyKind::Int, Some(false), Some(bits @ 1..=32)) = (ty.kind, ty.signed, ty.bits)
                else {
                    return atoms;
                };
                for a in &mut atoms {
                    match a.from {
                        Origin::Call(_) => {
                            a.unsigned = Some(a.unsigned.map_or(bits, |old| old.min(bits)));
                        }
                        _ if a.vals.is_all() => a.vals = Ranges::new([(0, (1 << bits) - 1)]),
                        _ => a.vals = to_unsigned(&a.vals, bits),
                    }
                }
                normalise(atoms)
            }
            Expr::Un { op, e } if op == "-" => {
                let atoms = self.eval(at, e, st);
                match &atoms[..] {
                    [Atom {
                        from: Origin::Const(..),
                        vals,
                        ..
                    }] => constant(sample(vals).wrapping_neg()),
                    // `return -errno;` and the like.
                    _ if st.failing || atoms.iter().all(|a| a.vals.is_subset(&positives())) => {
                        other(negatives())
                    }
                    _ => other(Ranges::all()),
                }
            }
            _ => {
                let known = Place::of(e).and_then(|p| {
                    let names = st.aliases.names(&p);
                    names.iter().find_map(|n| st.vals.get(n)).cloned()
                });
                known.unwrap_or_else(|| {
                    let ty = self.program.type_of(at.func, e);
                    let unsigned = ty.is_some_and(|t| {
                        t.kind == TyKind::Int
                            && t.signed == Some(false)
                            && t.bits.is_some_and(|b| b < 64)
                    });
                    other(if unsigned {
                        non_negatives()
                    } else {
                        Ranges::all()
                    })
                })
            }
        }
    }

    fn summarize(&self, f: FnIdx) -> Domain {
        let func = self.program.func(f);
        let mut d = Domain::default();
        if !matches!(func.ret.kind, TyKind::Int | TyKind::Ptr) {
            return d;
        }
        let mut unknown_at: Option<Point> = None;
        let mut orders = false;
        let own = self.program.programs(f);
        let params = self.kept_params(f);
        let flow = Flow::run(self.program, f, self);
        flow.replay(self.program, f, self, |at, step, st| {
            let Some(e) = returned(step) else { return };
            let known = params.iter().filter_map(|(i, p)| {
                let r = all_values(st.vals.get(p)?);
                (!r.is_all()).then_some((*i, r))
            });
            let given: Given = known.collect();
            for a in self.eval(at, e, st) {
                if let Origin::Call(c) = a.from {
                    let targets = self.targets(f, c);
                    if targets.is_empty() {
                        d.add_unknown(&a, at, st.failing, own, &mut unknown_at);
                    }
                    for t in targets {
                        orders |= self.add_result(&mut d, &a, t, at, st.failing, &mut unknown_at);
                    }
                    continue;
                }
                let (from, error) = match a.from {
                    Origin::Const(p, error) => (p, error || st.failing),
                    _ => (at, st.failing),
                };
                if a.from == Origin::Other {
                    d.add_unknown(&a, at, st.failing, own, &mut unknown_at);
                } else {
                    d.add(Item {
                        vals: a.vals,
                        at: from,
                        ret: at,
                        via: None,
                        error,
                        confidence: 1.0,
                        steps: 0,
                        programs: self.program.programs(f).clone(),
                        given: given.clone(),
                    });
                }
            }
        });
        self.interpret(f, &mut d, orders, unknown_at);
        d
    }

    /// Parameters that keep their value: never assigned, address never taken.
    fn kept_params(&self, f: FnIdx) -> Vec<(usize, Place)> {
        let func = self.program.func(f);
        let mut changed: BTreeSet<Place> = BTreeSet::new();
        for s in func.blocks.iter().flat_map(|b| &b.stmts) {
            match &s.kind {
                StmtKind::Assign { dst, .. } | StmtKind::Call { dst: Some(dst), .. } => {
                    changed.extend(Place::of(dst));
                }
                _ => {}
            }
        }
        let terms = func.blocks.iter().filter_map(|b| term_expr(&b.term));
        let stmts = func.blocks.iter().flat_map(|b| &b.stmts);
        for e in stmts.flat_map(stmt_exprs).chain(terms) {
            walk(e, &mut |e| {
                if let Expr::Addr { e } = e {
                    changed.extend(Place::of(e));
                }
            });
        }
        let params = func.params.iter().enumerate();
        let places = params.map(|(i, p)| (i, Place::var(Root::Param(p.name.as_str().into()))));
        places.filter(|(_, p)| !changed.contains(p)).collect()
    }

    /// Adds what `f` returns when it returns the result `a` of calling `t`.
    /// Returns whether that is an ordering.
    fn add_result(
        &self,
        d: &mut Domain,
        a: &Atom,
        t: &Target,
        at: Point,
        failing: bool,
        unknown_at: &mut Option<Point>,
    ) -> bool {
        let callee = self.domain(&t.func);
        let mut add = |vals: &Ranges, error, confidence, steps, programs: &ProgramSet| {
            let part = Atom {
                vals: a.vals.intersect(vals),
                ..a.clone()
            };
            let vals = part.converted();
            if !vals.is_empty() {
                d.add(Item {
                    vals,
                    at,
                    ret: at,
                    via: Some(t.func.clone()),
                    error,
                    confidence: t.confidence * confidence,
                    steps: steps + 1,
                    programs: t.programs.intersect(programs),
                    given: Given::new(),
                });
            }
        };
        for i in &callee.items {
            let error = i.error || failing;
            add(&i.vals, error, i.confidence, i.steps, &i.programs);
        }
        if callee.items.is_empty() {
            add(&callee.fail, true, 1.0, 0, &t.programs);
            add(&callee.ok, failing, 1.0, 0, &t.programs);
        }
        if callee.unsure {
            d.add_unknown(a, at, failing, &t.programs, unknown_at);
        }
        callee.ordering
    }

    /// Decides which returned values mean failure.
    fn interpret(&self, f: FnIdx, d: &mut Domain, orders: bool, unknown_at: Option<Point>) {
        let func = self.program.func(f);
        let union = |keep: &dyn Fn(&Item) -> bool| {
            let kept = d.items.iter().filter(|i| keep(i));
            kept.fold(Ranges::empty(), |all, i| all.union(&i.vals))
        };
        let all = union(&|_| true);
        let normal = union(&|i| !i.error);
        let only_errors = all.minus(&normal);
        let negative = all.intersect(&negatives());

        let compares = || {
            let same_types = matches!(&func.params[..], [a, b, ..] if a.ty.s == b.ty.s);
            same_types && self.compares_params(f)
        };
        let callback = || {
            let callers = self.program.calls().callers(&FnRef::Def(f)).iter();
            let mut sites = callers.filter_map(|at| self.program.calls().site(*at));
            sites.any(|s| {
                let mut targets = s.targets.iter();
                targets.any(|t| t.func == FnRef::Def(f) && t.via == Via::Callback)
            })
        };
        let signs = negative.is_subset(&Ranges::single(-1)) || Domain::is_vague(&negative);
        d.ordering = !negative.is_empty()
            && signs
            && !overlap(&only_errors, &negatives())
            && (orders || overlap(&all, &positives()) && (callback() || compares()));

        let mut late = only_errors.intersect(&non_negatives());
        if !d.ordering && !negative.is_empty() {
            d.fail = negative;
            d.odd = late.intersect(&positives());
            late = Ranges::empty();
        } else if normal.is_empty() && !d.unsure {
            // Every path fails the same way: nothing to tell apart.
            late = Ranges::empty();
        }
        d.fail = d.fail.union(&late);
        d.ok = all.minus(&d.fail).minus(&d.odd);

        // The success value usually comes last in the source.
        let place = |p: Point| {
            let l = self.program.loc(p);
            (l.line, l.col)
        };
        let ok = d.items.iter().filter(|i| overlap(&i.vals, &d.ok));
        let last = ok.max_by_key(|i| place(i.at));
        d.zero_is_normal = last.is_some_and(|i| {
            let later_unknown = unknown_at.is_some_and(|u| place(u) > place(i.at));
            let through = i
                .via
                .as_ref()
                .is_some_and(|v| self.domain(v).zero_is_normal);
            !later_unknown && (through || i.vals == Ranges::single(0))
        });
    }

    /// Whether the edge leaves the loop that repeats a pointer-returning call:
    /// `while ((p = next(it)) != NULL)`. NULL is then the normal end.
    fn ends_iteration(&self, edge: &Edge, call: CallId) -> bool {
        let f = edge.from.func;
        let pointer = |t: &&Target| {
            let ty = self.program.return_type(&t.func);
            ty.is_some_and(|t| t.kind == TyKind::Ptr)
        };
        let blocks = &self.program.func(f).blocks;
        let leads_to_call = |from: Vec<u32>| {
            let mut seen: BTreeSet<u32> = from.iter().copied().collect();
            let mut todo = from;
            while let Some(b) = todo.pop() {
                if b == call.0 {
                    return true;
                }
                let next = flow::successors(&blocks[b as usize].term.kind).into_iter();
                todo.extend(next.filter(|s| seen.insert(*s)));
            }
            false
        };
        self.targets(f, call).iter().all(pointer)
            && leads_to_call(flow::successors(&blocks[call.0 as usize].term.kind))
            && !leads_to_call(vec![edge.to])
    }

    /// Whether `f` finds out which of its first two parameters is greater, or
    /// what they lead to: `a->n < b->n`, `*a - *b`.
    fn compares_params(&self, f: FnIdx) -> bool {
        let func = self.program.func(f);
        // Variables computed from each of the two, in any number of steps.
        let mut from: [BTreeSet<Root>; 2] = Default::default();
        for (set, p) in from.iter_mut().zip(&func.params) {
            set.insert(Root::Param(p.name.as_str().into()));
        }
        let mentions = |e: &Expr, set: &BTreeSet<Root>| {
            let mut found = false;
            walk(e, &mut |e| {
                if matches!(e, Expr::Var { .. }) {
                    found |= Place::of(e).is_some_and(|p| set.contains(&p.root));
                }
            });
            found
        };
        let stmts = || func.blocks.iter().flat_map(|b| &b.stmts);
        loop {
            let mut grown = false;
            for s in stmts() {
                let (dst, sources) = match &s.kind {
                    StmtKind::Assign { dst, src } => (dst, std::slice::from_ref(src)),
                    StmtKind::Call {
                        dst: Some(dst),
                        args,
                        ..
                    } => (dst, &args[..]),
                    _ => continue,
                };
                let Some(root) = Place::of(dst).map(|p| p.root) else {
                    continue;
                };
                for set in &mut from {
                    if sources.iter().any(|e| mentions(e, set)) {
                        grown |= set.insert(root.clone());
                    }
                }
            }
            if !grown {
                break;
            }
        }
        let side = |e: &Expr| (mentions(e, &from[0]), mentions(e, &from[1]));
        let compares = |e: &Expr| {
            let mut found = false;
            walk(e, &mut |e| {
                if let Expr::Bin { op, l, r } = e {
                    let orders = matches!(op.as_str(), "<" | ">" | "<=" | ">=" | "-");
                    let sides = (side(l), side(r));
                    let apart = [
                        ((true, false), (false, true)),
                        ((false, true), (true, false)),
                    ];
                    found |= orders && apart.contains(&sides);
                }
            });
            found
        };
        stmts().any(|s| stmt_exprs(s).into_iter().any(compares))
            || func
                .blocks
                .iter()
                .filter_map(|b| term_expr(&b.term))
                .any(compares)
    }

    /// Sets the value of a place under all its names.
    fn learn(&self, st: &mut State, p: &Place, v: &[Atom]) {
        for n in st.aliases.names(p) {
            if n.is_precise() {
                st.vals.set(n, v.to_vec());
            }
        }
    }
}

fn returned(step: Step<'_>) -> Option<&Expr> {
    match step {
        Step::Term(Term {
            kind: TermKind::Return { value },
            ..
        }) => value.as_ref(),
        _ => None,
    }
}

impl Domain {
    fn add(&mut self, new: Item) {
        if new.programs.is_empty() {
            return;
        }
        let same = |i: &&mut Item| (i.at, &i.via, i.error) == (new.at, &new.via, new.error);
        for old in self.items.iter_mut().filter(same) {
            let covers = old.confidence >= new.confidence
                && old.steps <= new.steps
                && new.programs.is_subset(&old.programs);
            if covers && new.vals.is_subset(&old.vals) {
                old.also_given(&new.given);
                return;
            }
            // Equally good apart from the length of the way.
            if (old.confidence, &old.programs) == (new.confidence, &new.programs) {
                old.also_given(&new.given);
                old.vals = old.vals.union(&new.vals);
                old.steps = old.steps.min(new.steps);
                return;
            }
        }
        self.items.push(new);
    }

    /// Adds values of unknown origin. Only their sign can be known.
    fn add_unknown(
        &mut self,
        a: &Atom,
        at: Point,
        error: bool,
        programs: &ProgramSet,
        unknown_at: &mut Option<Point>,
    ) {
        let vals = a.converted();
        if overlap(&vals, &negatives()) && overlap(&vals, &non_negatives()) {
            self.unsure = true;
            *unknown_at = Some(at);
        } else {
            self.add(Item {
                vals,
                at,
                ret: at,
                via: None,
                error,
                confidence: 1.0,
                steps: 0,
                programs: programs.clone(),
                given: Given::new(),
            });
        }
    }
}

impl Analysis for Values<'_> {
    type State = State;

    fn entry(&self, _: FnIdx) -> State {
        State {
            aliases: Aliases::default(),
            vals: PlaceMap::default(),
            failing: false,
            known: BTreeMap::new(),
        }
    }

    fn stmt(&self, at: Point, stmt: &Stmt, st: &mut State) {
        let (dst, value) = match &stmt.kind {
            StmtKind::Assign { dst, src } => (dst, self.eval(at, src, st)),
            StmtKind::Call { dst, .. } => {
                let targets = self.program.calls().site(at);
                let targets = targets.map_or(&[][..], |s| &s.targets);
                let project = targets.iter().any(|t| t.func.def().is_some());
                for p in clobber(stmt, project) {
                    for l in st.aliases.locations(&p) {
                        st.vals.kill(&l);
                    }
                }
                st.aliases.call(stmt, project);
                let written = |p: &Place| self.program.may_write(project, p);
                st.vals.retain(|p, _| !written(p));
                st.aliases.forget_all(written);
                let id = (at.block, at.stmt);
                if self.watched.contains(&id) {
                    st.known.insert(id, Ranges::all());
                }
                let Some(dst) = dst else { return };
                (dst, vec![Atom::new(Origin::Call(id), Ranges::all())])
            }
            _ => return,
        };
        let Some(place) = Place::of(dst) else { return };
        let locations = st.aliases.locations(&place);
        for l in &locations {
            st.vals.kill(l);
        }
        match &stmt.kind {
            StmtKind::Assign { src, .. } => st.aliases.assign(&place, src),
            _ => st.aliases.kill(&place),
        }
        if value.iter().any(|a| a.from != Origin::Other) || !is_unknown(&value) {
            for l in locations.into_iter().filter(Place::is_precise) {
                st.vals.set(l, value.clone());
            }
        }
    }

    fn edge(&self, edge: &Edge, st: &mut State) -> bool {
        let Some((e, allowed)) = edge.values() else {
            return true;
        };
        let at = edge.from;
        let inner = strip_casts(e);
        let Some(p) = Place::of(inner) else {
            return true;
        };
        let (plain, seen) = (self.eval(at, inner, st), self.eval(at, e, st));
        if plain.len() != seen.len() {
            return true;
        }
        let narrow = |(a, b): (&Atom, &Atom)| {
            let set = match a.from {
                Origin::Call(_) => b.before_conversion(&allowed),
                _ if a.vals == b.vals => allowed.clone(),
                Origin::Const(..) if overlap(&b.vals, &allowed) => Ranges::all(),
                Origin::Const(..) => Ranges::empty(),
                _ => Ranges::all(),
            };
            Atom {
                vals: a.vals.intersect(&set),
                ..a.clone()
            }
        };
        let now = normalise(plain.iter().zip(&seen).map(narrow).collect());
        if now.is_empty() {
            return false;
        }
        if let [Atom {
            from: Origin::Call(c),
            vals,
            ..
        }] = &now[..]
        {
            if plain.len() == 1 {
                if let Some(k) = st.known.get_mut(c) {
                    *k = k.intersect(vals);
                }
            }
        }
        let failed = |a: &Atom| match a.from {
            Origin::Const(_, error) => error,
            Origin::Call(c) => {
                let targets = self.targets(at.func, c);
                !targets.is_empty()
                    && targets.iter().all(|t| self.all_failures(&t.func, &a.vals))
                    && !self.ends_iteration(edge, c)
            }
            _ => false,
        };
        let failed = now.iter().all(failed);
        if now != plain && (now.iter().any(|a| a.from != Origin::Other) || !is_unknown(&now)) {
            self.learn(st, &p, &now);
        }
        if failed && !st.failing {
            st.failing = true;
            // `ret = -1` before the failure is returned because of it.
            for v in st.vals.values_mut() {
                for a in v.iter_mut() {
                    if let Origin::Const(_, error) = &mut a.from {
                        *error = true;
                    }
                }
                *v = normalise(std::mem::take(v));
            }
        }
        true
    }
}

/// What a caller does with the result of one call.
#[derive(Debug, Clone, Default)]
struct Use {
    /// Tests: where, and a set of results told from the rest. Both sides of
    /// a test are listed.
    tests: Vec<(Point, Ranges)>,
    /// Results it returns to its own caller.
    returned: Ranges,
    /// Results it compares with something that is not constant.
    compared: Ranges,
    /// Results used as an index, a size or in arithmetic.
    counted: Ranges,
    /// Results given to a project function, or stored for others to see.
    shared: Ranges,
    /// The result is read at all, or lives in a shared place.
    read: bool,
    /// The call is made while handling an earlier failure.
    failing: bool,
    /// What each argument may be.
    args: Vec<Ranges>,
}

impl Use {
    /// The results no test tells apart from `v`.
    fn cell(&self, v: i64) -> Ranges {
        let sides = self.tests.iter().map(|(_, t)| match t.contains(v) {
            true => t.clone(),
            false => t.complement(),
        });
        sides.fold(Ranges::all(), |cell, s| cell.intersect(&s))
    }

    /// Whether `v` is lumped together with success under "anything else".
    fn misses(&self, d: &Domain, v: i64) -> bool {
        let cell = self.cell(v);
        cell.contains(ANYTHING) && d.may_succeed_with(&cell)
    }

    /// Whether the caller deals with `v`, or leaves that to its own caller.
    fn handles(&self, d: &Domain, v: i64) -> bool {
        !self.misses(d, v) || self.returned.contains(v) || self.compared.contains(v)
    }

    fn checks(&self) -> bool {
        !self.tests.is_empty() || !self.returned.is_empty() || !self.compared.is_empty()
    }

    fn is_ignored(&self) -> bool {
        !self.read && !self.checks() && self.counted.is_empty() && self.shared.is_empty()
    }

    /// Splits a set of results into parts treated alike.
    fn parts(&self, set: &Ranges) -> Vec<Ranges> {
        let mut parts = vec![set.clone()];
        for (_, t) in &self.tests {
            parts = parts
                .into_iter()
                .flat_map(|p| [p.intersect(t), p.minus(t)])
                .filter(|p| !p.is_empty())
                .collect();
        }
        parts
    }

    fn add_test(&mut self, at: Point, set: Ranges) {
        for side in [set.complement(), set] {
            let trivial = side.is_empty() || side.is_all();
            if !trivial && !self.tests.iter().any(|(p, t)| (*p, t) == (at, &side)) {
                self.tests.push((at, side));
            }
        }
    }
}

/// Collects the uses of every call result in a function.
struct Collector<'a> {
    values: &'a Values<'a>,
    f: FnIdx,
    uses: BTreeMap<CallId, Use>,
}

impl Collector<'_> {
    /// Applies `note` to each call whose result `e` may hold.
    fn each(&mut self, at: Point, e: &Expr, st: &State, note: impl Fn(&mut Use, &Atom)) {
        for a in self.values.eval(at, e, st) {
            if let Origin::Call(c) = a.from {
                note(self.uses.entry(c).or_default(), &a);
            }
        }
    }

    fn test(&mut self, at: Point, e: &Expr, set: &Ranges, st: &State) {
        self.each(at, e, st, |u, a| u.add_test(at, a.before_conversion(set)));
    }

    /// Looks at everything inside an expression that is evaluated.
    fn expr(&mut self, at: Point, e: &Expr, st: &State) {
        let mut inside = vec![];
        walk(e, &mut |x| inside.push(x));
        for x in inside {
            match x {
                Expr::Bin { op, l, r } if Rel::parse(op).is_some() => {
                    if let Some((v, set)) = self.values.truth(self.f, x) {
                        self.test(at, v, &set, st);
                    } else {
                        for side in [l, r] {
                            self.compared(at, side, st);
                        }
                    }
                }
                Expr::Un { op, .. } if op == "!" => {
                    if let Some((v, set)) = self.values.truth(self.f, x) {
                        self.test(at, v, &set, st);
                    }
                }
                Expr::Bin { op, l, r } if matches!(op.as_str(), "+" | "-" | "*" | "<<") => {
                    for side in [l, r] {
                        self.counted(at, side, st);
                    }
                }
                Expr::Index { idx, .. } => self.counted(at, idx, st),
                Expr::Var { .. } | Expr::Field { .. } | Expr::Deref { .. } => {
                    self.each(at, x, st, |u, _| u.read = true);
                }
                _ => {}
            }
        }
    }

    fn compared(&mut self, at: Point, e: &Expr, st: &State) {
        self.each(at, e, st, |u, a| u.compared = u.compared.union(&a.vals));
    }

    fn counted(&mut self, at: Point, e: &Expr, st: &State) {
        self.each(at, e, st, |u, a| u.counted = u.counted.union(&a.vals));
    }

    fn shared(&mut self, at: Point, e: &Expr, st: &State) {
        self.each(at, e, st, |u, a| u.shared = u.shared.union(&a.vals));
    }

    fn visit(&mut self, at: Point, step: Step, st: &State) {
        let program = self.values.program;
        let private = |dst: &Expr| {
            Place::of(dst).is_some_and(|p| {
                let Root::Local(n) = &p.root else {
                    return !p.is_global() && !p.is_indirect();
                };
                let locals = &program.func(at.func).locals;
                !p.is_indirect() && !locals.iter().any(|v| *v.name == **n && v.is_static)
            })
        };
        match step {
            Step::Stmt(s) => match &s.kind {
                StmtKind::Assign { dst, src } => {
                    self.expr(at, src, st);
                    if !private(dst) {
                        self.shared(at, src, st);
                    }
                }
                StmtKind::Call { dst, args, callee } => {
                    if let Callee::Indirect { expr } = callee {
                        self.expr(at, expr, st);
                    }
                    let site = program.calls().site(at);
                    let project = site.is_some_and(|s| s.callees().any(|t| t.func.def().is_some()));
                    for a in args {
                        self.expr(at, a, st);
                        if project {
                            self.shared(at, a, st);
                        }
                        // A signed result passed where a size is wanted.
                        if let Expr::Cast { ty, .. } = a {
                            if ty.kind == TyKind::Int
                                && ty.signed == Some(false)
                                && ty.bits == Some(64)
                            {
                                self.counted(at, a, st);
                            }
                        }
                    }
                    let given = args
                        .iter()
                        .map(|a| all_values(&self.values.eval(at, a, st)));
                    let given = given.collect();
                    let u = self.uses.entry((at.block, at.stmt)).or_default();
                    u.args = given;
                    u.failing = st.failing;
                    u.read |= dst.as_ref().is_some_and(|d| !private(d));
                }
                _ => {}
            },
            Step::Term(t) => {
                if let TermKind::Return { value: Some(e) } = &t.kind {
                    self.expr(at, e, st);
                    self.each(at, e, st, |u, a| u.returned = u.returned.union(&a.vals));
                    return;
                }
                for edge in flow::edges(program, at.func, at.block) {
                    if let Some((e, set)) = edge.values() {
                        self.expr(at, e, st);
                        self.test(at, e, &set, st);
                    } else if let EdgeKind::Cond(test) = &edge.kind {
                        for side in [test.lhs, test.rhs] {
                            self.expr(at, side, st);
                            self.compared(at, side, st);
                        }
                    }
                }
            }
        }
    }
}

/// Where the results of watched calls lead inside their function.
#[derive(Default)]
struct Fates {
    /// Values the function returns, with the results that lead there.
    outs: Vec<(Point, Atom, BTreeMap<CallId, Ranges>)>,
    /// The same where a constant or comparison was assigned.
    chosen: HashMap<Point, BTreeMap<CallId, Ranges>>,
    /// Comparisons of a result: true for these.
    truths: HashMap<Point, Vec<(CallId, Ranges)>>,
    /// Blocks: the results that lead there, number of statements, and whether
    /// the function ends there.
    blocks: Vec<(BTreeMap<CallId, Ranges>, usize, bool)>,
    /// Per reachable block: the results that lead there.
    entry: HashMap<u32, BTreeMap<CallId, Ranges>>,
}

#[derive(Debug, Default)]
struct Fate {
    returns: Ranges,
    /// It may return something else as well.
    unknown: bool,
}

impl Fates {
    fn of(values: &Values, f: FnIdx, watched: BTreeSet<CallId>) -> Fates {
        let program = values.program;
        let values = Values { watched, ..*values };
        let flow = Flow::run(program, f, &values);
        let mut out = Fates::default();
        for b in &program.func(f).blocks {
            if let Some(st) = flow.at_entry(b.id) {
                let ends = matches!(b.term.kind, TermKind::Return { .. } | TermKind::Unreachable);
                let size = b.stmts.len() + 1;
                out.blocks.push((st.known.clone(), size, ends));
                out.entry.insert(b.id, st.known.clone());
            }
        }
        flow.replay(program, f, &values, |at, step, st| {
            let value = match step {
                Step::Stmt(Stmt {
                    kind: StmtKind::Assign { src, .. },
                    ..
                }) => src,
                _ => match returned(step) {
                    Some(e) => e,
                    None => return,
                },
            };
            out.chosen.insert(at, st.known.clone());
            if let Some((e, set)) = values.truth(f, value) {
                let atoms = values.eval(at, e, st);
                let calls = atoms.iter().filter_map(|a| match a.from {
                    Origin::Call(c) => Some((c, a.before_conversion(&set))),
                    _ => None,
                });
                out.truths.insert(at, calls.collect());
            }
            if returned(step).is_some() {
                for a in values.eval(at, value, st) {
                    out.outs.push((at, a, st.known.clone()));
                }
            }
        });
        out
    }

    fn leads_to(&self, block: u32, call: CallId, v: i64) -> bool {
        let known = self.entry.get(&block).and_then(|k| k.get(&call));
        known.is_some_and(|k| k.contains(v))
    }

    /// Whether every path on which `call` returned `v` ends the program.
    fn ends_program(&self, program: &Program, f: FnIdx, call: CallId, v: i64) -> bool {
        let blocks = &program.func(f).blocks;
        let sites = program.calls().sites_in(f);
        // Whether control gets to the end of a block, from a statement on.
        let passes = |b: u32, from: Option<u32>| {
            let mut later = sites.iter().filter(|s| s.at.block == b);
            !later.any(|s| from.is_none_or(|n| s.at.stmt > n) && !program.call_returns(s.at))
        };
        let next = |b: u32| -> Vec<u32> {
            let next = flow::successors(&blocks[b as usize].term.kind).into_iter();
            next.filter(|s| self.leads_to(*s, call, v)).collect()
        };
        if !passes(call.0, Some(call.1)) {
            return true;
        }
        // Remove blocks all of whose successors are removed. What stays can
        // return or is part of a loop.
        let mut reached = BTreeSet::new();
        let mut todo = vec![call.0];
        while let Some(b) = todo.pop() {
            for s in next(b) {
                if reached.insert(s) && passes(s, None) {
                    todo.push(s);
                }
            }
        }
        let returns = |b: u32| matches!(blocks[b as usize].term.kind, TermKind::Return { .. });
        if returns(call.0) || reached.is_empty() {
            return false;
        }
        let mut left = reached.clone();
        loop {
            let stays = |b: &u32| {
                passes(*b, None) && (returns(*b) || next(*b).iter().any(|s| left.contains(s)))
            };
            let kept: BTreeSet<u32> = left.iter().copied().filter(stays).collect();
            if kept.len() == left.len() {
                return left.is_empty();
            }
            left = kept;
        }
    }

    /// What the function returns once `call` has returned `v`.
    fn fate(&self, call: CallId, v: i64) -> Fate {
        let mut fate = Fate::default();
        for (_, a, known) in &self.outs {
            if !known.get(&call).is_some_and(|k| k.contains(v)) {
                continue;
            }
            // Chosen before the call, or where `v` can lead.
            let possible = |p: &Point| {
                let k = self.chosen.get(p).and_then(|k| k.get(&call));
                k.is_none_or(|k| k.contains(v))
            };
            let vals = match &a.from {
                Origin::Const(p, _) if possible(p) => a.vals.clone(),
                Origin::Truth(p) if possible(p) => {
                    let on = self.truths.get(p).into_iter().flatten();
                    match on.clone().find(|(c, _)| *c == call) {
                        Some((_, set)) => Ranges::single(set.contains(v).into()).intersect(&a.vals),
                        None => a.vals.clone(),
                    }
                }
                Origin::Const(..) | Origin::Truth(_) => continue,
                Origin::Call(c) if *c == call => Ranges::single(v),
                _ if !Domain::is_vague(&a.vals) => a.vals.clone(),
                _ => {
                    fate.unknown = true;
                    continue;
                }
            };
            fate.returns = fate.returns.union(&vals);
        }
        fate
    }

    /// Whether the function always returns the same known value.
    fn constant(&self) -> bool {
        let all = self.outs.iter().map(|(_, a, _)| &a.vals);
        let all = all.fold(Ranges::empty(), |x, y| x.union(y));
        matches!(all.as_slice(), [] | [(_, _)] if all == Ranges::single(sample(&all)) || all.is_empty())
    }

    /// Size of the code only reached when `call` returned `a` rather than
    /// `b`, and whether the function ends in it.
    fn only(&self, call: CallId, a: i64, b: i64) -> (usize, bool) {
        let only = self.blocks.iter().filter(|(known, ..)| {
            known
                .get(&call)
                .is_some_and(|k| k.contains(a) && !k.contains(b))
        });
        only.fold((0, false), |(n, end), (_, size, e)| (n + size, end | e))
    }
}

/// A failure value that is lost.
struct Slip<'a> {
    target: &'a Target,
    /// Every failure value treated the same way.
    lost: Ranges,
    /// The test that misses it: where, and what it takes for failure.
    test: (Point, Ranges),
    kind: Kind,
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    /// The test looks for other failure values.
    Partial,
    /// The test tells zero from everything else, so a negative is "true".
    Truth,
    /// The test looks for negatives; the function returns 0 or 1.
    Boolean,
}

impl FamilyAnalysis for ReturnDomain {
    fn family(&self) -> Family {
        Family::ReturnDomain
    }

    fn run(&self, program: &Program, store: &mut Store) {
        let domains = summarize(program, |f, done| Values::new(program, done).summarize(f));
        let values = Values::new(program, &domains);
        let mut uses = HashMap::new();
        for (f, _) in program.functions() {
            let mut c = Collector {
                values: &values,
                f,
                uses: BTreeMap::new(),
            };
            let flow = Flow::run(program, f, &values);
            flow.replay(program, f, &values, |at, step, st| c.visit(at, step, st));
            for ((block, stmt), u) in c.uses {
                let at = Point {
                    func: f,
                    block,
                    stmt,
                };
                uses.insert(at, u);
            }
        }
        let mut m = Matcher {
            values: &values,
            uses,
            store,
        };
        for (f, _) in program.functions() {
            m.function(f);
        }
        let Matcher { uses, store, .. } = m;
        let shared = assignments(program);
        dropped::run(program, &uses, &shared, store);
        wanted::run(program, &shared, store);
    }
}

/// Compares assumptions with guarantees.
struct Matcher<'a, 'b> {
    values: &'a Values<'a>,
    uses: HashMap<Point, Use>,
    store: &'b mut Store,
}

impl<'a> Matcher<'a, '_> {
    fn program(&self) -> &'a Program {
        self.values.program
    }

    fn function(&mut self, f: FnIdx) {
        let sites = self.program().calls().sites_in(f);
        let mut slips: Vec<(Point, Vec<Slip<'a>>)> = vec![];
        for site in sites {
            // Unreachable calls have no uses.
            let Some(u) = self.uses.get(&site.at) else {
                continue;
            };
            let targets: Vec<&Target> = site
                .callees()
                .filter(|t| {
                    let ty = self.program().return_type(&t.func);
                    ty.is_none_or(|t| t.kind == TyKind::Int)
                })
                .collect();
            let found: Vec<Slip> = targets
                .iter()
                .flat_map(|t| self.slips(site.at, u, t))
                .collect();
            if !found.is_empty() {
                slips.push((site.at, found));
            }
            self.record(site.at, &targets);
        }
        if slips.is_empty() {
            return;
        }
        let watched = slips.iter().map(|(at, _)| (at.block, at.stmt)).collect();
        let fates = Fates::of(self.values, f, watched);
        for (at, found) in slips {
            let scored = found
                .into_iter()
                .filter_map(|s| Some((self.score(at, &s, &fates)?, s)))
                .collect::<Vec<_>>();
            let total = |s: &[Factor]| s.iter().map(|f| f.value).product::<f64>();
            let count = scored.len();
            // The first of the best, so that results do not change by chance.
            let best = scored
                .into_iter()
                .reduce(|a, b| if total(&b.0) > total(&a.0) { b } else { a });
            if let Some((factors, slip)) = best {
                self.report(at, &slip, factors, count - 1);
            }
        }
    }

    /// Failure values of `t` that no test on this result singles out.
    fn slips(&self, at: Point, u: &Use, t: &'a Target) -> Vec<Slip<'a>> {
        let d = self.values.domain(&t.func);
        let mut out = vec![];
        let handed_on = u.returned.union(&u.compared);
        let slip = |lost: Ranges, test: &(Point, Ranges), kind| Slip {
            target: t,
            lost,
            test: test.clone(),
            kind,
        };
        let rejects = self.program().model(&t.func).and_then(|m| m.rejects);
        let cannot = rejects.filter(|r| {
            let arg = u.args.get(r.arg as usize);
            arg.is_some_and(|a| !a.is_empty() && *a == Ranges::single(sample(a)))
        });
        let cannot = cannot.map_or_else(Ranges::empty, |r| Ranges::single(r.value));
        for part in u.parts(&d.failures_in(&t.programs, &u.args)) {
            let lost = part.minus(&handed_on).minus(&cannot);
            if lost.is_empty() || !u.cell(sample(&lost)).contains(ANYTHING) {
                continue;
            }
            let v = sample(&lost);
            let looks_for_failure = |t: &&(Point, Ranges)| {
                let (_, set) = t;
                !set.contains(v)
                    && !overlap(set, &d.ok)
                    && (set.is_subset(&negatives()) || overlap(set, &d.fail))
            };
            // `r == -2` says more about what is expected than `r < 0`.
            let by_overlap = |t: &&(Point, Ranges)| (!overlap(&t.1, &d.fail), t.0);
            if let Some(test) = u
                .tests
                .iter()
                .filter(looks_for_failure)
                .min_by_key(by_overlap)
            {
                out.push(slip(lost, test, Kind::Partial));
                continue;
            }
            let zero = |t: &&(Point, Ranges)| t.1 == Ranges::single(0);
            if let Some(test) = u.tests.iter().find(zero) {
                let cell = u.cell(v).intersect(&positives());
                if v < 0 && d.may_succeed_with(&cell) {
                    out.push(slip(lost, test, Kind::Truth));
                }
            }
        }
        // A yes-or-no function whose failure value is unclear: other callers
        // show that both answers matter.
        let bool_like = d.fail.is_empty() && !d.unsure && d.ok == Ranges::new([(0, 1)]);
        if bool_like && u.returned.is_empty() && u.compared.is_empty() {
            let dead = |t: &(Point, Ranges)| t.1.is_subset(&negatives());
            let apart = u.cell(0) != u.cell(1);
            if let (Some(test), false) = (u.tests.iter().find(|t| dead(t)), apart) {
                let (mut total, mut yes_no) = (0, 0);
                for p in self.peers(at, &t.func) {
                    total += 1;
                    yes_no += u32::from(p.cell(0) != p.cell(1));
                }
                if yes_no >= 2 && yes_no * 3 >= total * 2 {
                    out.push(slip(Ranges::single(0), test, Kind::Boolean));
                }
            }
        }
        out
    }

    /// How the other callers of `f` use its result.
    fn peers<'s>(&'s self, at: Point, f: &FnRef) -> impl Iterator<Item = &'s Use> {
        let callers = self.values.program.calls().callers(f).iter();
        callers
            .filter(move |c| **c != at)
            .filter_map(|c| self.uses.get(c))
    }

    /// Judges a slip by what the caller goes on to do. `None` if it does no
    /// harm or cannot be told from correct code.
    fn score(&self, at: Point, s: &Slip, fates: &Fates) -> Option<Vec<Factor>> {
        let call = (at.block, at.stmt);
        let d = self.values.domain(&s.target.func);
        let u = &self.uses[&at];
        let own = self.values.domains.get(at.func);
        let v = sample(&s.lost);
        let mut out: Vec<Factor> = vec![];
        let mut factor = |name: String, value| out.push(Factor { name, value });

        let fate = fates.fate(call, v);
        let certain = !fate.unknown && !fate.returns.is_empty();
        if certain && fate.returns.is_subset(&own.fail) {
            return None;
        }
        // The program ends there, so nothing goes on as if it had worked.
        let gives_up = || fates.ends_program(self.program(), at.func, call, v);
        if s.kind != Kind::Boolean && gives_up() {
            return None;
        }
        // What the caller returns for the failure it does recognise.
        let recognised = match s.kind {
            Kind::Truth => 0,
            _ => sample(&s.test.1),
        };
        let reference = fates.fate(call, recognised);
        let as_success = overlap(
            &fate.returns.minus(&own.fail),
            &reference.returns.complement(),
        );

        match s.kind {
            Kind::Partial => {
                let same = certain
                    && !reference.unknown
                    && !fates.constant()
                    && fate.returns.is_subset(&reference.returns)
                    && reference.returns == Ranges::single(sample(&reference.returns));
                if same {
                    return None;
                }
                let cell = u.cell(v);
                if !d.may_succeed_with(&cell) && !as_success {
                    return None;
                }
                if as_success {
                    factor("the caller returns success for it".into(), 1.0);
                } else {
                    factor("what the caller does with it is unclear".into(), 0.9);
                }
                // `if (r == -2) ... else if (r == 0) ... else ...`: the caller
                // knows this is not success, whatever it does next.
                let success = match d.zero_is_normal {
                    true => Ranges::single(0),
                    false => d.ok.clone(),
                };
                if !success.is_empty() && !overlap(&cell, &success) {
                    factor("a test already tells it from success".into(), 0.5);
                }
                if d.odd.contains(v) {
                    if !as_success {
                        return None;
                    }
                    let name = "a positive value beside negative failures may be deliberate";
                    factor(name.into(), 0.6);
                }
                if v == 0 && (d.unsure || !d.ok.is_subset(&Ranges::single(1))) {
                    factor("0 may be an ordinary count".into(), 0.5);
                }
            }
            Kind::Truth => {
                let zero_fails = !reference.unknown
                    && !reference.returns.is_empty()
                    && reference.returns.is_subset(&own.fail);
                // One yes-or-no answer made of another, errors besides.
                let answers = own.fail.is_empty() || own.is_verdict() && d.is_verdict();
                let to_bool = reference.returns == Ranges::single(0) && answers && as_success;
                let (value, name) = if zero_fails && as_success {
                    (1.0, "the caller fails on 0 but succeeds on it")
                } else if d.zero_is_normal && !(to_bool && d.is_verdict() && !own.zero_is_normal) {
                    // `if (f())` is then the test for any trouble. Unless the
                    // caller shows that 0 is a no, also where that comes last.
                    return None;
                } else if to_bool {
                    (0.9, "the caller turns it into true")
                } else if u.counted.contains(v) {
                    (0.85, "the caller uses it as a number")
                } else {
                    let (with, _) = fates.only(call, v, 0);
                    let (without, ends) = fates.only(call, 0, v);
                    if !ends || with <= without {
                        return None;
                    }
                    (0.75, "the caller gives up on 0 but goes on with it")
                };
                factor(name.into(), value);
            }
            Kind::Boolean => {
                factor("which answer means failure is unclear".into(), 0.6);
            }
        }

        let item = d.item(v, &s.target.programs, &u.args);
        if s.kind != Kind::Boolean {
            if item.is_none_or(|i| i.error) {
                factor("returned after a failure".into(), 0.95);
            } else {
                factor("a negative constant beside other results".into(), 0.85);
                // `again` beside `error`: a test for the value that follows
                // failures may leave out the other on purpose.
                let tested = d.item(recognised, &s.target.programs, &u.args);
                if s.kind == Kind::Partial && tested.is_some_and(|i| i.error) {
                    let name = "the caller tests the value returned after failures, \
                                and this one may only be a status";
                    factor(name.into(), 0.7);
                }
            }
        }
        if Domain::is_vague(&s.lost) {
            // If 1 means yes and 0 no, being negative says it all.
            let negative = s.lost.as_slice().iter().all(|(_, hi)| *hi < 0);
            match s.kind == Kind::Truth && negative && d.is_verdict() {
                true => factor("only known to be negative".into(), 0.95),
                false => factor("its exact value is unknown".into(), 0.6),
            }
        }
        let certainty = s.target.confidence * item.map_or(1.0, |i| i.confidence);
        if certainty < 1.0 {
            factor("certainty of the call targets".into(), certainty);
        }
        if u.shared.contains(v) {
            factor("others may see the result and judge it".into(), 0.75);
        }
        let (mut total, mut good) = (0u32, 0u32);
        for p in self.peers(at, &s.target.func).filter(|p| p.checks()) {
            total += 1;
            good += u32::from(p.handles(&d, v));
        }
        let value = match total {
            0 | 1 => 0.95,
            _ => 0.8 + 0.2 * f64::min(1.0, 2.0 * f64::from(good) / f64::from(total)),
        };
        factor(
            format!("{good} of {total} other callers deal with it"),
            value,
        );
        if s.target.func.def().is_some() {
            // `!= 0` tells a failure from success, even where it is not known
            // what else the function returns.
            let told = |u: &Use| u.handles(&d, v) || v != 0 && !u.cell(v).contains(0);
            let callers = self.values.program.calls().callers(&s.target.func).iter();
            let others = callers.filter(|c| **c != at);
            let others = others.filter_map(|c| Some((c, self.uses.get(c)?)));
            let (tell, miss): (Vec<_>, Vec<_>) = others
                .filter(|(_, u)| u.checks())
                .partition(|(_, u)| told(u));
            let holders = miss.iter().map(|(c, _)| c.func).chain([at.func]);
            let holders: BTreeSet<FnIdx> = holders.collect();
            if let Some((name, value)) = one_cause(holders.len(), tell.len() as u32, total) {
                factor(name, value);
            }
        }
        Some(out)
    }

    fn report(&mut self, at: Point, s: &Slip, factors: Vec<Factor>, others: usize) {
        let program = self.program();
        let holder = program.func(at.func).id.as_str();
        let provider = program.name(&s.target.func).to_string();
        let (caller, callee) = (short(holder), short(&provider));
        let v = sample(&s.lost);
        let (test_at, expected) = (s.test.0, &s.test.1);
        let lost = describe(&s.lost);
        let looks_for = describe(expected);

        let loc = program.loc(test_at);
        let mut a = Assumption::new(
            Family::ReturnDomain,
            holder,
            Subject::Return {
                func: provider.clone(),
            },
            Predicate::Values {
                ranges: expected.as_slice().to_vec(),
            },
            format!("`{caller}` assumes `{callee}` reports failure only as {looks_for}"),
            loc,
        );
        let note = format!("tests the result only for {looks_for}, which {lost} is not");
        a.evidence.push(Evidence::new(loc, holder, note));
        a.confidence = 0.9 * s.target.confidence;

        let mut path = self.origin(s.target, v, &self.uses[&at].args);
        path.push(Evidence::new(
            program.loc(at),
            holder,
            format!("`{caller}` gets the result of `{callee}`"),
        ));
        path.extend(a.evidence.clone());

        let source = match path.first() {
            Some(e) if path.len() > 2 => {
                let file = e.loc.file.rsplit('/').next().unwrap_or_default();
                format!(" (from `{}`, {file}:{})", short(&e.func), e.loc.line)
            }
            _ => String::new(),
        };
        let (title, mut why) = match s.kind {
            Kind::Partial => (
                format!("`{caller}` checks `{callee}` for {looks_for} but it can fail with {lost}"),
                format!(
                    "`{callee}` can return {lost} on failure{source}. `{caller}` only treats \
                     {looks_for} as failure, so {lost} is handled like success."
                ),
            ),
            Kind::Truth => (
                format!("`{caller}` takes the failure value {lost} of `{callee}` for true"),
                format!(
                    "`{callee}` can return {lost} on failure{source}. `{caller}` only tells 0 \
                     from other values, so {lost} is handled like a positive result."
                ),
            ),
            Kind::Boolean => (
                format!("`{caller}` checks `{callee}` for {looks_for}, but it returns only 0 or 1"),
                format!(
                    "`{callee}` answers with 0 or 1, and other callers tell the two apart. The \
                     test in `{caller}` is never true, so both are handled alike."
                ),
            ),
        };
        if others > 0 {
            why +=
                &format!(" The same test misses {others} more results of functions called here.");
        }
        let guarantee = self.guarantee(&s.target.func);
        let assumption = self.store.assume(a);
        let mut finding = Finding::new(
            Family::ReturnDomain,
            &assumption,
            guarantee.into_iter().collect(),
            holder,
            title,
            why,
        );
        finding.cwe = Some(253);
        finding.path = path;
        for f in factors {
            finding.factor(f.name, f.value);
        }
        self.store.report(finding);
    }

    /// Records assumptions that hold, and results nobody looks at.
    fn record(&mut self, at: Point, targets: &[&'a Target]) {
        let program = self.program();
        let u = self.uses[&at].clone();
        let known: Vec<_> = targets
            .iter()
            .map(|t| (*t, self.values.domain(&t.func)))
            .filter(|(_, d)| !d.fail.is_empty())
            .collect();
        let Some((t, first)) = known.first() else {
            return;
        };
        let holder = program.func(at.func).id.as_str();
        let provider = program.name(&t.func).to_string();
        let (caller, callee) = (short(holder), short(&provider));
        let subject = Subject::Return {
            func: provider.clone(),
        };
        if u.tests.is_empty() {
            if u.is_ignored() && !u.failing && t.func.def().is_some() {
                self.ignored(at, t, subject);
            }
            return;
        }
        let covered = known.iter().all(|(_, d)| {
            let parts = u.parts(&d.fail);
            parts.iter().all(|p| !u.misses(d, sample(p)))
        });
        if !covered {
            return;
        }
        let test = u
            .tests
            .iter()
            .find(|(_, set)| overlap(set, &first.fail) && !overlap(set, &first.ok));
        let (test_at, set) = test.unwrap_or(&u.tests[0]);
        let loc = program.loc(*test_at);
        let mut a = Assumption::new(
            Family::ReturnDomain,
            holder,
            subject,
            Predicate::Values {
                ranges: set.as_slice().to_vec(),
            },
            format!(
                "`{caller}` relies on {} to recognise failures of `{callee}`",
                describe(set)
            ),
            loc,
        );
        a.evidence
            .push(Evidence::new(loc, holder, "tests the result"));
        a.confidence = 0.9;
        let ids: Vec<String> = known
            .iter()
            .filter_map(|(t, _)| self.guarantee(&t.func))
            .collect();
        let id = self.store.assume(a);
        self.store.settle(&id, &ids, Status::Satisfied);
    }

    /// The result of the call at `at` is never read. That assumes it cannot
    /// fail, which matters if other callers think otherwise.
    fn ignored(&mut self, at: Point, t: &Target, subject: Subject) {
        let (mut total, mut checked) = (0u32, 0u32);
        for p in self.peers(at, &t.func).filter(|p| !p.failing || p.checks()) {
            total += 1;
            checked += u32::from(p.checks());
        }
        if checked == 0 {
            return;
        }
        let program = self.program();
        let holder = program.func(at.func).id.as_str();
        let provider = program.name(&t.func).to_string();
        let (caller, callee) = (short(holder), short(&provider));
        let ratio = f64::from(checked) / f64::from(total);
        let loc = program.loc(at);
        let mut a = Assumption::new(
            Family::ReturnDomain,
            holder,
            subject,
            Predicate::Values { ranges: vec![] },
            format!("`{caller}` assumes `{callee}` does not fail"),
            loc,
        );
        a.evidence
            .push(Evidence::new(loc, holder, "ignores the result"));
        a.confidence = t.confidence * (0.2 + 0.4 * ratio);
        let evidence = a.evidence.clone();
        let assumption = self.store.assume(a);
        let guarantee = self.guarantee(&t.func);
        if checked < 3 || ratio < 0.8 {
            let ids: Vec<String> = guarantee.into_iter().collect();
            self.store.settle(&assumption, &ids, Status::Unknown);
            return;
        }
        let fail = self.values.domain(&t.func).fail.clone();
        let lost = describe(&fail);
        let mut finding = Finding::new(
            Family::ReturnDomain,
            &assumption,
            guarantee.into_iter().collect(),
            holder,
            format!("`{caller}` ignores the result of `{callee}`, which other callers check"),
            format!(
                "`{callee}` returns {lost} on failure. `{caller}` does not look at the result, \
                 so it goes on as if the call had worked."
            ),
        );
        finding.cwe = Some(252);
        finding.path = self.origin(t, sample(&fail), &[]);
        finding.path.extend(evidence);
        finding.factor("ignored on purpose or by mistake", 0.5);
        finding.factor(
            format!("{checked} of {total} other callers check it"),
            ratio,
        );
        if t.confidence < 1.0 {
            finding.factor("certainty of the call targets", t.confidence);
        }
        self.store.report(finding);
    }

    /// What `f` returns on failure; `None` if that is not known.
    fn guarantee(&mut self, f: &FnRef) -> Option<String> {
        let d = self.values.domain(f);
        let set = if d.fail.is_empty() { &d.ok } else { &d.fail };
        if set.is_empty() {
            return None;
        }
        let name = self.program().name(f).to_string();
        let what = if d.fail.is_empty() {
            format!("`{}` returns {}", short(&name), describe(set))
        } else {
            format!("`{}` returns {} on failure", short(&name), describe(set))
        };
        let subject = Subject::Return { func: name.clone() };
        let ranges = set.as_slice().to_vec();
        let predicate = Predicate::Values { ranges };
        let mut g = Guarantee::new(Family::ReturnDomain, &name, subject, predicate, what);
        if f.def().is_some() {
            let items = d.items.iter().filter(|i| overlap(&i.vals, set));
            for i in items.take(8) {
                let vals = describe(&i.vals.intersect(set));
                let note = match &i.via {
                    Some(v) => format!("returns {vals} from `{}`", short(self.program().name(v))),
                    None => format!("returns {vals}"),
                };
                g.evidence
                    .push(Evidence::new(self.program().loc(i.at), &name, note));
            }
            g.confidence = 0.9;
        }
        Some(self.store.guarantee(g))
    }

    /// The statements that hand `v` up to the caller of `t`, origin first.
    fn origin(&self, t: &Target, v: i64, args: &[Ranges]) -> Vec<Evidence> {
        let program = self.program();
        let mut out = vec![];
        let mut seen = vec![];
        let mut cur = t.func.def();
        let mut programs = t.programs.clone();
        let mut args = args;
        while let Some(g) = cur.filter(|g| !seen.contains(g)) {
            seen.push(g);
            let Some(item) = self.values.domains.get(g).item(v, &programs, args) else {
                break;
            };
            programs = programs.intersect(&item.programs);
            args = &[];
            let id = &program.func(g).id;
            let value = match Domain::is_vague(&item.vals) {
                true => describe(&item.vals),
                false => v.to_string(),
            };
            if item.ret != item.at {
                let note = format!("returns the {value} chosen above");
                out.push(Evidence::new(program.loc(item.ret), id, note));
            }
            let note = match &item.via {
                Some(via) => format!(
                    "returns the {value} it got from `{}`",
                    short(program.name(via))
                ),
                None if item.ret != item.at => format!("sets the result to {value}"),
                None => format!("returns {value}"),
            };
            out.push(Evidence::new(program.loc(item.at), id, note));
            cur = item.via.as_ref().and_then(FnRef::def);
        }
        out.reverse();
        out
    }
}

/// The variable a statement sets.
fn written(s: &Stmt) -> Option<&Expr> {
    match &s.kind {
        StmtKind::Assign { dst, .. } | StmtKind::Call { dst: Some(dst), .. } => Some(dst),
        _ => None,
    }
}

fn points(program: &Program, f: FnIdx) -> impl Iterator<Item = (Point, &Stmt)> {
    let blocks = (0u32..).zip(&program.func(f).blocks);
    blocks.flat_map(move |(block, b)| {
        let stmts = (0u32..).zip(&b.stmts);
        stmts.map(move |(stmt, s)| {
            let func = f;
            (Point { func, block, stmt }, s)
        })
    })
}

/// How globals and fields are named everywhere: without the object, and an
/// element like its table.
fn shared_name(p: &Place) -> Option<Vec<Proj>> {
    let element = |p: &&Proj| matches!(p, Proj::Index(_));
    match (p.path.iter().rev().find(|p| !element(p)), &p.root) {
        (Some(f @ Proj::Field { .. }), _) => Some(vec![f.clone()]),
        (None, Root::Global(g)) => Some(vec![Proj::Field {
            record: "".into(),
            name: g.clone(),
        }]),
        _ => None,
    }
}

/// Where globals and fields are set, anywhere, by [`shared_name`].
type Assignments = HashMap<Vec<Proj>, Vec<Point>>;

fn assignments(program: &Program) -> Assignments {
    let mut out = Assignments::new();
    for (f, _) in program.functions() {
        for (at, s) in points(program, f) {
            if let Some(name) = written(s).and_then(Place::of).and_then(|p| shared_name(&p)) {
                out.entry(name).or_default().push(at);
            }
        }
    }
    out
}

/// Text for a set of integers: `-3 or -1`, `a negative value`.
fn describe(r: &Ranges) -> String {
    let mut parts = vec![];
    let slice = r.as_slice();
    if *r == negatives() {
        return "a negative value".into();
    }
    if let [(i64::MIN, a), rest @ ..] = slice {
        // The holes in "negative": `r < 0` without what was handled.
        if rest.iter().all(|(_, hi)| *hi < 0) {
            let holes = negatives().minus(r);
            return match *a < -1 && !holes.is_empty() {
                true => format!("a negative value other than {}", describe(&holes)),
                false => format!("{a} or less"),
            };
        }
    }
    for &(lo, hi) in slice {
        match (lo, hi) {
            (i64::MIN, i64::MAX) => parts.push("any value".into()),
            (i64::MIN, hi) => parts.push(format!("{hi} or less")),
            (lo, i64::MAX) => parts.push(format!("{lo} or more")),
            _ if hi.abs_diff(lo) < 3 => parts.extend((lo..=hi).map(|v| v.to_string())),
            _ => parts.push(format!("{lo} to {hi}")),
        }
    }
    if slice.iter().all(|(_, hi)| *hi < 0) {
        parts.reverse();
    }
    match parts.len() {
        0 => "nothing".into(),
        1 => parts.remove(0),
        7.. => format!("{} or other values", parts[..6].join(", ")),
        n => format!("{} or {}", parts[..n - 1].join(", "), parts[n - 1]),
    }
}

#[cfg(test)]
mod tests {
    use super::{describe, negatives, Atom, Origin};
    use crate::contract::*;
    use crate::families::{all, Store};
    use crate::ir::{Expr, Function};
    use crate::program::{Models, Program, Ranges};
    use crate::testkit::*;

    fn run(functions: Vec<Function>) -> (Vec<Assumption>, Vec<Guarantee>, Vec<Finding>) {
        let u = functions.into_iter().fold(unit("/p/a.c"), |u, f| u.with(f));
        let p = Program::new([u], Models::shipped());
        let mut store = Store::default();
        let family = all()
            .into_iter()
            .find(|f| f.family() == Family::ReturnDomain)
            .unwrap();
        family.run(&p, &mut store);
        store.finish()
    }

    /// Returns -1 or -2 on failure and 0 on success; `wrap` passes them on.
    fn providers() -> Vec<Function> {
        vec![
            func("parse", int_ty()).param("k", int_ty()).body(vec![
                set(local("r"), int(0)),
                if_(param("k"), vec![set(local("r"), int(-1))], vec![]),
                if_(global("full"), vec![set(local("r"), int(-2))], vec![]),
                ret(local("r")),
            ]),
            func("wrap", int_ty()).body(vec![
                call(Some(temp("%1")), "parse", vec![int(1)]),
                ret(temp("%1")),
            ]),
        ]
    }

    fn user(id: &str, cond: Expr) -> Function {
        func(id, int_ty()).body(vec![
            call(Some(temp("%1")), "wrap", vec![]),
            if_(cond, vec![ret(int(-1))], vec![]),
            ret(int(0)),
        ])
    }

    #[test]
    fn explains_which_value_slips_through() {
        let mut fs = providers();
        fs.push(user("user", bin("==", temp("%1"), int(-1))));
        let (assumptions, guarantees, findings) = run(fs);
        let [f] = &findings[..] else {
            panic!("{findings:#?}")
        };
        assert_eq!((f.violator.as_str(), f.cwe), ("user", Some(253)));
        assert_eq!(f.path[0].func, "parse");
        assert_eq!(f.path[0].note, "sets the result to -2");
        assert!(f.why.contains("can return -2 on failure"), "{}", f.why);
        let by_id = |id: &str| assumptions.iter().find(|a| a.id == id).unwrap();
        let a = by_id(&f.assumption);
        assert_eq!(a.status, Status::Mismatched);
        assert_eq!(
            a.predicate,
            Predicate::Values {
                ranges: vec![(-1, -1)]
            }
        );
        let g = guarantees.iter().find(|g| g.id == f.guarantees[0]).unwrap();
        assert_eq!(
            g.predicate,
            Predicate::Values {
                ranges: vec![(-2, -1)]
            }
        );
    }

    #[test]
    fn a_value_told_apart_from_success_ranks_lower() {
        // `if (r == -1) return -1; if (r == 0) return 0; log(); return 0;`
        let apart = func("user", int_ty()).body(vec![
            call(Some(temp("%1")), "wrap", vec![]),
            if_(bin("==", temp("%1"), int(-1)), vec![ret(int(-1))], vec![]),
            if_(bin("==", temp("%1"), int(0)), vec![ret(int(0))], vec![]),
            call(None, "note", vec![]),
            ret(int(0)),
        ]);
        let score = |user: Function| {
            let mut fs = providers();
            fs.push(user);
            let (_, _, findings) = run(fs);
            assert_eq!(findings.len(), 1, "{findings:#?}");
            findings[0].confidence
        };
        let lumped = score(user("user", bin("==", temp("%1"), int(-1))));
        assert!(score(apart) < 0.6 * lumped);
    }

    #[test]
    fn covering_tests_are_satisfied_assumptions() {
        let r = || temp("%1");
        for cond in [bin("<", r(), int(0)), r(), bin("<=", r(), int(0))] {
            let mut fs = providers();
            fs.push(user("user", cond));
            let (assumptions, _, findings) = run(fs);
            assert!(findings.is_empty(), "{findings:#?}");
            let a = assumptions.iter().find(|a| a.holder == "user").unwrap();
            assert_eq!(a.status, Status::Satisfied);
            assert_eq!(a.guarantees.len(), 1);
        }
    }

    #[test]
    fn ignored_results_are_weaker_assumptions() {
        let mut fs = providers();
        fs.push(user("a", bin("<", temp("%1"), int(0))));
        fs.push(func("lazy", void()).body(vec![call(Some(temp("%1")), "wrap", vec![])]));
        let (assumptions, _, findings) = run(fs);
        // One caller that checks is not a rule yet.
        assert!(findings.is_empty(), "{findings:#?}");
        let of = |h: &str| assumptions.iter().find(|a| a.holder == h).unwrap();
        assert_eq!(of("lazy").status, Status::Unknown);
        assert!(of("lazy").confidence < of("a").confidence);
    }

    #[test]
    fn conversions_to_unsigned_are_undone() {
        let mut a = Atom::new(Origin::Other, Ranges::all());
        a.unsigned = Some(32);
        let max = Ranges::single(0xffff_ffff);
        assert_eq!(a.before_conversion(&max), Ranges::single(-1));
        a.vals = Ranges::new([(-1, 1)]);
        assert_eq!(a.converted(), Ranges::new([(0, 1)]).union(&max));
    }

    #[test]
    fn sets_read_as_text() {
        assert_eq!(describe(&negatives()), "a negative value");
        assert_eq!(describe(&Ranges::new([(-3, -2), (-9, -9)])), "-2, -3 or -9");
        let other = negatives().minus(&Ranges::single(-1));
        assert_eq!(describe(&other), "a negative value other than -1");
        assert_eq!(describe(&Ranges::new([(1, 1), (5, 5)])), "1 or 5");
    }
}
