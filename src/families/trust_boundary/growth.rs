//! A position that moves on through an array, in a loop that goes on for as
//! long as there is input.
//!
//! * Assumption: at every write there is room for one more element.
//! * Guarantees: a comparison of the position on the way to the write, by the
//!   function, one it calls or its caller; or a count beside it that ends the
//!   loop in time.
//! * Mismatch: the input decides how often the loop runs, and nothing looks
//!   at the position.
//!
//! [`Growths`] finds the places by their shape. Which loops end by the input
//! is asked while values are followed, and decided afterwards.

use super::loops::{is_about, stmts, Look, Loop, Shape};
use super::probe::Probe;
use crate::ir::*;
use crate::program::expr::{const_int, show, strip_casts, walk};
use crate::program::models::SinkRole;
use crate::program::*;
use std::collections::{BTreeSet, HashMap};

/// A write that assumes there is room for one more.
pub struct Growth {
    pub at: Point,
    /// Text of the array and of the position in it.
    pub array: String,
    pub position: String,
    /// Number of elements.
    pub room: u64,
    /// The index at the write; `None` if the position is a pointer.
    pub index: Option<Expr>,
    /// Loops the write is in, from the inside out.
    pub levels: Vec<Level>,
    /// A comparison of the position on the way.
    pub looked: Option<Point>,
    /// A comparison that comes too late, or in another function.
    pub elsewhere: Option<Point>,
    /// The position is a field, which other functions know as well.
    pub shared: bool,
    /// The caller compares it.
    pub caller: Option<Point>,
}

/// What decides when one of the loops ends.
#[derive(Default)]
pub struct Level {
    /// Counts and pointers that end it when they reach something: this must
    /// be untrusted, or the number of rounds is known to somebody.
    pub limits: Vec<Ask>,
    /// Anything else that ends it.
    pub ends: Vec<Ask>,
}

/// Something whose origin matters.
pub struct Ask {
    pub at: Point,
    pub e: Expr,
    /// What it points to, not its own value.
    pub content: bool,
    /// The most there can be of it, if it is read out of an array.
    pub extent: Option<u64>,
    /// Something counted it beforehand, and looked at the result.
    pub counted: bool,
}

type FieldName<'a> = (&'a str, &'a str);

/// Comparisons and assignments of fields, in all functions.
struct Fields<'a> {
    looked: HashMap<FieldName<'a>, Vec<Point>>,
    set: HashMap<FieldName<'a>, BTreeSet<FnIdx>>,
}

/// The field an expression names.
fn field(e: &Expr) -> Option<FieldName<'_>> {
    match e {
        Expr::Field { record, name, .. } => Some((record, name)),
        _ => None,
    }
}

/// Whether a test only tells if there is anything at `x` yet. The same of
/// something computed from it, such as the room that is left, says more.
fn is_trivial(x: &Expr, lhs: &Expr, rhs: Option<&Expr>) -> bool {
    let small = |e: &Expr| const_int(e).is_some_and(|k| (-1..=1).contains(&k));
    strip_casts(lhs) == x && rhs.is_some_and(small)
}

impl<'a> Fields<'a> {
    fn of(program: &'a Program) -> Fields<'a> {
        let mut out = Fields {
            looked: HashMap::new(),
            set: HashMap::new(),
        };
        for (f, func) in program.functions() {
            let mut note = |at: Point, e: &'a Expr, other: Option<&Expr>| {
                walk(e, &mut |x| {
                    if let Some(n) = field(x).filter(|_| !is_trivial(x, e, other)) {
                        out.looked.entry(n).or_default().push(at);
                    }
                });
            };
            for b in &func.blocks {
                let point = |stmt| Point {
                    func: f,
                    block: b.id,
                    stmt,
                };
                let stmts = (0u32..).zip(&b.stmts);
                let stmts =
                    stmts.flat_map(|(i, s)| expr::stmt_exprs(s).into_iter().map(move |e| (i, e)));
                let end = b.stmts.len() as u32;
                let term = expr::term_expr(&b.term).into_iter().map(|e| (end, e));
                for (i, e) in stmts.chain(term) {
                    // Also those whose result is returned or kept.
                    walk(e, &mut |x| match x {
                        Expr::Bin { op, l, r } if Rel::parse(op).is_some() => {
                            note(point(i), l, Some(r));
                            note(point(i), r, Some(l));
                        }
                        _ => {}
                    });
                }
                if let TermKind::Switch { value, .. } = &b.term.kind {
                    note(point(end), value, None);
                }
            }
            for (_, s) in stmts(program, f) {
                if let StmtKind::Assign { dst, .. } | StmtKind::Call { dst: Some(dst), .. } =
                    &s.kind
                {
                    if let Some(n) = field(dst) {
                        out.set.entry(n).or_default().insert(f);
                    }
                }
            }
        }
        out
    }
}

/// Array and position of a write.
struct Spot<'a> {
    at: Point,
    array: &'a Expr,
    position: &'a Expr,
    index: Option<&'a Expr>,
    room: u64,
}

pub struct Growths<'a> {
    program: &'a Program,
    fields: Fields<'a>,
}

impl<'a> Growths<'a> {
    pub fn new(program: &'a Program) -> Self {
        Growths {
            program,
            fields: Fields::of(program),
        }
    }

    /// Everything in the program with this shape. What has to be known about
    /// it is asked of `probe`.
    pub fn find(&self, shape: &Shape<'a>, probe: &mut Probe) -> Vec<Growth> {
        let mut out: Vec<Growth> = vec![];
        let mut seen: Vec<&Expr> = vec![];
        for s in self.spots(shape) {
            // Several arrays filled side by side are one problem.
            if seen.contains(&s.position) {
                continue;
            }
            let Some(g) = self.look(shape, &s) else {
                continue;
            };
            seen.push(s.position);
            probe.want(g.at, g.index.as_ref());
            for a in g.levels.iter().flat_map(|l| l.limits.iter().chain(&l.ends)) {
                probe.want(a.at, Some(&a.e));
            }
            out.push(g);
        }
        out
    }

    fn array_len(&self, f: FnIdx, e: &Expr) -> Option<u64> {
        let t = self.program.type_of(f, e)?;
        // `x[1]` at the end of a structure is usually longer.
        t.len.filter(|n| t.kind == TyKind::Array && *n > 1)
    }

    /// Writes into arrays of a known size at a position that some statement
    /// moves on.
    fn spots(&self, shape: &Shape<'a>) -> Vec<Spot<'a>> {
        let program = self.program;
        let mut out = vec![];
        for (at, s) in shape.stmts() {
            if let StmtKind::Assign { dst, .. } | StmtKind::Call { dst: Some(dst), .. } = &s.kind {
                let mut e = dst;
                loop {
                    e = match e {
                        Expr::Field { base, .. } => base,
                        Expr::Index { base, idx } => {
                            self.spot(shape, at, base, Some(idx), &mut out);
                            base
                        }
                        Expr::Deref { e } => {
                            self.spot(shape, at, e, None, &mut out);
                            break;
                        }
                        _ => break,
                    }
                }
            }
            let (Some(call), Some(site)) = (program.call(at), program.calls().site(at)) else {
                continue;
            };
            for m in site.callees().filter_map(|t| program.model(&t.func)) {
                for x in &m.sinks {
                    let copies = x.role == SinkRole::Size && x.buffer != x.reads
                        || x.role == SinkRole::UnboundedCopy;
                    let to = x.buffer.filter(|_| copies);
                    match to.and_then(|b| call.args.get(b as usize)).map(strip_casts) {
                        Some(Expr::Addr { e }) => {
                            if let Expr::Index { base, idx } = &**e {
                                self.spot(shape, at, base, Some(idx), &mut out);
                            }
                        }
                        Some(e) => self.spot(shape, at, e, None, &mut out),
                        None => {}
                    }
                }
            }
        }
        out
    }

    fn spot(
        &self,
        shape: &Shape<'a>,
        at: Point,
        base: &'a Expr,
        idx: Option<&'a Expr>,
        out: &mut Vec<Spot<'a>>,
    ) {
        let moves = |e: &Expr| shape.moves.iter().find(|m| m.up && *m.place == *e);
        // `n`, `n + 1`, or a temporary that holds what `n` was before `n++`.
        let position = |e: &'a Expr| {
            let e = strip_casts(shape.behind(at, e));
            let e = match e {
                Expr::Bin { op, l, r } if op == "+" && const_int(r).is_some() => {
                    strip_casts(shape.behind(at, l))
                }
                e => e,
            };
            moves(e).map(|m| m.place)
        };
        let (base, idx) = match (strip_casts(base), idx) {
            (Expr::Bin { op, l, r }, None) if op == "+" => (strip_casts(l), Some(&**r)),
            (base, idx) => (base, idx),
        };
        if let (Some(i), Some(room)) = (idx, self.array_len(shape.f, base)) {
            if let Some(position) = position(i) {
                out.push(Spot {
                    at,
                    array: base,
                    position,
                    index: Some(i),
                    room,
                });
            }
            return;
        }
        // A pointer that starts in an array and is moved on.
        if idx.is_some_and(|i| const_int(i).is_none()) {
            return;
        }
        let Some(position) = position(base) else {
            return;
        };
        if let Some((array, room)) = self.start(shape, position) {
            out.push(Spot {
                at,
                array,
                position,
                index: None,
                room,
            });
        }
    }

    /// The array a local pointer is set to, if it is always the same one, and
    /// the room there is from where it starts.
    fn start(&self, shape: &Shape<'a>, p: &'a Expr) -> Option<(&'a Expr, u64)> {
        let local = matches!(
            p,
            Expr::Var {
                scope: Scope::Local,
                ..
            }
        );
        if !local || shape.is_exposed(p) {
            return None;
        }
        let mut out: Option<(&Expr, u64)> = None;
        for (at, s) in shape.stmts() {
            let src = match &s.kind {
                StmtKind::Assign { dst, src } if dst == p => src,
                StmtKind::Call { dst: Some(d), .. } if d == p => return None,
                _ => continue,
            };
            if shape.moves.iter().any(|m| m.at == at) {
                continue;
            }
            let (array, skip) = match strip_casts(src) {
                Expr::Addr { e } => match &**e {
                    Expr::Index { base, idx } => (&**base, const_int(idx)?),
                    _ => return None,
                },
                Expr::Bin { op, l, r } if op == "+" => (strip_casts(l), const_int(r)?),
                e => (e, 0),
            };
            let room = self.array_len(shape.f, array)?;
            let room = room.checked_sub(u64::try_from(skip).ok()?)?;
            match out {
                Some((a, _)) if a != array => return None,
                Some((_, r)) if r <= room => {}
                _ => out = Some((array, room)),
            }
        }
        out
    }

    fn look(&self, shape: &Shape<'a>, s: &Spot<'a>) -> Option<Growth> {
        let x = s.position;
        if matches!(x, Expr::Var { .. }) && shape.is_exposed(x) {
            return None;
        }
        let moved = |l: &Loop| {
            let mut here = shape
                .moves
                .iter()
                .filter(|m| l.blocks.contains(&m.at.block));
            here.any(|m| m.up && m.place == x)
        };
        let around: Vec<&Loop> = shape
            .around(s.at.block)
            .filter(|l| moved(l))
            .take_while(|l| !shape.resets(l, x) && !self.is_set_by_callee(shape, l, x))
            .collect();
        let outer = around.last()?;
        let vars = self.about(shape, x, s.array);
        let mut looked = None;
        let mut elsewhere = None;
        for t in &shape.looks {
            let both = [Some(t.lhs), t.rhs].into_iter().flatten();
            // `p > buf` only says that something is there.
            let start = |e: Option<&Expr>| e.is_some_and(|e| strip_casts(e) == s.array);
            if is_trivial(x, t.lhs, t.rhs) || start(Some(t.lhs)) || start(t.rhs) {
                continue;
            }
            if both.into_iter().any(|e| is_about(strip_casts(e), &vars)) {
                let before =
                    outer.blocks.contains(&t.at.block) || shape.leads(t.at.block, outer.head);
                let to = if before { &mut looked } else { &mut elsewhere };
                to.get_or_insert(t.at);
            }
        }
        looked = looked.or_else(|| self.callee_looks(shape, outer, x, &vars));
        let mut caller = None;
        if let Some(n) = field(x) {
            let looks = self.fields.looked.get(&n).map_or(&[][..], |l| l);
            let callers = self.program.calls().callers(&FnRef::Def(shape.f));
            let by = |p: &&Point| callers.iter().any(|c| c.func == p.func);
            caller = looks.iter().find(by).copied();
            let other = looks.iter().find(|p| p.func != shape.f && !by(p));
            elsewhere = elsewhere.or(other.copied());
        }
        let levels = around.iter().filter_map(|l| self.level(shape, l, s));
        Some(Growth {
            at: s.at,
            array: show(s.array),
            position: show(x),
            room: s.room,
            index: s.index.cloned(),
            levels: levels.collect(),
            looked,
            elsewhere,
            shared: field(x).is_some(),
            caller,
        })
    }

    /// The position and everything computed from it: `left = sizeof buf - n`.
    fn about(&self, shape: &Shape<'a>, x: &'a Expr, array: &Expr) -> Vec<&'a Expr> {
        let mut out = vec![x];
        for _ in 0..3 {
            let before = out.len();
            for (_, s) in shape.stmts() {
                let StmtKind::Assign { dst, src } = &s.kind else {
                    continue;
                };
                let own = matches!(dst, Expr::Var { .. }) && dst != array;
                if own && !out.contains(&dst) && is_about(src, &out) {
                    out.push(dst);
                }
            }
            if out.len() == before {
                break;
            }
        }
        out
    }

    /// Project functions called in a loop, and those they call.
    fn called(&self, shape: &Shape, l: &Loop) -> BTreeSet<FnIdx> {
        let calls = self.program.calls();
        let sites = calls.sites_in(shape.f).iter();
        let sites = sites.filter(|s| l.blocks.contains(&s.at.block));
        let direct: BTreeSet<FnIdx> = sites
            .flat_map(|s| s.callees().filter_map(|t| t.func.def()))
            .collect();
        let further = direct.iter().flat_map(|g| calls.sites_in(*g));
        let further = further.flat_map(|s| s.callees().filter_map(|t| t.func.def()));
        let mut out: BTreeSet<FnIdx> = further.collect();
        out.extend(direct);
        out.remove(&shape.f);
        out
    }

    /// Whether a function called in the loop sets the field: a flush.
    fn is_set_by_callee(&self, shape: &Shape, l: &Loop, x: &Expr) -> bool {
        let set = field(x).and_then(|n| self.fields.set.get(&n));
        set.is_some_and(|s| !s.is_disjoint(&self.called(shape, l)))
    }

    /// Whether the position is handed to something that can compare it.
    fn callee_looks(&self, shape: &Shape<'a>, l: &Loop, x: &Expr, vars: &[&Expr]) -> Option<Point> {
        if let Some(looks) = field(x).and_then(|n| self.fields.looked.get(&n)) {
            let called = self.called(shape, l);
            if let Some(p) = looks.iter().find(|p| called.contains(&p.func)) {
                return Some(*p);
            }
        }
        for (at, s) in shape.stmts().filter(|(at, _)| l.blocks.contains(&at.block)) {
            let StmtKind::Call { args, .. } = &s.kind else {
                continue;
            };
            let number = |e: &Expr| {
                let t = self.program.type_of(shape.f, e);
                t.is_none_or(|t| matches!(t.kind, TyKind::Int))
            };
            let given = |a: &Expr| number(a) && !matches!(a, Expr::Addr { .. });
            if args.iter().any(|a| given(a) && is_about(a, vars)) {
                return Some(at);
            }
        }
        None
    }

    /// What ends a loop. `None` if it cannot go on for long: a count that is
    /// known in advance ends it, or a number of which every round takes a
    /// digit, or what the array itself holds.
    fn level(&self, shape: &Shape<'a>, l: &Loop, s: &Spot<'a>) -> Option<Level> {
        let x = s.position;
        let shrinks = |e: &Expr| {
            shape.stmts().any(|(at, s)| match &s.kind {
                StmtKind::Assign { dst, src } if l.blocks.contains(&at.block) => {
                    matches!(strip_casts(src), Expr::Bin { op, l, .. }
                        if (op == "/" || op == ">>") && dst == e && strip_casts(l) == e)
                }
                _ => false,
            })
        };
        let own = |e: &Expr| match e {
            Expr::Deref { e } => strip_casts(e) == x,
            Expr::Index { base, idx } => strip_casts(base) == s.array && strip_casts(idx) == x,
            _ => false,
        };
        let mut out = Level::default();
        for t in shape
            .looks
            .iter()
            .filter(|t| l.blocks.contains(&t.at.block))
        {
            let ends = shape.ends(l, t.at.block);
            let other = |e: &Expr| match t.rhs {
                Some(r) if std::ptr::eq(r, e) => Some(t.lhs),
                Some(r) => Some(r),
                None => None,
            };
            let mut counted = false;
            for e in [Some(t.lhs), t.rhs].into_iter().flatten() {
                let Some((c, up)) = self.counter(shape, l, t.at, e).filter(|(c, _)| *c != x) else {
                    continue;
                };
                counted = true;
                let limit = if up { other(e) } else { Some(e) };
                let Some(limit) = limit else { continue };
                if up && const_int(limit).is_some_and(|k| k > 1)
                    || matches!(strip_casts(limit), Expr::Sizeof { .. })
                {
                    return None;
                }
                if !ends {
                    continue;
                }
                let pointer = self.is_pointer(shape.f, c);
                out.limits.push(Ask {
                    at: t.at,
                    e: if pointer { c.clone() } else { limit.clone() },
                    content: pointer,
                    extent: pointer.then(|| self.extent(shape.f, c, 0)).flatten(),
                    counted: pointer && self.is_counted(shape, l, c),
                });
            }
            if ends && !counted {
                let both = [Some(t.lhs), t.rhs].into_iter().flatten().map(strip_casts);
                if both.into_iter().any(|e| shrinks(e) || own(e)) {
                    return None;
                }
                for e in [Some(t.lhs), t.rhs].into_iter().flatten() {
                    if const_int(e).is_none() {
                        out.ends.extend(self.end(shape, l, t, e));
                    }
                }
            }
        }
        Some(out)
    }

    /// The variable that a test counts with, if it does nothing else in the
    /// loop, and its direction.
    fn counter<'e>(
        &self,
        shape: &Shape<'a>,
        l: &Loop,
        at: Point,
        e: &'e Expr,
    ) -> Option<(&'e Expr, bool)>
    where
        'a: 'e,
    {
        let find = |e: &'e Expr| {
            let e = strip_casts(e);
            Some((e, shape.counts(l, e)?))
        };
        // `n--` leaves what it was in a temporary.
        let old = shape.behind(at, e);
        find(e)
            .or_else(|| find(old))
            .or_else(|| match strip_casts(e) {
                Expr::Bin { op, l, r } if op == "+" || op == "-" => {
                    find(l).or_else(|| find(r).filter(|_| op == "+"))
                }
                _ => None,
            })
    }

    fn is_pointer(&self, f: FnIdx, e: &Expr) -> bool {
        let t = self.program.type_of(f, e);
        t.is_some_and(|t| matches!(t.kind, TyKind::Ptr | TyKind::Array))
    }

    /// Something that ends the loop by what it is.
    fn end(&self, shape: &Shape<'a>, l: &Loop, t: &Look<'a>, e: &'a Expr) -> Option<Ask> {
        let e = strip_casts(e);
        // Where the loop gets it from.
        let sets = shape.stmts().filter_map(|(at, s)| match &s.kind {
            StmtKind::Assign { dst, src } if dst == e => Some((at, Some(src))),
            StmtKind::Call { dst: Some(d), .. } if d == e => Some((at, None)),
            _ => None,
        });
        let sets: Vec<_> = sets.filter(|s| l.blocks.contains(&s.0.block)).collect();
        let called = sets.iter().any(|s| s.1.is_none());
        let content = self.is_pointer(shape.f, e);
        if content && !called {
            // The next element of a list.
            return None;
        }
        let from = sets
            .iter()
            .find_map(|(at, src)| Some(shape.behind(*at, (*src)?)));
        let source = match from.unwrap_or(e) {
            Expr::Deref { e } => Some(&**e),
            Expr::Index { base, .. } => Some(&**base),
            _ => None,
        };
        let at = sets.first().map_or(t.at, |s| s.0);
        let source = source.map(|s| shape.behind(at, s));
        Some(Ask {
            at: t.at,
            e: e.clone(),
            content,
            extent: source.and_then(|s| self.extent(shape.f, s, 0)),
            counted: source.is_some_and(|s| self.is_counted(shape, l, s)),
        })
    }

    /// Whether the length of the string at `s` was measured and compared
    /// before the loop.
    fn is_counted(&self, shape: &Shape<'a>, l: &Loop, s: &'a Expr) -> bool {
        // The string itself, or what the pointer into it was set to.
        let mut names = vec![s];
        for (_, x) in shape.stmts() {
            if let StmtKind::Assign { dst, src } = &x.kind {
                if dst == s && !is_about(src, &[s]) {
                    names.push(strip_casts(src));
                }
            }
        }
        let measured = |at: Point, args: &[Expr]| {
            let site = self.program.calls().site(at)?;
            let mut models = site.callees().filter_map(|t| self.program.model(&t.func));
            let arg = models.find_map(|m| m.measures)?;
            Some(names.contains(&strip_casts(args.get(arg as usize)?)))
        };
        let lengths = shape.stmts().filter_map(|(at, x)| match &x.kind {
            StmtKind::Call { dst, args, .. } if measured(at, args) == Some(true) => dst.as_ref(),
            _ => None,
        });
        lengths.into_iter().any(|n| {
            let vars = self.about(shape, n, s);
            let mut before = shape
                .looks
                .iter()
                .filter(|t| shape.leads(t.at.block, l.head));
            before.any(|t| {
                let both = [Some(t.lhs), t.rhs].into_iter().flatten();
                !is_trivial(n, t.lhs, t.rhs)
                    && both.into_iter().any(|e| is_about(strip_casts(e), &vars))
            })
        })
    }

    /// The most elements there can be behind a pointer, as far as the arrays
    /// it is made of tell.
    fn extent(&self, f: FnIdx, e: &Expr, depth: u32) -> Option<u64> {
        let e = strip_casts(e);
        if depth > 3 {
            return None;
        }
        match e {
            Expr::Str { v } => return Some(v.len() as u64 + 1),
            Expr::Bin { op, l, .. } if op == "+" => return self.extent(f, l, depth + 1),
            Expr::Addr { e } => {
                return match &**e {
                    Expr::Index { base, .. } => self.extent(f, base, depth + 1),
                    _ => None,
                }
            }
            _ => {}
        }
        if let Some(n) = self.array_len(f, e) {
            return Some(n);
        }
        let Expr::Var { scope, name } = e else {
            return None;
        };
        let mut out: Option<u64> = None;
        for (_, s) in stmts(self.program, f) {
            let src = match &s.kind {
                StmtKind::Assign { dst, src } if dst == e => src,
                StmtKind::Call { dst: Some(d), .. } if d == e => return None,
                _ => continue,
            };
            let own = matches!(strip_casts(src), Expr::Bin { l, .. } if strip_casts(l) == e);
            if !own {
                out = out.max(Some(self.extent(f, src, depth + 1)?));
            }
        }
        if *scope == Scope::Param {
            let i = self.program.param_index(f, name)?;
            let callers = self.program.calls().callers(&FnRef::Def(f));
            if callers.is_empty() {
                return None;
            }
            for c in callers {
                let a = self.program.call(*c)?.args.get(i as usize)?;
                out = out.max(Some(self.extent(c.func, a, depth + 1)?));
            }
        }
        out
    }
}
