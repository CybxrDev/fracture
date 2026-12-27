//! Which integers each expression may be at each point of a function, where they
//! came from, and the [`Domain`] that follows for its callers.

use super::domain::{negatives, non_negatives, overlap, positives, sample, Domain, Given, Item};
use crate::ir::*;
use crate::program::expr::{const_int, stmt_exprs, strip_casts, term_expr, walk};
use crate::program::flow;
use crate::program::models::NullKind;
use crate::program::place::clobber;
use crate::program::*;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

/// A call by (block, statement) inside the function being analysed.
pub type CallId = (u32, u32);

/// Where a value came from.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Origin {
    /// A constant named at this point, and whether a failure led to it.
    Const(Point, bool),
    /// The outcome of a comparison made at this point.
    Truth(Point),
    Call(CallId),
    Other,
}

/// Possible values with one origin.
#[derive(Debug, Clone, PartialEq)]
pub struct Atom {
    pub from: Origin,
    /// For calls these are values of the *result*, before any conversion.
    pub vals: Ranges,
    /// For calls: the result was converted to an unsigned type this wide.
    pub unsigned: Option<u32>,
}

impl Atom {
    pub fn new(from: Origin, vals: Ranges) -> Atom {
        Atom {
            from,
            vals,
            unsigned: None,
        }
    }

    /// The origin's values for which the converted value is in `set`.
    pub fn before_conversion(&self, set: &Ranges) -> Ranges {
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
pub fn all_values(atoms: &[Atom]) -> Ranges {
    let all = atoms.iter().map(Atom::converted);
    all.fold(Ranges::empty(), |all, r| all.union(&r))
}

fn is_unknown(atoms: &[Atom]) -> bool {
    atoms
        .iter()
        .any(|a| a.from == Origin::Other && a.vals.is_all())
}

#[derive(Clone)]
pub struct State {
    aliases: Aliases,
    /// Absent means nothing is known.
    vals: PlaceMap<Vec<Atom>>,
    /// Something this path called has failed.
    pub failing: bool,
    /// For watched calls made on this path: the results that lead here.
    pub known: BTreeMap<CallId, Ranges>,
}

impl flow::Domain for State {
    fn join(&mut self, other: &Self) -> bool {
        let mut changed = self.aliases.join(&other.aliases);
        changed |= self.vals.join_with(&other.vals, |a, b| {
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

pub struct Values<'a> {
    pub program: &'a Program,
    pub domains: &'a Summaries<Domain>,
    watched: BTreeSet<CallId>,
}

impl<'a> Values<'a> {
    pub fn new(program: &'a Program, domains: &'a Summaries<Domain>) -> Self {
        Values {
            program,
            domains,
            watched: BTreeSet::new(),
        }
    }

    /// The same, but [`State::known`] is kept for these calls.
    pub fn watching(&self, watched: BTreeSet<CallId>) -> Values<'a> {
        Values { watched, ..*self }
    }

    pub fn domain(&self, f: &FnRef) -> Cow<'a, Domain> {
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
    pub fn truth<'e>(&self, f: FnIdx, e: &'e Expr) -> Option<(&'e Expr, Ranges)> {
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

    pub fn eval(&self, at: Point, e: &Expr, st: &State) -> Vec<Atom> {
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

    pub fn summarize(&self, f: FnIdx) -> Domain {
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
                        d.add_unknown(a.converted(), at, st.failing, own, &mut unknown_at);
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
                    d.add_unknown(a.converted(), at, st.failing, own, &mut unknown_at);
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
        let places = params.map(|(i, p)| (i, Place::var(Root::Param(p.name))));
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
            d.add_unknown(a.converted(), at, failing, &t.programs, unknown_at);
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
            set.insert(Root::Param(p.name));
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
                        grown |= set.insert(root);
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
}

pub fn returned(step: Step<'_>) -> Option<&Expr> {
    match step {
        Step::Term(Term {
            kind: TermKind::Return { value },
            ..
        }) => value.as_ref(),
        _ => None,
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
            st.vals.learn(&st.aliases, &p, &now);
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn conversions_to_unsigned_are_undone() {
        let mut a = Atom::new(Origin::Other, Ranges::all());
        a.unsigned = Some(32);
        let max = Ranges::single(0xffff_ffff);
        assert_eq!(a.before_conversion(&max), Ranges::single(-1));
        a.vals = Ranges::new([(-1, 1)]);
        assert_eq!(a.converted(), Ranges::new([(0, 1)]).union(&max));
    }
}
