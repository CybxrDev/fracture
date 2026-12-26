//! What `main` knows about `argc` when it reads `argv`.
//!
//! The caller of `execve` chooses the argument list, which may be empty: then
//! `argc` is 0, and `argv[1]` lies beyond the end of `argv`.
//!
//! `argv[argc]` itself is NULL and may be read. That is a mistake only if the
//! NULL gets to something that needs a pointer.

use crate::ir::*;
use crate::program::expr::{const_int, stmt_exprs, strip_casts, term_expr, walk};
use crate::program::flow::EdgeKind;
use crate::program::*;
use std::collections::HashSet;

pub fn is_main(f: &Function) -> bool {
    f.name == "main" && !f.internal && f.params.len() >= 2
}

#[derive(Clone)]
struct State {
    /// Possible values of `argc`.
    argc: Ranges,
    /// How much further `argv` was advanced than `argc` was reduced.
    skew: i64,
    /// `argv` was advanced by a variable that `argc` was not reduced by, or
    /// the other way round. Usually the other half follows at once.
    apart: i32,
    /// Lower bounds of `argc - v`.
    ahead: PlaceMap<i64>,
    /// Variables that are a constant here.
    known: PlaceMap<i64>,
    /// The two no longer belong together, or were changed elsewhere.
    lost: bool,
}

impl State {
    fn ahead(&self, v: &Place) -> Option<i64> {
        let least = self.argc.as_slice().first().map(|r| r.0);
        let known = self
            .known
            .get(v)
            .zip(least)
            .map(|(k, l)| l.saturating_sub(*k));
        self.ahead.get(v).copied().max(known)
    }

    fn merge(&mut self, o: &Self, widen: bool) -> bool {
        let argc = self.argc.union(&o.argc);
        let mut changed = argc != self.argc;
        if widen && changed {
            let hi = argc.as_slice().last().map_or(i64::MAX, |r| r.1);
            self.argc = Ranges::new([(i64::MIN, hi)]);
        } else {
            self.argc = argc;
        }
        let places: Vec<Place> = self
            .ahead
            .iter()
            .map(|(p, _)| p)
            .chain(self.known.iter().map(|(p, _)| p))
            .chain(o.known.iter().map(|(p, _)| p))
            .cloned()
            .collect();
        for p in places {
            let new = self.ahead(&p).zip(o.ahead(&p)).map(|(a, b)| a.min(b));
            if new != self.ahead.get(&p).copied() {
                match new.filter(|_| !(widen && self.ahead.get(&p).is_some())) {
                    Some(n) => self.ahead.set(p, n),
                    None => {
                        self.ahead.remove(&p);
                    }
                }
                changed = true;
            }
        }
        changed |= self.known.join_with(&o.known, |_, _| None);
        let lost = self.lost || o.lost || self.skew != o.skew || self.apart != o.apart;
        changed |= lost != self.lost;
        self.lost = lost;
        changed
    }
}

impl Domain for State {
    fn join(&mut self, o: &Self) -> bool {
        self.merge(o, false)
    }
    fn widen(&mut self, o: &Self) -> bool {
        self.merge(o, true)
    }
    fn forget(&mut self, v: &Place) {
        self.ahead.kill(v);
        self.known.kill(v);
    }
}

/// `argc * a + var * b + c`.
struct Linear {
    argc: i64,
    var: Option<(i64, Place)>,
    c: i64,
}

struct Args<'a> {
    program: &'a Program,
    argc: Place,
    argv: Place,
}

impl Args<'_> {
    fn linear(&self, e: &Expr) -> Option<Linear> {
        if let Some(c) = const_int(e) {
            return Some(Linear {
                argc: 0,
                var: None,
                c,
            });
        }
        match strip_casts(e) {
            Expr::Bin { op, l, r } if op == "+" || op == "-" => {
                let sign = if op == "-" { -1 } else { 1 };
                self.sum(self.linear(l)?, self.linear(r)?, sign)
            }
            e => {
                let p = Place::of(e).filter(Place::is_precise)?;
                let own = p == self.argc;
                Some(Linear {
                    argc: i64::from(own),
                    var: (!own).then_some((1, p)),
                    c: 0,
                })
            }
        }
    }

    fn sum(&self, a: Linear, b: Linear, sign: i64) -> Option<Linear> {
        let var = match (a.var, b.var) {
            (Some((x, p)), Some((y, q))) if p == q => Some((x + sign * y, p)),
            (Some(_), Some(_)) => return None,
            (v, None) => v,
            (None, Some((y, q))) => Some((sign * y, q)),
        };
        Some(Linear {
            argc: a.argc + sign * b.argc,
            var: var.filter(|v| v.0 != 0),
            c: a.c.checked_add(b.c.checked_mul(sign)?)?,
        })
    }

    /// `large - small >= gap` holds.
    fn at_least(&self, large: &Expr, small: &Expr, gap: i64, st: &mut State) {
        let (Some(a), Some(b)) = (self.linear(large), self.linear(small)) else {
            return;
        };
        let Some(d) = self.sum(a, b, -1) else { return };
        let k = gap.saturating_sub(d.c);
        match (d.argc, d.var) {
            (1, None) => st.argc = st.argc.intersect(&Ranges::new([(k, i64::MAX)])),
            (-1, None) => st.argc = st.argc.intersect(&Ranges::new([(i64::MIN, -k)])),
            (1, Some((-1, v))) => {
                let old = st.ahead(&v);
                st.ahead.set(v, old.map_or(k, |o| o.max(k)));
            }
            _ => {}
        }
    }

    /// The element of `argv` that `e` reads: a variable, if any, and an offset.
    fn element(&self, e: &Expr) -> Option<(Option<Place>, i64)> {
        let (base, idx) = match e {
            Expr::Index { base, idx } => (&**base, Some(&**idx)),
            Expr::Deref { e } => match strip_casts(e) {
                Expr::Bin { op, l, r } if op == "+" => (&**l, Some(&**r)),
                e => (e, None),
            },
            _ => return None,
        };
        if Place::of(base)? != self.argv {
            return None;
        }
        let Some(idx) = idx else {
            return Some((None, 0));
        };
        match self.linear(idx) {
            Some(Linear {
                argc: 0,
                var: None,
                c,
            }) => Some((None, c)),
            Some(Linear {
                argc: 0,
                var: Some((1, v)),
                c,
            }) => Some((Some(v), c)),
            _ => None,
        }
    }
}

impl Analysis for Args<'_> {
    type State = State;

    fn entry(&self, _: FnIdx) -> State {
        State {
            argc: Ranges::new([(0, i64::from(i32::MAX))]),
            skew: 0,
            apart: 0,
            ahead: PlaceMap::default(),
            known: PlaceMap::default(),
            lost: false,
        }
    }

    fn stmt(&self, at: Point, s: &Stmt, st: &mut State) {
        for e in stmt_exprs(s) {
            walk(e, &mut |e| {
                if let Expr::Addr { e } = e {
                    st.lost |= Place::of(e).is_some_and(|p| p == self.argc || p == self.argv);
                }
            });
        }
        let dst = match &s.kind {
            StmtKind::Assign { dst, .. } => Some(dst),
            StmtKind::Call { dst, args, .. } => {
                for a in args {
                    if let Expr::Addr { e } = strip_casts(a) {
                        if let Some(p) = Place::of(e) {
                            st.forget(&p);
                        }
                    }
                }
                // A library function like `getopt` moves its index when it is
                // given the arguments, not otherwise.
                let given = args.iter().any(|a| {
                    Place::of(strip_casts(a)).is_some_and(|p| p == self.argc || p == self.argv)
                });
                let site = self.program.calls().site(at);
                let library = site.is_some_and(|s| s.callees().all(|t| t.func.def().is_none()));
                if given || !library {
                    st.ahead.retain(|p, _| !p.is_global());
                    st.known.retain(|p, _| !p.is_global());
                }
                dst.as_ref()
            }
            _ => None,
        };
        let Some(p) = dst.and_then(Place::of) else {
            return;
        };
        let src = match &s.kind {
            StmtKind::Assign { src, .. } => Some(src),
            _ => None,
        };
        let value = src.and_then(|e| self.linear(e));
        if p == self.argc {
            let old = std::mem::replace(&mut st.argc, Ranges::all());
            let before = std::mem::take(&mut st.ahead);
            match value {
                Some(Linear {
                    argc: 1,
                    var: None,
                    c,
                }) => {
                    let shift = old.as_slice().iter();
                    st.argc =
                        Ranges::new(shift.map(|(a, b)| (a.saturating_add(c), b.saturating_add(c))));
                    st.skew += c;
                    for (v, d) in before.iter() {
                        st.ahead.set(v.clone(), d + c);
                    }
                }
                // `argc -= optind`, normally followed by `argv += optind`.
                Some(Linear {
                    argc: 1,
                    var: Some((-1, v)),
                    c,
                }) => {
                    if let Some(d) = before.get(&v) {
                        st.argc = Ranges::new([(d + c, i64::MAX)]);
                    }
                    st.apart -= 1;
                    st.skew += c;
                }
                _ => st.lost = true,
            }
            return;
        }
        if p == self.argv {
            match value {
                Some(Linear {
                    argc: 0,
                    var: Some((1, v)),
                    c,
                }) if v == p => st.skew += c,
                _ => {
                    let adds = matches!(src, Some(Expr::Bin { op, l, r })
                        if op == "+" && Place::of(l).is_some_and(|l| l == p) && const_int(r).is_none());
                    st.lost |= !adds;
                    st.apart += 1;
                }
            }
            return;
        }
        let ahead = match &value {
            Some(Linear {
                argc: 0,
                var: Some((1, v)),
                c,
            }) => st.ahead(v).map(|d| d - c),
            Some(Linear {
                argc: 1,
                var: None,
                c,
            }) => Some(-c),
            _ => None,
        };
        st.forget(&p);
        match value {
            Some(Linear {
                argc: 0,
                var: None,
                c,
            }) => st.known.set(p, c),
            _ => {
                if let Some(d) = ahead.filter(|_| p.is_precise()) {
                    st.ahead.set(p, d);
                }
            }
        }
    }

    fn edge(&self, edge: &Edge, st: &mut State) -> bool {
        match &edge.kind {
            EdgeKind::Always => {}
            EdgeKind::Case { value, values } => {
                if Place::of(value).is_some_and(|p| p == self.argc) {
                    st.argc = st.argc.intersect(values);
                }
            }
            EdgeKind::Cond(t) => {
                let (l, r) = (t.lhs, t.rhs);
                match t.rel {
                    Rel::Lt => self.at_least(r, l, 1, st),
                    Rel::Le => self.at_least(r, l, 0, st),
                    Rel::Gt => self.at_least(l, r, 1, st),
                    Rel::Ge => self.at_least(l, r, 0, st),
                    Rel::Eq => {
                        self.at_least(l, r, 0, st);
                        self.at_least(r, l, 0, st);
                    }
                    Rel::Ne => {
                        for (l, r) in [(l, r), (r, l)] {
                            let d = self.linear(l).zip(self.linear(r));
                            let d = d.and_then(|(a, b)| self.sum(a, b, -1));
                            match d {
                                Some(Linear {
                                    argc: 1,
                                    var: None,
                                    c,
                                }) => st.argc = st.argc.minus(&Ranges::single(-c)),
                                // `i <= argc`, and now they differ.
                                Some(Linear {
                                    argc: 1,
                                    var: Some((-1, v)),
                                    c,
                                }) if st.ahead(&v) == Some(-c) => st.ahead.set(v, 1 - c),
                                _ => {}
                            }
                        }
                    }
                }
            }
        }
        !st.argc.is_empty()
    }
}

/// How sure it is that an element of `argv` exists.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Reached {
    Always,
    /// Not known: an index with nothing to compare.
    Unknown,
    /// Missing if the argument list is empty.
    NotIfEmpty,
    /// Missing with too few arguments.
    Unproven,
    /// The index is a variable that nothing relates to `argc`.
    Unrelated,
}

/// A read of `argv` in `main`.
pub struct Use<'a> {
    pub at: Point,
    pub expr: &'a Expr,
    pub reached: Reached,
}

pub fn check(program: &Program, f: FnIdx) -> Vec<Use<'_>> {
    let func = program.func(f);
    let param = |i: usize| Place::var(Root::Param(func.params[i].name.as_str().into()));
    let args = Args {
        program,
        argc: param(0),
        argv: param(1),
    };
    let tested = compared_with_null(func, &args);
    let flow = Flow::run(program, f, &args);
    // Statements that both read and are visited in a loop appear once.
    let mut seen = HashSet::new();
    let mut out = vec![];
    for (b, block) in func.blocks.iter().enumerate() {
        let Some(st) = flow.at_entry(b as u32) else {
            continue;
        };
        let mut st = st.clone();
        for stmt in 0..=block.stmts.len() {
            let at = Point {
                func: f,
                block: b as u32,
                stmt: stmt as u32,
            };
            let (exprs, dst) = match block.stmts.get(stmt) {
                Some(s) => (
                    stmt_exprs(s),
                    match &s.kind {
                        StmtKind::Assign { dst, src }
                            if args.element(strip_casts(src)).is_some() =>
                        {
                            Place::of(dst)
                        }
                        _ => None,
                    },
                ),
                None => (term_expr(&block.term).into_iter().collect(), None),
            };
            for e in exprs {
                walk(e, &mut |x| {
                    let Some(element) = args.element(x) else {
                        return;
                    };
                    if st.lost || st.apart != 0 || !seen.insert((at, element.clone())) {
                        return;
                    }
                    let tested = tested.contains(&Tested::Element(element.clone()))
                        || dst
                            .clone()
                            .is_some_and(|d| tested.contains(&Tested::Var(d)));
                    let looks = tested || {
                        let nulls = Nulls { program, f };
                        !nulls.matter_here(at, x)
                    };
                    out.push(Use {
                        at,
                        expr: x,
                        reached: reached(&st, &element, tested, looks),
                    });
                });
            }
            if let Some(s) = block.stmts.get(stmt) {
                args.stmt(at, s, &mut st);
                if as_call(s).is_some() && !program.call_returns(at) {
                    break;
                }
            }
        }
    }
    out
}

/// `tested`: the element is compared with NULL. `looks`: or a NULL does no harm
/// for another reason.
fn reached(st: &State, (var, c): &(Option<Place>, i64), tested: bool, looks: bool) -> Reached {
    let k = c + st.skew;
    // `argv[argc]` is NULL, which is fine for code that looks.
    let need = if looks { k } else { k + 1 };
    if let Some(v) = var {
        return match st.ahead(v) {
            Some(d) if d >= need => Reached::Always,
            Some(d) if d + 1 >= need && !looks => Reached::Unproven,
            Some(_) => Reached::NotIfEmpty,
            None if tested => Reached::Unknown,
            None => Reached::Unrelated,
        };
    }
    let missing = st.argc.intersect(&Ranges::new([(i64::MIN, need - 1)]));
    if missing.is_empty() {
        Reached::Always
    } else if k == 0 && st.skew == 0 {
        // Everybody trusts `argv[0]`; at worst it is NULL.
        Reached::Unknown
    } else if missing.as_slice() == [(0, 0)] && st.skew == 0 {
        Reached::NotIfEmpty
    } else {
        Reached::Unproven
    }
}

/// Follows a NULL from where it is read.
#[derive(Clone, Copy)]
struct Nulls<'a> {
    program: &'a Program,
    f: FnIdx,
}

/// A NULL that is handed on more often than this is taken to matter.
const MAX_CALLS: u32 = 4;

impl<'a> Nulls<'a> {
    /// Whether it matters if `x`, read at `at`, is NULL.
    fn matter_here(&self, at: Point, x: &Expr) -> bool {
        self.matters(at, &|e| std::ptr::eq(e, x), 0)
    }

    /// The same for a variable of the function, wherever it is used.
    fn matter_in(&self, var: &Expr, depth: u32) -> bool {
        if depth > MAX_CALLS {
            return true;
        }
        let func = self.program.func(self.f);
        let mut conds = func.blocks.iter().filter_map(|b| match &b.term.kind {
            TermKind::Branch { cond, .. } => Some(compared(cond)),
            _ => None,
        });
        if conds.any(|e| e == var) {
            return false;
        }
        func.blocks.iter().any(|b| {
            (0..=b.stmts.len() as u32).any(|stmt| {
                let at = Point {
                    func: self.f,
                    block: b.id,
                    stmt,
                };
                self.matters(at, &|e| e == var, depth)
            })
        })
    }

    fn matters(&self, at: Point, is: &dyn Fn(&Expr) -> bool, depth: u32) -> bool {
        let program = self.program;
        let is = |e: &Expr| is(strip_casts(e));
        let block = program.block(at);
        let stmt = program.stmt(at);
        let exprs = match stmt {
            Some(s) => stmt_exprs(s),
            None => term_expr(&block.term).into_iter().collect(),
        };
        // Used as an address, or to compute one.
        let mut used = false;
        for e in exprs {
            walk(e, &mut |x| {
                used |= match x {
                    Expr::Deref { e } | Expr::Index { base: e, .. } => is(e),
                    Expr::Bin { op, l, r } => Rel::parse(op).is_none() && (is(l) || is(r)),
                    _ => false,
                }
            });
        }
        if used {
            return true;
        }
        match stmt.map(|s| &s.kind) {
            Some(StmtKind::Assign { dst, src }) if is(src) => match dst {
                Expr::Var {
                    scope: Scope::Local | Scope::Temp,
                    ..
                } => self.matter_in(dst, depth + 1),
                // Who knows what is done with it later.
                _ => true,
            },
            Some(StmtKind::Call { args, .. }) => {
                let site = program.calls().site(at);
                let mut given = args.iter().zip(0u32..).filter(|(a, _)| is(a));
                given.any(|(_, i)| {
                    let mut to = site.iter().flat_map(|s| s.callees()).peekable();
                    to.peek().is_none() || to.any(|t| self.needed_by(&t.func, i, depth))
                })
            }
            None => matches!(&block.term.kind, TermKind::Return { value: Some(e) } if is(e)),
            _ => false,
        }
    }

    /// Whether a function may need argument `i` to be a pointer.
    fn needed_by(&self, func: &FnRef, i: u32, depth: u32) -> bool {
        let program = self.program;
        let FnRef::Def(g) = func else {
            let model = program.model(func);
            return !model.is_some_and(|m| m.frees.iter().any(|x| x.arg == i));
        };
        let Some(p) = program.func(*g).params.get(i as usize) else {
            return true;
        };
        let var = Expr::Var {
            scope: Scope::Param,
            name: p.name,
        };
        Nulls { program, f: *g }.matter_in(&var, depth + 1)
    }
}

/// What a condition compares with NULL, or else the condition itself.
fn compared(cond: &Expr) -> &Expr {
    let mut e = strip_casts(cond);
    loop {
        e = match e {
            Expr::Un { op, e } if op == "!" => strip_casts(e),
            Expr::Bin { op, l, r }
                if matches!(op.as_str(), "==" | "!=") && const_int(r) == Some(0) =>
            {
                strip_casts(l)
            }
            Expr::Bin { op, l, r }
                if matches!(op.as_str(), "==" | "!=") && const_int(l) == Some(0) =>
            {
                strip_casts(r)
            }
            _ => return e,
        };
    }
}

#[derive(PartialEq, Eq, Hash)]
enum Tested {
    Element((Option<Place>, i64)),
    Var(Place),
}

/// Elements of `argv` and variables that the function compares with NULL.
fn compared_with_null(func: &Function, args: &Args) -> HashSet<Tested> {
    let mut out = HashSet::new();
    for b in &func.blocks {
        let TermKind::Branch { cond, .. } = &b.term.kind else {
            continue;
        };
        let e = compared(cond);
        if let Some(x) = args.element(e) {
            out.insert(Tested::Element(x));
        } else if let Some(p) = Place::of(e) {
            out.insert(Tested::Var(p));
        }
    }
    out
}
