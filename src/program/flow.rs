//! Forward dataflow over one function, with facts on branch edges.
//!
//! Implement [`Analysis`] (what statements and edges do to a state) and
//! [`Domain`] (how states join), call [`Flow::run`], then use
//! [`Flow::replay`] to look at the state before every reachable statement.
//! See `families/nullness/analysis.rs` for a complete use.

mod refine;

use super::expr::{const_int, strip_casts, walk};
use super::place::{Place, Root};
use super::ranges::Ranges;
use super::{as_call, FnIdx, FnRef, Point, Program};
use crate::ir::*;
use std::collections::{BTreeSet, HashMap, HashSet};

/// A dataflow state.
///
/// `join` must only move up a lattice (joining twice changes nothing more).
/// If the lattice has very long chains, such as intervals, also implement
/// `widen`. Analysis of a block stops after a fixed number of visits in any
/// case; see [`Flow::converged`].
pub trait Domain: Clone {
    /// Merges the state of another path into this one; returns whether this
    /// changed.
    fn join(&mut self, other: &Self) -> bool;

    /// Used instead of `join` once a block has been visited several times.
    fn widen(&mut self, other: &Self) -> bool {
        self.join(other)
    }

    /// Drops facts about a temporary or local that is never read again (nor
    /// has its address taken). Implement it: large functions have thousands
    /// of them, and analysis time grows with the size of states. Facts that
    /// must outlive a variable belong on another name for the same storage or
    /// value; see `Aliases`.
    fn forget(&mut self, _var: &Place) {}
}

/// The transfer functions of a forward analysis. Implementors usually hold
/// `&Program` and the summaries computed so far.
pub trait Analysis {
    type State: Domain;

    /// State at the start of the function.
    fn entry(&self, f: FnIdx) -> Self::State;

    /// Effect of one statement. For calls, `Program::calls().site(at)` gives
    /// the targets.
    fn stmt(&self, at: Point, stmt: &Stmt, state: &mut Self::State);

    /// Called once at the end of a block, before [`edge`](Self::edge) is for
    /// each way out: the place to drop what no longer matters.
    fn leave(&self, _state: &mut Self::State) {}

    /// Effect of leaving a block along one edge. Return `false` if the edge
    /// cannot be taken in this state.
    fn edge(&self, _edge: &Edge, _state: &mut Self::State) -> bool {
        true
    }
}

/// Comparison operators.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Rel {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl Rel {
    pub fn parse(op: &str) -> Option<Rel> {
        Some(match op {
            "==" => Rel::Eq,
            "!=" => Rel::Ne,
            "<" => Rel::Lt,
            "<=" => Rel::Le,
            ">" => Rel::Gt,
            ">=" => Rel::Ge,
            _ => return None,
        })
    }

    /// The operator that holds when this one does not.
    pub fn negate(self) -> Rel {
        match self {
            Rel::Eq => Rel::Ne,
            Rel::Ne => Rel::Eq,
            Rel::Lt => Rel::Ge,
            Rel::Le => Rel::Gt,
            Rel::Gt => Rel::Le,
            Rel::Ge => Rel::Lt,
        }
    }

    /// The operator with its operands swapped.
    pub fn flip(self) -> Rel {
        match self {
            Rel::Lt => Rel::Gt,
            Rel::Le => Rel::Ge,
            Rel::Gt => Rel::Lt,
            Rel::Ge => Rel::Le,
            same => same,
        }
    }

    /// All `x` with `x REL k`.
    pub fn values(self, k: i64) -> Ranges {
        match self {
            Rel::Eq => Ranges::single(k),
            Rel::Ne => Ranges::single(k).complement(),
            Rel::Lt => Rel::Ge.values(k).complement(),
            Rel::Le => Ranges::new([(i64::MIN, k)]),
            Rel::Gt => Rel::Le.values(k).complement(),
            Rel::Ge => Ranges::new([(k, i64::MAX)]),
        }
    }

    /// Like [`values`](Self::values) for 64-bit unsigned numbers whose bits
    /// are held in an `i64`.
    pub fn unsigned_values(self, k: i64) -> Ranges {
        let up_to = |hi: i64| match hi {
            0.. => Ranges::new([(0, hi)]),
            _ => Ranges::new([(0, i64::MAX), (i64::MIN, hi)]),
        };
        match self {
            Rel::Eq | Rel::Ne => self.values(k),
            Rel::Le => up_to(k),
            Rel::Gt => up_to(k).complement(),
            Rel::Lt if k == 0 => Ranges::empty(),
            Rel::Lt => up_to(k.wrapping_sub(1)),
            Rel::Ge => Rel::Lt.unsigned_values(k).complement(),
        }
    }
}

/// A comparison known to hold. Conditions are normalised: `!p` holding is
/// `p == 0`, `p` holding is `p != 0`, and the false side of `a < b` is
/// `a >= b`. A local or temporary set earlier in the same block to a
/// comparison, a negation or a call returning its argument
/// (`__builtin_expect`) is replaced by that; others appear as themselves.
///
/// Casts that keep every value (`char` to `int`) are removed from both sides.
/// One that remains can change the value, such as `(size_t)n` for a signed
/// `n`: what the test says then holds for the cast expression, not for `n`.
#[derive(Debug, Clone, Copy)]
pub struct Test<'a> {
    pub lhs: &'a Expr,
    pub rel: Rel,
    pub rhs: &'a Expr,
    /// The operands are compared as unsigned integers.
    pub unsigned: bool,
}

impl<'a> Test<'a> {
    /// If one side is constant: the other side and the values it may have.
    /// Unsigned values above `i64::MAX` appear as negative numbers, as they do
    /// in FIR.
    pub fn values(&self) -> Option<(&'a Expr, Ranges)> {
        let values = |rel: Rel, k| match self.unsigned {
            true => rel.unsigned_values(k),
            false => rel.values(k),
        };
        if let Some(k) = const_int(self.rhs) {
            Some((self.lhs, values(self.rel, k)))
        } else {
            const_int(self.lhs).map(|k| (self.rhs, values(self.rel.flip(), k)))
        }
    }
}

/// One way out of a block, with what must hold to take it.
#[derive(Debug, Clone)]
pub struct Edge<'a> {
    /// The terminator.
    pub from: Point,
    pub to: u32,
    pub kind: EdgeKind<'a>,
}

#[derive(Debug, Clone)]
pub enum EdgeKind<'a> {
    Always,
    Cond(Test<'a>),
    /// A switch edge: `value` is in `values`. Cases sharing a destination are
    /// one edge, and the default edge has the complement of all cases.
    Case {
        value: &'a Expr,
        values: Ranges,
    },
}

impl<'a> Edge<'a> {
    /// What the edge says about the value of one expression, for `if` and
    /// `switch` alike. `p` is non-null here if the ranges exclude 0. `None`
    /// for unconditional edges and comparisons of two variables.
    pub fn values(&self) -> Option<(&'a Expr, Ranges)> {
        match &self.kind {
            EdgeKind::Always => None,
            EdgeKind::Cond(t) => t.values(),
            EdgeKind::Case { value, values } => Some((value, values.clone())),
        }
    }
}

const ZERO: &Expr = &Expr::Int { v: 0 };

/// Successor blocks of a terminator, without duplicates.
pub fn successors(t: &TermKind) -> Vec<u32> {
    let mut out = match t {
        TermKind::Goto { to } => vec![*to],
        TermKind::Branch { then, els, .. } => vec![*then, *els],
        TermKind::Switch { cases, default, .. } => {
            cases.iter().map(|c| c.to).chain([*default]).collect()
        }
        TermKind::Return { .. } | TermKind::Unreachable => vec![],
    };
    let mut seen = BTreeSet::new();
    out.retain(|b| seen.insert(*b));
    out
}

/// The edges leaving a block. Edges a constant condition rules out are left
/// out (`while (1)`).
pub fn edges(program: &Program, f: FnIdx, block: u32) -> Vec<Edge<'_>> {
    let b = &program.func(f).blocks[block as usize];
    let from = Point {
        func: f,
        block,
        stmt: b.stmts.len() as u32,
    };
    let mut out = vec![];
    match &b.term.kind {
        TermKind::Goto { to } => out.push(Edge {
            from,
            to: *to,
            kind: EdgeKind::Always,
        }),
        TermKind::Branch { cond, then, els } => {
            for (to, taken) in [(*then, true), (*els, false)] {
                let kind = EdgeKind::Cond(decode(program, from, cond, taken));
                out.push(Edge { from, to, kind });
            }
        }
        TermKind::Switch {
            value,
            cases,
            default,
        } => {
            let value = strip_widening(program, f, value);
            for to in successors(&b.term.kind) {
                let here = Ranges::new(cases.iter().filter(|c| c.to == to).map(|c| (c.lo, c.hi)));
                let values = if to == *default {
                    let all = Ranges::new(cases.iter().map(|c| (c.lo, c.hi)));
                    all.complement().union(&here)
                } else {
                    here
                };
                out.push(Edge {
                    from,
                    to,
                    kind: EdgeKind::Case { value, values },
                });
            }
        }
        TermKind::Return { .. } | TermKind::Unreachable => {}
    }
    out.retain(|e| match e.values() {
        Some((e, allowed)) => const_int(e).is_none_or(|v| allowed.contains(v)),
        None => true,
    });
    out
}

/// Normalises "`cond` is true (or false)" into a [`Test`].
fn decode<'a>(program: &'a Program, at: Point, cond: &'a Expr, taken: bool) -> Test<'a> {
    // Invariant: `e` compared with zero using `rel` (Ne = true, Eq = false).
    let (mut e, mut truth) = (cond, taken);
    for _ in 0..32 {
        match strip_casts(e) {
            Expr::Un { op, e: inner } if op == "!" => {
                e = inner;
                truth = !truth;
                continue;
            }
            Expr::Bin { op, l, r } => {
                if let Some(rel) = Rel::parse(op) {
                    let zero = if const_int(r) == Some(0) {
                        Some(l)
                    } else if const_int(l) == Some(0) {
                        Some(r)
                    } else {
                        None
                    };
                    // `(a == b) != 0` and the like.
                    if let (Some(inner), Rel::Eq | Rel::Ne) = (zero, rel) {
                        if is_truth_value(program, at, inner) {
                            e = inner;
                            truth = truth == (rel == Rel::Ne);
                            continue;
                        }
                    }
                    let is_unsigned = |e| {
                        program
                            .type_of(at.func, e)
                            .is_some_and(|t| t.kind == TyKind::Int && t.signed == Some(false))
                    };
                    return Test {
                        lhs: strip_widening(program, at.func, l),
                        rel: if truth { rel } else { rel.negate() },
                        rhs: strip_widening(program, at.func, r),
                        unsigned: is_unsigned(l) || is_unsigned(r),
                    };
                }
            }
            var @ Expr::Var { .. } => {
                if let Some(def) = truth_value_of(program, at, var) {
                    e = def;
                    continue;
                }
            }
            _ => {}
        }
        break;
    }
    Test {
        lhs: strip_widening(program, at.func, e),
        rel: if truth { Rel::Ne } else { Rel::Eq },
        rhs: ZERO,
        unsigned: false,
    }
}

/// Removes outer casts that cannot change the value.
fn strip_widening<'a>(program: &'a Program, f: FnIdx, mut e: &'a Expr) -> &'a Expr {
    while let Expr::Cast { ty: to, e: inner } = e {
        let keeps = match program.type_of(f, inner) {
            Some(from) if from.kind == TyKind::Int && to.kind == TyKind::Int => {
                match (
                    from.bits,
                    to.bits,
                    from.signed == Some(true),
                    to.signed == Some(true),
                ) {
                    (Some(a), Some(b), true, true) | (Some(a), Some(b), false, false) => a <= b,
                    (Some(a), Some(b), false, true) => a < b,
                    _ => false,
                }
            }
            Some(from) => from.kind == TyKind::Ptr && to.kind == TyKind::Ptr,
            None => false,
        };
        if !keeps {
            break;
        }
        e = inner;
    }
    e
}

fn is_truth_value(program: &Program, at: Point, e: &Expr) -> bool {
    match strip_casts(e) {
        Expr::Un { op, .. } => op == "!",
        Expr::Bin { op, .. } => Rel::parse(op).is_some(),
        var @ Expr::Var { .. } => truth_value_of(program, at, var).is_some(),
        _ => false,
    }
}

/// The comparison or negation a variable was computed from (`ok = p != 0`),
/// if that happened earlier in the same block and is still true at `at`.
/// Plain copies are left to `Aliases`.
fn truth_value_of<'a>(program: &'a Program, at: Point, var: &Expr) -> Option<&'a Expr> {
    if matches!(
        var,
        Expr::Var {
            scope: Scope::Global,
            ..
        }
    ) {
        return None;
    }
    let stmts = &program.block(at).stmts[..at.stmt as usize];
    for (i, s) in stmts.iter().enumerate().rev() {
        let value = match &s.kind {
            StmtKind::Assign { dst, src } if dst == var => match strip_casts(src) {
                Expr::Un { op, .. } if op == "!" => src,
                Expr::Bin { op, .. } if Rel::parse(op).is_some() => src,
                _ => return None,
            },
            StmtKind::Call {
                dst: Some(dst),
                args,
                ..
            } if dst == var => {
                let site = program.calls().site(Point {
                    stmt: i as u32,
                    ..at
                })?;
                let [t] = &site.targets[..] else { return None };
                let FnRef::Lib(_) = t.func else { return None };
                args.get(program.model(&t.func)?.returns_arg? as usize)?
            }
            _ => continue,
        };
        let mut reads = vec![];
        walk(value, &mut |e| reads.extend(Place::of(e)));
        let involved = |p: &Place| {
            Place::of(var).is_some_and(|v| v.root == p.root)
                || reads.iter().any(|r| r.root == p.root)
        };
        let stale = stmts[i + 1..].iter().any(|s| {
            if super::place::clobber(s, false).iter().any(involved) {
                return true;
            }
            let written = match &s.kind {
                StmtKind::Assign { dst, .. } => Place::of(dst),
                StmtKind::Call { dst, .. } => {
                    if reads.iter().any(|r| r.is_indirect() || r.is_global()) {
                        return true;
                    }
                    dst.as_ref().and_then(Place::of)
                }
                _ => None,
            };
            written.is_some_and(|w| reads.iter().any(|r| r.is_within(&w)))
        });
        return (!stale).then_some(value);
    }
    None
}

/// What [`Flow::replay`] is looking at.
#[derive(Debug, Clone, Copy)]
pub enum Step<'a> {
    Stmt(&'a Stmt),
    /// Reached only if no call in the block is known not to return.
    Term(&'a Term),
}

/// The fixpoint of an [`Analysis`] over one function.
pub struct Flow<S> {
    at_entry: Vec<Option<S>>,
    /// False if a block hit the visit limit. States are then incomplete: they
    /// may miss paths. Results are still usable for finding problems.
    pub converged: bool,
    /// Whether states were widened, which loses what [`Flow::refined`] can
    /// find again.
    pub widened: bool,
}

const WIDEN_AFTER: u32 = 8;
const MAX_VISITS: u32 = 48;

impl<S: Domain> Flow<S> {
    /// Runs the analysis to a fixpoint. Paths end at calls that never return.
    pub fn run<A: Analysis<State = S>>(program: &Program, f: FnIdx, analysis: &A) -> Flow<S> {
        let func = program.func(f);
        let n = func.blocks.len();
        let mut flow = Flow {
            at_entry: vec![None; n],
            converged: true,
            widened: false,
        };
        if n == 0 {
            return flow;
        }
        let order = reverse_postorder(func);
        let vars = Liveness::new(func);
        let mut visits = vec![0u32; n];
        flow.at_entry[func.entry as usize] = Some(analysis.entry(f));
        // Blocks by position in reverse postorder, so that all predecessors
        // outside loops come first.
        let mut todo = BTreeSet::from([(order[func.entry as usize], func.entry)]);
        while let Some((_, b)) = todo.pop_first() {
            visits[b as usize] += 1;
            if visits[b as usize] > MAX_VISITS {
                flow.converged = false;
                continue;
            }
            let mut out = flow.at_entry[b as usize]
                .clone()
                .expect("queued blocks have a state");
            if !through_block(program, f, b, analysis, &mut out, &mut |_, _, _| {}) {
                continue;
            }
            analysis.leave(&mut out);
            for edge in edges(program, f, b) {
                let mut state = out.clone();
                if !analysis.edge(&edge, &mut state) {
                    continue;
                }
                for t in vars.dying(b, edge.to) {
                    state.forget(t);
                }
                let to = edge.to as usize;
                let changed = match &mut flow.at_entry[to] {
                    Some(old) if visits[to] >= WIDEN_AFTER => {
                        flow.widened = true;
                        old.widen(&state)
                    }
                    Some(old) => old.join(&state),
                    slot => {
                        *slot = Some(state);
                        true
                    }
                };
                if changed {
                    todo.insert((order[to], edge.to));
                }
            }
        }
        flow
    }

    /// State at the start of a block; `None` if the block is unreachable.
    pub fn at_entry(&self, block: u32) -> Option<&S> {
        self.at_entry[block as usize].as_ref()
    }

    /// Visits every reachable statement and terminator in block order, with
    /// the state just before it.
    pub fn replay<A: Analysis<State = S>>(
        &self,
        program: &Program,
        f: FnIdx,
        analysis: &A,
        mut visit: impl FnMut(Point, Step, &S),
    ) {
        for (b, state) in self.at_entry.iter().enumerate() {
            if let Some(state) = state {
                through_block(
                    program,
                    f,
                    b as u32,
                    analysis,
                    &mut state.clone(),
                    &mut visit,
                );
            }
        }
    }
}

/// Applies a block's statements; returns false if its end is not reached.
fn through_block<A: Analysis>(
    program: &Program,
    f: FnIdx,
    block: u32,
    analysis: &A,
    state: &mut A::State,
    visit: &mut dyn FnMut(Point, Step, &A::State),
) -> bool {
    let b = &program.func(f).blocks[block as usize];
    for (i, s) in b.stmts.iter().enumerate() {
        let at = Point {
            func: f,
            block,
            stmt: i as u32,
        };
        visit(at, Step::Stmt(s), state);
        analysis.stmt(at, s, state);
        if as_call(s).is_some() && !program.call_returns(at) {
            return false;
        }
    }
    let at = Point {
        func: f,
        block,
        stmt: b.stmts.len() as u32,
    };
    visit(at, Step::Term(&b.term), state);
    true
}

/// Position of each block in reverse postorder.
pub fn reverse_postorder(f: &Function) -> Vec<u32> {
    let n = f.blocks.len();
    let mut post = vec![];
    let mut seen = vec![false; n];
    seen[f.entry as usize] = true;
    let mut stack = vec![(f.entry, successors(&f.blocks[f.entry as usize].term.kind))];
    while let Some((b, rest)) = stack.last_mut() {
        match rest.pop() {
            Some(s) if !seen[s as usize] => {
                seen[s as usize] = true;
                stack.push((s, successors(&f.blocks[s as usize].term.kind)));
            }
            Some(_) => {}
            None => {
                post.push(*b);
                stack.pop();
            }
        }
    }
    let mut order = vec![0; n];
    for (i, b) in post.iter().rev().enumerate() {
        order[*b as usize] = i as u32;
    }
    order
}

/// Which temporaries and private locals are still read after the start of each
/// block. Arrays, statics and locals whose address is taken are left out:
/// they can be read under another name.
struct Liveness {
    /// Tracked variables by number.
    places: Vec<Place>,
    live_in: Vec<BTreeSet<u32>>,
    mentioned: Vec<BTreeSet<u32>>,
}

impl Liveness {
    fn new(f: &Function) -> Liveness {
        let n = f.blocks.len();
        let shared = shared_locals(f);
        let mut ids: HashMap<&str, u32> = HashMap::new();
        let mut out = Liveness {
            places: vec![],
            live_in: vec![BTreeSet::new(); n],
            mentioned: vec![BTreeSet::new(); n],
        };
        let mut defined: Vec<BTreeSet<u32>> = vec![BTreeSet::new(); n];
        let mut preds: Vec<Vec<u32>> = vec![vec![]; n];
        // Variables needed on entry to a block, to be passed to its
        // predecessors.
        let mut todo: Vec<(u32, u32)> = vec![];
        for (i, b) in f.blocks.iter().enumerate() {
            for s in successors(&b.term.kind) {
                preds[s as usize].push(i as u32);
            }
            let uses_then_def = b.stmts.iter().map(|s| {
                let def = match &s.kind {
                    StmtKind::Assign { dst, .. } => Some(dst),
                    StmtKind::Call { dst, .. } => dst.as_ref(),
                    _ => None,
                };
                (super::expr::stmt_exprs(s), def)
            });
            let last = super::expr::term_expr(&b.term);
            for (uses, def) in uses_then_def.chain([(last.into_iter().collect(), None)]) {
                let mut def_id = None;
                for e in uses {
                    walk(e, &mut |x| {
                        let Expr::Var { scope, name } = x else {
                            return;
                        };
                        let root: fn(Name) -> Root = match scope {
                            Scope::Temp => Root::Temp,
                            Scope::Local if !shared.contains(name.as_str()) => Root::Local,
                            _ => return,
                        };
                        let id = *ids.entry(name).or_insert_with(|| {
                            out.places.push(Place::var(root(name.as_str().into())));
                            out.places.len() as u32 - 1
                        });
                        out.mentioned[i].insert(id);
                        if def.is_some_and(|d| std::ptr::eq(d, x)) {
                            def_id = Some(id);
                        } else if !defined[i].contains(&id) && out.live_in[i].insert(id) {
                            todo.push((id, i as u32));
                        }
                    });
                }
                defined[i].extend(def_id);
            }
        }
        while let Some((id, b)) = todo.pop() {
            for &p in &preds[b as usize] {
                if !defined[p as usize].contains(&id) && out.live_in[p as usize].insert(id) {
                    todo.push((id, p));
                }
            }
        }
        out
    }

    /// Variables that a state may hold in `from` but nobody needs in `to`.
    fn dying(&self, from: u32, to: u32) -> impl Iterator<Item = &Place> {
        let live = &self.live_in[to as usize];
        self.live_in[from as usize]
            .union(&self.mentioned[from as usize])
            .filter(move |t| !live.contains(t))
            .map(|t| &self.places[*t as usize])
    }
}

/// Locals that can be read without being named.
fn shared_locals(f: &Function) -> HashSet<&str> {
    let mut out: HashSet<&str> = f
        .locals
        .iter()
        .filter(|v| v.is_static || v.ty.kind == TyKind::Array)
        .map(|v| v.name.as_str())
        .collect();
    for b in &f.blocks {
        let exprs = b.stmts.iter().flat_map(super::expr::stmt_exprs);
        for e in exprs.chain(super::expr::term_expr(&b.term)) {
            walk(e, &mut |e| {
                let Expr::Addr { e: target } = e else {
                    return;
                };
                let mut inner = &**target;
                while let Expr::Field { base, .. } | Expr::Index { base, .. } = inner {
                    inner = base;
                }
                if let Expr::Var { name, .. } = inner {
                    out.insert(name);
                }
            });
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::{Models, PlaceMap};
    use crate::testkit::*;

    /// Tracks the possible values of variables compared with constants.
    struct Values;

    #[derive(Clone)]
    struct State(PlaceMap<Ranges>);

    impl Domain for State {
        fn join(&mut self, other: &Self) -> bool {
            self.0.join_with(&other.0, |a, b| Some(a?.union(b?)))
        }
        fn forget(&mut self, t: &Place) {
            self.0.kill(t);
        }
    }

    impl Analysis for Values {
        type State = State;
        fn entry(&self, _: FnIdx) -> State {
            State(PlaceMap::default())
        }
        fn stmt(&self, _: Point, s: &Stmt, st: &mut State) {
            let (StmtKind::Assign { dst, .. } | StmtKind::Call { dst: Some(dst), .. }) = &s.kind
            else {
                return;
            };
            let dst = Place::of(dst).unwrap();
            let before = st.clone();
            st.0.kill(&dst);
            if let StmtKind::Assign { src, .. } = &s.kind {
                let v = match const_int(src) {
                    Some(v) => Some(Ranges::single(v)),
                    // Grows forever without the visit limit.
                    None => match src {
                        Expr::Bin { l, r, .. } => const_int(r).and_then(|k| {
                            let old = before.0.get(&Place::of(l)?)?;
                            let parts = old.as_slice().iter();
                            Some(Ranges::new(parts.map(|(a, b)| (a + k, b + k))))
                        }),
                        _ => None,
                    },
                };
                if let Some(v) = v {
                    st.0.set(dst, v);
                }
            }
        }
        fn edge(&self, edge: &Edge, st: &mut State) -> bool {
            if let Some((e, allowed)) = edge.values() {
                if let Some(p) = Place::of(e) {
                    let now =
                        st.0.get(&p)
                            .map_or(allowed.clone(), |v| v.intersect(&allowed));
                    let feasible = !now.is_empty();
                    st.0.set(p, now);
                    return feasible;
                }
            }
            true
        }
    }

    /// Values of `x` at each call to `probe`, which passes its line number on.
    fn probes(body: Vec<S>) -> Vec<Vec<(i64, i64)>> {
        let u = unit("/p/a.c").with(func("f", int_ty()).param("x", int_ty()).body(body));
        let p = Program::new([u], Models::shipped());
        let f = FnIdx(0);
        let flow = Flow::run(&p, f, &Values);
        let mut out = vec![];
        flow.replay(&p, f, &Values, |_, step, st| {
            if let Step::Stmt(Stmt {
                kind:
                    StmtKind::Call {
                        callee: Callee::Direct { func },
                        ..
                    },
                ..
            }) = step
            {
                if func == "probe" {
                    let x = Place::of(&param("x")).unwrap();
                    out.push(st.0.get(&x).map_or(vec![], |r| r.as_slice().to_vec()));
                }
            }
        });
        out
    }

    fn probe() -> S {
        call(None, "probe", vec![])
    }

    const MIN: i64 = i64::MIN;
    const MAX: i64 = i64::MAX;

    #[test]
    fn early_return_leaves_the_other_side() {
        let got = probes(vec![
            if_(not(param("x")), vec![ret(int(0))], vec![]),
            probe(),
        ]);
        assert_eq!(got, [[(MIN, -1), (1, MAX)]]);
        let got = probes(vec![if_(
            bin("<", int(5), param("x")),
            vec![probe()],
            vec![probe()],
        )]);
        assert_eq!(got, [[(6, MAX)], [(MIN, 5)]]);
    }

    #[test]
    fn sees_through_temporaries() {
        for cond in [
            set(temp("%1"), bin("==", param("x"), int(-1))),
            call(
                Some(temp("%1")),
                "__builtin_expect",
                vec![not(not(bin("==", param("x"), int(-1)))), int(0)],
            ),
        ] {
            let got = probes(vec![
                cond,
                if_(
                    bin("!=", temp("%1"), int(0)),
                    vec![probe(), ret(int(0))],
                    vec![],
                ),
            ]);
            assert_eq!(got, [[(-1, -1)]]);
        }
        // x changed after the comparison: nothing is known about it.
        let got = probes(vec![
            set(temp("%1"), bin("==", param("x"), int(-1))),
            call(Some(param("x")), "next", vec![]),
            if_(temp("%1"), vec![probe()], vec![]),
        ]);
        assert_eq!(got, [[]]);
    }

    #[test]
    fn casts_are_removed_only_if_they_keep_the_value() {
        let sized = |bits, signed| Ty {
            bits: Some(bits),
            signed: Some(signed),
            ..int_ty()
        };
        let cast = |ty: &Ty, e| Expr::Cast {
            ty: ty.clone(),
            e: Box::new(e),
        };
        let tests = |x: Ty, cond: Expr| {
            let u = unit("/p/a.c").with(func("f", int_ty()).param("x", x).body(vec![if_(
                cond,
                vec![],
                vec![],
            )]));
            let p = Program::new([u], Models::default());
            let e = edges(&p, FnIdx(0), 0);
            let (e, r) = e[0].values().unwrap();
            (matches!(e, Expr::Var { .. }), r.as_slice().to_vec())
        };
        let (char_, int32) = (sized(8, true), sized(32, true));
        let (size_t, uint8) = (sized(64, false), sized(8, false));
        let eq_a = bin("==", cast(&int32, param("x")), int(97));
        assert_eq!(tests(char_, eq_a.clone()), (true, vec![(97, 97)]));
        assert_eq!(tests(uint8, eq_a), (true, vec![(97, 97)]));
        let below = bin("<", cast(&size_t, param("x")), int(10));
        assert_eq!(tests(int32, below), (false, vec![(0, 9)]));
        let above = bin(">", param("x"), int(10));
        assert_eq!(tests(size_t, above), (true, vec![(MIN, -1), (11, MAX)]));
    }

    #[test]
    fn switch_edges_carry_values() {
        let got = probes(vec![S::Switch(
            param("x"),
            vec![(1, 3, vec![probe()]), (7, 7, vec![])],
            vec![probe()],
        )]);
        assert_eq!(got, [vec![(1, 3)], vec![(MIN, 0), (4, 6), (8, MAX)]]);
    }

    #[test]
    fn stops_at_noreturn_and_constant_conditions() {
        let got = probes(vec![
            if_(
                not(param("x")),
                vec![call(None, "abort", vec![]), probe()],
                vec![],
            ),
            while_(int(1), vec![]),
            probe(),
        ]);
        assert!(got.is_empty());
    }

    #[test]
    fn terminates_on_growing_states() {
        let u = unit("/p/a.c").with(func("f", int_ty()).param("x", int_ty()).body(vec![
            set(param("x"), int(0)),
            while_(
                local("c"),
                vec![set(param("x"), bin("+", param("x"), int(2)))],
            ),
        ]));
        let p = Program::new([u], Models::default());
        assert!(!Flow::run(&p, FnIdx(0), &Values).converged);
    }

    #[test]
    fn temporaries_are_kept_while_needed() {
        // Merged on two paths, read after the join.
        let got = probes(vec![
            if_(
                local("c"),
                vec![set(temp("%1"), int(1))],
                vec![set(temp("%1"), int(2))],
            ),
            if_(local("d"), vec![], vec![]),
            set(param("x"), bin("+", temp("%1"), int(0))),
            probe(),
        ]);
        assert_eq!(got, [[(1, 2)]]);
    }

    #[test]
    fn large_functions_finish_quickly() {
        let mut body = vec![];
        for i in 0..3000 {
            body.push(call(Some(temp(&format!("%{i}"))), "g", vec![]));
            body.push(while_(
                temp(&format!("%{i}")),
                vec![if_(param("x"), vec![set(local("y"), int(i))], vec![])],
            ));
        }
        let u = unit("/p/a.c").with(func("f", int_ty()).param("x", int_ty()).body(body));
        let p = Program::new([u], Models::default());
        assert!(Flow::run(&p, FnIdx(0), &Values).converged);
    }
}
