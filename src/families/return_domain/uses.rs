//! What callers do with the results they get: test them, hand them on, count
//! with them.

use super::domain::Domain;
use super::values::{all_values, Atom, CallId, Origin, State, Values};
use crate::ir::*;
use crate::program::expr::walk;
use crate::program::flow::{self, EdgeKind};
use crate::program::*;
use std::collections::{BTreeMap, HashMap};

/// The uses of every reachable call's result.
pub fn collect(values: &Values) -> HashMap<Point, Use> {
    let program = values.program;
    let mut uses = HashMap::new();
    for (f, _) in program.functions() {
        let mut c = Collector {
            values,
            f,
            uses: BTreeMap::new(),
        };
        let flow = Flow::run(program, f, values);
        flow.replay(program, f, values, |at, step, st| c.visit(at, step, st));
        for ((block, stmt), u) in c.uses {
            let at = Point {
                func: f,
                block,
                stmt,
            };
            uses.insert(at, u);
        }
    }
    uses
}

/// Larger than any code a test would name: a cell containing it is the one
/// for "anything else".
pub const ANYTHING: i64 = 0x3fff_ffff;

/// What a caller does with the result of one call.
#[derive(Debug, Clone, Default)]
pub struct Use {
    /// Tests: where, and a set of results told from the rest. Both sides of
    /// a test are listed.
    pub tests: Vec<(Point, Ranges)>,
    /// Results it returns to its own caller.
    pub returned: Ranges,
    /// Results it compares with something that is not constant.
    pub compared: Ranges,
    /// Results used as an index, a size or in arithmetic.
    pub counted: Ranges,
    /// Results given to a project function, or stored for others to see.
    pub shared: Ranges,
    /// The result is read at all, or lives in a shared place.
    pub read: bool,
    /// The call is made while handling an earlier failure.
    pub failing: bool,
    /// What each argument may be.
    pub args: Vec<Ranges>,
}

impl Use {
    /// The results no test tells apart from `v`.
    pub fn cell(&self, v: i64) -> Ranges {
        let sides = self.tests.iter().map(|(_, t)| match t.contains(v) {
            true => t.clone(),
            false => t.complement(),
        });
        sides.fold(Ranges::all(), |cell, s| cell.intersect(&s))
    }

    /// Whether `v` is lumped together with success under "anything else".
    pub fn misses(&self, d: &Domain, v: i64) -> bool {
        let cell = self.cell(v);
        cell.contains(ANYTHING) && d.may_succeed_with(&cell)
    }

    /// Whether the caller deals with `v`, or leaves that to its own caller.
    pub fn handles(&self, d: &Domain, v: i64) -> bool {
        !self.misses(d, v) || self.returned.contains(v) || self.compared.contains(v)
    }

    pub fn checks(&self) -> bool {
        !self.tests.is_empty() || !self.returned.is_empty() || !self.compared.is_empty()
    }

    pub fn is_ignored(&self) -> bool {
        !self.read && !self.checks() && self.counted.is_empty() && self.shared.is_empty()
    }

    /// Splits a set of results into parts treated alike.
    pub fn parts(&self, set: &Ranges) -> Vec<Ranges> {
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
