//! Return domains: a caller's test on a result covers only some of the values
//! its callee uses for failure, so the others are taken for success.
//!
//! * Guarantees: for each function, which values it can return and which of
//!   them mean failure (`domain`), inferred bottom-up or from a model.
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
//!
//! `values` says what a function can return (its `domain`), `uses` what callers
//! do with it, `fates` what becomes of them after a certain result, and
//! `matching` compares.
//!
//! Two more ways to miss a failure have a file each: `ignored` for results
//! nobody looks at, `unread` for callbacks that ignore the status they get.

mod domain;
mod dropped;
mod fates;
mod ignored;
mod matching;
mod text;
mod unread;
mod uses;
mod values;
mod wanted;

use super::{FamilyAnalysis, Store};
use crate::contract::Family;
use crate::ir::*;
use crate::program::*;
use matching::Matcher;
use std::collections::HashMap;
use values::Values;

pub struct ReturnDomain;

impl FamilyAnalysis for ReturnDomain {
    fn family(&self) -> Family {
        Family::ReturnDomain
    }

    fn run(&self, program: &Program, store: &mut Store) {
        let domains = summarize(program, |f, done| Values::new(program, done).summarize(f));
        let values = Values::new(program, &domains);
        let mut m = Matcher {
            values: &values,
            uses: uses::collect(&values),
            store,
        };
        for (f, _) in program.functions() {
            m.function(f);
        }
        m.ignored();
        m.unread();
        let Matcher { uses, store, .. } = m;
        let shared = assignments(program);
        dropped::run(program, &uses, &shared, store);
        wanted::run(program, &shared, store);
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
        (Some(f @ Proj::Field { .. }), _) => Some(vec![*f]),
        (None, Root::Global(g)) => Some(vec![Proj::Field {
            record: "".into(),
            name: *g,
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

#[cfg(test)]
mod tests {
    use crate::contract::*;
    use crate::families::{all, Store};
    use crate::ir::{Expr, Function};
    use crate::program::{Models, Program};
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
}
