//! Nullness: a pointer that its provider may return (or pass) as NULL is
//! dereferenced without a check.
//!
//! * Guarantees: for each function returning a pointer, whether it can return
//!   NULL, inferred bottom-up from its returns or taken from a model.
//! * Assumptions: a function dereferences a call result unchecked, or
//!   dereferences its own parameter unchecked and so relies on its callers.
//! * Mismatch: a value that may be NULL reaches such a dereference, directly
//!   or through calls that pass it on.
//!
//! * Within one function: a local that starts as NULL is followed where it may
//!   not have been set yet. This is weak, unless the only thing that guards it
//!   can be true before anything was set.
//! * Between functions: a field that is NULL in a new object, which others test
//!   (`fields`). Mostly weak, since how far the object got is not followed.
//!
//! NULLs that only appear when memory runs out are kept apart from ordinary
//! ones ("not found"), because they matter much less. So are those for extreme
//! input.
//!
//! `analysis` follows pointers through one function and sums it up for its
//! callers (`summary`). `matching` compares, with what `known` says about
//! callers that had reason to be sure.

mod analysis;
mod fields;
mod known;
mod matching;
mod summary;

use super::{FamilyAnalysis, Store};
use crate::contract::Family;
use crate::program::Program;
use analysis::{Contexts, Nulls};

pub struct Nullness;

impl FamilyAnalysis for Nullness {
    fn family(&self) -> Family {
        Family::Nullness
    }

    fn run(&self, program: &Program, store: &mut Store) {
        let contexts = Contexts::new(program);
        let summaries = contexts.summaries(program);
        let nulls = Nulls::new(program, &summaries, &contexts);
        matching::run(&nulls, store);
    }
}

#[cfg(test)]
mod tests {
    use crate::contract::*;
    use crate::families::{all, Store};
    use crate::ir::{Expr, Function};
    use crate::program::{Models, Program};
    use crate::testkit::*;

    struct Got {
        assumptions: Vec<Assumption>,
        guarantees: Vec<Guarantee>,
        findings: Vec<Finding>,
    }

    fn run(functions: Vec<Function>) -> Got {
        let u = functions.into_iter().fold(unit("/p/a.c"), |u, f| u.with(f));
        let p = Program::new([u], Models::shipped());
        let mut store = Store::default();
        let family = all()
            .into_iter()
            .find(|f| f.family() == Family::Nullness)
            .unwrap();
        family.run(&p, &mut store);
        let (assumptions, guarantees, findings) = store.finish();
        Got {
            assumptions,
            guarantees,
            findings,
        }
    }

    /// `find` returns NULL on an ordinary path; `wrap` and `outer` pass it on.
    fn providers() -> Vec<Function> {
        vec![
            func("find", ptr()).param("k", int_ty()).body(vec![
                if_(param("k"), vec![ret(Expr::Null)], vec![]),
                ret(addr(global("table"))),
            ]),
            func("wrap", ptr()).body(vec![
                call(Some(local("r")), "find", vec![int(1)]),
                ret(local("r")),
            ]),
            func("outer", ptr()).body(vec![
                call(Some(temp("%1")), "wrap", vec![]),
                ret(temp("%1")),
            ]),
        ]
    }

    fn with_user(body: Vec<S>) -> Got {
        let mut fs = providers();
        fs.push(func("user", int_ty()).body(body));
        run(fs)
    }

    #[test]
    fn null_through_wrappers_is_found() {
        let got = with_user(vec![
            call(Some(local("p")), "outer", vec![]),
            ret(arrow(local("p"), "s", "f")),
        ]);
        let [f] = &got.findings[..] else {
            panic!("{:#?}", got.findings)
        };
        assert_eq!(f.violator, "user");
        assert_eq!(f.classification, Classification::StrongCandidate);
        let steps: Vec<&str> = f.path.iter().map(|e| e.func.as_str()).collect();
        assert_eq!(steps, ["find", "wrap", "outer", "user", "user"]);
        let a = got
            .assumptions
            .iter()
            .find(|a| a.id == f.assumption)
            .unwrap();
        assert_eq!(a.status, Status::Mismatched);
        assert_eq!(
            a.subject,
            Subject::Return {
                func: "outer".into()
            }
        );
        assert_eq!(a.guarantees, f.guarantees);
    }

    #[test]
    fn checked_and_reassigned_results_are_not() {
        let use_p = || ret(arrow(local("p"), "s", "f"));
        let get = || call(Some(local("p")), "outer", vec![]);
        let default = || set(local("p"), addr(global("d")));
        for body in [
            vec![
                get(),
                if_(not(local("p")), vec![ret(int(0))], vec![]),
                use_p(),
            ],
            vec![
                get(),
                if_(bin("==", local("p"), Expr::Null), vec![default()], vec![]),
                use_p(),
            ],
            vec![
                get(),
                set(local("q"), local("p")),
                if_(not(local("q")), vec![ret(int(0))], vec![]),
                use_p(),
            ],
            vec![
                get(),
                if_(not(local("p")), vec![call(None, "abort", vec![])], vec![]),
                use_p(),
            ],
            vec![get(), default(), use_p()],
            vec![get(), if_(local("p"), vec![use_p()], vec![]), ret(int(0))],
        ] {
            let got = with_user(body);
            assert!(got.findings.is_empty(), "{:#?}", got.findings);
        }
    }

    #[test]
    fn never_null_results_are_satisfied_assumptions() {
        let got = run(vec![
            func("get", ptr()).body(vec![ret(addr(global("table")))]),
            func("user", int_ty()).body(vec![
                call(Some(local("p")), "get", vec![]),
                ret(deref(local("p"))),
            ]),
        ]);
        assert!(got.findings.is_empty());
        let [a] = &got.assumptions[..] else {
            panic!("{:#?}", got.assumptions)
        };
        assert_eq!(a.status, Status::Satisfied);
        assert_eq!(got.guarantees[0].id, a.guarantees[0]);
        assert_eq!(got.guarantees[0].predicate, Predicate::NonNull);
    }

    #[test]
    fn a_callee_dereferencing_its_parameter_moves_the_assumption() {
        let run_with = |guarded: bool, arg: Expr| {
            let deref_it = set(arrow(param("o"), "s", "n"), int(1));
            let body = if guarded {
                vec![if_(param("o"), vec![deref_it], vec![])]
            } else {
                vec![deref_it]
            };
            let mut fs = providers();
            fs.push(func("leaf", void()).param("o", ptr()).body(body));
            fs.push(func("mid", void()).param("x", ptr()).body(vec![call(
                None,
                "leaf",
                vec![param("x")],
            )]));
            fs.push(func("user", void()).body(vec![
                call(Some(temp("%1")), "outer", vec![]),
                call(None, "mid", vec![arg]),
            ]));
            run(fs)
        };
        for (arg, cwe) in [(temp("%1"), 690), (Expr::Null, 476)] {
            let got = run_with(false, arg.clone());
            let [f] = &got.findings[..] else {
                panic!("{:#?}", got.findings)
            };
            assert_eq!((f.violator.as_str(), f.cwe), ("user", Some(cwe)));
            let a = got
                .assumptions
                .iter()
                .find(|a| a.id == f.assumption)
                .unwrap();
            assert_eq!(a.holder, "leaf");
            assert_eq!(f.path.last().unwrap().func, "leaf");
            assert!(run_with(true, arg).findings.is_empty());
        }
        let got = run_with(false, addr(global("d")));
        assert!(got.findings.is_empty());
        let a = got.assumptions.iter().find(|a| a.holder == "leaf").unwrap();
        // `mid` forwards an unknown argument, so nothing proves the rule.
        assert_eq!(a.status, Status::Unknown);
    }

    #[test]
    fn null_that_may_come_with_length_zero_ranks_lower() {
        let copy = |id: &str, cond: Expr| {
            let body = vec![if_(cond, vec![set(deref(param("v")), int(1))], vec![])];
            func(id, void())
                .param("v", ptr())
                .param("n", int_ty())
                .body(body)
        };
        let score = |cond: Expr, n: Expr| {
            let got = run(vec![
                copy("copy", cond),
                func("user", void()).param("n", int_ty()).body(vec![call(
                    None,
                    "copy",
                    vec![Expr::Null, n],
                )]),
            ]);
            got.findings.first().map(|f| f.confidence)
        };
        assert_eq!(score(param("n"), int(0)), None);
        let unknown = score(param("n"), param("n")).unwrap();
        let certain = score(param("n"), int(3)).unwrap();
        let unrelated = score(global("on"), param("n")).unwrap();
        assert!(unknown < certain && certain == unrelated);
    }

    #[test]
    fn allocation_failure_ranks_below_ordinary_null() {
        let user = |provider: &str| {
            func("user", int_ty()).body(vec![
                call(Some(local("p")), provider, vec![int(8)]),
                ret(deref(local("p"))),
            ])
        };
        let new = func("new", ptr()).param("n", int_ty()).body(vec![
            set(local("r"), Expr::Null),
            call(Some(local("m")), "malloc", vec![param("n")]),
            if_(not(local("m")), vec![ret(local("r"))], vec![]),
            ret(local("m")),
        ]);
        let score = |fs: Vec<Function>| {
            let got = run(fs);
            assert_eq!(got.findings.len(), 1, "{:#?}", got.findings);
            (got.findings[0].confidence, got.findings[0].classification)
        };
        let (direct, class) = score(vec![user("malloc")]);
        assert_eq!(class, Classification::PotentialIssue);
        let (wrapped, _) = score(vec![new, user("new")]);
        let (ordinary, class) = score(vec![providers().remove(0), user("find")]);
        assert_eq!(class, Classification::StrongCandidate);
        assert!(ordinary > direct && ordinary > wrapped);
    }

    #[test]
    fn allocators_that_exit_never_return_null() {
        let got = run(vec![
            func("xmalloc", ptr()).body(vec![
                call(Some(local("p")), "malloc", vec![int(1)]),
                if_(
                    bin("==", local("p"), Expr::Null),
                    vec![call(None, "fatal", vec![])],
                    vec![],
                ),
                ret(local("p")),
            ]),
            func("fatal", void()).body(vec![call(None, "exit", vec![int(1)])]),
            func("user", int_ty()).body(vec![
                call(Some(local("p")), "xmalloc", vec![]),
                ret(deref(local("p"))),
            ]),
        ]);
        assert!(got.findings.is_empty(), "{:#?}", got.findings);
        assert_eq!(got.assumptions[0].status, Status::Satisfied);
    }

    #[test]
    fn a_null_argument_is_the_callers_doing() {
        // `if (!s) return NULL;` does not make the result nullable for a
        // caller that passes a valid pointer.
        let got = run(vec![
            func("skip", ptr()).param("s", ptr()).body(vec![
                if_(not(param("s")), vec![ret(Expr::Null)], vec![]),
                ret(bin("+", param("s"), int(1))),
            ]),
            func("user", int_ty()).body(vec![
                call(Some(local("p")), "skip", vec![addr(global("d"))]),
                ret(deref(local("p"))),
            ]),
        ]);
        assert!(got.findings.is_empty(), "{:#?}", got.findings);
        assert_eq!(got.assumptions[0].status, Status::Unknown);
    }

    #[test]
    fn library_requirements_and_peer_checks_count() {
        let getenv = || {
            let name = Expr::Str { v: "X".into() };
            call(Some(local("e")), "getenv", vec![name])
        };
        let peer = |id: &str| {
            func(id, int_ty()).body(vec![
                getenv(),
                if_(local("e"), vec![ret(int(1))], vec![]),
                ret(int(0)),
            ])
        };
        let user =
            func("user", void()).body(vec![getenv(), call(None, "strlen", vec![local("e")])]);
        let got = run(vec![peer("a"), peer("b"), peer("c"), user]);
        let [f] = &got.findings[..] else {
            panic!("{:#?}", got.findings)
        };
        assert!(f
            .factors
            .iter()
            .any(|x| x.name.starts_with("3 of 3") && x.value == 1.0));
    }

    #[test]
    fn ids_do_not_depend_on_lines() {
        let body = || {
            vec![
                call(Some(local("p")), "outer", vec![]),
                ret(deref(local("p"))),
            ]
        };
        let a = with_user(body());
        let mut moved = vec![set(local("i"), int(1)); 5];
        moved.extend(body());
        let b = with_user(moved);
        assert_eq!(a.findings[0].id, b.findings[0].id);
        assert_ne!(a.assumptions[0].loc, b.assumptions[0].loc);
    }
}
