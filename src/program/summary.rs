//! Bottom-up summaries: one value per function, reused at its call sites.

use super::{FnIdx, FnRef, Program};
use std::cell::Cell;

/// Rounds over a recursive component before accepting what there is.
const MAX_ROUNDS: usize = 8;

/// One summary per defined function.
#[derive(Debug, Clone)]
pub struct Summaries<S> {
    all: Vec<S>,
    /// Per function: the last step of [`summarize`] that read its summary.
    read: Vec<Cell<u32>>,
    step: u32,
}

impl<S> Summaries<S> {
    pub fn get(&self, f: FnIdx) -> &S {
        self.read[f.0 as usize].set(self.step);
        &self.all[f.0 as usize]
    }

    /// Like [`get`](Self::get), for a function that asks for its own last
    /// summary only to compare it: this does not make it depend on it.
    pub fn last(&self, f: FnIdx) -> &S {
        &self.all[f.0 as usize]
    }

    /// The summary of a call target; `None` for library functions, which are
    /// described by [`Program::model`].
    pub fn of(&self, f: &FnRef) -> Option<&S> {
        f.def().map(|f| self.get(f))
    }
}

/// Computes a summary for every function, callees first. `compute` sees the
/// summaries of everything the function calls; inside recursion these start
/// as `S::default()` ("nothing known yet") and are recomputed until stable.
///
/// A function is only recomputed if a summary it read has changed since, so
/// what `compute` returns must depend on nothing else that changes. Functions
/// are always taken in the same order, so the result is the same on every run
/// even where [`MAX_ROUNDS`] ends the work.
///
/// Typical use: run a [`Flow`](super::Flow) in `compute` with an analysis
/// that consults the summaries at call sites, and derive the result from the
/// states at returns.
pub fn summarize<S: Default + Clone + PartialEq>(
    program: &Program,
    mut compute: impl FnMut(FnIdx, &Summaries<S>) -> S,
) -> Summaries<S> {
    let mut all = Summaries {
        all: vec![S::default(); program.len()],
        read: vec![Cell::new(0); program.len()],
        step: 0,
    };
    for scc in program.calls().bottom_up() {
        // Per member: the members it read when last computed.
        let mut reads: Vec<Vec<usize>> = vec![vec![]; scc.len()];
        let mut stale = vec![true; scc.len()];
        for _ in 0..MAX_ROUNDS {
            for (i, &f) in scc.iter().enumerate() {
                if !std::mem::take(&mut stale[i]) {
                    continue;
                }
                all.step += 1;
                let new = compute(f, &all);
                let read = |g: &FnIdx| all.read[g.0 as usize].get() == all.step;
                reads[i] = (0..scc.len()).filter(|j| read(&scc[*j])).collect();
                if new != all.all[f.0 as usize] {
                    all.all[f.0 as usize] = new;
                    for (j, r) in reads.iter().enumerate() {
                        stale[j] |= r.contains(&i);
                    }
                }
            }
            if !stale.contains(&true) {
                break;
            }
        }
    }
    all
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::Models;
    use crate::testkit::*;
    use std::collections::BTreeSet;

    #[test]
    fn library_calls_are_collected_through_recursion() {
        let u = unit("/p/a.c")
            .with(func("even", void()).body(vec![call(None, "odd", vec![])]))
            .with(func("odd", void()).body(vec![
                call(None, "even", vec![]),
                call(None, "write", vec![]),
            ]));
        let p = Program::new([u], Models::default());
        let s = summarize::<BTreeSet<String>>(&p, |f, all| {
            let targets = p.calls().sites_in(f).iter().flat_map(|s| &s.targets);
            targets
                .flat_map(|t| match all.of(&t.func) {
                    Some(callee) => callee.clone(),
                    None => BTreeSet::from([p.name(&t.func).to_string()]),
                })
                .collect()
        });
        for (f, _) in p.functions() {
            assert_eq!(*s.get(f), BTreeSet::from(["write".to_string()]));
        }
    }

    /// a and b call each other, and so do b and c.
    fn ring() -> Program {
        let u = unit("/p/a.c")
            .with(func("a", void()).body(vec![call(None, "b", vec![])]))
            .with(func("b", void()).body(vec![call(None, "a", vec![]), call(None, "c", vec![])]))
            .with(func("c", void()).body(vec![call(None, "b", vec![])]));
        Program::new([u], Models::default())
    }

    #[test]
    fn only_functions_whose_callees_changed_are_recomputed() {
        let p = ring();
        let mut computed = vec![];
        let s = summarize::<u32>(&p, |f, all| {
            let name = p.func(f).id.clone();
            let callees = p.calls().sites_in(f).iter().flat_map(|s| &s.targets);
            let highest = callees.filter_map(|t| all.of(&t.func)).max();
            let own = if name == "a" { 7 } else { 0 };
            computed.push(name);
            own.max(*highest.unwrap())
        });
        assert!(p.functions().all(|(f, _)| *s.get(f) == 7));
        // Everyone in every round, the last one to see no change, would be 9.
        assert!(computed.len() < 9, "{computed:?}");
    }

    #[test]
    fn comparing_with_the_last_summary_is_not_a_dependency() {
        let u = unit("/p/a.c").with(func("a", void()).body(vec![call(None, "a", vec![])]));
        let p = Program::new([u], Models::default());
        let mut computed = 0;
        summarize::<u32>(&p, |f, all| {
            computed += 1;
            all.last(f) + 1
        });
        assert_eq!(computed, 1);
    }

    #[test]
    fn work_ends_at_the_round_limit_with_the_same_result_each_time() {
        let p = ring();
        let run = || {
            let mut computed = 0;
            let s = summarize::<u32>(&p, |f, all| {
                computed += 1;
                let callees = p.calls().sites_in(f).iter().flat_map(|s| &s.targets);
                callees.filter_map(|t| all.of(&t.func)).sum::<u32>() + 1
            });
            let all: Vec<u32> = p.functions().map(|(f, _)| *s.get(f)).collect();
            (all, computed)
        };
        let first = run();
        assert_eq!(first.1, 3 * MAX_ROUNDS);
        assert_eq!(first, run());
    }
}
