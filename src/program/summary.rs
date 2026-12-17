//! Bottom-up summaries: one value per function, reused at its call sites.

use super::{FnIdx, FnRef, Program};

/// Rounds over a recursive component before accepting what there is.
const MAX_ROUNDS: usize = 8;

/// One summary per defined function.
#[derive(Debug, Clone)]
pub struct Summaries<S>(Vec<S>);

impl<S> Summaries<S> {
    pub fn get(&self, f: FnIdx) -> &S {
        &self.0[f.0 as usize]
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
/// Typical use: run a [`Flow`](super::Flow) in `compute` with an analysis
/// that consults the summaries at call sites, and derive the result from the
/// states at returns.
pub fn summarize<S: Default + Clone + PartialEq>(
    program: &Program,
    mut compute: impl FnMut(FnIdx, &Summaries<S>) -> S,
) -> Summaries<S> {
    let mut all = Summaries(vec![S::default(); program.len()]);
    for scc in program.calls().bottom_up() {
        for _ in 0..MAX_ROUNDS {
            let mut changed = false;
            for &f in scc {
                let new = compute(f, &all);
                if new != all.0[f.0 as usize] {
                    all.0[f.0 as usize] = new;
                    changed = true;
                }
            }
            let recursive = scc.len() > 1
                || program
                    .calls()
                    .sites_in(scc[0])
                    .iter()
                    .any(|s| s.targets.iter().any(|t| t.func == FnRef::Def(scc[0])));
            if !changed || !recursive {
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
}
