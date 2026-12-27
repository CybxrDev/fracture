//! Where a function goes, and what it returns, once a call has returned a
//! certain value.

use super::domain::{sample, Domain};
use super::values::{returned, Atom, CallId, Origin, Values};
use crate::ir::*;
use crate::program::flow;
use crate::program::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Where the results of watched calls lead inside their function.
#[derive(Default)]
pub struct Fates {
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
pub struct Fate {
    pub returns: Ranges,
    /// It may return something else as well.
    pub unknown: bool,
}

impl Fates {
    pub fn of(values: &Values, f: FnIdx, watched: BTreeSet<CallId>) -> Fates {
        let program = values.program;
        let values = values.watching(watched);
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
    pub fn ends_program(&self, program: &Program, f: FnIdx, call: CallId, v: i64) -> bool {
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
    pub fn fate(&self, call: CallId, v: i64) -> Fate {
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
    pub fn constant(&self) -> bool {
        let all = self.outs.iter().map(|(_, a, _)| &a.vals);
        let all = all.fold(Ranges::empty(), |x, y| x.union(y));
        matches!(all.as_slice(), [] | [(_, _)] if all == Ranges::single(sample(&all)) || all.is_empty())
    }

    /// Size of the code only reached when `call` returned `a` rather than
    /// `b`, and whether the function ends in it.
    pub fn only(&self, call: CallId, a: i64, b: i64) -> (usize, bool) {
        let only = self.blocks.iter().filter(|(known, ..)| {
            known
                .get(&call)
                .is_some_and(|k| k.contains(a) && !k.contains(b))
        });
        only.fold((0, false), |(n, end), (_, size, e)| (n + size, end | e))
    }
}
