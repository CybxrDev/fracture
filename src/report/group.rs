//! Findings with one cause.

use super::{Group, Report};
use crate::contract::*;
use std::collections::HashMap;
use std::mem::discriminant;

/// Lines between two uses that are still read as one place.
const NEAR: u32 = 5;

/// Groups findings that rest on the same kind of assumption about the same
/// subject. Findings about different objects of one function are joined too,
/// if the same providers let them down on neighbouring lines. Takes findings
/// best first and keeps that order, between groups and inside them.
pub fn by_cause<'a>(report: &Report<'a>, findings: Vec<&'a Finding>) -> Vec<Group<'a>> {
    let mut parent: Vec<usize> = (0..findings.len()).collect();
    let mut by_subject = HashMap::new();
    let mut by_place: HashMap<_, Vec<(u32, usize)>> = HashMap::new();
    for (i, f) in findings.iter().enumerate() {
        let Some(a) = report.assumption(f) else {
            continue;
        };
        let lock = match &a.predicate {
            Predicate::HeldLock { lock } => Some(lock),
            _ => None,
        };
        let kind = (f.family, discriminant(&a.predicate));
        let first = *by_subject.entry((kind, &a.subject, lock)).or_insert(i);
        join(&mut parent, first, i);
        if let Subject::Object { .. } = a.subject {
            let mut providers: Vec<_> = report.guarantees(f).map(|g| &g.provider).collect();
            providers.sort();
            providers.dedup();
            by_place
                .entry((kind, &a.holder, &a.loc.file, providers))
                .or_default()
                .push((a.loc.line, i));
        }
    }
    for mut uses in by_place.into_values() {
        uses.sort();
        for pair in uses.windows(2) {
            if pair[1].0 - pair[0].0 <= NEAR {
                join(&mut parent, pair[0].1, pair[1].1);
            }
        }
    }

    let mut groups: Vec<Group> = vec![];
    let mut index = HashMap::new();
    for (i, f) in findings.into_iter().enumerate() {
        let at = *index.entry(top(&parent, i)).or_insert(groups.len());
        if at == groups.len() {
            groups.push(Group { members: vec![] });
        }
        groups[at].members.push(f);
    }
    groups
}

fn top(parent: &[usize], mut i: usize) -> usize {
    while parent[i] != i {
        i = parent[i];
    }
    i
}

/// The lower index becomes the top, so the result does not depend on order.
fn join(parent: &mut [usize], a: usize, b: usize) {
    let (a, b) = (top(parent, a), top(parent, b));
    parent[a.max(b)] = a.min(b);
}
