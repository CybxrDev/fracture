//! What a reader sees of a scan: findings ranked, narrowed and grouped by
//! cause. Nothing here changes what the scan concluded.

mod focus;
mod group;
pub(crate) mod source;
mod text;

pub use focus::unknown_focus;
pub use text::{render, Format};

use crate::contract::*;
use crate::program::temps;
use crate::scan::{FailedFile, ScanResult, UnitReport, NOT_C};
use serde::Serialize;
use std::cmp::Reverse;
use std::collections::HashMap;

/// `1 finding`, `2 findings`.
pub(crate) fn count(n: usize, what: &str) -> String {
    let s = if n == 1 { "" } else { "s" };
    format!("{n} {what}{s}")
}

/// Which findings to show. The default shows all of them.
#[derive(Debug, Default)]
pub struct Filter {
    /// Functions, files or directories; a finding may involve any of them.
    pub focus: Vec<String>,
    pub families: Vec<Family>,
    pub min_confidence: f64,
    /// Most groups to show.
    pub limit: Option<usize>,
}

/// Findings with one cause, best first.
pub struct Group<'a> {
    pub members: Vec<&'a Finding>,
}

pub struct Report<'a> {
    pub result: &'a ScanResult,
    pub groups: Vec<Group<'a>>,
    pub hidden: Hidden,
    /// Of the selected findings, before any limit.
    pub strongest: Option<Classification>,
    assumptions: HashMap<&'a str, &'a Assumption>,
    guarantees: HashMap<&'a str, &'a Guarantee>,
}

/// Findings that exist but are not shown.
#[derive(Debug, Default, Clone, Copy, PartialEq, Serialize)]
pub struct Hidden {
    pub by_filter: usize,
    pub by_limit: usize,
    /// Groups the limit left out.
    pub groups_by_limit: usize,
}

impl<'a> Report<'a> {
    pub fn new(result: &'a ScanResult, filter: &Filter) -> Report<'a> {
        let mut report = Report::empty(result);
        let ranked = ranked(result);
        let total = ranked.len();
        let focus = focus::Focus::new(&filter.focus, &result.root);
        let kept: Vec<_> = ranked
            .into_iter()
            .filter(|f| filter.families.is_empty() || filter.families.contains(&f.family))
            .filter(|f| f.confidence >= filter.min_confidence)
            .filter(|f| focus.matches(&report, f))
            .collect();
        report.hidden.by_filter = total - kept.len();
        report.strongest = kept.iter().map(|f| f.classification).max();
        report.groups = group::by_cause(&report, kept);
        if let Some(limit) = filter.limit.filter(|n| *n < report.groups.len()) {
            let rest = report.groups.split_off(limit);
            report.hidden.groups_by_limit = rest.len();
            report.hidden.by_limit = rest.iter().map(|g| g.members.len()).sum();
        }
        report
    }

    /// The group of one finding, with that finding first.
    pub fn of_finding(result: &'a ScanResult, id: &str) -> Option<Report<'a>> {
        let mut report = Report::empty(result);
        let groups = group::by_cause(&report, ranked(result));
        let mut group = groups
            .into_iter()
            .find(|g| g.members.iter().any(|f| f.id == id))?;
        group.members.sort_by_key(|f| f.id != id);
        report.hidden.by_filter = result.findings.len() - group.members.len();
        report.strongest = group.members.iter().map(|f| f.classification).max();
        report.groups = vec![group];
        Some(report)
    }

    fn empty(result: &'a ScanResult) -> Report<'a> {
        Report {
            result,
            groups: vec![],
            hidden: Hidden::default(),
            strongest: None,
            assumptions: result.assumptions.iter().map(|a| (&*a.id, a)).collect(),
            guarantees: result.guarantees.iter().map(|g| (&*g.id, g)).collect(),
        }
    }

    fn assumption(&self, f: &Finding) -> Option<&'a Assumption> {
        self.assumptions.get(&*f.assumption).copied()
    }

    fn guarantees<'s>(&'s self, f: &'s Finding) -> impl Iterator<Item = &'a Guarantee> + 's {
        let known = |g: &String| self.guarantees.get(&**g).copied();
        f.guarantees.iter().filter_map(known)
    }

    /// Who does not guarantee what the finding is about: the function that
    /// breaks the rule, or what it gets that from if it also relies on it.
    fn not_guaranteed_by(&self, f: &Finding) -> String {
        let holder = self.assumption(f).map(|a| &a.holder);
        if holder != Some(&f.violator) {
            return format!("`{}`", f.violator);
        }
        // Others can be named as examples of who keeps the rule.
        let breaks =
            |p: &Predicate| !matches!(p, Predicate::Usual { .. } | Predicate::HeldLock { .. });
        let others = self.guarantees(f).filter(|g| breaks(&g.predicate));
        let mut names: Vec<_> = others.map(|g| &g.provider).collect();
        names.retain(|n| **n != f.violator);
        names.sort();
        names.dedup();
        match names.is_empty() {
            true => format!("`{}` itself", f.violator),
            false => {
                let names: Vec<_> = names.iter().map(|n| format!("`{n}`")).collect();
                names.join(", ")
            }
        }
    }

    fn findings(&self) -> impl Iterator<Item = &'a Finding> + '_ {
        self.groups.iter().flat_map(|g| g.members.iter().copied())
    }

    /// The scan result with the shown findings only, plus their groups.
    /// Field meanings: `docs/json.md`.
    pub fn json(&self) -> impl Serialize + '_ {
        let mut findings: Vec<_> = self.findings().collect();
        findings.sort_by_key(|f| rank(f));
        Json {
            version: self.result.version,
            root: &self.result.root,
            families: &self.result.families,
            units: &self.result.units,
            failed: &self.result.failed,
            skipped: skipped(self.result),
            functions: self.result.functions,
            assumptions: &self.result.assumptions,
            guarantees: &self.result.guarantees,
            findings,
            groups: self
                .groups
                .iter()
                .map(|g| JsonGroup {
                    about: self.about(g),
                    members: g.members.iter().map(|f| &*f.id).collect(),
                })
                .collect(),
            hidden: self.hidden,
        }
    }

    /// What the findings of a group have in common, in words.
    fn about(&self, group: &Group) -> String {
        let Some(a) = self.assumption(group.members[0]) else {
            return String::new();
        };
        match &a.subject {
            Subject::Return { func } => format!("what `{func}` returns"),
            Subject::Param { func, name, .. } => format!("parameter `{name}` of `{func}`"),
            Subject::Object { func, path } if temps::split(path).len() > 1 => {
                format!("a value computed in `{func}`")
            }
            Subject::Object { func, path } => format!("`{path}` in `{func}`"),
            Subject::Shared { path } => match &a.predicate {
                Predicate::HeldLock { lock } => format!("`{path}` without `{lock}`"),
                _ => format!("`{path}`"),
            },
            Subject::Context { func } => format!("the context `{func}` runs in"),
        }
    }
}

/// How many C++ files were found.
fn skipped(result: &ScanResult) -> usize {
    result.failed.iter().filter(|f| f.reason == NOT_C).count()
}

#[derive(Serialize)]
struct Json<'a> {
    version: u32,
    root: &'a str,
    families: &'a [Family],
    units: &'a [UnitReport],
    failed: &'a [FailedFile],
    skipped: usize,
    functions: usize,
    assumptions: &'a [Assumption],
    guarantees: &'a [Guarantee],
    findings: Vec<&'a Finding>,
    groups: Vec<JsonGroup<'a>>,
    hidden: Hidden,
}

#[derive(Serialize)]
struct JsonGroup<'a> {
    about: String,
    members: Vec<&'a str>,
}

/// Verified findings first, then by confidence. Ids break ties, so that the
/// order is the same in every run.
fn ranked(result: &ScanResult) -> Vec<&Finding> {
    let mut all: Vec<_> = result.findings.iter().collect();
    all.sort_by_key(|f| rank(f));
    all
}

fn rank(f: &Finding) -> (bool, Reverse<u64>, &str) {
    let unverified = f.classification != Classification::VerifiedVulnerability;
    // The bits of floats that are not negative sort like the floats.
    (unverified, Reverse(f.confidence.max(0.0).to_bits()), &f.id)
}
