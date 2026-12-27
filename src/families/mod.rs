//! Contract families: discovery of assumptions and guarantees, and their
//! comparison. How to add one: `docs/families.md`.

mod lifetime;
mod nullness;
mod object_state;
mod return_domain;
mod shared_state;
mod signal_context;
mod trust_boundary;

use crate::contract::*;
use crate::program::{temps, Program};
use std::collections::HashMap;

/// One kind of contract.
pub trait FamilyAnalysis {
    fn family(&self) -> Family;

    /// Records every assumption and guarantee found, satisfied or not, and a
    /// finding for each mismatch.
    fn run(&self, program: &Program, store: &mut Store);
}

/// Many functions that all break one rule about a function of the project
/// share one cause: more likely the rule is misunderstood here than by all of
/// them. `holders` break it. Of `total` other uses `good` keep to it: if that
/// is half of them, the rule stands. Returns a factor for each finding.
fn one_cause(holders: usize, good: u32, total: u32) -> Option<(String, f64)> {
    const FEW: usize = 3;
    (holders > FEW && 2 * good < total).then(|| {
        let name = format!("{holders} functions do the same, and few others do not");
        (name, f64::max(0.6, (FEW as f64 / holders as f64).sqrt()))
    })
}

/// Names the factor for what other callers of the same function do.
fn of_others(good: u32, total: u32, what: &str) -> String {
    match total {
        0 => "no other caller to compare with".into(),
        _ => format!("{good} of {total} other callers {what}"),
    }
}

/// Rewrites texts so that they say what the source has where the frontend
/// made a temporary. Ids and subjects, which only have to be the same in the
/// next scan, stay.
pub fn spell_out_temps(
    program: &Program,
    assumptions: &mut [Assumption],
    guarantees: &mut [Guarantee],
    findings: &mut [Finding],
) {
    fn mentions(text: &str, temp: &str) -> bool {
        temps::split(text).contains(&(true, temp))
    }
    let plain = |func: &str, text: &mut String| {
        if let Some(f) = program.find(func).filter(|_| text.contains('%')) {
            *text = program.without_temps(f, text);
        }
    };
    let index: HashMap<String, usize> = (assumptions.iter().map(|a| a.id.clone()))
        .zip(0..)
        .collect();
    for f in findings {
        let holder = index.get(&f.assumption).map(|i| &assumptions[*i]);
        for text in [&mut f.title, &mut f.why] {
            // A temporary is the one of the function that something else said
            // about the finding names it for.
            let owner = |temp: &str| {
                let step = f.path.iter().find(|e| mentions(&e.note, temp));
                let holder = holder.filter(|a| step.is_none() || mentions(&a.statement, temp));
                holder.map(|a| &a.holder).or(step.map(|e| &e.func))
            };
            let parts = temps::split(text).into_iter().map(|(temp, part)| {
                let owner = owner(part).filter(|_| temp);
                match owner.and_then(|f| program.find(f)) {
                    Some(f) => program.temp_source(f, part),
                    None => part.into(),
                }
            });
            *text = parts.collect();
        }
        for e in &mut f.path {
            plain(&e.func, &mut e.note);
        }
    }
    let evidence = (assumptions.iter_mut().flat_map(|a| &mut a.evidence))
        .chain(guarantees.iter_mut().flat_map(|g| &mut g.evidence));
    evidence.for_each(|e| plain(&e.func, &mut e.note));
    for a in assumptions {
        plain(&a.holder, &mut a.statement);
    }
    for g in guarantees {
        plain(&g.provider, &mut g.statement);
    }
}

/// Every implemented family, in the order they run.
pub fn all() -> Vec<Box<dyn FamilyAnalysis>> {
    vec![
        Box::new(nullness::Nullness),
        Box::new(signal_context::SignalContext),
        Box::new(lifetime::Lifetime),
        Box::new(return_domain::ReturnDomain),
        Box::new(trust_boundary::TrustBoundary),
        Box::new(shared_state::SharedState),
        Box::new(object_state::ObjectState),
    ]
}

/// Collects what families discover, and assigns ids.
///
/// Ids hash the family, functions and subject, never line numbers. Records
/// that would get the same id are numbered in the order they are added, so
/// add them in program order.
#[derive(Debug, Default)]
pub struct Store {
    assumptions: Vec<Assumption>,
    guarantees: Vec<Guarantee>,
    findings: Vec<Finding>,
    index: HashMap<String, usize>,
}

/// For findings that need an allocation or a system call to fail: just enough
/// to rank them below equal ones that input alone can cause.
pub const NEEDS_FAILURE: f64 = 0.92;

impl Store {
    /// Adds an assumption and returns its id.
    pub fn assume(&mut self, mut a: Assumption) -> String {
        let what = [
            a.family.name(),
            &a.holder,
            &key(&a.subject),
            predicate_kind(&a.predicate),
        ];
        a.id = self.fresh_id('A', &what);
        self.index.insert(a.id.clone(), self.assumptions.len());
        self.assumptions.push(a);
        self.assumptions.last().expect("just added").id.clone()
    }

    /// Adds a guarantee and returns its id. The same provider guaranteeing
    /// the same thing about the same subject is one guarantee: the first is
    /// kept, so this can be called at every use.
    pub fn guarantee(&mut self, mut g: Guarantee) -> String {
        let what = [
            g.family.name(),
            &g.provider,
            &key(&g.subject),
            &key(&g.predicate),
        ];
        g.id = format!("G{:016x}", hash(&what));
        if !self.index.contains_key(&g.id) {
            self.index.insert(g.id.clone(), self.guarantees.len());
            self.guarantees.push(g.clone());
        }
        g.id
    }

    /// Links guarantees to an assumption and sets its status. `Mismatched`
    /// is never downgraded.
    pub fn settle(&mut self, assumption: &str, guarantees: &[String], status: Status) {
        let a = &mut self.assumptions[self.index[assumption]];
        for g in guarantees {
            if !a.guarantees.contains(g) {
                a.guarantees.push(g.clone());
            }
        }
        if a.status != Status::Mismatched {
            a.status = status;
        }
    }

    /// Adds a finding, marks its assumption mismatched, and returns its id.
    pub fn report(&mut self, mut f: Finding) -> String {
        self.settle(&f.assumption, &f.guarantees, Status::Mismatched);
        let a = &self.assumptions[self.index[&f.assumption]];
        let (holder, subject) = (a.holder.clone(), key(&a.subject));
        let what = [f.family.name(), &holder, &f.violator, &subject];
        f.id = self.fresh_id('F', &what);
        self.index.insert(f.id.clone(), self.findings.len());
        self.findings.push(f);
        self.findings.last().expect("just added").id.clone()
    }

    pub fn assumption(&self, id: &str) -> Option<&Assumption> {
        self.assumptions
            .get(*self.index.get(id)?)
            .filter(|a| a.id == id)
    }

    /// Adds everything from a store that another family filled. Ids hash the
    /// family, so they do not clash.
    pub fn append(&mut self, other: Store) {
        let (a, g, f) = (
            self.assumptions.len(),
            self.guarantees.len(),
            self.findings.len(),
        );
        self.index.extend(
            other
                .assumptions
                .iter()
                .zip(a..)
                .map(|(x, i)| (x.id.clone(), i)),
        );
        self.index.extend(
            other
                .guarantees
                .iter()
                .zip(g..)
                .map(|(x, i)| (x.id.clone(), i)),
        );
        self.index.extend(
            other
                .findings
                .iter()
                .zip(f..)
                .map(|(x, i)| (x.id.clone(), i)),
        );
        self.assumptions.extend(other.assumptions);
        self.guarantees.extend(other.guarantees);
        self.findings.extend(other.findings);
    }

    /// Everything collected; findings by descending confidence.
    pub fn finish(mut self) -> (Vec<Assumption>, Vec<Guarantee>, Vec<Finding>) {
        self.findings.sort_by(|a, b| {
            b.confidence
                .total_cmp(&a.confidence)
                .then_with(|| a.id.cmp(&b.id))
        });
        // A macro that evaluates its argument often repeats one mistake, and so
        // do the versions of a function.
        let (assumptions, index) = (&self.assumptions, &self.index);
        let mut seen = std::collections::HashSet::new();
        self.findings.retain(|f| {
            let a = &assumptions[index[&f.assumption]];
            let path: Vec<_> = f.path.iter().map(|e| (&e.func, &e.loc)).collect();
            seen.insert(without_versions(&format!(
                "{} {:?} {:?} {path:?}",
                f.title, a.subject, a.predicate
            )))
        });
        (self.assumptions, self.guarantees, self.findings)
    }

    fn fresh_id(&self, prefix: char, what: &[&str]) -> String {
        (1..)
            .map(|n: u32| {
                let n = n.to_string();
                let mut parts = what.to_vec();
                if n != "1" {
                    parts.push(&n);
                }
                format!("{prefix}{:016x}", hash(&parts))
            })
            .find(|id| !self.index.contains_key(id))
            .expect("ids do not run out")
    }
}

/// `file#2::name` is `file::name` again.
fn without_versions(text: &str) -> String {
    let mut parts = text.split("::").peekable();
    let mut out = String::new();
    while let Some(part) = parts.next() {
        let version = part.rsplit_once('#').filter(|(_, n)| {
            !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()) && parts.peek().is_some()
        });
        out += version.map_or(part, |(file, _)| file);
        if parts.peek().is_some() {
            out += "::";
        }
    }
    out
}

fn key(v: &impl serde::Serialize) -> String {
    serde_json::to_string(v).expect("contract types serialise")
}

/// The variant name only: details such as counts may change with edits.
fn predicate_kind(p: &Predicate) -> &'static str {
    match p {
        Predicate::NonNull => "non_null",
        Predicate::MayBeNull => "may_be_null",
        Predicate::Values { .. } => "values",
        Predicate::AsyncSignalSafe => "async_signal_safe",
        Predicate::NotAsyncSignalSafe { .. } => "not_async_signal_safe",
        Predicate::Live => "live",
        Predicate::Freed { .. } => "freed",
        Predicate::Bounded { .. } => "bounded",
        Predicate::Untrusted { .. } => "untrusted",
        Predicate::HeldLock { .. } => "held_lock",
        Predicate::NoLock => "no_lock",
        Predicate::InState { .. } => "in_state",
        Predicate::Usual { .. } => "usual",
    }
}

/// FNV-1a, because ids must not change between versions of the standard
/// library.
pub(crate) fn hash(parts: &[&str]) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for part in parts {
        for b in part.bytes().chain([0]) {
            h = (h ^ u64::from(b)).wrapping_mul(0x100000001b3);
        }
    }
    h
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn versions_of_a_function_read_the_same() {
        let text = "a.c#2::f x#2 b.h::g#3 c#1::h";
        assert_eq!(without_versions(text), "a.c::f x#2 b.h::g#3 c::h");
    }
}
