//! Shared state: an object is used without the lock its other users hold.
//!
//! * Assumptions: code that uses a shared object relies on nobody changing it
//!   meanwhile.
//! * Guarantees: the lock each function holds, itself or through all its
//!   callers, whenever it uses the object.
//! * Mismatch: most accesses to a field hold one lock, and one does not. No
//!   source says which lock protects what: it is inferred from the accesses.
//!
//! [`locks`] is the state of a lock and how locks are named, [`track`]
//! follows a function, [`basics`] has the facts that need no paths, and
//! [`infer`] finds the lock of each field.

mod basics;
mod infer;
mod locks;
mod track;

use super::{FamilyAnalysis, Store};
use crate::contract::*;
use crate::program::expr::short;
use crate::program::models::ContextKind;
use crate::program::*;
use basics::leads_to;
use infer::*;
use locks::Names;
use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use track::*;

pub struct SharedState;

impl FamilyAnalysis for SharedState {
    fn family(&self) -> Family {
        Family::SharedState
    }

    fn run(&self, program: &Program, store: &mut Store) {
        let calls = program.calls();
        let uses_locks = program
            .models
            .iter()
            .any(|(n, m)| !m.locks.is_empty() && !calls.callers(&FnRef::Lib(n.into())).is_empty());
        if !uses_locks {
            return;
        }
        let names = Names::new(program);
        let summaries = summarize(program, |f, done| {
            Tracker::new(program, done, &names, f).summarize()
        });

        // A rule needs accesses under a lock: in functions that take one and
        // in what they call. Elsewhere only the same fields matter.
        let mut under: BTreeSet<FnIdx> = BTreeSet::new();
        let mut todo: Vec<FnIdx> = program
            .functions()
            .map(|(f, _)| f)
            .filter(|f| !summaries.get(*f).locks_nothing())
            .collect();
        while let Some(f) = todo.pop() {
            if under.insert(f) {
                let targets = calls.sites_in(f).iter().flat_map(|s| s.callees());
                todo.extend(targets.filter_map(|t| t.func.def()));
            }
        }
        let track = |f| Tracker::new(program, &summaries, &names, f);
        let mut facts: Vec<Facts> = program.functions().map(|_| Facts::default()).collect();
        let mut keys = HashSet::new();
        for f in &under {
            let found = track(*f).facts(None);
            keys.extend(found.accesses.iter().map(|a| a.key.clone()));
            facts[f.0 as usize] = found;
        }
        for (f, _) in program.functions() {
            if !under.contains(&f) {
                facts[f.0 as usize] = track(f).facts(Some(&keys));
            }
        }

        let threads = calls.registrations(ContextKind::Thread).next().is_some();
        let rules = Rules::new(program, &names, &facts, threads);
        let mut m = Matcher {
            program,
            rules: &rules,
            threads,
            store,
            found: BTreeMap::new(),
        };
        for rule in rules.all() {
            m.compare(&rule);
        }
        m.report();
    }
}

/// A finding waiting for others about the same omission.
struct Candidate {
    finding: Finding,
    extra: Vec<Evidence>,
    /// The call made without the lock, and the lock.
    call: Option<(Point, String)>,
}

struct Matcher<'a, 'b> {
    program: &'a Program,
    rules: &'a Rules<'a>,
    threads: bool,
    store: &'b mut Store,
    /// By function with the access, function to blame, and lock.
    found: BTreeMap<(FnIdx, FnIdx, String), Candidate>,
}

/// How bad an unprotected access is, by what it does.
struct Kind {
    does: &'static str,
    factor: (&'static str, f64),
    cwe: u32,
}

impl Matcher<'_, '_> {
    fn id(&self, f: FnIdx) -> &str {
        &self.program.func(f).id
    }

    fn evidence(&self, at: Point, note: impl Into<String>) -> Evidence {
        Evidence::new(self.program.loc(at), self.id(at.func), note)
    }

    fn compare(&mut self, rule: &Rule) {
        let subject = Subject::Shared {
            path: rule.key.show(),
        };
        let what = rule.key.show();
        let lock = rule.lock.to_string();
        let written_without = rule.misses.iter().any(|m| m.access.mode == Mode::Write);

        // Those who hold the lock, one access each, preferring changes.
        let mut holders: BTreeMap<FnIdx, &Access> = BTreeMap::new();
        for a in &rule.held {
            let slot = holders.entry(a.at.func).or_insert(a);
            if a.mode == Mode::Write && slot.mode != Mode::Write {
                *slot = a;
            }
        }
        let mut examples: Vec<&Access> = holders.values().copied().collect();
        examples.sort_by_key(|a| (a.mode != Mode::Write, a.at));
        let mut guarantees = vec![];
        for a in examples.iter().take(3) {
            let name = short(self.id(a.at.func)).to_string();
            let mut g = Guarantee::new(
                Family::SharedState,
                self.id(a.at.func),
                subject.clone(),
                Predicate::HeldLock { lock: lock.clone() },
                format!("`{name}` holds `{lock}` while it uses `{what}`"),
            );
            let does = if a.mode == Mode::Write {
                "changes"
            } else {
                "reads"
            };
            let note = format!("{does} `{}` holding `{lock}`", a.place);
            g.evidence.push(self.evidence(a.at, note));
            g.confidence = 0.95;
            guarantees.push(self.store.guarantee(g));
        }
        for (f, a) in &holders {
            let id = self.assume(*f, a, &subject, &lock);
            let status = match written_without {
                false => Status::Satisfied,
                true => Status::Unknown,
            };
            self.store.settle(&id, &guarantees, status);
        }

        let mut misses: BTreeMap<(FnIdx, FnIdx), Vec<&Miss>> = BTreeMap::new();
        for m in &rule.misses {
            let blamed = m.chain.first().map_or(m.access.at.func, |c| c.func);
            misses
                .entry((m.access.at.func, blamed))
                .or_default()
                .push(m);
        }
        for ((f, blamed), misses) in misses {
            let scored = misses.iter().map(|m| (*m, self.kind(rule, m)));
            let Some((worst, kind)) = scored.reduce(|a, b| {
                match b.1.factor.1 * nearness(b.0) > a.1.factor.1 * nearness(a.0) {
                    true => b,
                    false => a,
                }
            }) else {
                continue;
            };
            let assumption = self.assume(f, worst.access, &subject, &lock);
            let finding = self.finding(
                rule,
                worst,
                &kind,
                blamed,
                &assumption,
                &guarantees,
                examples[0],
            );
            let extra = self.evidence(
                worst.access.at,
                format!("{} `{}` as well", kind.does, worst.access.place),
            );
            // Forgetting one lock is one mistake, whatever it protects.
            let call = worst.chain.first().map(|c| (*c, lock.clone()));
            match self.found.get_mut(&(f, blamed, lock.clone())) {
                Some(old) if old.finding.confidence >= finding.confidence => old.extra.push(extra),
                Some(old) => {
                    let last = old.finding.path.last().cloned();
                    old.extra.extend(last);
                    old.finding = finding;
                    old.call = call;
                }
                None => {
                    self.found.insert(
                        (f, blamed, lock.clone()),
                        Candidate {
                            finding,
                            extra: vec![],
                            call,
                        },
                    );
                }
            }
        }
    }

    fn assume(&mut self, f: FnIdx, a: &Access, subject: &Subject, lock: &str) -> String {
        let name = short(self.id(f)).to_string();
        let loc = self.program.loc(a.at);
        let mut out = Assumption::new(
            Family::SharedState,
            self.id(f),
            subject.clone(),
            Predicate::HeldLock { lock: lock.into() },
            format!(
                "`{name}` assumes nobody changes `{}` while it uses it",
                a.key.show()
            ),
            loc,
        );
        let does = if a.mode == Mode::Write {
            "changes"
        } else {
            "reads"
        };
        out.evidence.push(Evidence::new(
            loc,
            self.id(f),
            format!("{does} `{}`", a.place),
        ));
        out.confidence = 0.9;
        self.store.assume(out)
    }

    /// What an unprotected access does, and how much that matters.
    fn kind(&self, rule: &Rule, m: &Miss) -> Kind {
        let a = m.access;
        if a.mode == Mode::Write {
            return Kind {
                does: "changes",
                factor: ("the object is changed", 1.0),
                cwe: 362,
            };
        }
        // Read first, then changed with the lock held.
        let later = |b: &Access| leads_to(self.program, a.at, b.at);
        if m.how == How::Never || m.how == How::Released {
            let mut here = rule.held.iter().filter(|b| b.at.func == a.at.func);
            if self.tests_twice(rule, a.at.func) {
                return Kind {
                    does: "reads",
                    factor: ("tested without the lock, then again with it", 0.4),
                    cwe: 367,
                };
            }
            if m.how == How::Never && here.any(|b| b.mode == Mode::Write && later(b)) {
                if self.rules.is_asserted(a) {
                    return Kind {
                        does: "reads",
                        factor: ("only read to assert something, then changed", 0.6),
                        cwe: 367,
                    };
                }
                return Kind {
                    does: "reads",
                    factor: (
                        "changed later under the lock, on the strength of this read",
                        1.0,
                    ),
                    cwe: 367,
                };
            }
        }
        let ty = self.rules.names.ty(&a.place);
        let factor = if ty.is_some_and(|t| t.volatile) {
            ("only read, and declared volatile", 0.5)
        } else if a.key.contents
            || a.mode != Mode::Tested && ty.is_some_and(|t| t.kind == crate::ir::TyKind::Ptr)
        {
            ("what a shared pointer leads to is used", 0.95)
        } else if a.mode == Mode::Tested {
            ("only read, to decide something", 0.8)
        } else if m.near() {
            ("only read, next to code holding the lock", 0.8)
        } else {
            ("only read, as statistics often are", 0.55)
        };
        Kind {
            does: "reads",
            factor,
            cwe: 362,
        }
    }

    /// `if (!x) { lock(); if (!x) ...`
    fn tests_twice(&self, rule: &Rule, f: FnIdx) -> bool {
        let tests = |a: &Access| a.at.func == f && a.mode == Mode::Tested;
        let mut first = rule.misses.iter().filter(|m| tests(m.access));
        first.any(|m| {
            let mut again = rule.held.iter().filter(|b| tests(b));
            m.how == How::Never && again.any(|b| leads_to(self.program, m.access.at, b.at))
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn finding(
        &self,
        rule: &Rule,
        m: &Miss,
        kind: &Kind,
        blamed: FnIdx,
        assumption: &str,
        guarantees: &[String],
        example: &Access,
    ) -> Finding {
        let (what, lock) = (rule.key.show(), rule.lock.to_string());
        let f = m.access.at.func;
        let (name, culprit) = (short(self.id(f)), short(self.id(blamed)));
        let Kind { does, .. } = kind;
        let (held, total) = (rule.count, rule.count + rule.missed);
        let rest = format!("{held} of {total} uses of `{what}` hold `{lock}`");
        let how = match m.how {
            How::Never => format!("`{name}` {does} it without taking the lock"),
            How::Released => format!("`{name}` {does} it when it does not have the lock"),
            How::SomePaths => format!("`{name}` {does} it after a path that gave the lock up"),
            How::Shared => format!("`{name}` {does} it holding the lock only for reading"),
            How::OtherObject => format!("`{name}` {does} it holding the lock of another object"),
            How::Caller => {
                format!("`{name}` {does} it and leaves locking to its callers, but `{culprit}` does not")
            }
        };
        let title = match m.how {
            How::Caller => format!(
                "`{culprit}` calls `{name}`, which {does} `{what}`, without holding `{lock}`"
            ),
            _ => format!("`{name}` {does} `{what}` without holding `{lock}`"),
        };
        let mut out = Finding::new(
            Family::SharedState,
            assumption,
            guarantees.to_vec(),
            self.id(blamed),
            title,
            format!(
                "{rest}, so the lock is what keeps threads apart. {how}. Another thread can \
                 change or free the data at the same moment."
            ),
        );
        out.cwe = Some(kind.cwe);
        let does_example = if example.mode == Mode::Write {
            "changes"
        } else {
            "reads"
        };
        out.path.push(self.evidence(
            example.at,
            format!("{does_example} `{}` holding `{lock}`", example.place),
        ));
        for c in &m.chain {
            out.path
                .push(self.evidence(*c, format!("calls towards `{name}` without `{lock}`")));
        }
        if let Some(left) = m.left {
            out.path
                .push(self.evidence(left, format!("no longer holds `{lock}`")));
        }
        let how = if m.how == How::Shared {
            "only for reading"
        } else {
            "not held"
        };
        out.path.push(self.evidence(
            m.access.at,
            format!("{does} `{}` with `{lock}` {how}", m.access.place),
        ));
        if let (How::Never, Some(taken)) = (m.how, m.taken_later) {
            out.path
                .push(self.evidence(taken, format!("takes `{lock}` only here")));
        }

        let ratio = held as f64 / total as f64;
        out.factor(rest, 0.5 + 0.5 * ratio);
        if held < 6 {
            out.factor(
                "few uses to infer the rule from",
                0.85 + 0.03 * (held as f64 - 3.0).max(0.0),
            );
        }
        out.factor(kind.factor.0, kind.factor.1);
        out.factor(m.describe(), nearness(m));
        match self.threads {
            true => out.factor("the program starts threads", 1.0),
            false => out.factor(
                "locks are used, but no thread is started in this code",
                0.88,
            ),
        }
        if m.certainty < 1.0 {
            out.factor("certainty of the call targets", m.certainty);
        }
        out
    }

    fn report(self) {
        let mut all: Vec<Candidate> = vec![];
        let mut by_call: BTreeMap<(Point, String), usize> = BTreeMap::new();
        for mut c in self.found.into_values() {
            // One call that forgets a lock is one mistake, whoever needs it.
            let known = c.call.clone().and_then(|k| match by_call.entry(k) {
                Entry::Occupied(e) => Some(*e.get()),
                Entry::Vacant(e) => {
                    e.insert(all.len());
                    None
                }
            });
            let Some(old) = known.map(|i| &mut all[i]) else {
                all.push(c);
                continue;
            };
            if c.finding.confidence > old.finding.confidence {
                std::mem::swap(&mut c, old);
            }
            old.extra.extend(c.finding.path.last().cloned());
            old.extra.append(&mut c.extra);
        }
        for c in &mut all {
            c.extra.sort_by(|a, b| a.loc.cmp(&b.loc));
            c.extra.truncate(6);
            c.finding.path.append(&mut c.extra);
        }
        for c in all {
            self.store.report(c.finding);
        }
    }
}

fn nearness(m: &Miss) -> f64 {
    match m.how {
        How::Released | How::Shared => 1.0,
        How::Caller | How::SomePaths => 0.95,
        How::OtherObject => 0.85,
        How::Never if m.near() => 1.0,
        How::Never => 0.85,
    }
}
