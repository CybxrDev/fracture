//! Object state: an object is used in a state in which it should not be.
//!
//! * Assumptions: code that uses an object relies on somebody having brought
//!   it into the right state.
//! * Guarantees: what each function does to a handle, and what most other
//!   code establishes before it does the same thing.
//! * Mismatch, by how the rule is known, strongest first:
//!   1. a model says that a handle must be open ([`handles`]);
//!   2. most uses of the object establish something first, and one does not
//!      ([`beliefs`]);
//!   3. a field works as a state machine, and code moves it on, or does what
//!      others do only in some states, without a look at it ([`machines`]);
//!   4. a new object is stored or handed back, one field was not set on the
//!      way, and other code reads that field ([`unset`]);
//!   5. bytes are used as a string, and what stored them put no zero behind
//!      them ([`unended`]).
//!
//! [`facts`] collects what 2 to 4 are read from.

mod beliefs;
mod facts;
mod handles;
mod machines;
mod unended;
mod unset;

use super::{FamilyAnalysis, Store};
use crate::contract::*;
use crate::program::expr::short;
use crate::program::*;
use beliefs::*;
use facts::{Collector, Facts, FieldId, Key, Names, Topic};
use handles::{Closed, Fault, Need, Tracker};
use machines::{Ignored, Offence};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

pub struct ObjectState;

impl FamilyAnalysis for ObjectState {
    fn family(&self) -> Family {
        Family::ObjectState
    }

    fn run(&self, program: &Program, store: &mut Store) {
        let names = Names::default();
        let collector = Collector {
            program,
            names: &names,
            tests: false,
        };
        let traits = summarize(program, |f, done| collector.summarize(f, done));

        let done = summarize(program, |f, done| {
            tracker(program, &names, &traits, done).summarize(f)
        });
        let t = tracker(program, &names, &traits, &done);
        let mut m = HandleMatcher {
            t: &t,
            store,
            closed: BTreeMap::new(),
            raw: BTreeMap::new(),
        };
        for (f, _) in program.functions() {
            if done.get(f).faulty {
                let flow = Flow::run(program, f, &t);
                flow.replay(program, f, &t, |at, _, st| m.visit(at, st));
            }
        }
        m.report();

        let facts: Vec<Facts> = program
            .functions()
            .map(|(f, _)| collector.collect(f, &traits))
            .collect();
        let judge = Judge::new(program, &names, &traits, &facts);
        let all = uses(&judge);
        let ignored = machines::find(&judge, &all);
        let rules = rules(&judge, &all);
        let mut m = HabitMatcher {
            judge: &judge,
            store,
            found: BTreeMap::new(),
        };
        // First, so that the state wins over a rule about the same field.
        for i in ignored {
            m.machine(i);
        }
        for r in rules {
            m.rule(r);
        }
        m.report();
        unset::run(&judge, store);
        unended::run(program, store);
    }
}

fn tracker<'a>(
    program: &'a Program,
    names: &'a Names,
    traits: &'a Summaries<Rc<facts::Summary>>,
    done: &'a Summaries<Rc<handles::Summary>>,
) -> Tracker<'a> {
    Tracker {
        program,
        names,
        traits,
        done,
    }
}

/// How others would name a place: a field of a type, a global, or a variable.
fn subject(program: &Program, f: FnIdx, p: &Place) -> Subject {
    let func = program.func(f).id.clone();
    match (&p.root, p.path.last()) {
        (_, Some(Proj::Field { record, name })) => Subject::Shared {
            path: format!("{record}.{name}"),
        },
        (Root::Global(_), _) => Subject::Shared {
            path: p.to_string(),
        },
        (Root::Param(n), None) => Subject::Param {
            index: program.param_index(f, n).unwrap_or(0),
            func,
            name: n.to_string(),
        },
        _ => Subject::Object {
            func,
            path: p.to_string(),
        },
    }
}

fn step(program: &Program, at: Point, note: impl Into<String>) -> Evidence {
    Evidence::new(program.loc(at), &program.func(at.func).id, note)
}

struct Fallen {
    at: Point,
    need: Need,
    closed: Rc<Closed>,
    factors: Vec<(&'static str, f64)>,
}

impl Fallen {
    fn confidence(&self) -> f64 {
        self.factors.iter().map(|f| f.1).product()
    }
}

/// Compares what models require of handles with what was done to them.
struct HandleMatcher<'a, 'b> {
    t: &'a Tracker<'a>,
    store: &'b mut Store,
    /// The best use of each handle after each call that closes it.
    closed: BTreeMap<Point, Fallen>,
    /// The first use of each raw variable.
    raw: BTreeMap<(FnIdx, Place), (Point, Need)>,
}

/// What a kind of handle is called.
fn noun(kind: &str) -> &str {
    match kind {
        "fd" => "descriptor",
        "regex" => "regular expression",
        "glob" => "list of paths",
        k => k,
    }
}

impl HandleMatcher<'_, '_> {
    fn name(&self, f: FnIdx) -> &str {
        short(&self.t.program.func(f).id)
    }

    fn visit(&mut self, at: Point, st: &handles::State) {
        for n in self.t.needs(at) {
            match self.t.fault(&n, st) {
                None => {}
                Some(Fault::Raw) => {
                    self.raw
                        .entry((at.func, n.place.clone()))
                        .or_insert((at, n));
                }
                Some(Fault::Closed {
                    closed,
                    partly,
                    guarded,
                }) => {
                    let mut factors = vec![("used after it was closed", 0.95)];
                    if partly {
                        factors.push(("closed only on some paths leading here", 0.85));
                    }
                    if guarded {
                        factors.push(("used only under a condition of its own", 0.75));
                    }
                    if n.confidence < 1.0 {
                        factors.push(("certainty of the call targets", n.confidence));
                    }
                    // `while (retry(close(fd)));`: only if it failed, perhaps.
                    let looked_at = |at| self.t.program.call(at).is_some_and(|c| c.dst.is_some());
                    if closed.at == at && n.closes && looked_at(at) {
                        factors.push(("the same call is repeated, and its result is used", 0.6));
                    }
                    if n.closes && n.kind.as_ref() != "fd" {
                        factors.push(("closing it twice is often harmless", 0.6));
                    }
                    let new = Fallen {
                        at,
                        need: n,
                        closed,
                        factors,
                    };
                    let old = self.closed.get(&new.closed.at);
                    if old.is_none_or(|o| new.confidence() > o.confidence()) {
                        self.closed.insert(new.closed.at, new);
                    }
                }
            }
        }
    }

    /// From a call down to the library call that uses or closes the handle.
    fn descend(
        &self,
        mut at: Point,
        mut via: Option<(FnIdx, Place)>,
        closes: bool,
        place: &Place,
        path: &mut Vec<Evidence>,
    ) -> (Point, Place) {
        let verb = if closes { "closes" } else { "uses" };
        let mut place = place.clone();
        let mut seen = BTreeSet::new();
        while let Some((g, q)) = via.take().filter(|v| seen.insert(v.clone())) {
            let note = format!("calls `{}`, which {verb} `{q}`", self.name(g));
            path.push(step(self.t.program, at, note));
            let summary = self.t.done.get(g);
            let next = match summary.effects.get(&(q.clone(), closes)) {
                Some(e) => Some((e.at, e.via.clone())),
                None if closes => summary.closed(&q).map(|c| (c.at, c.via.clone())),
                None => None,
            };
            place = q;
            let Some(next) = next else { break };
            (at, via) = next;
        }
        (at, place)
    }

    fn library(&self, at: Point) -> String {
        let site = self.t.program.calls().site(at);
        let found = site.into_iter().flat_map(|s| s.callees());
        let mut libs = found.filter(|t| t.func.def().is_none());
        libs.next().map_or("the library".into(), |t| {
            self.t.program.name(&t.func).to_string()
        })
    }

    fn assume(&mut self, at: Point, place: &Place, kind: &str) -> String {
        let program = self.t.program;
        let lib = self.library(at);
        let id = &program.func(at.func).id;
        let mut a = Assumption::new(
            Family::ObjectState,
            id,
            subject(program, at.func, place),
            Predicate::InState {
                state: "open".into(),
            },
            format!(
                "`{}` assumes the {} `{place}` is open",
                short(id),
                noun(kind)
            ),
            program.loc(at),
        );
        a.evidence
            .push(step(program, at, format!("passes `{place}` to `{lib}`")));
        a.confidence = 0.95;
        self.store.assume(a)
    }

    /// What `g`, or the library, leaves of a handle.
    fn guarantee(&mut self, c: &Closed) -> (String, String) {
        let program = self.t.program;
        let predicate = Predicate::InState {
            state: "closed".into(),
        };
        let Some((g, q)) = &c.via else {
            let lib = self.library(c.at);
            let subject = Subject::Param {
                func: lib.clone(),
                index: 0,
                name: noun(&c.kind).into(),
            };
            let text = format!("`{lib}` closes the {}", noun(&c.kind));
            let g = Guarantee::new(Family::ObjectState, &lib, subject, predicate, text);
            return (self.store.guarantee(g), lib);
        };
        let id = &program.func(*g).id;
        let when = match self.t.done.get(*g).always(q) {
            true => "always",
            false => "on some paths",
        };
        let text = format!("`{}` closes `{q}` {when}", short(id));
        let mut out = Guarantee::new(
            Family::ObjectState,
            id,
            subject(program, *g, q),
            predicate,
            text,
        );
        let mut path = vec![];
        let (at, place) = self.descend(c.at, c.via.clone(), true, q, &mut path);
        path.push(step(program, at, format!("closes `{place}`")));
        out.evidence = path.split_off(1);
        out.confidence = 0.95;
        (self.store.guarantee(out), short(id).to_string())
    }

    fn report(mut self) {
        let program = self.t.program;
        // One closing call can be reached through several callers; the code
        // that is wrong is where the two meet.
        for u in std::mem::take(&mut self.closed).into_values() {
            let mut path = vec![];
            let (at, place) = self.descend(
                u.closed.at,
                u.closed.via.clone(),
                true,
                &u.need.place,
                &mut path,
            );
            path.push(step(
                program,
                at,
                format!("`{}` closes `{place}`", self.library(at)),
            ));
            let (at, place) = self.descend(
                u.at,
                u.need.via.clone(),
                u.need.closes,
                &u.need.place,
                &mut path,
            );
            let lib = self.library(at);
            path.push(step(program, at, format!("passes `{place}` to `{lib}`")));
            let assumption = self.assume(at, &place, &u.need.kind);
            let (guarantee, by) = self.guarantee(&u.closed);
            let blamed = &program.func(u.at.func).id;
            let what = &u.need.place;
            let does = if u.need.closes { "closes" } else { "uses" };
            let again = if u.need.closes { " again" } else { "" };
            let title = format!(
                "`{}` {does} the {} `{what}`{again} after `{by}` closed it",
                short(blamed),
                noun(&u.need.kind)
            );
            let harm = match (u.need.kind.as_ref(), u.need.closes) {
                ("fd", true) => {
                    "The number may belong to another file by now, which is then closed under \
                     its owner."
                }
                ("fd", false) => {
                    "The number may belong to another file by now, so data goes to or comes from \
                     the wrong place."
                }
                _ => "What it held is gone, so this reads released or meaningless data.",
            };
            let why = format!("`{lib}` needs an open {}. {harm}", noun(&u.need.kind));
            let mut f = Finding::new(
                Family::ObjectState,
                &assumption,
                vec![guarantee],
                blamed,
                title,
                why,
            );
            f.cwe = Some(match (u.need.kind.as_ref(), u.need.closes) {
                (_, true) => 1341,
                ("fd", false) => 910,
                _ => 672,
            });
            for (name, value) in u.factors {
                f.factor(name, value);
            }
            if path.len() > 4 {
                f.factor("length of the path", 0.97f64.powi(path.len() as i32 - 4));
            }
            f.path = path;
            self.store.report(f);
        }
        for ((f, var), (at, need)) in std::mem::take(&mut self.raw) {
            let mut path = vec![step(program, at, format!("`{var}` was never set up here"))];
            let (last, place) = self.descend(at, need.via.clone(), need.closes, &var, &mut path);
            let lib = self.library(last);
            path.push(step(program, last, format!("passes `{place}` to `{lib}`")));
            let assumption = self.assume(last, &place, &need.kind);
            let blamed = &program.func(f).id;
            let mut out = Finding::new(
                Family::ObjectState,
                &assumption,
                vec![],
                blamed,
                format!(
                    "`{}` uses the {} `{var}` before it is set up",
                    short(blamed),
                    noun(&need.kind)
                ),
                format!(
                    "`{lib}` needs a {} that was opened, but `{var}` has no value yet. What the \
                     call does depends on what the stack held before.",
                    noun(&need.kind)
                ),
            );
            out.cwe = Some(908);
            out.factor("never set on any path", 0.9);
            if need.confidence < 1.0 {
                out.factor("certainty of the call targets", need.confidence);
            }
            out.path = path;
            self.store.report(out);
        }
    }
}

/// What a finding from habits is about: near-identical ones are merged.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum About {
    Field(FieldId),
    Call(facts::FnId),
    Value(Key),
}

struct Candidate {
    key: Key,
    /// The function with the use, if its callers are blamed.
    helper: Option<FnIdx>,
    finding: Finding,
    extra: Vec<Evidence>,
}

/// Compares single uses with what most others do.
struct HabitMatcher<'a, 'b> {
    judge: &'a Judge<'a>,
    store: &'b mut Store,
    found: BTreeMap<(FnIdx, About), Candidate>,
}

/// How a set of values reads after the thing it is about.
fn values(r: &Ranges) -> String {
    let other = r.complement();
    match (r.as_slice(), other.as_slice()) {
        ([(a, b)], _) if a == b => format!("== {a}"),
        (_, [(a, b)]) if a == b => format!("!= {a}"),
        ([(i64::MIN, b)], _) => format!("<= {b}"),
        ([(a, i64::MAX)], _) => format!(">= {a}"),
        ([(a, b)], _) => format!("in {a}..{b}"),
        _ => "in the usual values".into(),
    }
}

impl<'a> HabitMatcher<'a, '_> {
    fn id(&self, f: FnIdx) -> &'a str {
        &self.judge.program.func(f).id
    }

    fn step(&self, at: Point, note: impl Into<String>) -> Evidence {
        step(self.judge.program, at, note)
    }

    fn field(&self, x: FieldId) -> String {
        let (record, name) = self.judge.names.field_name(x);
        // Records without a name are called after where they are.
        match record.starts_with("anon@") {
            true => format!("(unnamed).{name}"),
            false => format!("{record}.{name}"),
        }
    }

    fn func(&self, f: facts::FnId) -> String {
        let f = self.judge.names.func_ref(f);
        short(self.judge.program.name(&f)).to_string()
    }

    /// What is done with the object, as "calls ..." or "uses ...".
    fn does(&self, key: Key) -> String {
        match key {
            Key::Follow(x) => format!("follows `{}`", self.field(x)),
            Key::Read(x) => format!("reads `{}`", self.field(x)),
            Key::Write(x, _) => format!("changes `{}`", self.field(x)),
            Key::Call(g, _) => format!("calls `{}`", self.func(g)),
        }
    }

    fn subject(&self, key: Key) -> Subject {
        match key {
            Key::Follow(x) | Key::Read(x) | Key::Write(x, _) => Subject::Shared {
                path: self.field(x),
            },
            Key::Call(g, i) => {
                let f = self.judge.names.func_ref(g);
                let name = match f.def() {
                    Some(f) => self
                        .judge
                        .program
                        .func(f)
                        .params
                        .get(i as usize)
                        .map(|p| p.name.clone()),
                    None => None,
                };
                Subject::Param {
                    func: self.judge.program.name(&f).to_string(),
                    index: i,
                    name: name.unwrap_or_else(|| format!("argument {}", i + 1)),
                }
            }
        }
    }

    /// Records what `f` relies on at `at`.
    fn assume(
        &mut self,
        at: Point,
        subject: Subject,
        what: &str,
        does: &str,
        counts: (u32, u32),
    ) -> String {
        let id = self.id(at.func);
        let mut a = Assumption::new(
            Family::ObjectState,
            id,
            subject,
            Predicate::Usual {
                what: what.into(),
                established: counts.0,
                total: counts.1,
            },
            format!("`{}` assumes that {what} when it {does}", short(id)),
            self.judge.program.loc(at),
        );
        a.evidence.push(self.step(at, does));
        a.confidence = 0.5 + 0.5 * f64::from(counts.0) / f64::from(counts.1);
        self.store.assume(a)
    }

    /// Records those who follow a rule, and returns up to three examples.
    fn examples(
        &mut self,
        held: &BTreeMap<FnIdx, Point>,
        subject: &Subject,
        what: &str,
        does: &str,
        counts: (u32, u32),
    ) -> (Vec<String>, Vec<Evidence>) {
        let (mut ids, mut steps) = (vec![], vec![]);
        for (f, at) in held.iter().take(3) {
            let name = short(self.id(*f));
            let mut g = Guarantee::new(
                Family::ObjectState,
                self.id(*f),
                subject.clone(),
                Predicate::Usual {
                    what: what.into(),
                    established: counts.0,
                    total: counts.1,
                },
                format!("`{name}` makes sure that {what} before it {does}"),
            );
            let e = self.step(*at, format!("{does} after making sure that {what}"));
            g.evidence.push(e.clone());
            g.confidence = 0.95;
            ids.push(self.store.guarantee(g));
            steps.push(e);
        }
        for at in held.values() {
            let a = self.assume(*at, subject.clone(), what, does, counts);
            self.store.settle(&a, &ids, Status::Satisfied);
        }
        (ids, steps)
    }

    fn rule(&mut self, r: Rule) {
        let does = self.does(r.key);
        let counts = (r.held.len() as u32, r.total() as u32);
        let (what, verb, about) = match &r.want {
            Want::Is(Topic::Field(x, mask), v) => {
                let bits = mask.map_or(String::new(), |m| format!(" & {m:#x}"));
                let what = format!("`{}{bits}` is {}", self.field(*x), values(v));
                (what, "testing", About::Field(*x))
            }
            Want::Is(Topic::Value, v) => {
                let Key::Call(_, i) = r.key else { return };
                let what = format!("argument {} is {}", i + 1, values(v));
                (what, "testing", About::Value(r.key))
            }
            Want::Is(Topic::Result(h, _), v) => {
                let what = format!("`{}` returned a value {}", self.func(*h), values(v));
                (what, "testing", About::Call(*h))
            }
            Want::Called(h, _) => {
                let what = format!("`{}` was called for it", self.func(*h));
                (what, "calling", About::Call(*h))
            }
            Want::Looked(_) => return,
        };
        let subject = self.subject(r.key);
        let (guarantees, examples) = self.examples(&r.held, &subject, &what, &does, counts);
        for (f, m) in r.misses {
            let blamed = short(self.id(f)).to_string();
            let assumption = self.assume(m.at, subject.clone(), &what, &does, counts);
            let omits = match &r.want {
                Want::Called(h, _) => format!("calling `{}` first", self.func(*h)),
                _ => format!("{verb} that {what}"),
            };
            let mut out = Finding::new(
                Family::ObjectState,
                &assumption,
                guarantees.clone(),
                self.id(f),
                match m.chain.is_empty() {
                    true => format!("`{blamed}` {does} without {omits}"),
                    false => format!(
                        "`{blamed}` calls `{}`, which {does}, without {omits}",
                        short(self.id(m.at.func))
                    ),
                },
                format!(
                    "{} of {} functions make sure that {what} before this, so the code relies on \
                     it. `{blamed}` does not, and neither do its callers.",
                    counts.0, counts.1
                ),
            );
            out.cwe = Some(match r.want {
                Want::Called(..) => 665,
                _ => 754,
            });
            out.path.extend(examples.first().cloned());
            for c in &m.chain {
                out.path
                    .push(self.step(*c, format!("calls towards `{}`", short(self.id(m.at.func)))));
            }
            out.path
                .push(self.step(m.at, format!("{does} without {omits}")));
            let (held, total) = (f64::from(counts.0), f64::from(counts.1));
            out.factor(
                format!(
                    "{} of {} functions make sure that {what}",
                    counts.0, counts.1
                ),
                (held + 1.0) / (total + 2.0),
            );
            out.factor(r.relevance.0, r.relevance.1);
            // Measured on projects not used for tuning: none of 23 such
            // findings above 0.7 was real. What most code does is a hint.
            out.factor("a habit of other code, which may not be needed", 0.7);
            let done = matches!(r.want, Want::Called(..) | Want::Is(Topic::Result(..), _));
            if m.open && done {
                out.factor("its callers are not here, and may have done it", 0.8);
            }
            if m.certainty < 1.0 {
                out.factor("certainty of the call targets", m.certainty);
            }
            self.keep(f, about, r.key, m.helper(), out);
        }
    }

    fn machine(&mut self, i: Ignored) {
        let state = self.field(i.state);
        let what = format!("`{state}` was tested");
        let counts = (i.held.len() as u32, i.total as u32);
        let key = match i.offence {
            Offence::Advance(v) => Key::Write(i.state, Some(v)),
            Offence::Act(k) => k,
        };
        let does = match i.offence {
            Offence::Advance(v) => format!("sets `{state}` to {v}"),
            Offence::Act(k) => self.does(k),
        };
        let subject = Subject::Shared {
            path: state.clone(),
        };
        let does_usually = match i.table {
            Some(_) => format!("handles an event that depends on `{state}`"),
            None => format!("changes `{state}`"),
        };
        let (guarantees, examples) = self.examples(&i.held, &subject, &what, &does_usually, counts);
        let f = i.miss.blamed();
        let blamed = short(self.id(f)).to_string();
        let assumption = self.assume(i.miss.at, subject, &what, &does, counts);
        let among = match &i.table {
            Some(t) => format!(
                "{} of {} handlers in {t} test `{state}`",
                counts.0, counts.1
            ),
            None => format!(
                "{} of {} functions that change `{state}` test it first",
                counts.0, counts.1
            ),
        };
        let guard = i
            .guarded
            .map(|(n, all)| format!("{n} of {all} functions that do this look at `{state}` first"));
        let harm = match i.offence {
            Offence::Advance(_) => {
                "Whoever triggers it at the wrong moment skips the steps in between."
            }
            Offence::Act(_) => "It can be triggered in a state in which others refuse.",
        };
        let guard_text = guard.as_ref().map_or(String::new(), |g| format!(" {g}."));
        let mut out = Finding::new(
            Family::ObjectState,
            &assumption,
            guarantees,
            self.id(f),
            format!("`{blamed}` {does} without looking at `{state}`"),
            format!(
                "{among}.{guard_text} `{blamed}` does not, and neither does its caller. {harm}"
            ),
        );
        out.cwe = Some(841);
        out.path.extend(examples.first().cloned());
        for c in &i.miss.chain {
            out.path.push(self.step(
                *c,
                format!("calls towards `{}`", short(self.id(i.miss.at.func))),
            ));
        }
        out.path
            .push(self.step(i.miss.at, format!("{does} in any state")));
        let (held, total) = (f64::from(counts.0), f64::from(counts.1));
        out.factor(among, (held + 1.0) / (total + 1.5));
        if let (Some(g), Some((n, all))) = (guard, i.guarded) {
            out.factor(g, (n as f64 + 1.0) / (all as f64 + 1.5));
        }
        out.factor("a rule read off other code, not a documented one", 0.9);
        if i.miss.certainty < 1.0 {
            out.factor("certainty of the call targets", i.miss.certainty);
        }
        self.keep(f, About::Field(i.state), key, i.miss.helper(), out);
    }

    /// Forgetting one thing is one mistake, whatever is done afterwards.
    fn keep(&mut self, f: FnIdx, about: About, key: Key, helper: Option<FnIdx>, finding: Finding) {
        match self.found.get_mut(&(f, about)) {
            Some(old) if old.finding.confidence >= finding.confidence => {
                old.extra.extend(finding.path.last().cloned());
            }
            Some(old) => {
                old.extra.extend(old.finding.path.last().cloned());
                (old.finding, old.key, old.helper) = (finding, key, helper);
            }
            None => {
                let extra = vec![];
                self.found.insert(
                    (f, about),
                    Candidate {
                        key,
                        helper,
                        finding,
                        extra,
                    },
                );
            }
        }
    }

    fn report(self) {
        // Several tests missing before one use: the most common one will do.
        let mut best: BTreeMap<(FnIdx, Key), (About, Candidate)> = BTreeMap::new();
        for ((f, about), c) in self.found {
            let old = best.get(&(f, c.key));
            if old.is_none_or(|(_, o)| o.finding.confidence < c.finding.confidence) {
                best.insert((f, c.key), (about, c));
            }
        }
        // Several callers of one function that all forget the same thing are
        // one mistake: that function could look itself.
        let mut shared: BTreeMap<(FnIdx, About), usize> = BTreeMap::new();
        let mut kept: Vec<Candidate> = vec![];
        for (about, c) in best.into_values() {
            let Some(helper) = c.helper else {
                kept.push(c);
                continue;
            };
            let Some(&n) = shared.get(&(helper, about)) else {
                shared.insert((helper, about), kept.len());
                kept.push(c);
                continue;
            };
            // The examples come first, then the calls.
            let old = &mut kept[n];
            let (gone, stays) = match c.finding.confidence > old.finding.confidence {
                true => (std::mem::replace(old, c), old),
                false => (c, old),
            };
            stays.extra.extend(gone.finding.path.get(1).cloned());
            stays.extra.extend(gone.extra);
        }
        for mut c in kept {
            c.extra.sort_by(|a, b| a.loc.cmp(&b.loc));
            c.extra.dedup();
            c.extra.truncate(5);
            c.finding.path.append(&mut c.extra);
            self.store.report(c.finding);
        }
    }
}
