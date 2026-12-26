//! Bytes used as a string that nothing ended with a zero.
//!
//! * Assumption: a call that reads up to a zero (`strlen`, `%s`, or a function
//!   that ends in one) relies on there being one.
//! * Guarantees: a zero that was stored, memory that was cleared further than
//!   it was filled, functions that always store one. A call that fills a
//!   buffer with bytes as they come guarantees only the bytes.
//! * Mismatch: such bytes reach such a call, through variables, fields, calls
//!   and returns ([`track`]).
//!
//! If no use can be followed from where the buffer was filled, but the buffer
//! is a field, a use of the same field of the same type elsewhere is reported
//! with less confidence.

mod size;
mod track;

use super::{step, subject};
use crate::contract::*;
use crate::families::Store;
use crate::ir::TyKind;
use crate::program::expr::short;
use crate::program::*;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use track::{Fill, Gap, Kind, Summary, Tracker, Types};

/// Less than this is a guess built on guesses.
const LEAST: f64 = 0.25;

/// Further uses of the same bytes that are listed.
const MORE: usize = 2;

pub fn run(program: &Program, store: &mut Store) {
    let types = Types::new(program);
    let done = summarize(program, |f, done| {
        Tracker {
            program,
            types: &types,
            done,
        }
        .summarize(f)
    });
    let t = Tracker {
        program,
        types: &types,
        done: &done,
    };
    let mut m = Matcher {
        t: &t,
        store,
        found: BTreeMap::new(),
        ended: BTreeMap::new(),
    };
    for (f, _) in program.functions() {
        if done.get(f).meets {
            let flow = Flow::run(program, f, &t);
            flow.replay(program, f, &t, |at, step, st| {
                if let Step::Stmt(_) = step {
                    m.visit(at, st);
                }
            });
        }
    }
    m.elsewhere();
    m.report();
}

/// Unended bytes that reach a use.
struct Hit {
    fill: Rc<Fill>,
    /// The call in the function where both meet, and the place there.
    at: Point,
    place: Place,
    via: Option<(FnIdx, Place)>,
    factors: Vec<(&'static str, f64)>,
}

impl Hit {
    fn confidence(&self) -> f64 {
        self.factors.iter().map(|f| f.1).product()
    }

    /// Better examples come first.
    fn beats(&self, o: &Hit) -> bool {
        let (a, b) = (self.confidence(), o.confidence());
        let length = |h: &Hit| h.fill.chain.len() + usize::from(h.via.is_some());
        a > b || a == b && length(self) < length(o)
    }
}

struct Matcher<'a, 'b> {
    t: &'a Tracker<'a, 'a>,
    store: &'b mut Store,
    /// By the call that filled the buffer and where its size was known: the
    /// best use, and others.
    found: BTreeMap<(Point, Point), (Hit, BTreeSet<Point>)>,
    /// Uses of strings that a zero was stored for, and where.
    ended: BTreeMap<(Point, Place), Point>,
}

fn state(s: &str) -> Predicate {
    Predicate::InState { state: s.into() }
}

/// The field a buffer is, or is behind.
fn field(p: &Place) -> Option<(&str, &str)> {
    match p.path.as_slice() {
        [.., Proj::Field { record, name }] | [.., Proj::Field { record, name }, Proj::Deref] => {
            Some((record, name))
        }
        _ => None,
    }
}

/// A buffer as the source names it.
fn text(p: &Place) -> String {
    let mut p = p.clone();
    if p.path.last() == Some(&Proj::Deref) {
        p.path.pop();
    }
    let text = p.to_string().replace('@', "");
    match p.root {
        Root::Temp(_) if p.path.is_empty() => "the result".into(),
        _ => text,
    }
}

fn weigh(fill: &Fill) -> Vec<(&'static str, f64)> {
    let mut out = vec![match fill.gap {
        Gap::Full => ("the bytes fill the whole buffer", 0.92),
        Gap::Bare => ("what follows the bytes was never set", 0.88),
        Gap::Unknown => ("the size of the buffer is not known", 0.5),
    }];
    out.extend(match fill.kind {
        Kind::Outside => None,
        Kind::Copied => Some(("copied from bytes read outside", 0.9)),
        Kind::Counted => Some(("copied with a length read outside", 0.85)),
        Kind::Exact => Some(("copied without the zero of the string", 0.95)),
        Kind::Spare => Some(("copied, and the byte after it is left as it was", 0.75)),
        Kind::Cut => Some(("only if the text is as long as the buffer", 0.72)),
    });
    out
}

impl Matcher<'_, '_> {
    fn id(&self, f: FnIdx) -> &str {
        &self.t.program.func(f).id
    }

    fn visit(&mut self, at: Point, st: &track::State) {
        for w in self.t.needs(at, st) {
            let (m, whole) = self.t.look(at.func, &w.place, st);
            let Some(fill) = &m.fill else {
                if let (false, Some(by)) = (m.given, m.by) {
                    self.ended.entry((at, w.place)).or_insert(by);
                }
                continue;
            };
            let mut factors = weigh(fill);
            if whole {
                factors.push(("one field of a structure that is read as a whole", 0.7));
            }
            if m.ended {
                factors.push(("ended on other paths leading here", 0.85));
            }
            let inner = w.via.as_ref().and_then(|(g, q)| {
                let need = self.t.done.get(*g).needs.get(q)?;
                Some((need.certainty, need.partly))
            });
            if w.via.as_ref().is_some_and(|(g, q)| self.told_length(*g, q)) {
                factors.push((
                    "the function that uses it is also given a number, perhaps its length",
                    0.7,
                ));
            }
            let (certainty, partly) = inner.unwrap_or((1.0, false));
            if partly {
                factors.push(("the function that uses it ends it on other paths", 0.8));
            }
            let sure = w.certainty * certainty * f64::from(fill.certainty) / 100.0;
            if sure < 0.995 {
                factors.push(("certainty of the call targets", sure));
            }
            self.add(Hit {
                fill: fill.clone(),
                at,
                place: w.place,
                via: w.via,
                factors,
            });
        }
    }

    /// Whether `g` gets a number right after the string `q`, and does not
    /// always read up to the zero.
    fn told_length(&self, g: FnIdx, q: &Place) -> bool {
        let program = self.t.program;
        let Root::Param(n) = &q.root else {
            return false;
        };
        let next = program.param_index(g, n.trim_end_matches('@'));
        let next = next.and_then(|i| program.func(g).params.get(i as usize + 1));
        let need = self.t.done.get(g).needs.get(q);
        next.is_some_and(|p| p.ty.kind == TyKind::Int && p.ty.bits >= Some(32))
            && need.is_some_and(|n| program.avoidable(g, n.at.block))
    }

    fn add(&mut self, h: Hit) {
        if h.confidence() < LEAST {
            return;
        }
        // Who fills a buffer of unknown size is known, but not who should
        // have made it larger.
        let owner = match h.fill.gap {
            Gap::Unknown => h.fill.at,
            _ => h.fill.owner,
        };
        let key = (h.fill.at, owner);
        match self.found.get_mut(&key) {
            None => {
                self.found.insert(key, (h, BTreeSet::new()));
            }
            Some((old, more)) => {
                let other = if h.beats(old) {
                    std::mem::replace(old, h).at
                } else {
                    h.at
                };
                more.insert(other);
                more.remove(&old.at);
            }
        }
    }

    /// Buffers in fields that nobody uses on the way: whoever else uses the
    /// field may get the object.
    fn elsewhere(&mut self) {
        let program = self.t.program;
        let mut users: BTreeMap<(&str, &str), Vec<(FnIdx, &Place)>> = BTreeMap::new();
        for (f, _) in program.functions() {
            for q in self.t.done.get(f).needs.keys() {
                if let Some(x) = field(q).filter(|x| !program.is_ambiguous(x.0)) {
                    users.entry(x).or_default().push((f, q));
                }
            }
        }
        let used: BTreeSet<Point> = self.found.keys().map(|k| k.0).collect();
        let mut hits = vec![];
        for (f, _) in program.functions() {
            for (p, m) in &self.t.done.get(f).leaves {
                let Some(fill) = m.fill.as_ref() else {
                    continue;
                };
                // Two guesses in one are not worth telling.
                if fill.gap == Gap::Unknown || used.contains(&fill.at) {
                    continue;
                }
                let Some(users) = field(p).and_then(|x| users.get(&x)) else {
                    continue;
                };
                let near = |(g, _): &&(FnIdx, &Place)| {
                    *g != f && program.programs(*g).meets(program.programs(f))
                };
                // The function closest to the string call says most.
                let direct =
                    |(g, q): &&(FnIdx, &Place)| self.t.done.get(*g).needs[*q].via.is_none();
                let mut all = users.iter().filter(near);
                let best = all.clone().find(direct).or_else(|| all.next());
                let Some((g, q)) = best else { continue };
                let need = &self.t.done.get(*g).needs[*q];
                let mut factors = weigh(fill);
                factors.push((
                    "another function uses the same field, perhaps of this object",
                    0.6,
                ));
                hits.push(Hit {
                    fill: fill.clone(),
                    at: need.at,
                    place: (*q).clone(),
                    via: need.via.clone(),
                    factors,
                });
            }
        }
        for h in hits {
            self.add(h);
        }
    }

    fn library(&self, at: Point) -> String {
        let site = self.t.program.calls().site(at);
        let target = site.and_then(|s| s.callees().next());
        target.map_or("the library".into(), |t| {
            short(self.t.program.name(&t.func)).to_string()
        })
    }

    /// From a call down to the one that reads up to the zero.
    fn descend(
        &self,
        mut at: Point,
        mut place: Place,
        mut via: Option<(FnIdx, Place)>,
        path: &mut Vec<Evidence>,
    ) -> (Point, Place) {
        let mut seen = BTreeSet::new();
        while let Some((g, q)) = via.take().filter(|v| seen.insert(v.clone())) {
            let note = format!(
                "passes it to `{}`, which uses `{}` as a string",
                short(self.id(g)),
                text(&q)
            );
            path.push(step(self.t.program, at, note));
            let done: &Rc<Summary> = self.t.done.get(g);
            let Some(need) = done.needs.get(&q) else {
                break;
            };
            (at, via) = (need.at, need.via.clone());
            place = q;
        }
        (at, place)
    }

    fn assume(&mut self, at: Point, place: &Place) -> String {
        let program = self.t.program;
        let id = &program.func(at.func).id;
        let lib = self.library(at);
        let named = text(place);
        let mut a = Assumption::new(
            Family::ObjectState,
            id,
            match field(place) {
                Some((record, name)) => Subject::Shared {
                    path: format!("{record}.{name}"),
                },
                None => subject(program, at.func, place),
            },
            state("ended by a zero"),
            format!("`{}` assumes that a zero ends `{named}`", short(id)),
            program.loc(at),
        );
        a.evidence.push(step(
            program,
            at,
            format!("`{lib}` reads `{named}` up to a zero"),
        ));
        a.confidence = 0.95;
        self.store.assume(a)
    }

    fn report(mut self) {
        let program = self.t.program;
        for (h, more) in std::mem::take(&mut self.found).into_values() {
            let fill = &h.fill;
            let lib = self.library(fill.at);
            let provider = self.id(fill.at.func).to_string();
            let stored = match fill.kind {
                Kind::Outside => format!("`{lib}` stores what it gets, and no zero after it"),
                _ => format!("`{lib}` copies bytes, and no zero after them"),
            };
            let mut path = vec![step(program, fill.at, stored.clone())];
            for c in &fill.chain {
                let note = format!("gets the bytes from `{}`", self.library(*c));
                path.push(step(program, *c, note));
            }
            let mut g = Guarantee::new(
                Family::ObjectState,
                &provider,
                Subject::Object {
                    func: provider.clone(),
                    path: text(&h.place),
                },
                state("filled without a zero at the end"),
                format!("in `{}`, {stored}", short(&provider)),
            );
            g.evidence = path.clone();
            g.confidence = 0.95;
            let guarantee = self.store.guarantee(g);

            let (at, place) = self.descend(h.at, h.place.clone(), h.via.clone(), &mut path);
            let assumption = self.assume(at, &place);
            let user = self.library(at);
            let named = text(&place);
            path.push(step(
                program,
                at,
                format!("`{user}` reads `{named}` up to a zero"),
            ));
            for m in more.iter().filter(|m| **m != at).take(MORE) {
                path.push(step(program, *m, "uses the same bytes as a string"));
            }
            let blamed = self.id(fill.owner.func).to_string();
            let holder = short(self.id(at.func)).to_string();
            let title = format!(
                "`{holder}` uses `{named}` as a string, but `{}` fills it without a zero at the end",
                short(&provider)
            );
            let room = match fill.gap {
                Gap::Full => "The bytes take up the whole buffer.",
                Gap::Bare => "The byte after them was never set.",
                Gap::Unknown => "Nothing seen here puts one there.",
            };
            let why = format!(
                "`{user}` goes on until it finds a zero. {stored}. {room} If the bytes hold no \
                 zero themselves, it reads on into whatever comes next in memory."
            );
            let mut f = Finding::new(
                Family::ObjectState,
                &assumption,
                vec![guarantee],
                &blamed,
                title,
                why,
            );
            f.cwe = Some(170);
            for (name, value) in &h.factors {
                f.factor(*name, *value);
            }
            if path.len() > 4 {
                f.factor("length of the path", 0.97f64.powi(path.len() as i32 - 4));
            }
            f.path = path;
            self.store.report(f);
        }
        for ((at, place), by) in std::mem::take(&mut self.ended) {
            let assumption = self.assume(at, &place);
            let provider = self.id(by.func).to_string();
            let mut g = Guarantee::new(
                Family::ObjectState,
                &provider,
                subject(program, by.func, &place),
                state("ended by a zero"),
                format!("`{}` ends `{}` with a zero", short(&provider), text(&place)),
            );
            g.evidence.push(step(program, by, "stores a zero"));
            let guarantee = self.store.guarantee(g);
            self.store
                .settle(&assumption, &[guarantee], Status::Satisfied);
        }
    }
}
