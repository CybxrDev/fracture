//! A field of a new object that nobody sets.
//!
//! * Assumption: code that reads a field of an object it was given, or found
//!   in a list or a global, relies on its maker having set it.
//! * Guarantee: the fields the maker sets on each path before others can find
//!   the object ([`made`]).
//! * Mismatch: memory that was not cleared goes from one to the other
//!   ([`spread`]) with a field that was not set.

mod made;
mod spread;

use super::beliefs::Judge;
use super::step;
use crate::contract::*;
use crate::families::Store;
use crate::program::expr::short;
use crate::program::*;
use made::{Made, Maker, Mask, Shape, To, World};
use spread::{Hit, Index, Spread};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

pub fn run(judge: &Judge, store: &mut Store) {
    let program = judge.program;
    let world = World::new(program, judge.names, judge.summaries);
    let done = summarize(program, |f, done| world.summarize(f, done));
    let mut objects: Vec<Made> = vec![];
    for (f, _) in program.functions() {
        let maker = Maker::new(&world, &done, f);
        if !maker.is_idle() {
            objects.extend(maker.made());
        }
    }
    if objects.is_empty() {
        return;
    }
    let index = Index::new(&world);
    let hits = Spread::new(&world, &done, &index, &objects).run();
    Matcher {
        world: &world,
        index: &index,
        objects: &objects,
        store,
    }
    .compare(hits);
}

struct Matcher<'a, 'b> {
    world: &'a World<'a>,
    index: &'a Index<'a>,
    objects: &'a [Made],
    store: &'b mut Store,
}

/// A mismatch, before it is known whether there is a better example.
struct Candidate {
    hit: Hit,
    surely: bool,
    factors: Vec<(&'static str, f64)>,
}

impl Candidate {
    fn confidence(&self) -> f64 {
        self.factors.iter().map(|f| f.1).product()
    }
}

fn name(shape: &Shape, field: Mask) -> String {
    let record = match shape.name.starts_with("anon@") {
        true => "(unnamed)",
        false => &shape.name,
    };
    format!("{record}.{}", shape.fields[field.trailing_zeros() as usize])
}

fn shared(field: &str) -> Subject {
    Subject::Shared { path: field.into() }
}

fn state(s: &str) -> Predicate {
    Predicate::InState { state: s.into() }
}

impl Matcher<'_, '_> {
    fn id(&self, f: FnIdx) -> &str {
        &self.world.program.func(f).id
    }

    /// Whether functions that make no such object set the field.
    fn set_elsewhere(&self, m: &Made, shape: &Shape, field: Mask) -> bool {
        // Linking in the next object is no reason to leave the last one as
        // it is.
        if shape.links & field != 0 {
            return false;
        }
        let calls = self.world.program.calls();
        let makers: BTreeSet<FnIdx> = self
            .objects
            .iter()
            .filter(|o| o.rec == m.rec)
            .flat_map(|o| [o.at.func, o.origin.func])
            .collect();
        let makes = |f: &FnIdx| {
            let callers = calls.callers(&FnRef::Def(*f));
            makers.contains(f)
                || !callers.is_empty() && callers.iter().all(|c| makers.contains(&c.func))
        };
        let field = &shape.fields[field.trailing_zeros() as usize];
        self.index
            .writers(&shape.name, field)
            .iter()
            .any(|f| !makes(f))
    }

    fn weigh(&self, hit: Hit) -> Candidate {
        let m = &self.objects[hit.object as usize];
        let shape = self.world.shape(m.rec);
        let gift = m.gifts.iter().find(|g| Some(&g.at) == hit.path.first());
        let surely = match gift.filter(|_| !hit.kept) {
            Some(g) => g.surely,
            None => m.surely,
        } & hit.field
            != 0;
        let mut factors = vec![("nothing sets the field on the way to its reader", 0.95)];
        if !surely {
            factors.push(("set on other paths", 0.85));
        }
        if hit.guarded {
            factors.push((
                "read only after a test of something else about the object",
                0.6,
            ));
        }
        if hit.kept && self.set_elsewhere(m, &shape, hit.field) {
            factors.push(("other code sets the field later, perhaps in time", 0.65));
        }
        if m.pool {
            factors.push(("the allocator may hand out memory it has cleared", 0.8));
        }
        if hit.places > 1 {
            let f = 0.85f64.powi(hit.places as i32 - 1);
            factors.push(("moved between places that are told apart by name only", f));
        }
        if hit.certainty < 1.0 {
            factors.push(("certainty of the way to the reader", hit.certainty));
        }
        Candidate {
            hit,
            surely,
            factors,
        }
    }

    fn compare(mut self, hits: Vec<Hit>) {
        // Leaving one field out is one mistake, whoever reads it.
        let mut best: BTreeMap<(FnIdx, u32, Mask), Candidate> = BTreeMap::new();
        let mut all: Vec<Hit> = hits;
        for (m, i) in self.objects.iter().zip(0..) {
            for g in &m.gifts {
                if let To::Read(field, kept) = g.to {
                    let shape = self.world.shape(m.rec);
                    if field & shape.judged & g.unset != 0 {
                        all.push(Hit {
                            object: i,
                            field,
                            at: g.at,
                            guarded: false,
                            path: vec![g.at],
                            kept,
                            places: 0,
                            certainty: 1.0,
                        });
                    }
                }
            }
        }
        for hit in all {
            let m = &self.objects[hit.object as usize];
            // The maker reports a failure: nobody goes on with the object.
            if hit.kept && m.told(hit.field) {
                continue;
            }
            let key = (m.origin.func, m.rec, hit.field);
            let new = self.weigh(hit);
            let better = best.get(&key).is_none_or(|old| {
                let (a, b) = (new.confidence(), old.confidence());
                a > b || a == b && new.hit.path.len() < old.hit.path.len()
            });
            if better {
                best.insert(key, new);
            }
        }
        let broken: BTreeSet<(u32, Mask)> = best.keys().map(|k| (k.1, k.2)).collect();
        for c in best.into_values() {
            self.report(c);
        }
        self.satisfied(&broken);
    }

    /// Records what readers rely on where nothing was found missing.
    fn satisfied(&mut self, broken: &BTreeSet<(u32, Mask)>) {
        let program = self.world.program;
        let mut makers: BTreeMap<u32, Vec<&Made>> = BTreeMap::new();
        for m in self.objects.iter().filter(|m| m.remains && !m.to_caller) {
            makers.entry(m.rec).or_default().push(m);
        }
        for (rec, makers) in makers {
            let shape = self.world.shape(rec);
            for i in 0..shape.fields.len().min(128) {
                let bit = 1 << i;
                if shape.judged & bit == 0 || broken.contains(&(rec, bit)) {
                    continue;
                }
                let readers = self.index.readers(&shape.name, &shape.fields[i]);
                let other = |p: &&Point| makers.iter().all(|m| m.at.func != p.func);
                let Some(&reader) = readers.iter().find(other) else {
                    continue;
                };
                let (good, bad): (Vec<&Made>, Vec<&Made>) =
                    makers.iter().partition(|m| m.unset & bit == 0);
                if good.is_empty() {
                    continue;
                }
                let field = name(&shape, bit);
                let a = self.assume(reader, &field);
                let mut ids = vec![];
                for m in good.iter().take(3) {
                    let id = self.id(m.at.func).to_string();
                    let text = format!("`{}` sets `{field}` in the object it makes", short(&id));
                    let mut g = Guarantee::new(
                        Family::ObjectState,
                        &id,
                        shared(&field),
                        state("set"),
                        text,
                    );
                    let made = format!("makes a `{}` and sets `{field}`", shape.name);
                    g.evidence.push(step(program, m.at, made));
                    g.confidence = 0.95;
                    ids.push(self.store.guarantee(g));
                }
                let status = match bad.is_empty() {
                    true => Status::Satisfied,
                    false => Status::Unknown,
                };
                self.store.settle(&a, &ids, status);
            }
        }
    }

    /// Records that a function relies on a field being set.
    fn assume(&mut self, at: Point, field: &str) -> String {
        let program = self.world.program;
        let reader = self.id(at.func).to_string();
        let mut a = Assumption::new(
            Family::ObjectState,
            &reader,
            shared(field),
            state("set"),
            format!(
                "`{}` assumes that whoever made the object set `{field}`",
                short(&reader)
            ),
            program.loc(at),
        );
        a.evidence
            .push(step(program, at, format!("reads `{field}`")));
        a.confidence = 0.95;
        self.store.assume(a)
    }

    fn report(&mut self, c: Candidate) {
        let program = self.world.program;
        let m = &self.objects[c.hit.object as usize];
        let shape: Rc<Shape> = self.world.shape(m.rec);
        let field = name(&shape, c.hit.field);
        let maker = self.id(m.origin.func).to_string();
        let reader = self.id(c.hit.at.func).to_string();
        let assumption = self.assume(c.hit.at, &field);
        let read = step(program, c.hit.at, format!("reads `{field}`"));
        let when = if c.surely { "never" } else { "not always" };
        let mut g = Guarantee::new(
            Family::ObjectState,
            &maker,
            shared(&field),
            state(if c.surely {
                "not set"
            } else {
                "not always set"
            }),
            format!(
                "`{}` {when} sets `{field}` in the object it makes",
                short(&maker)
            ),
        );
        let made = step(
            program,
            m.origin,
            format!("makes a `{}` in memory that is not cleared", shape.name),
        );
        g.evidence.push(made.clone());
        g.confidence = 0.95;
        let guarantee = self.store.guarantee(g);
        let mut f = Finding::new(
            Family::ObjectState,
            &assumption,
            vec![guarantee],
            &maker,
            format!(
                "`{}` {when} sets `{field}`, which `{}` reads",
                short(&maker),
                short(&reader)
            ),
            format!(
                "The memory still holds what was there before. `{}` finds the object and has no \
                 sign that `{field}` means nothing.",
                short(&reader)
            ),
        );
        f.cwe = Some(908);
        f.path.push(made);
        if m.origin != m.at {
            f.path.push(step(program, m.at, "gets the new object"));
        }
        let ways = c.hit.path.iter().filter(|p| **p != c.hit.at);
        for (p, i) in ways.zip(0..) {
            let note = match i {
                0 => format!("gives it away without `{field}`"),
                _ => "passes it on".to_string(),
            };
            f.path.push(step(program, *p, note));
        }
        f.path.push(read);
        for (name, value) in c.factors {
            f.factor(name, value);
        }
        if f.path.len() > 5 {
            let n = f.path.len() as i32 - 5;
            f.factor("length of the path", 0.97f64.powi(n));
        }
        self.store.report(f);
    }
}
