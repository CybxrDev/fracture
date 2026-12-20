//! State machines in the project: a field that is assigned and compared with a
//! few constants. Code that moves such a machine on, or does what others do
//! only in some states, should have looked at the state.

use super::beliefs::*;
use super::facts::*;
use crate::ir::*;
use crate::program::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Functions that look before they change the state, and their share.
const MIN_TESTERS: usize = 4;
/// Enough among the handlers of one table.
const MIN_SIBLINGS: usize = 3;
const MIN_SHARE: f64 = 0.7;
/// Handlers of a table that must look at the state at all, of those that work
/// with the object, before one that does something others guard is suspicious.
const MIN_HABIT: f64 = 0.6;
/// Functions that do the same thing after a look at the state.
const MIN_GUARDED: usize = 2;
/// Functions that enter a state from anywhere, before it counts as one that is.
const MIN_EXITS: usize = 3;
/// Larger tables hold unrelated functions.
const MAX_TABLE: usize = 400;

/// What is known about one state field.
#[derive(Default)]
struct Machine {
    assigned: BTreeSet<i64>,
    tested: BTreeSet<i64>,
    testers: BTreeSet<FnIdx>,
    /// Assignments of something that is not a constant.
    other: usize,
    constant: usize,
    /// States new and cleared objects have.
    initial: BTreeSet<i64>,
    /// Values some code requires before it does something.
    /// With the state it then moves on to, if that is what it does.
    required: Vec<(Ranges, Option<i64>)>,
}

impl Machine {
    fn is_one(&self) -> bool {
        let values = self.assigned.union(&self.tested).count();
        self.assigned.len() >= 2
            && self.tested.len() >= 2
            && values >= 3
            && self.testers.len() >= 2
            && self.other * 4 <= self.constant
    }

    /// Being in state `v` allows something: ending in it is progress.
    fn is_progress(&self, v: i64) -> bool {
        v != 0
            && !self.initial.contains(&v)
            && self.required.iter().any(|(r, next)| {
                // A range that new objects are in as well asks for nothing.
                let mut initial = self.initial.iter();
                *next != Some(v)
                    && r.contains(v)
                    && !r.contains(0)
                    && !initial.any(|i| r.contains(*i))
            })
    }
}

/// What is suspicious about code that ignores the state.
#[derive(Debug, Clone, PartialEq)]
pub enum Offence {
    /// Moves on to this state.
    Advance(i64),
    /// Does what others do in some states only.
    Act(Key),
}

pub struct Ignored {
    pub state: FieldId,
    pub offence: Offence,
    pub miss: Miss,
    /// Functions that look first, with an example each, out of `total`.
    pub held: BTreeMap<FnIdx, Point>,
    pub total: usize,
    /// The table whose handlers were compared.
    pub table: Option<String>,
    /// For [`Offence::Act`]: functions that guard the action, of how many.
    pub guarded: Option<(usize, usize)>,
}

/// Finds state fields and code that ignores them.
pub fn find(judge: &Judge, all: &BTreeMap<Key, Vec<Use>>) -> Vec<Ignored> {
    let (machines, setters) = machines(judge, all);
    let mut fields: BTreeSet<FieldId> = BTreeSet::new();
    let found = machines.iter().filter(|(_, m)| m.is_one());
    fields.extend(found.map(|(x, _)| *x));
    if fields.is_empty() {
        return vec![];
    }
    let exits = |x: &FieldId| {
        let mut found = exits(judge, all, *x);
        found.retain(|v| !machines[x].is_progress(*v));
        found
    };
    let states = fields.iter().map(|x| (*x, exits(x)));
    let states = judge.states.get_or_init(|| states.collect());
    let tables = tables(judge.program);
    let mut out = vec![];
    for x in fields {
        let m = &machines[&x];
        let own = all
            .range(Key::Write(x, Some(i64::MIN))..=Key::Write(x, Some(i64::MAX)))
            .filter_map(|(k, u)| match k {
                Key::Write(_, Some(v)) => Some((*v, &u[..])),
                _ => None,
            });
        let through = setters.get(&x).into_iter().flatten();
        let mut moves: BTreeMap<i64, Vec<Use>> = BTreeMap::new();
        for (v, uses) in own.chain(through.map(|(v, u)| (*v, &u[..]))) {
            if m.is_progress(v) && !states[&x].contains(&v) {
                moves.entry(v).or_default().extend(uses);
            }
        }
        let want = Want::Looked(x);
        let mut held: BTreeMap<FnIdx, Point> = BTreeMap::new();
        let mut misses: BTreeMap<FnIdx, (i64, Miss)> = BTreeMap::new();
        for (v, uses) in &moves {
            let (yes, no) = poll(judge, Key::Write(x, Some(*v)), uses.iter(), &want);
            // A state most code enters at any time, such as an error.
            if no.len() >= 2 && no.len() > yes.len() {
                continue;
            }
            // Nobody looks before entering this one: what is done for other
            // states says nothing about it. It may be where all begins.
            if yes.is_empty() {
                continue;
            }
            held.extend(yes);
            for (f, miss) in no {
                misses.entry(f).or_insert((*v, miss));
            }
        }
        held.retain(|f, _| !misses.contains_key(f));

        // Who works with the state at all, however they do it.
        let looks = |f: FnIdx| looks(judge, f, x);
        let mut habits: BTreeMap<usize, (BTreeMap<FnIdx, Point>, usize)> = BTreeMap::new();
        for (i, t) in tables.iter().enumerate() {
            let record = judge.names.field_name(x).0;
            let involved = t.members.iter().filter(|f| works_with(judge, **f, &record));
            let involved: Vec<FnIdx> = involved.copied().collect();
            let testers: BTreeMap<FnIdx, Point> = involved
                .iter()
                .filter_map(|f| Some((*f, looks(*f)?)))
                .collect();
            if testers.len() >= MIN_SIBLINGS {
                habits.insert(i, (testers, involved.len()));
            }
        }

        let total = held.len() + misses.len();
        let mut told: BTreeSet<FnIdx> = BTreeSet::new();
        for (f, (v, miss)) in misses {
            let sibling = habits
                .iter()
                .filter(|(i, _)| tables[**i].members.contains(&f));
            // Siblings that change nothing say nothing about changing it.
            let sibling = sibling
                .map(|(i, (testers, _))| {
                    let movers = tables[*i].members.iter();
                    let movers =
                        movers.filter(|g| moves.values().flatten().any(|u| u.at.func == **g));
                    (
                        i,
                        testers,
                        testers.len() + movers.filter(|g| !testers.contains_key(g)).count(),
                    )
                })
                .max_by_key(|(_, t, _)| t.len());
            let common = held.len() >= MIN_TESTERS && held.len() as f64 >= MIN_SHARE * total as f64;
            let by_table = sibling.filter(|(_, t, n)| t.len() as f64 >= MIN_SHARE * *n as f64);
            let (held, total, table) = match by_table {
                Some((i, t, n)) if !common || t.len() > held.len() => {
                    (t.clone(), n, Some(tables[*i].name.clone()))
                }
                _ if common => (held.clone(), total, None),
                _ => continue,
            };
            told.insert(f);
            out.push(Ignored {
                state: x,
                offence: Offence::Advance(v),
                miss,
                held,
                total,
                table,
                guarded: None,
            });
        }

        // Handlers that never look, and do what others guard.
        for (i, (testers, involved)) in &habits {
            if (testers.len() as f64) < MIN_HABIT * *involved as f64 {
                continue;
            }
            for f in &tables[*i].members {
                if testers.contains_key(f) || told.contains(f) || looks(*f).is_some() {
                    continue;
                }
                if let Some((key, miss, guarded)) = unguarded(judge, all, *f, x, &machines[&x]) {
                    told.insert(*f);
                    out.push(Ignored {
                        state: x,
                        offence: Offence::Act(key),
                        miss,
                        held: testers.clone(),
                        total: *involved,
                        table: Some(tables[*i].name.clone()),
                        guarded: Some(guarded),
                    });
                }
            }
        }
    }
    out
}

/// States that several functions enter without a condition on the state, and
/// more than have one.
fn exits(judge: &Judge, all: &BTreeMap<Key, Vec<Use>>, x: FieldId) -> BTreeSet<i64> {
    let writes = all.range(Key::Write(x, Some(i64::MIN))..=Key::Write(x, Some(i64::MAX)));
    let mut out = BTreeSet::new();
    for (key, uses) in writes {
        let Key::Write(_, Some(v)) = key else {
            continue;
        };
        let mut looked: BTreeMap<FnIdx, bool> = BTreeMap::new();
        for u in uses {
            let facts = judge.facts(u.at.func);
            if u.base
                .is_some_and(|b| facts.fresh.iter().any(|p| b.is_within(p)))
            {
                continue;
            }
            let here = |i: &u32| &facts.facts[*i as usize].what;
            // What the function has set before, it knows.
            if u.known.iter().any(|(i, _)| *here(i) == Known::Set(x)) {
                continue;
            }
            let look = u.known.iter().any(|(i, must)| {
                *must
                    && match here(i) {
                        // Not being there yet is no condition for going there.
                        Known::Is(Topic::Field(y, _), r) => {
                            *y == x && single(&r.complement()) != Some(*v)
                        }
                        // A question asked through a function.
                        Known::Is(Topic::Result(g, i), _) => {
                            judge.traits(*g, *i).is_some_and(|t| has(&t.tests, x))
                        }
                        _ => false,
                    }
            });
            *looked.entry(u.at.func).or_default() |= look;
        }
        let without = looked.values().filter(|l| !**l).count();
        if without >= MIN_EXITS && without * 2 > looked.len() {
            out.insert(*v);
        }
    }
    out
}

type Moves<'a> = HashMap<FieldId, BTreeMap<i64, Vec<Use<'a>>>>;

/// Collects how every integer field is assigned and compared, and the calls
/// that assign one through a function.
fn machines<'a>(
    judge: &Judge<'a>,
    all: &BTreeMap<Key, Vec<Use<'a>>>,
) -> (BTreeMap<FieldId, Machine>, Moves<'a>) {
    let mut out: BTreeMap<FieldId, Machine> = BTreeMap::new();
    let mut through: Moves = HashMap::new();
    let mut set_by: BTreeSet<(FnIdx, FieldId)> = BTreeSet::new();
    for (f, _) in judge.program.functions() {
        for (_, x, _) in &judge.summaries.get(f).setters {
            set_by.insert((f, *x));
        }
    }
    for (key, uses) in all {
        let Key::Write(x, v) = key else { continue };
        let int = field_type(judge.program, judge.names, *x).is_some_and(|t| t.kind == TyKind::Int);
        if !int {
            continue;
        }
        let m = out.entry(*x).or_default();
        for u in uses {
            match v {
                Some(v) => {
                    m.constant += 1;
                    m.assigned.insert(*v);
                    let fresh = &judge.facts(u.at.func).fresh;
                    if u.base.is_some_and(|b| fresh.iter().any(|p| b.is_within(p))) {
                        m.initial.insert(*v);
                    }
                }
                None if set_by.contains(&(u.at.func, *x)) => {}
                None => m.other += 1,
            }
        }
    }
    for (f, _) in judge.program.functions() {
        let facts = judge.facts(f);
        for x in &facts.facts {
            let Known::Is(Topic::Field(y, None), r) = &x.what else {
                continue;
            };
            let Some(m) = out.get_mut(y) else { continue };
            if let Some(v) = single(r).or_else(|| single(&r.complement())) {
                m.tested.insert(v);
                m.testers.insert(f);
            }
        }
        // Leaving again when a state is found asks for nothing: something must
        // be done to the object where it holds.
        let mut require = |known: &KnownFacts, next: &dyn Fn(FieldId) -> Option<Option<i64>>| {
            for (i, _) in known.iter().filter(|k| k.1) {
                let Known::Is(Topic::Field(y, None), r) = &facts.facts[*i as usize].what else {
                    continue;
                };
                let (Some(m), Some(next)) = (out.get_mut(y), next(*y)) else {
                    continue;
                };
                let new = (r.clone(), next);
                if !r.contains(0) && !m.required.contains(&new) && m.required.len() < 64 {
                    m.required.push(new);
                }
            }
        };
        for e in &facts.events {
            if let Key::Write(x, v) = e.key {
                require(&e.known, &|y| Some(v.filter(|_| x == y)));
            }
        }
        for c in &facts.calls {
            let site = judge.program.calls().site(c.at);
            for t in site.into_iter().flat_map(|s| s.callees()) {
                let g = judge.names.func(&t.func);
                let args = 0..c.args.len() as u32;
                let written = args.filter_map(|i| Some(&judge.traits(g, i)?.writes));
                if !written.clone().any(|w| !w.is_empty()) {
                    continue;
                }
                let setters = t.func.def().map(|g| &judge.summaries.get(g).setters);
                require(&c.known, &|y| {
                    if !written.clone().any(|w| has(w, y)) {
                        return Some(None);
                    }
                    // It moves on itself; to where is only known of setters.
                    let (_, _, j) = setters?.iter().find(|s| s.1 == y)?;
                    Some(Some(c.args.get(*j as usize)?.constant?))
                });
            }
        }
        for c in &facts.calls {
            let site = judge.program.calls().site(c.at);
            for t in site.into_iter().flat_map(|s| s.callees()) {
                let Some(g) = t.func.def() else { continue };
                for (i, x, j) in &judge.summaries.get(g).setters {
                    let base = c.args.get(*i as usize).and_then(|a| a.object.as_ref());
                    let v = c.args.get(*j as usize).and_then(|a| a.constant);
                    let (Some(base), Some(v)) = (base, v) else {
                        continue;
                    };
                    let Some(m) = out.get_mut(x) else { continue };
                    m.constant += 1;
                    m.assigned.insert(v);
                    if facts.fresh.iter().any(|p| base.is_within(p)) {
                        m.initial.insert(v);
                    }
                    let to = through.entry(*x).or_default().entry(v).or_default();
                    to.push(Use {
                        at: c.at,
                        base: Some(base),
                        value: None,
                        known: &c.known,
                        within: None,
                    });
                }
            }
        }
    }
    (out, through)
}

/// Where a function, or what it gives an object to, tests this field.
fn looks(judge: &Judge, f: FnIdx, x: FieldId) -> Option<Point> {
    let facts = judge.facts(f);
    let tests = |k: &Known| match k {
        Known::Is(Topic::Field(y, _), _) | Known::Looked(Topic::Field(y, _)) => *y == x,
        Known::Called(g, i) => judge.traits(*g, *i).is_some_and(|t| has(&t.tests, x)),
        _ => false,
    };
    facts.facts.iter().any(|k| tests(&k.what)).then(|| {
        // The first thing done after the look, else the start.
        let after = facts.events.iter().find(|e| {
            let mut known = e.known.iter();
            known.any(|(i, _)| tests(&facts.facts[*i as usize].what))
        });
        after.map_or(
            Point {
                func: f,
                block: judge.program.func(f).entry,
                stmt: 0,
            },
            |e| e.at,
        )
    })
}

/// Whether a function uses objects of this type.
fn works_with(judge: &Judge, f: FnIdx, record: &str) -> bool {
    let facts = judge.facts(f);
    let of = |x: FieldId| *judge.names.field_name(x).0 == *record;
    let topic = |t: &Topic| matches!(t, Topic::Field(x, _) if of(*x));
    facts.facts.iter().any(|k| match &k.what {
        Known::Is(t, _) | Known::Looked(t) => topic(t),
        Known::Set(x) => of(*x),
        _ => false,
    }) || facts.events.iter().any(|e| match e.key {
        Key::Follow(x) | Key::Read(x) | Key::Write(x, _) => of(x),
        Key::Call(..) => false,
    })
}

/// Something `f` does that others do only after a look at the state.
fn unguarded(
    judge: &Judge,
    all: &BTreeMap<Key, Vec<Use>>,
    f: FnIdx,
    x: FieldId,
    m: &Machine,
) -> Option<(Key, Miss, (usize, usize))> {
    let facts = judge.facts(f);
    let mut keys: BTreeSet<Key> = BTreeSet::new();
    keys.extend(
        facts
            .events
            .iter()
            .map(|e| e.key)
            .filter(|k| matches!(k, Key::Write(y, _) if *y != x)),
    );
    for c in &facts.calls {
        let site = judge.program.calls().site(c.at);
        for t in site.into_iter().flat_map(|s| s.callees()) {
            let g = judge.names.func(&t.func);
            for i in 0..c.args.len() as u32 {
                // It must have some effect, and not look itself.
                let t = judge.traits(g, i);
                if t.is_some_and(|t| !t.writes.is_empty() && !has(&t.tests, x)) {
                    keys.insert(Key::Call(g, i));
                }
            }
        }
    }
    let want = Want::Looked(x);
    let mut best: Option<(Key, Miss, (usize, usize))> = None;
    for key in keys {
        let Some(uses) = all.get(&key) else { continue };
        // Guarded means that the state was found to be one that allows it.
        let (held, mut misses) = poll(judge, key, uses.iter(), &want);
        let real = held.keys().filter(|g| {
            let mut here = uses.iter().filter(|u| u.at.func == **g);
            here.any(|u| {
                u.known.iter().any(|(i, _)| {
                    let what = &judge.facts(u.at.func).facts[*i as usize].what;
                    matches!(what, Known::Is(Topic::Field(y, _), r)
                        if *y == x && m.required.iter().any(|q| q.0 == *r))
                })
            })
        });
        let real = real.count();
        let total = held.len() + misses.len();
        let Some(miss) = misses.remove(&f) else {
            continue;
        };
        let better = best.as_ref().is_none_or(|(_, _, (n, _))| *n < real);
        if real >= MIN_GUARDED && real as f64 >= MIN_HABIT * total as f64 && better {
            best = Some((key, miss, (real, total)));
        }
    }
    best
}

struct Table {
    name: String,
    members: BTreeSet<FnIdx>,
}

/// Functions that are kept in the same place, or that one call through a
/// pointer may reach.
fn tables(program: &Program) -> Vec<Table> {
    let mut sets: BTreeMap<BTreeSet<FnIdx>, String> = BTreeMap::new();
    let mut add = |name: String, members: BTreeSet<FnIdx>| {
        if (MIN_SIBLINGS + 1..=MAX_TABLE).contains(&members.len()) {
            sets.entry(members).or_insert(name);
        }
    };
    let mut fields: BTreeMap<(&str, &str), BTreeSet<FnIdx>> = BTreeMap::new();
    for g in program.globals() {
        let mut whole = BTreeSet::new();
        for i in &g.init_funcs {
            let Some(f) = program.find(&i.func) else {
                continue;
            };
            whole.insert(f);
            if let (Some(r), Some(x)) = (&i.record, &i.field) {
                fields.entry((r, x)).or_default().insert(f);
            }
        }
        add(format!("`{}`", expr::short(&g.id)), whole);
    }
    for ((r, x), members) in fields {
        add(format!("`{r}.{x}`"), members);
    }
    for (f, func) in program.functions() {
        for site in program.calls().sites_in(f) {
            let by_pointer = site.targets.iter().filter(|t| t.via == Via::Pointer);
            let members: BTreeSet<FnIdx> = by_pointer.filter_map(|t| t.func.def()).collect();
            if members.len() > MIN_SIBLINGS {
                add(format!("the pointers `{}` calls", func.name), members);
            }
        }
    }
    let tables = sets.into_iter();
    tables
        .map(|(members, name)| Table { name, members })
        .collect()
}
