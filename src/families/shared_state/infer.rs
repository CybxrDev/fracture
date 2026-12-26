//! Which lock protects which field, judged from how it is used.

use super::basics::{asserts, certain, leads_to};
use super::locks::*;
use super::track::*;
use crate::ir::Name;
use crate::program::*;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt;
use std::rc::Rc;

/// Uses under the lock needed before a rule is inferred, and by how many
/// functions.
const MIN_HELD: usize = 3;
const MIN_FUNCTIONS: usize = 2;
/// Share of the uses that must hold the lock.
const MIN_SHARE: f64 = 0.6;
/// Locks passed down to one function by its callers, and in how many steps
/// from an object: beyond this only names are kept.
const MAX_OFFERED: usize = 16;
const MAX_PATH: usize = 8;
/// How many callers up to look for a lock. Longer chains explain nothing.
const MAX_CALLERS: usize = 24;

/// A lock as seen from the object it protects.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Shape {
    /// Reached from the object itself: inside it, or through a pointer in it.
    Own(Vec<Proj>, Name),
    Global(Place),
    /// This field of some object that could not be related.
    Named(Name),
}

impl fmt::Display for Shape {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Shape::Own(_, n) | Shape::Named(n) => f.write_str(n),
            Shape::Global(p) => write!(f, "{p}"),
        }
    }
}

/// Part of the object itself, not of another it leads to.
fn direct(steps: &[Proj]) -> bool {
    steps.iter().all(|s| matches!(s, Proj::Field { .. }))
}

/// How an access lacks the lock.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum How {
    Never,
    Released,
    SomePaths,
    /// Changes the object holding the lock only for reading.
    Shared,
    OtherObject,
    /// Most callers hold it, but not this one.
    Caller,
}

pub struct Miss<'a> {
    pub access: &'a Access,
    pub how: How,
    /// Where the lock was released.
    pub left: Option<Point>,
    /// Where the same function takes it after the access.
    pub taken_later: Option<Point>,
    /// The function has the lock elsewhere.
    takes: bool,
    /// Calls from the function to blame to the access, outermost first.
    pub chain: Vec<Point>,
    pub certainty: f64,
}

impl Miss<'_> {
    /// The access is next to code that holds the lock.
    pub fn near(&self) -> bool {
        self.takes || self.how == How::Released || self.how == How::SomePaths
    }

    pub fn describe(&self) -> &'static str {
        match self.how {
            How::Released => "released before in the same function",
            How::Shared => "the lock is held only for reading",
            How::SomePaths => "released before on some paths",
            How::OtherObject => "the lock of another object is held",
            How::Caller => "other callers hold the lock",
            How::Never if self.taken_later.is_some() => "the same function takes the lock later",
            How::Never if self.takes => "the same function takes the lock elsewhere",
            How::Never => "the function never takes the lock",
        }
    }
}

/// An inferred rule: `lock` protects `key`.
pub struct Rule<'a> {
    pub key: &'a Key,
    pub lock: Shape,
    pub held: Vec<&'a Access>,
    pub misses: Vec<Miss<'a>>,
    /// Uses with and without the lock. A use in a helper counts once for each
    /// caller that decides about the lock.
    pub count: usize,
    pub missed: usize,
}

/// The lock an access needs, spelled in one function.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum Lock {
    At(Place),
    Named(Name),
}

/// What callers are asked.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Need {
    lock: Lock,
    /// The parameter that is the object used.
    object: Option<u32>,
    writes: bool,
    /// Nothing in the function has started threads, so the caller decides
    /// whether any are running.
    early: bool,
}

/// What callers answered.
#[derive(Debug, Default)]
struct Answer {
    holders: BTreeSet<FnIdx>,
    /// Calls that leave the lock out, outermost first, with their certainty.
    missing: Vec<(Vec<Point>, f64)>,
    unclear: bool,
    exempt: bool,
}

struct Caller {
    func: FnIdx,
    call: usize,
    callback: bool,
    once: bool,
    certainty: f64,
}

pub struct Rules<'a> {
    program: &'a Program,
    pub names: &'a Names<'a>,
    facts: &'a [Facts],
    threads: bool,
    callers: HashMap<FnIdx, Vec<Caller>>,
    /// Locks some caller holds, spelled in the function called.
    offered: HashMap<FnIdx, BTreeSet<LockName>>,
    /// Names of locks that some function both takes and releases. Others are
    /// signals, such as a semaphore that counts items.
    paired: HashSet<Name>,
    answers: RefCell<HashMap<(FnIdx, Need), Rc<Answer>>>,
    /// How many callers up the current question is.
    depth: Cell<usize>,
    certain: RefCell<HashMap<(FnIdx, u32, BTreeSet<u32>), bool>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum LockName {
    At(Place),
    Named(Name),
}

impl<'a> Rules<'a> {
    pub fn new(
        program: &'a Program,
        names: &'a Names<'a>,
        facts: &'a [Facts],
        threads: bool,
    ) -> Rules<'a> {
        let mut callers: HashMap<FnIdx, Vec<Caller>> = HashMap::new();
        for (f, _) in program.functions() {
            for (i, h) in facts[f.0 as usize].calls.iter().enumerate() {
                let Some(site) = program.calls().site(h.at) else {
                    continue;
                };
                let mut models = site.callees().filter_map(|t| program.model(&t.func));
                let once = models.any(|m| m.once);
                for t in &site.targets {
                    let Some(g) = t.func.def() else { continue };
                    callers.entry(g).or_default().push(Caller {
                        func: f,
                        call: i,
                        callback: t.via == Via::Callback,
                        once: once && t.via == Via::Callback,
                        certainty: t.confidence,
                    });
                }
            }
        }
        let paired = facts
            .iter()
            .flat_map(|f| &f.paired)
            .filter_map(|l| names.lock(l))
            .collect();
        let mut out = Rules {
            program,
            names,
            facts,
            threads,
            callers,
            offered: HashMap::new(),
            paired,
            answers: RefCell::default(),
            depth: Cell::default(),
            certain: RefCell::default(),
        };
        out.offer();
        out
    }

    fn facts(&self, f: FnIdx) -> &'a Facts {
        &self.facts[f.0 as usize]
    }

    /// Passes held locks down to the functions called with them.
    fn offer(&mut self) {
        let mut calls: HashMap<FnIdx, Vec<(FnIdx, usize, bool)>> = HashMap::new();
        for (g, cs) in &self.callers {
            for c in cs {
                calls
                    .entry(c.func)
                    .or_default()
                    .push((*g, c.call, c.callback));
            }
        }
        let mut todo: BTreeSet<FnIdx> = calls.keys().copied().collect();
        while let Some(f) = todo.pop_last() {
            let mut out: Vec<(FnIdx, LockName)> = vec![];
            let from_above = self.offered.get(&f);
            for (g, call, callback) in calls.get(&f).into_iter().flatten() {
                let h = &self.facts(f).calls[*call];
                let args: &[Argument] = if *callback { &[] } else { &h.args };
                let pass = |l: &Place, out: &mut Vec<(FnIdx, LockName)>| {
                    for (a, i) in args.iter().zip(0..) {
                        let Some(p) = self.program.func(*g).params.get(i) else {
                            break;
                        };
                        let Some(rest) = a.object.as_ref().and_then(|o| l.strip_prefix(o)) else {
                            continue;
                        };
                        if rest.len() < MAX_PATH {
                            let root = Root::Param(p.name);
                            let mut q = Place::var(root).then(Proj::Deref);
                            q.path.extend_from_slice(rest);
                            out.push((*g, LockName::At(q)));
                        }
                    }
                    if l.is_global() {
                        out.push((*g, LockName::At(l.clone())));
                    }
                    out.extend(self.names.lock(l).map(|n| (*g, LockName::Named(n))));
                };
                for l in held(&h.locks).into_keys() {
                    pass(l, &mut out);
                }
                let gone = |l: &Place| h.locks.get(l).is_some_and(|x| !x.is_held());
                for l in from_above.into_iter().flatten() {
                    match l {
                        LockName::At(l) if !gone(l) => pass(l, &mut out),
                        LockName::At(_) => {}
                        LockName::Named(n) => out.push((*g, LockName::Named(*n))),
                    }
                }
            }
            for (g, l) in out {
                let slot = self.offered.entry(g).or_default();
                if slot.len() < MAX_OFFERED && slot.insert(l) && calls.contains_key(&g) {
                    todo.insert(g);
                }
            }
        }
    }

    /// The rule for every field that has one.
    pub fn all(&self) -> Vec<Rule<'a>> {
        let mut by_key: BTreeMap<&Key, Vec<&Access>> = BTreeMap::new();
        for f in self.facts {
            for a in &f.accesses {
                by_key.entry(&a.key).or_default().push(a);
            }
        }
        let rules = by_key.into_iter().filter_map(|(k, all)| self.infer(k, all));
        rules.collect()
    }

    fn infer(&self, key: &'a Key, all: Vec<&'a Access>) -> Option<Rule<'a>> {
        if all.iter().any(|a| a.mode == Mode::Atomic) {
            return None;
        }
        // A lock is used without holding another: that is its purpose.
        let lock = self.names.lock(&all[0].place);
        if lock.is_some_and(|n| self.paired.contains(&n)) {
            return None;
        }
        if self.names.ty(&all[0].place).is_some_and(|t| t.atomic) {
            return None;
        }
        let visible: Vec<&Access> = all
            .into_iter()
            .filter(|a| !a.private && a.phase != Phase::Joined)
            .collect();
        let mut votes: BTreeMap<Shape, usize> = BTreeMap::new();
        for a in &visible {
            for s in self.shapes(a) {
                *votes.entry(s).or_default() += 1;
            }
        }
        let mut votes: Vec<(Shape, usize)> = votes
            .into_iter()
            .filter(|(s, _)| self.is_paired(s))
            .collect();
        votes.sort_by_key(|(_, n)| std::cmp::Reverse(*n));
        // Whoever holds a lock that every change holds is safe, even if most
        // hold another one too.
        let guards = self.held_by_all_changes(&visible);
        let mut best: Option<(usize, Rule)> = None;
        for (lock, _) in votes.into_iter().take(4) {
            // An exact relation is worth more than a name.
            let worth = if matches!(lock, Shape::Own(..)) { 2 } else { 1 };
            if let Some(r) = self.judge(key, &visible, lock, &guards) {
                let worth = r.count * worth;
                if best.as_ref().is_none_or(|(w, _)| *w < worth) {
                    best = Some((worth, r));
                }
            }
        }
        best.map(|(_, r)| r)
    }

    /// Locks in the object itself that are held wherever it is changed.
    fn held_by_all_changes(&self, uses: &[&'a Access]) -> BTreeSet<Shape> {
        let changes: Vec<&'a Access> = uses
            .iter()
            .copied()
            .filter(|a| a.mode == Mode::Write)
            .collect();
        let own = |s: &Shape| matches!(s, Shape::Own(d, _) if direct(d)) && self.is_paired(s);
        let mut all: BTreeSet<Shape> = changes.iter().flat_map(|a| self.shapes(a)).collect();
        all.retain(|s| {
            let safe = |a: &&'a Access| self.holds(a, s) || self.check(a, s).is_none();
            own(s) && changes.iter().any(|a| self.holds(a, s)) && changes.iter().all(safe)
        });
        all
    }

    /// The lock is held at this use, for certain.
    fn holds(&self, a: &'a Access, lock: &Shape) -> bool {
        let who = self.check(a, lock);
        who.is_some_and(|(holders, misses)| !holders.is_empty() && misses.is_empty())
    }

    fn is_paired(&self, s: &Shape) -> bool {
        match s {
            Shape::Own(_, n) | Shape::Named(n) => self.paired.contains(n),
            Shape::Global(p) => self.names.lock(p).is_none_or(|n| self.paired.contains(&n)),
        }
    }

    /// Locks that are or may be held at an access, seen from the object.
    fn shapes(&self, a: &Access) -> BTreeSet<Shape> {
        let object = a.object();
        let mut out = BTreeSet::new();
        let mut add = |l: &Place| {
            let name = self.names.lock(l);
            let down = l.strip_prefix(&object).filter(|d| !d.is_empty());
            if let (Some(down), Some(n)) = (down, &name) {
                out.insert(Shape::Own(down.to_vec(), *n));
            }
            if l.is_global() {
                out.insert(Shape::Global(l.clone()));
            }
            out.extend(name.map(Shape::Named));
        };
        for l in held(&a.locks).into_keys() {
            add(l);
        }
        let mut named = vec![];
        for l in self.offered.get(&a.at.func).into_iter().flatten() {
            match l {
                LockName::At(l) => add(l),
                LockName::Named(n) => named.push(Shape::Named(*n)),
            }
        }
        out.extend(named);
        out
    }

    /// Checks every use against one lock.
    fn judge(
        &self,
        key: &'a Key,
        uses: &[&'a Access],
        lock: Shape,
        guards: &BTreeSet<Shape>,
    ) -> Option<Rule<'a>> {
        let mut rule = Rule {
            key,
            lock,
            held: vec![],
            misses: vec![],
            count: 0,
            missed: 0,
        };
        let line = |a: &Access| self.program.loc(a.at).line;
        let mut held: BTreeSet<(FnIdx, FnIdx, u32)> = BTreeSet::new();
        let mut missed: BTreeSet<(FnIdx, FnIdx, u32)> = BTreeSet::new();
        let mut written = false;
        let mut changed_by_holder = false;
        for a in uses {
            let Some((holders, misses)) = self.check(a, &rule.lock) else {
                continue;
            };
            let guarded = |a| guards.iter().any(|g| *g != rule.lock && self.holds(a, g));
            if holders.is_empty() && !misses.is_empty() && guarded(a) {
                continue;
            }
            let misses = match !misses.is_empty() && self.only_asserted(a, uses) {
                true if holders.is_empty() => continue,
                true => vec![],
                false => misses,
            };
            written |= a.mode == Mode::Write;
            changed_by_holder |= a.mode == Mode::Write && holders.contains(&a.at.func);
            if !holders.is_empty() {
                rule.held.push(a);
            }
            held.extend(holders.into_iter().map(|h| (h, a.at.func, line(a))));
            for m in misses {
                let blamed = m.chain.first().map_or(a.at.func, |c| c.func);
                missed.insert((blamed, a.at.func, line(a)));
                rule.misses.push(m);
            }
        }
        rule.count = held.len();
        rule.missed = missed.len();
        let functions: BTreeSet<FnIdx> = held.iter().map(|(h, ..)| *h).collect();
        let share = rule.count as f64 / (rule.count + rule.missed).max(1) as f64;
        // Callers of a helper may hold a lock that has nothing to do with what
        // the helper touches. A lock in some other object needs functions that
        // take it and use the data themselves.
        let own_use = held.iter().filter(|(h, user, _)| h == user);
        let users: BTreeSet<FnIdx> = own_use.map(|(h, ..)| *h).collect();
        if matches!(rule.lock, Shape::Named(_)) && users.len() < MIN_FUNCTIONS {
            return None;
        }
        // The same goes for a lock of the whole program. If the data is one
        // object of the whole program too, helpers may leave the lock to those
        // who call them, but not to somebody further away.
        if matches!(rule.lock, Shape::Global(_)) {
            let is_one = |a: &&Access| !a.place.is_indirect() && a.place.is_global();
            let one = rule.held.iter().all(is_one);
            held.retain(|(h, user, _)| h == user || one && self.calls_directly(*h, *user));
            let near: BTreeSet<FnIdx> = held.iter().map(|(h, ..)| *h).collect();
            let mut changes = rule.held.iter().filter(|a| a.mode == Mode::Write);
            if near.len() < MIN_FUNCTIONS
                || (held.len() as f64) < MIN_SHARE * (held.len() + rule.missed) as f64
                || !changes.any(|a| held.iter().any(|(_, user, _)| *user == a.at.func))
                || self.holds_another(&rule)
            {
                return None;
            }
        }
        // Reading a field while busy with something else that has a lock does
        // not make it the field's lock.
        let elsewhere = match &rule.lock {
            Shape::Named(_) if !changed_by_holder => return None,
            Shape::Named(_) => true,
            Shape::Own(down, _) => !direct(down),
            Shape::Global(_) => false,
        };
        if elsewhere && self.has_other_lock(key, &rule) {
            return None;
        }
        (written
            && rule.count >= MIN_HELD
            && functions.len() >= MIN_FUNCTIONS
            && share >= MIN_SHARE)
            .then_some(rule)
    }

    fn calls_directly(&self, caller: FnIdx, f: FnIdx) -> bool {
        let callers = self.callers.get(&f).into_iter().flatten();
        callers.into_iter().any(|c| c.func == caller)
    }

    /// Most of those who have the lock from their callers take another one of
    /// the whole program themselves.
    fn holds_another(&self, rule: &Rule) -> bool {
        let Shape::Global(lock) = &rule.lock else {
            return false;
        };
        let other = |a: &&&Access| {
            let mut locks = held(&a.locks).into_keys();
            locks.any(|l| l != lock && l.is_global() && self.is_paired(&Shape::Global(l.clone())))
                && !held(&a.locks).into_keys().any(|l| l == lock)
        };
        2 * rule.held.iter().filter(other).count() > rule.held.len()
    }

    /// The value read only decides whether to abort.
    pub fn is_asserted(&self, a: &Access) -> bool {
        let block = &self.program.func(a.at.func).blocks[a.at.block as usize];
        a.mode == Mode::Tested
            && a.at.stmt as usize >= block.stmts.len()
            && asserts(self.program, a.at.func, a.at.block)
    }

    /// The value read only decides whether to abort, and nothing is done on the
    /// strength of it.
    fn only_asserted(&self, a: &Access, uses: &[&Access]) -> bool {
        self.is_asserted(a)
            && !uses.iter().any(|w| {
                w.mode == Mode::Write
                    && w.at.func == a.at.func
                    && leads_to(self.program, a.at, w.at)
            })
    }

    /// Some change without this lock holds another that explains it: one in
    /// the object itself, or, if the field links objects into lists, the lock
    /// of another list.
    fn has_other_lock(&self, key: &Key, rule: &Rule) -> bool {
        let links = |a: &Access| {
            let ty = self.names.ty(&a.place);
            let to = ty.and_then(|t| t.elem.as_ref()?.record.as_ref());
            to.is_some_and(|r| **r == *key.owner)
        };
        let other = |a: &Access| {
            let mut locks = held(&a.locks).into_keys();
            locks.any(|l| {
                let within = l.strip_prefix(&a.object());
                let own = within.is_some_and(|d| !d.is_empty() && direct(d));
                let n = self.names.lock(l);
                (own || links(a))
                    && n.is_some_and(|n| self.paired.contains(&n) && *n != *rule.lock.to_string())
            })
        };
        let mut misses = rule.misses.iter().map(|m| m.access);
        misses.any(|a| a.mode == Mode::Write && other(a))
    }

    /// Who holds the lock at one use, and who does not. `None` if the use
    /// needs no lock or nothing can be said.
    fn check(&self, a: &'a Access, lock: &Shape) -> Option<(Vec<FnIdx>, Vec<Miss<'a>>)> {
        let f = a.at.func;
        let facts = self.facts(f);
        let object = a.object();
        let need = match lock {
            Shape::Own(down, _) => {
                let mut p = object.clone();
                p.path.extend_from_slice(down);
                Lock::At(p)
            }
            Shape::Global(p) => Lock::At(p.clone()),
            Shape::Named(n) => Lock::Named(*n),
        };
        if self.sets_up(a.at, a.published, &need) || self.is_doomed(a.at, &object) {
            return None;
        }
        if let Lock::At(p) = &need {
            // The lock itself is put in place here.
            let mut writes = facts.accesses.iter().filter(|w| w.mode == Mode::Write);
            if writes.any(|w| w.place.path.len() > a.object && p.is_within(&w.place)) {
                return None;
            }
        }
        let writes = a.mode == Mode::Write;
        let miss = |how, left, chain, certainty| {
            let mut takes = facts.takes.iter().filter(|(_, l)| match &need {
                Lock::At(p) => l == p,
                Lock::Named(n) => self.names.lock(l).as_ref() == Some(n),
            });
            Miss {
                access: a,
                how,
                left,
                takes: takes.clone().next().is_some(),
                taken_later: takes
                    .find(|(at, _)| leads_to(self.program, a.at, *at))
                    .map(|(at, _)| *at),
                chain,
                certainty,
            }
        };
        let sole = |how, left| Some((vec![], vec![miss(how, left, vec![], 1.0)]));
        match self.local(&a.locks, &need, writes) {
            Local::Held => Some((vec![f], vec![])),
            Local::Shared => sole(How::Shared, None),
            Local::Released(at) => sole(How::Released, at),
            Local::Partly(at) => sole(How::SomePaths, at),
            Local::Unclear => None,
            Local::OtherObject => sole(How::OtherObject, None),
            Local::Untouched => {
                let answer = self.ask(
                    f,
                    &Need {
                        lock: need.clone(),
                        object: self.param_object(f, &object),
                        writes,
                        early: a.phase == Phase::AsCaller,
                    },
                );
                if !answer.holders.is_empty() {
                    let misses = answer.missing.iter();
                    let misses = misses.map(|(c, p)| miss(How::Caller, None, c.clone(), *p));
                    return Some((answer.holders.iter().copied().collect(), misses.collect()));
                }
                match !answer.missing.is_empty() {
                    true => sole(How::Never, None),
                    false => None,
                }
            }
        }
    }

    /// The parameter whose object this is.
    fn param_object(&self, f: FnIdx, object: &Place) -> Option<u32> {
        match (&object.root, &object.path[..]) {
            (Root::Param(n), [Proj::Deref]) => self.program.param_index(f, n),
            _ => None,
        }
    }

    /// The lock was initialised before, or is certain to be destroyed (or
    /// initialised) after this point, so nobody else is using the object.
    /// Once others can find the object, only the time before counts.
    fn sets_up(&self, at: Point, published: bool, lock: &Lock) -> bool {
        let points: Vec<Point> = self
            .facts(at.func)
            .sets_up
            .iter()
            .filter(|(_, l)| match lock {
                Lock::At(p) => p.is_within(l),
                Lock::Named(n) => self.names.lock(l).as_ref() == Some(n),
            })
            .map(|(x, _)| *x)
            .collect();
        !published && points.iter().any(|x| leads_to(self.program, *x, at))
            || self.always_reaches(at, &points, None)
    }

    /// The object is certain to be freed later in the same function.
    fn is_doomed(&self, at: Point, object: &Place) -> bool {
        let [Proj::Deref] = object.path[..] else {
            return false;
        };
        let pointer = Place::var(object.root);
        let frees = self.facts(at.func).frees.iter();
        let points: Vec<Point> = frees
            .filter(|(_, p)| *p == pointer)
            .map(|(x, _)| *x)
            .collect();
        self.always_reaches(at, &points, Some(&pointer))
    }

    /// Whether all runs from `at` on pass one of `points`, except those where
    /// `pointer` is NULL.
    fn always_reaches(&self, at: Point, points: &[Point], pointer: Option<&Place>) -> bool {
        if points.is_empty() {
            return false;
        }
        let blocks: BTreeSet<u32> = points.iter().map(|x| x.block).collect();
        points
            .iter()
            .any(|x| x.block == at.block && x.stmt >= at.stmt)
            || *self
                .certain
                .borrow_mut()
                .entry((at.func, at.block, blocks.clone()))
                .or_insert_with(|| certain(self.program, at.func, at.block, &blocks, pointer))
    }

    /// What a function itself knows about a lock at some point.
    fn local(&self, locks: &Locks, lock: &Lock, writes: bool) -> Local {
        let judged = |h: &Hold| match h.judge() {
            Judged::Untouched => Local::Untouched,
            Judged::Held { shared: true } if writes => Local::Shared,
            Judged::Held { .. } => Local::Held,
            Judged::Released(at) => Local::Released(at),
            Judged::Partly(at) => Local::Partly(at),
            Judged::Unclear => Local::Unclear,
        };
        match lock {
            Lock::At(p) => {
                if let Some(h) = locks.get(p) {
                    return judged(h);
                }
                if !locks.iter().any(|(_, h)| h.may_be_held()) {
                    return Local::Untouched;
                }
                let name = self.names.lock(p);
                let mut same = locks
                    .iter()
                    .filter(|(l, h)| h.may_be_held() && self.names.lock(l) == name)
                    .peekable();
                if name.is_none() || same.peek().is_none() {
                    return Local::Untouched;
                }
                // Two parameters are two objects; anything else may be one.
                let apart = |l: &Place| matches!((&l.root, &p.root), (Root::Param(a), Root::Param(b)) if a != b);
                match same.all(|(l, _)| apart(l)) {
                    true => Local::OtherObject,
                    false => Local::Unclear,
                }
            }
            Lock::Named(n) => {
                let same = locks
                    .iter()
                    .filter(|(l, _)| self.names.lock(l).as_ref() == Some(n));
                let states: Vec<Local> = same.map(|(_, h)| judged(h)).collect();
                let first = [Local::Held, Local::Unclear, Local::Shared];
                let held = first.into_iter().find(|s| states.contains(s));
                held.or(states.first().copied()).unwrap_or(Local::Untouched)
            }
        }
    }

    /// Whether the callers of `f` hold what it needs.
    fn ask(&self, f: FnIdx, need: &Need) -> Rc<Answer> {
        let key = (f, need.clone());
        if let Some(a) = self.answers.borrow().get(&key) {
            return a.clone();
        }
        if self.depth.get() >= MAX_CALLERS {
            return Rc::new(Answer {
                unclear: true,
                ..Answer::default()
            });
        }
        // Recursive calls add nothing.
        self.answers
            .borrow_mut()
            .insert(key.clone(), Rc::new(Answer::default()));
        self.depth.set(self.depth.get() + 1);
        let answer = Rc::new(self.ask_callers(f, need));
        self.depth.set(self.depth.get() - 1);
        self.answers.borrow_mut().insert(key, answer.clone());
        answer
    }

    fn ask_callers(&self, f: FnIdx, need: &Need) -> Answer {
        let mut out = Answer::default();
        if need.early && self.threads && self.program.func(f).name == "main" {
            out.exempt = true;
            return out;
        }
        let Some(callers) = self.callers.get(&f) else {
            // An entry point: of a library, a thread or a table.
            out.missing.push((vec![], 1.0));
            return out;
        };
        for c in callers {
            let one = self.ask_caller(f, need, c);
            out.holders.extend(one.holders);
            out.unclear |= one.unclear;
            out.exempt |= one.exempt;
            for (chain, p) in one.missing {
                if p < 0.5 {
                    out.unclear = true;
                } else if out.missing.len() < 8 {
                    out.missing.push((chain, p));
                }
            }
        }
        out
    }

    fn ask_caller(&self, f: FnIdx, need: &Need, c: &Caller) -> Answer {
        let h = &self.facts(c.func).calls[c.call];
        let exempt = || Answer {
            exempt: true,
            ..Answer::default()
        };
        let unclear = || Answer {
            unclear: true,
            ..Answer::default()
        };
        if c.once || need.early && h.phase == Phase::Joined {
            return exempt();
        }
        let args: &[Argument] = if c.callback { &[] } else { &h.args };
        let argument = |i: u32| args.get(i as usize);
        let object = need.object.and_then(argument);
        if let Some(a) = object {
            let doomed = a.object.as_ref().is_some_and(|o| self.is_doomed(h.at, o));
            if a.private || doomed {
                return exempt();
            }
        }
        let lock = match &need.lock {
            Lock::At(p) => match &p.root {
                Root::Global(_) => need.lock.clone(),
                Root::Param(n) => {
                    let i = self.program.param_index(f, n);
                    let base = i.and_then(argument).and_then(|a| a.object.as_ref());
                    match (base, p.path.split_first()) {
                        (Some(o), Some((Proj::Deref, rest))) => {
                            let mut q = o.clone();
                            q.path.extend_from_slice(rest);
                            if too_far(&q) {
                                return unclear();
                            }
                            Lock::At(q)
                        }
                        _ => return unclear(),
                    }
                }
                // Not something a caller can name.
                _ => match self.names.lock(p) {
                    Some(n) => Lock::Named(n),
                    None => return unclear(),
                },
            },
            named => named.clone(),
        };
        if self.sets_up(h.at, false, &lock) {
            return exempt();
        }
        let missing = |p| Answer {
            missing: vec![(vec![h.at], p)],
            ..Answer::default()
        };
        // Only a lock of the same kind was asked for, of an unknown object.
        let vague = matches!((&need.lock, &lock), (Lock::At(_), Lock::Named(_)));
        match self.local(&h.locks, &lock, need.writes) {
            Local::Held if vague => unclear(),
            Local::Held => Answer {
                holders: [c.func].into(),
                ..Answer::default()
            },
            Local::Unclear => unclear(),
            Local::Untouched => {
                let object = object.and_then(|a| a.object.as_ref());
                let above = self.ask(
                    c.func,
                    &Need {
                        lock,
                        object: object.and_then(|o| self.param_object(c.func, o)),
                        writes: need.writes,
                        early: need.early && h.phase == Phase::AsCaller,
                    },
                );
                if vague && !above.holders.is_empty() {
                    return unclear();
                }
                // Nobody above holds it, whichever way they come: the caller
                // here is the one that forgot, once.
                if above.holders.is_empty() && above.missing.len() > 1 {
                    let p = above.missing.iter().map(|(_, p)| *p).fold(0.0, f64::max);
                    return Answer {
                        unclear: above.unclear,
                        exempt: above.exempt,
                        ..missing(p * c.certainty)
                    };
                }
                let missing = above.missing.iter().map(|(chain, p)| {
                    let chain = chain.iter().copied().chain([h.at]).collect();
                    (chain, p * c.certainty)
                });
                Answer {
                    holders: above.holders.clone(),
                    missing: missing.collect(),
                    unclear: above.unclear,
                    exempt: above.exempt,
                }
            }
            _ => missing(c.certainty),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Local {
    Untouched,
    Held,
    /// Held for reading, though this is a change.
    Shared,
    Released(Option<Point>),
    Partly(Option<Point>),
    /// One of the same kind is held, for an object known to be different.
    OtherObject,
    Unclear,
}
