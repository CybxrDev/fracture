//! Follows the locks one function holds, and which objects nobody else can
//! see, and collects its accesses to shared objects.

use super::basics::{basics, given_new, library_touches, returns_new, Touch};
use super::locks::*;
use crate::ir::*;
use crate::program::expr::{const_int, strip_casts};
use crate::program::models::LockAction;
use crate::program::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::rc::Rc;

/// What callers need to know about a function. Places start from its
/// parameters, a global, or [`returned`].
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Summary {
    /// What it does to locks, by result. Empty if it leaves all as they were.
    pub outcomes: Vec<Outcome>,
    /// It uses locks, whether or not that shows to callers.
    pub uses_locks: bool,
    /// Locks it initialises or destroys.
    pub sets_up: BTreeSet<Place>,
    /// Parameters it stores where others can find them, or into the object of
    /// another parameter.
    pub publishes: BTreeSet<(u32, Option<u32>)>,
    /// Parameters it always frees.
    pub frees: BTreeSet<u32>,
    pub touches: Vec<Touch>,
    pub returns_new: bool,
    /// Parameters through which it hands back an object nobody else knows.
    pub gives_new: BTreeSet<u32>,
    pub starts_threads: bool,
    pub joins_threads: bool,
}

impl Summary {
    pub fn locks_nothing(&self) -> bool {
        !self.uses_locks
    }
}

/// Locks changed when the result is in `when`.
#[derive(Debug, Clone, PartialEq)]
pub struct Outcome {
    pub when: Ranges,
    pub effects: Vec<(Place, Hold)>,
    /// Only when taking a lock fails that never should.
    pub unexpected: bool,
}

/// Stands for the object a function returns a pointer to.
fn returned() -> Root {
    Root::Temp("return".into())
}

/// A lock that is held although the variable that led to it has changed.
fn lost() -> Root {
    Root::Temp("#lost".into())
}

/// Whether other threads can be running.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Phase {
    /// They were waited for here.
    Joined,
    AsCaller,
    /// Started here.
    Started,
}

#[derive(Clone)]
pub struct State {
    aliases: Aliases,
    locks: Locks,
    /// Results that tell which outcome a locking call had.
    results: PlaceMap<Rc<Vec<Outcome>>>,
    /// Pointers to memory only this function knows.
    private: BTreeSet<Place>,
    /// Own variables whose address has been given away.
    shown: BTreeSet<Place>,
    /// Pointers to memory that was private before.
    published: BTreeSet<Place>,
    phase: Phase,
    unexpected: bool,
}

impl Domain for State {
    fn join(&mut self, other: &Self) -> bool {
        let mut changed = self.aliases.join(&other.aliases);
        changed |= self.locks.join_with(&other.locks, |a, b| {
            Some(a.unwrap_or(&Hold::NONE).or(b.unwrap_or(&Hold::NONE)))
        });
        changed |= self
            .results
            .join_with(&other.results, |a, b| either(a?, b?));
        let sizes = |s: &Self| (s.private.len(), s.shown.len(), s.published.len(), s.phase);
        let before = sizes(self);
        self.private.retain(|p| other.private.contains(p));
        self.shown.extend(other.shown.iter().cloned());
        self.phase = self.phase.max(other.phase);
        self.published.extend(other.published.iter().cloned());
        changed |= before != sizes(self);
        if self.unexpected && !other.unexpected {
            self.unexpected = false;
            changed = true;
        }
        changed
    }

    fn forget(&mut self, var: &Place) {
        self.lose(var);
        self.results.kill(var);
        self.renew(var);
        self.aliases.kill(var);
    }
}

/// What a variable tells if it was set in one of two ways. Nothing if the same
/// value may mean both.
fn either(a: &Rc<Vec<Outcome>>, b: &Rc<Vec<Outcome>>) -> Option<Rc<Vec<Outcome>>> {
    const MAX: usize = 6;
    if a == b {
        return Some(a.clone());
    }
    let mut out = a.to_vec();
    for c in b.iter().filter(|c| !a.contains(c)) {
        if a.iter().any(|o| !o.when.intersect(&c.when).is_empty()) {
            return None;
        }
        out.push(c.clone());
    }
    // The order must not depend on which side came first.
    out.sort_by(|x, y| x.when.cmp(&y.when));
    (out.len() <= MAX).then(|| Rc::new(out))
}

impl State {
    /// `var` is about to change: locks named through it need another name.
    fn lose(&mut self, var: &Place) {
        if self.locks.is_empty() {
            return;
        }
        let through = |p: &Place| p.path.len() > var.path.len() && p.is_within(var);
        let doomed: Vec<(Place, Hold)> = self
            .locks
            .iter()
            .filter(|(p, _)| through(p))
            .map(|(p, h)| (p.clone(), h.clone()))
            .collect();
        for (p, h) in doomed {
            self.locks.remove(&p);
            if !h.may_be_held() {
                continue;
            }
            // A loop that prepends to a list would find a longer name each round.
            let mut names = self.aliases.locations(&p).into_iter();
            let other = names.find(|q| !through(q) && !too_far(q));
            let to = other.unwrap_or(Place {
                root: lost(),
                path: p.path,
            });
            self.locks.set(to, h);
        }
    }

    fn set_lock(&mut self, lock: &Place, h: Hold) {
        self.results.retain(|_, cases| {
            !cases
                .iter()
                .any(|c| c.effects.iter().any(|(l, _)| l == lock))
        });
        self.locks.set(lock.clone(), h);
    }

    /// `var` holds something else now.
    fn renew(&mut self, var: &Place) {
        self.private.retain(|p| !p.is_within(var));
        self.published.retain(|p| !p.is_within(var));
    }

    fn is_private(&self, owner: &Owner) -> bool {
        match owner {
            Owner::Variable(p) => !p.is_global() && !self.shown.contains(p),
            Owner::Pointer(p) => {
                !self.private.is_empty()
                    && (self.private.contains(p)
                        || self.private.contains(&self.aliases.canonical(p)))
            }
        }
    }

    fn publish(&mut self, owner: &Owner) {
        match owner {
            Owner::Variable(p) => {
                self.shown.insert(p.clone());
            }
            Owner::Pointer(p) => {
                for n in self.aliases.names(p) {
                    if self.private.remove(&n) {
                        self.published.insert(n);
                    }
                }
            }
        }
    }
}

/// The object a pointer value points into.
enum Owner {
    /// A variable itself.
    Variable(Place),
    /// What this pointer points to.
    Pointer(Place),
}

impl Owner {
    /// The object holding `place`.
    fn of(place: &Place) -> Owner {
        match place.path.iter().rposition(|p| *p == Proj::Deref) {
            Some(n) => Owner::Pointer(Place {
                root: place.root.clone(),
                path: place.path[..n].to_vec(),
            }),
            None => Owner::Variable(Place::var(place.root.clone())),
        }
    }

    fn pointed_to(e: &Expr) -> Option<Owner> {
        match strip_casts(e) {
            Expr::Addr { e } => Some(Owner::of(&Place::of(e)?)),
            e => Some(Owner::Pointer(Place::of(e)?)),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Mode {
    /// Only passed on, stored or returned.
    Read,
    /// Decides a branch.
    Tested,
    Write,
    Atomic,
}

#[derive(Debug, Clone)]
pub struct Access {
    pub at: Point,
    pub place: Place,
    /// Length of the prefix of `place` that names the object.
    pub object: usize,
    pub key: Key,
    pub mode: Mode,
    pub locks: Rc<Locks>,
    pub private: bool,
    /// Nobody else knew the object before, but now they do.
    pub published: bool,
    pub phase: Phase,
}

impl Access {
    pub fn object(&self) -> Place {
        Place {
            root: self.place.root.clone(),
            path: self.place.path[..self.object].to_vec(),
        }
    }
}

/// An argument that points to something.
#[derive(Debug, Clone)]
pub struct Argument {
    pub object: Option<Place>,
    pub private: bool,
}

/// A call to a project function.
#[derive(Debug, Clone)]
pub struct Handover {
    pub at: Point,
    pub args: Vec<Argument>,
    pub locks: Rc<Locks>,
    pub phase: Phase,
}

/// Everything the comparison needs to know about one function.
#[derive(Debug, Default)]
pub struct Facts {
    pub accesses: Vec<Access>,
    pub calls: Vec<Handover>,
    /// Pointers freed here.
    pub frees: Vec<(Point, Place)>,
    /// Locks initialised or destroyed here.
    pub sets_up: Vec<(Point, Place)>,
    pub takes: Vec<(Point, Place)>,
    /// Locks taken and released here.
    pub paired: BTreeSet<Place>,
}

/// Whether a lock is too remote to tell callers about, or to ask them about: many pointers away, or
/// reached by following the same link twice. Recursion over linked objects
/// would otherwise name one more lock per round (`o->next->next->lock`), and
/// every caller would inherit them all.
pub(super) fn too_far(l: &Place) -> bool {
    const POINTERS: usize = 4;
    let pointers = l.path.iter().filter(|p| **p == Proj::Deref).count();
    let fields = || l.path.iter().filter(|p| matches!(p, Proj::Field { .. }));
    pointers > POINTERS
        || fields()
            .enumerate()
            .any(|(i, p)| fields().skip(i + 1).any(|q| p == q))
}

pub struct Tracker<'a> {
    program: &'a Program,
    done: &'a Summaries<Summary>,
    names: &'a Names<'a>,
    f: FnIdx,
    statics: HashSet<&'a str>,
    /// Parameters that may no longer hold what the caller passed.
    moved: HashSet<&'a str>,
    empty: Rc<Locks>,
    last: RefCell<Rc<Locks>>,
}

impl<'a> Tracker<'a> {
    pub fn new(
        program: &'a Program,
        done: &'a Summaries<Summary>,
        names: &'a Names<'a>,
        f: FnIdx,
    ) -> Tracker<'a> {
        let func = program.func(f);
        let statics = func.locals.iter().filter(|v| v.is_static && !v.ty.atomic);
        let mut moved = HashSet::new();
        for s in func.blocks.iter().flat_map(|b| &b.stmts) {
            if let StmtKind::Assign { dst, .. } | StmtKind::Call { dst: Some(dst), .. } = &s.kind {
                if let Expr::Var {
                    scope: Scope::Param,
                    name,
                } = dst
                {
                    moved.insert(name.as_str());
                }
            }
        }
        let empty = Rc::new(Locks::default());
        Tracker {
            program,
            done,
            names,
            f,
            statics: statics.map(|v| v.name.as_str()).collect(),
            moved,
            last: RefCell::new(empty.clone()),
            empty,
        }
    }

    pub fn summarize(&self) -> Summary {
        let mut out = basics(self.program, self.f, self.done);
        let sites = self.program.calls().sites_in(self.f);
        out.uses_locks = sites
            .iter()
            .flat_map(|s| s.callees())
            .any(|t| match &t.func {
                FnRef::Def(g) => {
                    let s = self.done.get(*g);
                    !s.outcomes.is_empty() || !s.sets_up.is_empty()
                }
                FnRef::Lib(n) => {
                    let m = self.program.models.get(n);
                    m.is_some_and(|m| !m.locks.is_empty() || m.sets_up_lock.is_some())
                }
            });
        let atomic = matches!(out.touches.first(), Some(Touch::Atomic));
        let home_made = self.names.home_made(self.f);
        if !out.uses_locks && !(atomic && home_made.is_some()) {
            return out;
        }
        out.uses_locks = true;
        let mut found: Vec<Outcome> = vec![];
        let flow = Flow::run(self.program, self.f, self);
        flow.replay(self.program, self.f, self, |at, step, st| match step {
            Step::Stmt(_) => {
                for l in self.set_up_by(at, st) {
                    out.sets_up.extend(self.exportable(&l, None));
                }
            }
            Step::Term(Term {
                kind: TermKind::Return { value },
                ..
            }) => self.note_return(value.as_ref(), st, &mut found),
            _ => {}
        });
        if found.iter().any(|o| !o.effects.is_empty()) {
            if let [only] = &mut found[..] {
                only.when = Ranges::all();
            }
            out.outcomes = found;
        } else if let Some(action) = home_made {
            // It uses locks or atomics and leaves nothing locked that can be
            // seen, so the object it was given is the lock.
            out.outcomes = self.as_lock(action);
        }
        // Setting up a part of such a lock sets up all of it.
        let func = self.program.func(self.f);
        let whole: Vec<Place> = func
            .params
            .iter()
            .filter(|p| {
                let r = p.ty.elem.as_ref().and_then(|t| t.record.as_deref());
                r.is_some_and(|r| self.names.is_home_made(r))
            })
            .map(|p| Place::var(Root::Param(p.name.as_str().into())).then(Proj::Deref))
            .filter(|p| out.sets_up.iter().any(|l| l.is_within(p)))
            .collect();
        out.sets_up.extend(whole);
        out
    }

    fn note_return(&self, value: Option<&Expr>, st: &State, found: &mut Vec<Outcome>) {
        let handle = value.and_then(|e| Place::of(strip_casts(e)));
        let handle = handle.map(|p| st.aliases.storage(&p.then(Proj::Deref)));
        for case in self.returned_cases(value, st) {
            let mut locks = st.locks.clone();
            for (l, h) in &case.effects {
                locks.set(l.clone(), h.clone());
            }
            let effects: Vec<(Place, Hold)> = locks
                .iter()
                .filter_map(|(l, h)| Some((self.exportable(l, handle.as_ref())?, h.exported()?)))
                .collect();
            let unexpected = case.unexpected || st.unexpected;
            let same = found
                .iter_mut()
                .find(|o| o.effects == effects && o.unexpected == unexpected);
            match same {
                Some(o) => o.when = o.when.union(&case.when),
                None => found.push(Outcome {
                    when: case.when,
                    effects,
                    unexpected,
                }),
            }
        }
    }

    /// Splits a return by what the returned value says about locks.
    fn returned_cases(&self, value: Option<&Expr>, st: &State) -> Vec<Outcome> {
        let plain = |when| {
            vec![Outcome {
                when,
                effects: vec![],
                unexpected: false,
            }]
        };
        let Some(e) = value else {
            return plain(Ranges::all());
        };
        if let Some(v) = const_int(e) {
            return plain(Ranges::single(v));
        }
        if let Some(cases) = self.cases_of(e, st) {
            return cases;
        }
        match self.program.func(self.f).ret.kind {
            TyKind::Ptr => plain(Ranges::single(0).complement()),
            _ => plain(Ranges::all()),
        }
    }

    /// The outcomes an expression's value tells apart.
    fn cases_of(&self, e: &Expr, st: &State) -> Option<Vec<Outcome>> {
        if st.results.is_empty() {
            return None;
        }
        let truth = |inner: &Expr, holds: Ranges| {
            let cases = self.cases_of(inner, st)?;
            let mut out = vec![];
            for (value, set) in [(1, holds.clone()), (0, holds.complement())] {
                for c in &cases {
                    if !c.when.intersect(&set).is_empty() {
                        out.push(Outcome {
                            when: Ranges::single(value),
                            ..c.clone()
                        });
                    }
                }
            }
            Some(out)
        };
        match strip_casts(e) {
            Expr::Un { op, e } if op == "!" => truth(e, Ranges::single(0)),
            Expr::Bin { op, l, r } => {
                let k = const_int(r)?;
                truth(l, Rel::parse(op)?.values(k))
            }
            e => {
                let p = Place::of(e)?;
                let cases = st
                    .results
                    .get(&p)
                    .or_else(|| st.results.get(&st.aliases.canonical(&p)))?;
                Some(cases.to_vec())
            }
        }
    }

    /// A constant given to a variable stands for the locks held at that time:
    /// `ok = trylock(m) == 0 ? OK : BUSY`.
    fn standing_for(&self, to: &Place, src: &Expr, st: &State) -> Option<Vec<Outcome>> {
        if st.locks.is_empty() || to.is_global() || !to.path.is_empty() {
            return None;
        }
        let k = const_int(src)?;
        let locks = st.locks.iter();
        Some(vec![Outcome {
            when: Ranges::single(k),
            effects: locks.map(|(l, h)| (l.clone(), h.clone())).collect(),
            unexpected: st.unexpected,
        }])
    }

    /// The effect of a lock operation on what the first parameter points to.
    fn as_lock(&self, action: LockAction) -> Vec<Outcome> {
        let func = self.program.func(self.f);
        let Some(p) = func.params.first() else {
            return vec![];
        };
        let lock = Place::var(Root::Param(p.name.as_str().into())).then(Proj::Deref);
        let outcome = |when, h: Option<Hold>| Outcome {
            when,
            effects: h.into_iter().map(|h| (lock.clone(), h)).collect(),
            unexpected: false,
        };
        let held = Hold::NONE.take(false).exported();
        match action {
            LockAction::Acquire => vec![outcome(Ranges::all(), held)],
            LockAction::TryAcquire => {
                let yes = i64::from(matches!(func.ret.s.as_str(), "bool" | "_Bool"));
                let yes = Ranges::single(yes);
                vec![outcome(yes.complement(), None), outcome(yes, held)]
            }
            _ => {
                let at = Point {
                    func: self.f,
                    block: func.entry,
                    stmt: 0,
                };
                vec![outcome(Ranges::all(), Hold::NONE.release(at).exported())]
            }
        }
    }

    /// A lock or object as callers would name it.
    fn exportable(&self, l: &Place, handle: Option<&Place>) -> Option<Place> {
        if too_far(l) {
            return None;
        }
        match &l.root {
            Root::Global(_) => Some(l.clone()),
            Root::Param(n) if !self.moved.contains(&**n) => {
                (l.path.first() == Some(&Proj::Deref)).then(|| l.clone())
            }
            _ => {
                let rest = l.strip_prefix(handle?)?;
                let mut p = Place::var(returned()).then(Proj::Deref);
                p.path.extend_from_slice(rest);
                Some(p)
            }
        }
    }

    /// A callee's place, named in this function.
    fn import(&self, callee: FnIdx, p: &Place, call: &Call, st: &State) -> Option<Place> {
        let base = match &p.root {
            Root::Global(_) => return Some(p.clone()),
            Root::Param(n) => self.argument(call, self.program.param_index(callee, n)?)?,
            r if *r == returned() => {
                // What the variable held before says nothing about it.
                let mut place = Place::of(call.dst?)?;
                place.path.extend_from_slice(&p.path);
                return Some(self.global(place));
            }
            _ => return None,
        };
        let mut base = base;
        base.path.extend_from_slice(&p.path[1..]);
        Some(self.stored(&base, st))
    }

    /// The place a pointer expression leads to.
    fn pointee(&self, e: &Expr) -> Option<Place> {
        match strip_casts(e) {
            Expr::Addr { e } => Place::of(e),
            Expr::Bin { op, l, r } if op == "+" => {
                Some(Place::of(l)?.then(Proj::Index(const_int(r))))
            }
            e => {
                let ty = self.program.type_of(self.f, e);
                Some(
                    Place::of(e)?.then(match ty.is_some_and(|t| t.kind == TyKind::Array) {
                        true => Proj::Index(None),
                        false => Proj::Deref,
                    }),
                )
            }
        }
    }

    /// The object an argument points to.
    fn argument(&self, call: &Call, i: u32) -> Option<Place> {
        self.pointee(call.args.get(i as usize)?)
    }

    /// The canonical name of a storage location.
    fn stored(&self, p: &Place, st: &State) -> Place {
        self.global(st.aliases.storage(p))
    }

    /// Function-scope statics are globals with a longer name.
    fn global(&self, mut p: Place) -> Place {
        if let Root::Local(n) = &p.root {
            if self.statics.contains(&**n) {
                p.root = Root::Global(format!("{}.{n}", self.program.func(self.f).id).into());
            }
        }
        p
    }

    fn set_up_by(&self, at: Point, st: &State) -> Vec<Place> {
        let (Some(call), Some(site)) = (self.program.call(at), self.program.calls().site(at))
        else {
            return vec![];
        };
        let mut out = vec![];
        for t in site.callees() {
            match &t.func {
                FnRef::Def(g) => out.extend(
                    self.done
                        .get(*g)
                        .sets_up
                        .iter()
                        .filter_map(|l| self.import(*g, l, &call, st)),
                ),
                FnRef::Lib(n) => {
                    let lock = self.program.models.get(n).and_then(|m| m.sets_up_lock);
                    let lock = lock.and_then(|i| self.argument(&call, i));
                    out.extend(lock.map(|l| self.stored(&l, st)));
                }
            }
        }
        out
    }

    /// What a call may do to locks: the possible outcomes with the state of
    /// each lock afterwards.
    fn outcomes(&self, at: Point, call: &Call, st: &State) -> Vec<Outcome> {
        let Some(site) = self.program.calls().site(at) else {
            return vec![];
        };
        let hold = |l: &Place| st.locks.get(l).unwrap_or(&Hold::NONE);
        let mut out = vec![];
        for t in site.callees() {
            let unchanged = Outcome {
                when: Ranges::all(),
                effects: vec![],
                unexpected: false,
            };
            match &t.func {
                _ if t.via == Via::Signature => out.push(unchanged),
                FnRef::Def(g) => {
                    let s = self.done.get(*g);
                    if s.outcomes.is_empty() {
                        out.push(unchanged);
                    }
                    for o in &s.outcomes {
                        let effects = o.effects.iter().filter_map(|(l, e)| {
                            let l = self.import(*g, l, call, st)?;
                            let l = match e.may_be_held() {
                                true => l,
                                false => self.held_as(l, st),
                            };
                            let h = hold(&l).after(e, at);
                            Some((l, h))
                        });
                        out.push(Outcome {
                            when: o.when.clone(),
                            effects: effects.collect(),
                            unexpected: o.unexpected,
                        });
                    }
                }
                FnRef::Lib(n) => {
                    let Some(m) = self.program.models.get(n) else {
                        out.push(unchanged);
                        continue;
                    };
                    let before = out.len();
                    for op in &m.locks {
                        let Some(l) = self.argument(call, op.arg) else {
                            continue;
                        };
                        let l = self.stored(&l, st);
                        let taken = Outcome {
                            when: if m.success.is_empty() {
                                Ranges::all()
                            } else {
                                m.success.clone()
                            },
                            effects: vec![(l.clone(), hold(&l).take(op.shared))],
                            unexpected: false,
                        };
                        match op.op {
                            LockAction::Acquire | LockAction::TryAcquire => {
                                if !m.success.is_empty() {
                                    out.push(Outcome {
                                        when: m.success.complement(),
                                        effects: vec![(l.clone(), hold(&l).fail(at))],
                                        unexpected: op.op == LockAction::Acquire,
                                    });
                                }
                                out.push(taken);
                            }
                            LockAction::Release => {
                                let l = self.held_as(l, st);
                                let h = hold(&l).release(at);
                                out.push(Outcome {
                                    effects: vec![(l, h)],
                                    ..unchanged.clone()
                                });
                            }
                            LockAction::Wait => {}
                        }
                    }
                    if out.len() == before {
                        out.push(unchanged);
                    }
                }
            }
        }
        out
    }

    /// The name under which a lock about to be released is held, if its own
    /// is unknown: the only held lock of the same kind.
    fn held_as(&self, l: Place, st: &State) -> Place {
        if st.locks.get(&l).is_some_and(Hold::may_be_held) {
            return l;
        }
        let Some(name) = self.names.lock(&l) else {
            return l;
        };
        let mut same = st
            .locks
            .iter()
            .filter(|(p, h)| h.may_be_held() && self.names.lock(p).as_ref() == Some(&name));
        match (same.next(), same.next()) {
            (Some((p, _)), None) => p.clone(),
            _ => l,
        }
    }

    fn apply(&self, outcomes: Vec<Outcome>, call: &Call, st: &mut State) {
        let locks: BTreeSet<Place> = outcomes
            .iter()
            .flat_map(|o| o.effects.iter().map(|(l, _)| l.clone()))
            .collect();
        if locks.is_empty() {
            return;
        }
        // Every outcome mentions every lock, so that a test can pick one.
        let mut full = outcomes;
        for o in &mut full {
            for l in &locks {
                if !o.effects.iter().any(|(m, _)| m == l) {
                    let h = st.locks.get(l).cloned().unwrap_or(Hold::NONE);
                    o.effects.push((l.clone(), h));
                }
            }
        }
        let all_unexpected = full.iter().all(|o| o.unexpected);
        for l in &locks {
            let likely = full.iter().filter(|o| all_unexpected || !o.unexpected);
            if let Some(h) = merged(likely, l) {
                st.set_lock(l, h);
            }
        }
        if let (Some(dst), true) = (call.dst.and_then(Place::of), full.len() > 1) {
            st.results.set(dst, Rc::new(full));
        }
    }

    /// Everything a function does to shared state. `wanted` limits it to
    /// some keys.
    pub fn facts(&self, wanted: Option<&HashSet<Key>>) -> Facts {
        let mut out = Facts::default();
        let flow = Flow::run(self.program, self.f, self);
        flow.replay(self.program, self.f, self, |at, step, st| {
            self.visit(at, step, st, wanted, &mut out)
        });
        out
    }

    fn snapshot(&self, st: &State) -> Rc<Locks> {
        if st.locks.is_empty() {
            return self.empty.clone();
        }
        let mut last = self.last.borrow_mut();
        if **last != st.locks {
            *last = Rc::new(st.locks.clone());
        }
        last.clone()
    }

    fn visit(
        &self,
        at: Point,
        step: Step,
        st: &State,
        wanted: Option<&HashSet<Key>>,
        out: &mut Facts,
    ) {
        let mut used: Vec<(Place, Mode)> = vec![];
        match step {
            Step::Term(t) => match &t.kind {
                TermKind::Branch { cond: e, .. } | TermKind::Switch { value: e, .. } => {
                    self.reads(e, Mode::Tested, &mut used)
                }
                TermKind::Return { value } => {
                    if let Some(e) = value {
                        self.reads(e, Mode::Read, &mut used);
                    }
                    let paired = st.locks.iter().filter(|(_, h)| h.was_released());
                    out.paired.extend(paired.map(|(l, _)| l.clone()));
                }
                _ => {}
            },
            Step::Stmt(s) => match &s.kind {
                StmtKind::Assign { dst, src } => {
                    let compared = matches!(strip_casts(src), Expr::Bin { op, .. } if Rel::parse(op).is_some());
                    let mode = if compared { Mode::Tested } else { Mode::Read };
                    self.reads(src, mode, &mut used);
                    self.writes(dst, &mut used);
                }
                StmtKind::Call { .. } => self.visit_call(at, st, &mut used, out),
                _ => {}
            },
        }
        // After a lock that cannot fail did fail, nothing is certain.
        if st.unexpected {
            used.clear();
        }
        // `x = x + 1` is one access.
        used.sort_by(|a, b| a.0.cmp(&b.0).then(b.1.cmp(&a.1)));
        used.dedup_by(|later, first| later.0 == first.0);
        for (p, mode) in used {
            let p = st.aliases.storage(&p);
            if !matches!(p.root, Root::Global(_))
                && !p.path.contains(&Proj::Deref)
                && !matches!(p.path.first(), Some(Proj::Index(_)))
                && !st.shown.contains(&Place::var(p.root.clone()))
                && !matches!(&p.root, Root::Local(n) if self.statics.contains(&**n))
            {
                continue;
            }
            let place = self.global(p);
            let Some((object, key)) = self.names.split(&place) else {
                continue;
            };
            if wanted.is_some_and(|w| !w.contains(&key)) {
                continue;
            }
            let owner = Owner::of(&Place {
                root: place.root.clone(),
                path: place.path[..object].to_vec(),
            });
            out.accesses.push(Access {
                at,
                private: st.is_private(&owner),
                published: matches!(&owner, Owner::Pointer(p) if st.published.contains(p)),
                locks: self.snapshot(st),
                phase: st.phase,
                place,
                object,
                key,
                mode,
            });
        }
    }

    fn visit_call(&self, at: Point, st: &State, used: &mut Vec<(Place, Mode)>, out: &mut Facts) {
        let (Some(call), Some(site)) = (self.program.call(at), self.program.calls().site(at))
        else {
            return;
        };
        out.sets_up
            .extend(self.set_up_by(at, st).into_iter().map(|l| (at, l)));
        if let Some(d) = call.dst {
            self.writes(d, used);
        }
        if let Callee::Indirect { expr } = call.callee {
            self.reads(expr, Mode::Read, used);
        }
        let mut about_locks = false;
        for o in self.outcomes(at, &call, st) {
            for (l, h) in o.effects {
                about_locks = true;
                if h.may_be_held() && !o.unexpected {
                    out.takes.push((at, l));
                }
            }
        }
        if !about_locks {
            for a in call.args {
                self.reads(a, Mode::Read, used);
            }
        }
        let mut project = false;
        for t in &site.targets {
            let mut touch = |i: u32, how: Touch| {
                let mode = match how {
                    Touch::Never => return,
                    Touch::Reads => Mode::Read,
                    Touch::Writes => Mode::Write,
                    Touch::Atomic => Mode::Atomic,
                };
                used.extend(self.argument(&call, i).map(|p| (p, mode)));
            };
            match &t.func {
                FnRef::Def(g) => {
                    project = true;
                    if t.via == Via::Callback || t.via == Via::Signature {
                        continue;
                    }
                    let s = self.done.get(*g);
                    if s.locks_nothing() {
                        for (how, (a, i)) in s.touches.iter().zip(call.args.iter().zip(0..)) {
                            // What a plain pointer leads to is seen in the
                            // callee, under the type it has there.
                            if matches!(strip_casts(a), Expr::Addr { .. }) {
                                touch(i, *how);
                            }
                        }
                    }
                    for &i in &s.frees {
                        self.note_free(at, &call, i, st, out);
                    }
                }
                FnRef::Lib(n) => {
                    let Some(m) = self.program.models.get(n) else {
                        continue;
                    };
                    for (i, how) in library_touches(m) {
                        touch(i, how);
                    }
                    for x in &m.frees {
                        if !x.contents && !x.on_success_only {
                            self.note_free(at, &call, x.arg, st, out);
                        }
                    }
                }
            }
        }
        if project {
            let args = call.args.iter().map(|a| {
                let owner = Owner::pointed_to(a);
                Argument {
                    object: self.pointee(a).map(|p| self.stored(&p, st)),
                    private: owner.is_some_and(|o| st.is_private(&o)),
                }
            });
            out.calls.push(Handover {
                at,
                args: args.collect(),
                locks: self.snapshot(st),
                phase: st.phase,
            });
        }
    }

    fn note_free(&self, at: Point, call: &Call, arg: u32, st: &State, out: &mut Facts) {
        let p = call
            .args
            .get(arg as usize)
            .and_then(|a| Place::of(strip_casts(a)));
        out.frees.extend(p.map(|p| (at, st.aliases.canonical(&p))));
    }

    /// Storage read when `e` is evaluated.
    fn reads(&self, e: &Expr, mode: Mode, out: &mut Vec<(Place, Mode)>) {
        match e {
            Expr::Var { .. } | Expr::Field { .. } | Expr::Index { .. } | Expr::Deref { .. } => {
                if may_be_shared(e, &self.statics) {
                    out.extend(Place::of(e).map(|p| (p, mode)));
                }
                self.on_the_way(e, out);
            }
            Expr::Addr { e } => self.on_the_way(e, out),
            Expr::Un { e, .. } | Expr::Cast { e, .. } => self.reads(e, mode, out),
            Expr::Bin { l, r, .. } => {
                self.reads(l, mode, out);
                self.reads(r, mode, out);
            }
            _ => {}
        }
    }

    fn writes(&self, dst: &Expr, out: &mut Vec<(Place, Mode)>) {
        if may_be_shared(dst, &self.statics) {
            out.extend(Place::of(dst).map(|p| (p, Mode::Write)));
        }
        self.on_the_way(dst, out);
    }

    /// Pointers and indices read to find out where an lvalue is.
    fn on_the_way(&self, lvalue: &Expr, out: &mut Vec<(Place, Mode)>) {
        match lvalue {
            Expr::Field { base, .. } => self.on_the_way(base, out),
            Expr::Deref { e } => self.reads(e, Mode::Read, out),
            Expr::Index { base, idx } => {
                self.reads(idx, Mode::Read, out);
                let ty = self.program.type_of(self.f, base);
                match ty.is_some_and(|t| t.kind == TyKind::Ptr) {
                    true => self.reads(base, Mode::Read, out),
                    false => self.on_the_way(base, out),
                }
            }
            Expr::Cast { e, .. } => self.on_the_way(e, out),
            _ => {}
        }
    }
}

/// False for variables that only this function can name.
fn may_be_shared(e: &Expr, statics: &HashSet<&str>) -> bool {
    match e {
        Expr::Var { scope, name } => match scope {
            Scope::Global => true,
            Scope::Local => statics.contains(name.as_str()),
            _ => false,
        },
        // The variable may be shown to others, which the state knows.
        _ => true,
    }
}

/// The state of a lock after any of the outcomes.
fn merged<'o>(outcomes: impl Iterator<Item = &'o Outcome>, lock: &Place) -> Option<Hold> {
    let holds = outcomes.flat_map(|o| o.effects.iter().filter(|(l, _)| l == lock));
    holds.map(|(_, h)| h.clone()).reduce(|a, b| a.or(&b))
}

impl Analysis for Tracker<'_> {
    type State = State;

    fn entry(&self, _: FnIdx) -> State {
        State {
            aliases: Aliases::default(),
            locks: Locks::default(),
            results: PlaceMap::default(),
            private: BTreeSet::new(),
            shown: BTreeSet::new(),
            published: BTreeSet::new(),
            phase: Phase::AsCaller,
            unexpected: false,
        }
    }

    fn stmt(&self, at: Point, stmt: &Stmt, st: &mut State) {
        match &stmt.kind {
            StmtKind::Assign { dst, src } => {
                let Some(to) = Place::of(dst) else { return };
                let cases = self
                    .cases_of(src, st)
                    .or_else(|| self.standing_for(&to, src, st));
                let owner = Owner::pointed_to(src);
                // A pointer to an own variable is resolved by the aliases.
                let private = matches!(&owner, Some(o @ Owner::Pointer(_)) if st.is_private(o));
                st.lose(&to);
                st.results.kill(&to);
                st.renew(&to);
                let leaves = (to.is_global() || !to.path.is_empty())
                    && !st.is_private(&Owner::of(&st.aliases.storage(&to)));
                st.aliases.assign(&to, src);
                match owner {
                    Some(o) if leaves => {
                        if private || matches!(o, Owner::Variable(_)) {
                            st.publish(&o);
                        }
                    }
                    _ if private => {
                        st.private.insert(to.clone());
                    }
                    _ => {}
                }
                if let Some(cases) = cases {
                    st.results.set(to, Rc::new(cases));
                }
            }
            StmtKind::Call { dst, .. } => {
                let (Some(call), Some(site)) =
                    (self.program.call(at), self.program.calls().site(at))
                else {
                    return;
                };
                let outcomes = self.outcomes(at, &call, st);
                for t in site.callees().filter(|t| t.via != Via::Signature) {
                    match &t.func {
                        FnRef::Def(g) => {
                            let s = self.done.get(*g);
                            for (i, into) in &s.publishes {
                                let owner = |i: u32| Owner::pointed_to(call.args.get(i as usize)?);
                                let kept = into.and_then(owner).is_some_and(|o| st.is_private(&o));
                                if let Some(o) = owner(*i).filter(|_| !kept) {
                                    st.publish(&o);
                                }
                            }
                            self.pass_threads(s.starts_threads, s.joins_threads, st);
                        }
                        FnRef::Lib(n) => {
                            let Some(m) = self.program.models.get(n) else {
                                continue;
                            };
                            let mut starts = false;
                            for r in &m.registers {
                                starts |= r.context == models::ContextKind::Thread;
                                let data = r.data.and_then(|d| call.args.get(d as usize));
                                if let Some(o) = data.and_then(Owner::pointed_to) {
                                    st.publish(&o);
                                }
                            }
                            self.pass_threads(starts, m.joins_thread, st);
                        }
                    }
                }
                let to = dst.as_ref().and_then(Place::of);
                if let Some(to) = &to {
                    st.lose(to);
                    st.results.kill(to);
                    st.renew(to);
                }
                st.aliases.call(stmt, false);
                if let Some(to) = &to {
                    st.aliases.kill(to);
                    if returns_new(self.program, at, self.done) {
                        st.private.insert(to.clone());
                    }
                }
                for x in given_new(self.program, at, self.done) {
                    st.renew(&x);
                    st.private.insert(x);
                }
                self.apply(outcomes, &call, st);
            }
            _ => {}
        }
    }

    fn edge(&self, edge: &Edge, st: &mut State) -> bool {
        if st.results.is_empty() {
            return true;
        }
        let Some((e, allowed)) = edge.values() else {
            return true;
        };
        let Some(cases) = self.cases_of(e, st) else {
            return true;
        };
        let left: Vec<Outcome> = cases
            .into_iter()
            .filter(|c| !c.when.intersect(&allowed).is_empty())
            .collect();
        let locks: BTreeSet<&Place> = left
            .iter()
            .flat_map(|o| o.effects.iter().map(|(l, _)| l))
            .collect();
        for l in locks {
            if let Some(h) = merged(left.iter(), l) {
                st.locks.set(l.clone(), h);
            }
        }
        if !left.is_empty() && left.iter().all(|c| c.unexpected) {
            st.unexpected = true;
        }
        true
    }
}

impl Tracker<'_> {
    fn pass_threads(&self, starts: bool, joins: bool, st: &mut State) {
        if joins {
            st.phase = Phase::Joined;
        } else if starts {
            st.phase = Phase::Started;
        }
    }
}

/// Locks held for certain.
pub fn held(locks: &Locks) -> BTreeMap<&Place, &Hold> {
    locks.iter().filter(|(_, h)| h.is_held()).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testkit::*;

    /// `while (more) { n = get(); lock(&n->lock); n->next = o->head; o->head = n; }`
    /// Each round puts the locks held one link further down the list.
    #[test]
    fn locks_on_a_growing_list_settle() {
        let of = |v: Expr, f: &str| arrow(v, "node", f);
        let list = func("fill", void())
            .param("o", ptr())
            .param("more", int_ty())
            .local("n", ptr())
            .body(vec![while_(
                param("more"),
                vec![
                    call(Some(local("n")), "get", vec![]),
                    call(
                        None,
                        "pthread_mutex_lock",
                        vec![addr(of(local("n"), "lock"))],
                    ),
                    set(of(local("n"), "next"), of(param("o"), "head")),
                    set(of(param("o"), "head"), local("n")),
                ],
            )]);
        let program = Program::new([unit("/p/a.c").with(list)], Models::shipped());
        let names = Names::new(&program);
        let done = summarize(&program, |_, _| Summary::default());
        let f = program.functions().next().unwrap().0;
        let flow = Flow::run(&program, f, &Tracker::new(&program, &done, &names, f));
        assert!(flow.converged);
    }
}
