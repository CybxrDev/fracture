//! Handles with a known life cycle: descriptors and library objects that are
//! opened, used and closed. Models say which calls do that.
//!
//! A few paths are kept apart, by which handles are closed on them, together
//! with the values tests have shown. So a test that goes with the closing
//! (`fd = -1`, `if (!keep) close(fd)`) is understood.

use super::facts::{contains, has, Names, Summary as Traits};
use crate::ir::*;
use crate::program::expr::{const_int, strip_casts};
use crate::program::models::HandleAction;
use crate::program::place::clobber;
use crate::program::*;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::sync::Arc;

const MAX_PATHS: usize = 8;
const MAX_OUTCOMES: usize = 6;
/// Handles of its caller one function is followed on, and how deep.
const MAX_SPOTS: usize = 24;
const MAX_LEN: usize = 6;
/// Tests that protect one use.
const MAX_GUARDS: usize = 4;

/// Where a handle was closed: a library call, or one that leads there.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Closed {
    pub at: Point,
    /// The function called and the handle as it names it.
    pub via: Option<(FnIdx, Place)>,
    pub kind: Arc<str>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Status {
    Closed(Rc<Closed>),
    /// Declared, and never set.
    Raw,
    /// Part of something raw that was set.
    Set,
}

/// Values of the caller's data under which something happens.
type Guards = Vec<(Place, Ranges)>;

/// A use, or closing, of a handle the caller passed.
#[derive(Debug, Clone, PartialEq)]
pub struct Effect {
    pub at: Point,
    pub via: Option<(FnIdx, Place)>,
    pub kind: Arc<str>,
    pub closes: bool,
    guards: Guards,
    confidence: f64,
}

/// One way for a function to end.
#[derive(Debug, Clone, PartialEq)]
struct Outcome {
    ret: Ranges,
    closed: BTreeMap<Place, Rc<Closed>>,
    /// Values at the end, and whether they were there from the start.
    vals: Vec<(Place, Ranges, bool)>,
}

#[derive(Debug, Clone, Default, PartialEq)]
pub struct Summary {
    /// A handle may not be open where it is needed.
    pub faulty: bool,
    outcomes: Vec<Outcome>,
    /// By handle and whether it is closed: the first of each.
    pub effects: BTreeMap<(Place, bool), Effect>,
}

impl Summary {
    pub fn closes(&self) -> impl Iterator<Item = &Place> {
        let all: BTreeSet<&Place> = self.outcomes.iter().flat_map(|o| o.closed.keys()).collect();
        all.into_iter()
    }

    /// Whether every way to end leaves the handle closed.
    pub fn always(&self, p: &Place) -> bool {
        self.outcomes.iter().all(|o| o.closed.contains_key(p))
    }

    pub fn closed(&self, p: &Place) -> Option<&Rc<Closed>> {
        self.outcomes.iter().find_map(|o| o.closed.get(p))
    }
}

/// Variables and fields that were assigned, as bits. Fields count for all
/// objects of their type: that is quick, and errs towards silence.
#[derive(Debug, Clone, Default, PartialEq)]
struct Changes(Vec<u64>);

impl Changes {
    fn add(&mut self, id: u32) {
        let word = id as usize / 64;
        if self.0.len() <= word {
            self.0.resize(word + 1, 0);
        }
        self.0[word] |= 1 << (id % 64);
    }

    fn has(&self, id: u32) -> bool {
        let word = self.0.get(id as usize / 64);
        word.is_some_and(|w| w >> (id % 64) & 1 == 1)
    }

    fn join(&mut self, other: &Changes) -> bool {
        if self.0.len() < other.0.len() {
            self.0.resize(other.0.len(), 0);
        }
        let mut changed = false;
        for (a, b) in self.0.iter_mut().zip(&other.0) {
            changed |= *a | b != *a;
            *a |= b;
        }
        changed
    }

    /// The variable itself, and what a pointer in it leads to directly.
    fn ids(names: &Names, root: &Root) -> Option<(u32, u32)> {
        match root {
            Root::Param(n) => Some((names.field("param", n), names.field("*param", n))),
            Root::Global(n) => Some((names.global(n), names.field("*", n))),
            _ => None,
        }
    }

    fn assign(&mut self, names: &Names, p: &Place) {
        match p.field() {
            Some((record, name)) => self.add(names.field(record, name)),
            None => {
                if let Some((own, inner)) = Changes::ids(names, &p.root) {
                    self.add(if p.path.is_empty() { own } else { inner });
                }
            }
        }
    }

    fn touch(&self, names: &Names, root: &Root, path: &[Proj]) -> bool {
        let Some((own, inner)) = Changes::ids(names, root) else {
            return true;
        };
        self.has(own)
            || !path.is_empty() && self.has(inner)
            || path.iter().any(|x| match x {
                Proj::Field { record, name } => self.has(names.field(record, name)),
                _ => false,
            })
    }
}

#[derive(Debug, Clone, Default)]
struct Path {
    handles: PlaceMap<Status>,
    vals: PlaceMap<Ranges>,
    aliases: Aliases,
    /// What has changed since the start.
    changed: Changes,
    /// Results of closing calls: failing leaves the handle open.
    results: Vec<(Place, Point)>,
}

impl Path {
    fn same_handles(&self, other: &Path) -> bool {
        let telling = |p: &(&Place, &Status)| *p.1 != Status::Set;
        let ours = self.handles.iter().filter(telling);
        ours.eq(other.handles.iter().filter(telling))
    }

    fn absorb(&mut self, other: &Path) -> bool {
        let mut changed = self.handles.join_with(&other.handles, |a, b| match (a, b) {
            (Some(Status::Set), None) | (None, Some(Status::Set)) => Some(Status::Set),
            _ => (a == b).then(|| a.cloned()).flatten(),
        });
        changed |= self.vals.join_with(&other.vals, |a, b| {
            let all = a?.union(b?);
            (!all.is_all()).then_some(all)
        });
        changed |= self.aliases.join(&other.aliases);
        changed |= self.changed.join(&other.changed);
        let before = self.results.len();
        self.results.retain(|r| other.results.contains(r));
        changed | (before != self.results.len())
    }

    /// Forgets what an assignment to `p` overwrites.
    fn overwrite(&mut self, names: &Names, p: &Place) {
        for l in self.aliases.locations(p) {
            self.handles.kill(&l);
            self.vals.kill(&l);
            self.results.retain(|(d, _)| *d != l);
            self.changed.assign(names, &l);
        }
    }

    /// Something inside a raw object was set.
    fn set(&mut self, p: &Place) {
        let within = self
            .handles
            .iter()
            .any(|(q, s)| *s == Status::Raw && contains(q, p));
        if within {
            self.handles.set(p.clone(), Status::Set);
        }
    }

    fn value(&self, p: &Place) -> Option<Ranges> {
        let names = self.aliases.names(p);
        names.iter().find_map(|n| self.vals.get(n)).cloned()
    }

    fn learn(&mut self, p: &Place, r: Ranges) {
        for n in self.aliases.names(p) {
            if n.is_precise() {
                self.vals.set(n, r.clone());
            }
        }
    }

    fn close(&mut self, p: &Place, c: Closed) {
        if !p.is_precise() {
            return;
        }
        let c = Rc::new(c);
        for n in self.aliases.names(p) {
            if n.is_precise() {
                self.handles.set(n, Status::Closed(c.clone()));
            }
        }
    }

    fn open(&mut self, names: &Names, p: &Place) {
        let mut opened = self.aliases.names(p);
        // `pipe(p)` with a pointer opens `p[0]` and `p[1]`.
        for n in opened.clone() {
            if n.path.last() == Some(&Proj::Deref) {
                let mut all = n;
                all.path.pop();
                opened.push(all.then(Proj::Index(None)));
            }
        }
        for n in opened {
            self.handles.kill(&n);
            self.set(&n);
            // Closing it later is not closing what the caller had.
            self.changed.assign(names, &n);
        }
    }

    fn closed(&self, p: &Place) -> Option<&Rc<Closed>> {
        self.aliases
            .names(p)
            .iter()
            .find_map(|n| match self.handles.get(n) {
                Some(Status::Closed(c)) => Some(c),
                _ => None,
            })
    }

    fn is_raw(&self, p: &Place) -> bool {
        let p = self.aliases.canonical(p);
        let raw = self
            .handles
            .iter()
            .any(|(q, s)| *s == Status::Raw && contains(q, &p));
        // An element with an unknown index may be this one.
        let mut set = self.handles.iter().filter(|(_, s)| **s == Status::Set);
        raw && !set.any(|(q, _)| p.is_within(q) || q.is_within(&p))
    }

    /// The caller's name for a value that has not changed since the start.
    fn original(&self, names: &Names, p: &Place) -> Option<Place> {
        let p = self.aliases.canonical(p);
        let ours = matches!(p.root, Root::Param(_) | Root::Global(_));
        let known = ours && p.is_precise() && p.path.len() <= MAX_LEN;
        (known && !self.changed.touch(names, &p.root, &p.path)).then_some(p)
    }

    fn allows(&self, p: &Place, r: &Ranges) -> bool {
        self.value(p).is_none_or(|v| !v.intersect(r).is_empty())
    }
}

#[derive(Debug, Clone)]
pub struct State(Vec<Path>);

impl State {
    fn add(&mut self, path: Path) -> bool {
        if let Some(old) = self.0.iter_mut().find(|p| p.same_handles(&path)) {
            return old.absorb(&path);
        }
        if self.0.len() < MAX_PATHS {
            self.0.push(path);
            return true;
        }
        self.0.last_mut().expect("paths are full").absorb(&path)
    }
}

impl Domain for State {
    fn join(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for p in &other.0 {
            changed |= self.add(p.clone());
        }
        changed
    }

    fn forget(&mut self, var: &Place) {
        let mut merge = false;
        for p in &mut self.0 {
            merge |= p.handles.iter().any(|(q, _)| q.root == var.root);
            p.handles.kill(var);
            p.vals.kill(var);
            p.aliases.kill(var);
            p.results.retain(|(d, _)| d != var);
        }
        // Paths that only differed in this handle are one now.
        if merge && self.0.len() > 1 {
            for p in std::mem::take(&mut self.0) {
                self.add(p);
            }
        }
    }
}

/// A handle something in the code needs open, seen from where it is.
pub struct Need {
    pub place: Place,
    pub kind: Arc<str>,
    pub closes: bool,
    /// The call that does it and the handle as it names it.
    pub via: Option<(FnIdx, Place)>,
    pub guards: Guards,
    pub confidence: f64,
}

/// A handle that is not open where it is needed.
pub enum Fault {
    Closed {
        closed: Rc<Closed>,
        /// It is open on other paths leading here.
        partly: bool,
        /// Depends on something this function does not know.
        guarded: bool,
    },
    Raw,
}

pub struct Tracker<'a> {
    pub program: &'a Program,
    pub names: &'a Names,
    pub traits: &'a Summaries<Rc<Traits>>,
    pub done: &'a Summaries<Rc<Summary>>,
}

impl<'a> Tracker<'a> {
    /// Whether anything in `f` concerns a handle.
    pub fn concerned(&self, f: FnIdx) -> bool {
        let sites = self.program.calls().sites_in(f).iter();
        let mut targets = sites.flat_map(|s| s.callees());
        targets.any(|t| match t.func.def() {
            Some(g) => {
                let s = self.done.get(g);
                t.via != Via::Signature && !(s.effects.is_empty() && s.outcomes.is_empty())
            }
            None => self.program.model(&t.func).is_some_and(|m| {
                let int = |k: &str| matches!(k, "fd");
                !m.handles.is_empty() || m.frees.iter().any(|x| x.contents || int(&x.kind))
            }),
        })
    }

    /// The handle a library call works on: the integer itself, or what the
    /// pointer leads to.
    fn handle(&self, f: FnIdx, arg: &Expr) -> Option<Place> {
        match strip_casts(arg) {
            Expr::Addr { e } => Place::of(e),
            e => {
                let p = Place::of(e)?;
                match self.program.type_of(f, e).map(|t| t.kind) {
                    Some(TyKind::Ptr) => Some(p.then(Proj::Deref)),
                    _ => Some(p),
                }
            }
        }
    }

    /// Handles a library function closes, opens or needs, with the kind.
    fn library(m: &models::FnModel) -> impl Iterator<Item = (u32, &str, HandleAction)> {
        let ops = m.handles.iter().map(|h| (h.arg, h.kind.as_str(), h.op));
        // Closing a pointer frees memory: see the lifetime family.
        let frees = m.frees.iter().filter(|x| x.contents || x.kind == "fd");
        let frees = frees.map(|x| (x.arg, x.kind.as_str(), HandleAction::Close));
        let opens = m.allocates.iter();
        let opens = opens.filter_map(|x| Some((x.out?, x.kind.as_str(), HandleAction::Open)));
        ops.chain(frees).chain(opens)
    }

    /// A place of the callee `g` as the caller names it.
    fn translate(&self, f: FnIdx, g: FnIdx, p: &Place, args: &[Expr]) -> Option<Place> {
        let Root::Param(n) = &p.root else {
            return Some(p.clone());
        };
        let arg = strip_casts(args.get(self.program.param_index(g, n)? as usize)?);
        let (mut out, rest) = match (arg, p.path.first()) {
            (Expr::Addr { e }, Some(Proj::Deref)) => {
                // `void *` leads to different things in different calls: what
                // the callee does with a structure is not done to a number.
                if let Some(Proj::Field { record, .. }) = p.path.get(1) {
                    let other = self.program.type_of(f, e).is_some_and(|t| match t.kind {
                        TyKind::Ptr | TyKind::Int | TyKind::Float => true,
                        TyKind::Record => t.record.as_deref().is_some_and(|r| *r != **record),
                        _ => false,
                    });
                    if other {
                        return None;
                    }
                }
                (Place::of(e)?, &p.path[1..])
            }
            (e, _) => (Place::of(e)?, &p.path[..]),
        };
        out.path.extend_from_slice(rest);
        Some(out)
    }

    /// What a call passes for a parameter of `g`, if the argument itself tells.
    fn passed(&self, g: FnIdx, p: &Place, args: &[Expr]) -> Option<Ranges> {
        let Root::Param(n) = &p.root else { return None };
        if !p.path.is_empty() {
            return None;
        }
        let arg = args.get(self.program.param_index(g, n)? as usize)?;
        match strip_casts(arg) {
            Expr::Null => Some(Ranges::single(0)),
            Expr::Addr { .. } | Expr::Str { .. } | Expr::Func { .. } => {
                Some(Ranges::single(0).complement())
            }
            _ => const_int(arg).map(Ranges::single),
        }
    }

    /// Handles that must be open for the call at `at`.
    pub fn needs(&self, at: Point) -> Vec<Need> {
        let (Some(call), Some(site)) = (self.program.call(at), self.program.calls().site(at))
        else {
            return vec![];
        };
        let mut out = vec![];
        for t in site.callees().filter(|t| t.via != Via::Signature) {
            if let Some(m) = self.program.model(&t.func) {
                for (i, kind, op) in Self::library(m) {
                    if op == HandleAction::Open {
                        continue;
                    }
                    let arg = call.args.get(i as usize);
                    if let Some(place) = arg.and_then(|a| self.handle(at.func, a)) {
                        out.push(Need {
                            place,
                            kind: kind.into(),
                            closes: op == HandleAction::Close,
                            via: None,
                            guards: vec![],
                            confidence: t.confidence,
                        });
                    }
                }
            }
            let Some(g) = t.func.def() else { continue };
            for ((p, closes), e) in &self.done.get(g).effects {
                let Some(place) = self.translate(at.func, g, p, call.args) else {
                    continue;
                };
                let told = |(p, r): &(Place, Ranges)| {
                    let passed = self.passed(g, p, call.args)?;
                    Some(!passed.intersect(r).is_empty())
                };
                // The caller passes what rules it out.
                if e.guards.iter().any(|x| told(x) == Some(false)) {
                    continue;
                }
                let guards = e.guards.iter();
                let guards = guards.filter_map(|(p, r)| {
                    Some((self.translate(at.func, g, p, call.args)?, r.clone()))
                });
                out.push(Need {
                    place,
                    kind: e.kind.clone(),
                    closes: *closes,
                    via: Some((g, p.clone())),
                    guards: guards.collect(),
                    confidence: t.confidence * e.confidence,
                });
            }
        }
        out
    }

    /// Why a needed handle may not be open here.
    pub fn fault(&self, n: &Need, st: &State) -> Option<Fault> {
        let mut found: Option<(Rc<Closed>, bool)> = None;
        let (mut open, mut raw) = (false, true);
        for p in &st.0 {
            // This path does not get to the use.
            if n.guards.iter().any(|(g, r)| !p.allows(g, r)) {
                raw = false;
                continue;
            }
            raw &= p.is_raw(&n.place);
            match p.closed(&n.place) {
                Some(c) => {
                    let unknown =
                        |(g, r): &(Place, Ranges)| p.value(g).is_none_or(|v| !v.is_subset(r));
                    let own = p.aliases.names(&n.place);
                    let mut others = n.guards.iter().filter(|(g, _)| !own.contains(g));
                    let guarded = others.any(unknown);
                    if found.as_ref().is_none_or(|(_, g)| *g && !guarded) {
                        found = Some((c.clone(), guarded));
                    }
                }
                None => open = true,
            }
        }
        match found {
            Some((closed, guarded)) => Some(Fault::Closed {
                closed,
                partly: open,
                guarded,
            }),
            None => (raw && !st.0.is_empty()).then_some(Fault::Raw),
        }
    }

    pub fn summarize(&self, f: FnIdx) -> Rc<Summary> {
        if !self.concerned(f) {
            return Rc::default();
        }
        let mut out = Summary::default();
        let flow = Flow::run(self.program, f, self);
        flow.replay(self.program, f, self, |at, step, st| match step {
            Step::Stmt(Stmt {
                kind: StmtKind::Call { .. },
                ..
            }) => {
                for n in self.needs(at) {
                    out.faulty |= self.fault(&n, st).is_some();
                    self.note_effect(at, &n, st, &mut out);
                }
            }
            Step::Term(Term {
                kind: TermKind::Return { value },
                ..
            }) => {
                for p in &st.0 {
                    self.note_end(value.as_ref(), p, &mut out);
                }
            }
            _ => {}
        });
        if !out.faulty && out.effects.is_empty() && out.closes().next().is_none() {
            return Rc::default();
        }
        Rc::new(out)
    }

    fn note_effect(&self, at: Point, n: &Need, st: &State, out: &mut Summary) {
        for p in &st.0 {
            let Some(spot) = p.original(self.names, &n.place) else {
                continue;
            };
            let key = (spot, n.closes);
            let known = out
                .effects
                .get(&key)
                .map(|e| (e.guards.len(), e.via.is_some()));
            if p.closed(&n.place).is_some() || known.is_none() && out.effects.len() >= MAX_SPOTS {
                continue;
            }
            // What this path has found out about the caller's data.
            let mut guards: Guards = vec![];
            let own = p
                .vals
                .iter()
                .filter(|(q, _)| p.original(self.names, q).as_ref() == Some(*q));
            for (q, r) in own.take(MAX_GUARDS) {
                guards.push((q.clone(), r.clone()));
            }
            for (g, r) in &n.guards {
                if let (Some(q), true) = (p.original(self.names, g), guards.len() < 2 * MAX_GUARDS)
                {
                    guards.push((q, r.clone()));
                }
            }
            // The least conditional one says most, and then the one that does
            // it here: the other may be this one again, reached by recursion.
            if known.is_some_and(|k| k <= (guards.len(), n.via.is_some())) {
                continue;
            }
            let effect = Effect {
                at,
                via: n.via.clone(),
                kind: n.kind.clone(),
                closes: n.closes,
                guards,
                confidence: n.confidence,
            };
            out.effects.insert(key, effect);
        }
    }

    fn note_end(&self, value: Option<&Expr>, p: &Path, out: &mut Summary) {
        let ret = match value {
            None => Ranges::all(),
            Some(e) => match const_int(e) {
                Some(v) => Ranges::single(v),
                None => {
                    let known = Place::of(strip_casts(e)).and_then(|q| p.value(&q));
                    known.unwrap_or_else(Ranges::all)
                }
            },
        };
        let ours = |q: &Place| {
            matches!(q.root, Root::Param(_) | Root::Global(_))
                && q.path.len() <= MAX_LEN
                // A parameter is a copy: the caller has its own.
                && (q.is_indirect() || q.is_global() || !p.changed.touch(self.names, &q.root, &q.path))
                // The pointer that leads there must still be the caller's.
                && q.path.iter().rposition(|x| *x == Proj::Deref).is_none_or(|n| {
                    !p.changed.touch(self.names, &q.root, &q.path[..n])
                })
        };
        let mut closed = BTreeMap::new();
        for (q, s) in p.handles.iter() {
            if let (Status::Closed(c), true) = (s, ours(q)) {
                closed.insert(q.clone(), c.clone());
            }
        }
        let vals = p.vals.iter().filter(|(q, _)| ours(q));
        let vals = vals.map(|(q, r)| {
            let same = !p.changed.touch(self.names, &q.root, &q.path);
            (q.clone(), r.clone(), same)
        });
        let new = Outcome {
            ret,
            closed,
            vals: vals.take(MAX_SPOTS).collect(),
        };
        let all = &mut out.outcomes;
        let close_enough = |o: &Outcome| o.closed == new.closed && o.vals == new.vals;
        if let Some(old) = all.iter_mut().find(|o| close_enough(o)) {
            old.ret = old.ret.union(&new.ret);
        } else if all.len() < MAX_OUTCOMES {
            all.push(new);
        } else {
            // Say less, about the ending most like it.
            let i = all.iter().position(|o| o.closed == new.closed);
            let old = &mut all[i.unwrap_or(MAX_OUTCOMES - 1)];
            old.ret = old.ret.union(&new.ret);
            old.closed.retain(|q, c| new.closed.get(q) == Some(c));
            let vals = std::mem::take(&mut old.vals)
                .into_iter()
                .filter_map(|(q, r, same)| {
                    let (_, s, t) = new.vals.iter().find(|x| x.0 == q)?;
                    Some((q, r.union(s), same && *t))
                });
            old.vals = vals.collect();
        }
    }

    /// Runs a call on one path; it may come back in several ways.
    fn call(&self, at: Point, stmt: &Stmt, mut path: Path, out: &mut State) {
        let call = self.program.call(at).expect("given a call");
        let site = self.program.calls().site(at);
        let targets: Vec<&Target> = site.map_or(vec![], |s| s.callees().collect());
        let dst = call.dst.and_then(Place::of);
        let mut result = None;
        // What it may write.
        let defs: Vec<FnIdx> = targets.iter().filter_map(|t| t.func.def()).collect();
        if targets.is_empty() || targets.iter().any(|t| t.via == Via::Signature) {
            for p in clobber(stmt, true) {
                path.overwrite(self.names, &p);
            }
            path.aliases.call(stmt, true);
        } else if !defs.is_empty() {
            self.clobbered(at.func, &defs, call.args, &mut path);
        } else {
            // Its effect on handles is in the model, but a library may fill
            // in what it is given.
            for a in call.args {
                if let Expr::Addr { e } = strip_casts(a) {
                    if let Some(p) = Place::of(e) {
                        let closed: Vec<_> = path
                            .handles
                            .iter()
                            .filter(|(q, s)| matches!(s, Status::Closed(_)) && q.is_within(&p))
                            .map(|(q, s)| (q.clone(), s.clone()))
                            .collect();
                        let raw = path.is_raw(&p);
                        path.overwrite(self.names, &p);
                        path.aliases.kill(&p);
                        for (q, s) in closed {
                            path.handles.set(q, s);
                        }
                        if raw {
                            path.set(&p);
                        }
                    }
                }
            }
        }
        for t in &targets {
            let Some(m) = self.program.model(&t.func) else {
                continue;
            };
            for (i, kind, op) in Self::library(m) {
                let arg = call.args.get(i as usize);
                let Some(p) = arg.and_then(|a| self.handle(at.func, a)) else {
                    continue;
                };
                match op {
                    HandleAction::Open => path.open(self.names, &p),
                    HandleAction::Close => {
                        path.close(
                            &p,
                            Closed {
                                at,
                                via: None,
                                kind: kind.into(),
                            },
                        );
                        if let (Some(d), false) = (&dst, m.failure.is_empty()) {
                            result = Some((d.clone(), at));
                        }
                    }
                    HandleAction::Use => {}
                }
            }
        }
        let mut paths: Vec<(Path, Ranges)> = vec![];
        let known = defs
            .iter()
            .filter(|g| !self.done.get(**g).outcomes.is_empty());
        for g in known {
            for o in &self.done.get(*g).outcomes {
                let translate = |p: &Place| self.translate(at.func, *g, p, call.args);
                let possible = o.vals.iter().all(|(q, r, same)| {
                    !same
                        || match self.passed(*g, q, call.args) {
                            Some(v) => !v.intersect(r).is_empty(),
                            None => translate(q).is_none_or(|q| path.allows(&q, r)),
                        }
                });
                if !possible {
                    continue;
                }
                let mut p = path.clone();
                for (q, r, _) in &o.vals {
                    if let Some(q) = translate(q).filter(Place::is_precise) {
                        let r = p.value(&q).map_or(r.clone(), |v| v.intersect(r));
                        if !r.is_empty() {
                            p.learn(&q, r);
                        }
                    }
                }
                for (q, c) in &o.closed {
                    if let Some(place) = translate(q) {
                        if p.closed(&place).is_none() {
                            let c = Closed {
                                at,
                                via: Some((*g, q.clone())),
                                kind: c.kind.clone(),
                            };
                            p.close(&place, c);
                        }
                    }
                }
                paths.push((p, o.ret.clone()));
            }
        }
        if paths.is_empty() || defs.iter().any(|g| self.done.get(*g).outcomes.is_empty()) {
            paths.push((path, Ranges::all()));
        }
        for (mut p, ret) in paths {
            if let Some(d) = &dst {
                p.overwrite(self.names, d);
                p.aliases.kill(d);
                p.set(d);
                if !ret.is_all() && d.is_precise() {
                    p.vals.set(d.clone(), ret);
                }
                p.results.extend(result.clone());
            }
            out.add(p);
        }
    }

    /// Forgets the fields and globals project functions may write.
    fn clobbered(&self, f: FnIdx, defs: &[FnIdx], args: &[Expr], path: &mut Path) {
        for g in defs {
            let traits = self.traits.get(*g);
            let written: Vec<Place> = {
                let vals = path.vals.iter().map(|(p, _)| p);
                let handles = path.handles.iter().map(|(p, _)| p);
                let all = vals.chain(handles);
                let hit = |p: &&Place| match &p.root {
                    Root::Global(n) => has(&traits.globals, self.names.global(n)),
                    _ => false,
                };
                all.filter(hit).cloned().collect()
            };
            for p in written {
                path.overwrite(self.names, &p);
            }
            for n in traits.globals.iter() {
                path.changed.add(*n);
            }
            for (a, i) in args.iter().zip(0..) {
                let (object, whole) = match strip_casts(a) {
                    Expr::Addr { e } => (Place::of(e), true),
                    e => {
                        let ty = self.program.type_of(f, e).map(|t| t.kind);
                        let array = ty == Some(TyKind::Array);
                        let p = Place::of(e);
                        let object = p.map(|p| if array { p } else { p.then(Proj::Deref) });
                        (object, array)
                    }
                };
                let Some(object) = object else { continue };
                let empty = vec![];
                let writes = traits.params.get(i).map_or(&empty, |t| &t.writes);
                let reached: Vec<Place> = path.aliases.locations(&object).into_iter().collect();
                let places = path.vals.iter().map(|(p, _)| p);
                let places = places.chain(path.handles.iter().map(|(p, _)| p));
                let hit: Vec<Place> = places
                    .filter(|p| reached.iter().any(|r| p.is_within(r)))
                    .filter(|p| match p.path.last() {
                        Some(Proj::Field { record, name }) => {
                            has(writes, self.names.field(record, name))
                        }
                        _ => true,
                    })
                    .cloned()
                    .collect();
                for p in hit {
                    path.overwrite(self.names, &p);
                }
                if whole {
                    path.overwrite_scalar(self.names, &object);
                }
                // Later uses of these fields are not of the caller's values.
                for w in writes {
                    path.changed.add(*w);
                }
            }
        }
        path.aliases.forget_all(|p| match &p.root {
            Root::Global(n) => {
                let n = self.names.global(n);
                defs.iter().any(|g| has(&self.traits.get(*g).globals, n))
            }
            _ => false,
        });
    }
}

impl Path {
    /// `&x` was handed to project code: `x` itself may be new.
    fn overwrite_scalar(&mut self, names: &Names, p: &Place) {
        let raw = self.is_raw(p);
        self.vals.remove(p);
        self.handles.remove(p);
        self.aliases.kill(p);
        self.changed.assign(names, p);
        if raw {
            self.handles.kill(p);
            self.set(p);
        }
    }
}

impl Analysis for Tracker<'_> {
    type State = State;

    fn entry(&self, _: FnIdx) -> State {
        State(vec![Path::default()])
    }

    fn stmt(&self, at: Point, stmt: &Stmt, st: &mut State) {
        match &stmt.kind {
            StmtKind::Call { .. } => {
                let mut out = State(vec![]);
                for p in std::mem::take(&mut st.0) {
                    self.call(at, stmt, p, &mut out);
                }
                *st = out;
            }
            StmtKind::Assign { dst, src } => {
                let Some(d) = Place::of(dst) else { return };
                for p in &mut st.0 {
                    let from = Place::of(strip_casts(src));
                    let value = match const_int(src) {
                        Some(v) => Some(Ranges::single(v)),
                        None => from.as_ref().and_then(|q| p.value(q)),
                    };
                    let raw = from.as_ref().is_some_and(|q| p.is_raw(q));
                    let closed = from.as_ref().and_then(|q| p.closed(q)).cloned();
                    p.overwrite(self.names, &d);
                    p.aliases.assign(&d, src);
                    if !raw {
                        p.set(&d);
                    }
                    if !d.is_precise() {
                        continue;
                    }
                    if let Some(v) = value {
                        p.vals.set(d.clone(), v);
                    }
                    if let Some(c) = closed {
                        p.handles.set(d.clone(), Status::Closed(c));
                    }
                }
            }
            StmtKind::Uninit { var } => {
                let v = Place::var(Root::Local(var.as_str().into()));
                for p in &mut st.0 {
                    p.overwrite(self.names, &v);
                    p.aliases.kill(&v);
                    p.handles.set(v.clone(), Status::Raw);
                }
            }
            StmtKind::Opaque { .. } => {}
        }
    }

    fn edge(&self, edge: &Edge, st: &mut State) -> bool {
        let Some((e, allowed)) = edge.values() else {
            return true;
        };
        // A cast that remains may change the value.
        let Some(place) = Place::of(e).filter(|_| !matches!(e, Expr::Cast { .. })) else {
            return true;
        };
        let calls = self.program.calls();
        for mut p in std::mem::take(&mut st.0) {
            let now = match p.value(&place) {
                Some(v) => v.intersect(&allowed),
                None => allowed.clone(),
            };
            if now.is_empty() {
                continue;
            }
            // Closing failed: leave it to the code that tries again.
            let failed: Vec<Point> = p
                .results
                .iter()
                .filter(|(d, at)| {
                    let mut targets = calls.site(*at).into_iter().flat_map(|s| s.callees());
                    let fails = |t: &Target| {
                        let m = self.program.model(&t.func);
                        m.is_some_and(|m| now.intersect(&m.success).is_empty())
                    };
                    p.aliases.names(&place).contains(d) && targets.any(fails)
                })
                .map(|r| r.1)
                .collect();
            p.handles.retain(|_, s| match s {
                Status::Closed(c) => !failed.contains(&c.at),
                _ => true,
            });
            if !now.is_all() {
                p.learn(&place, now);
            }
            st.add(p);
        }
        !st.0.is_empty()
    }
}
