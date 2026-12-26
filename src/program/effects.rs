//! What a function leaves behind, told apart by what it returns.
//!
//! For each result a function can return: what it did to the memory its caller
//! can see. `if (fd < 0) return -1; c->fd = fd; return 0;` leaves `c->fd` as it
//! was when it returns -1 and sets it when it returns 0.
//!
//! A path is followed on its own as long as it has another result than the
//! rest, so a result chosen early (`ret = -1; goto out;`) still counts.

use crate::ir::*;
use crate::program::expr::{const_int, strip_casts, term_expr, walk};
use crate::program::models::SinkRole;
use crate::program::*;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// What a place may hold afterwards. Several can be possible.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Vals {
    /// What it held before the call.
    pub old: bool,
    /// Nothing: it is in new memory that was never written.
    pub raw: bool,
    /// Something not known.
    pub set: bool,
    /// Or something else: a function called on the way changes it on some
    /// paths of its own.
    pub maybe: bool,
    ints: [Option<i64>; MAX_INTS],
}

/// More different numbers are "something".
const MAX_INTS: usize = 4;

impl Vals {
    const NONE: Vals = Vals {
        old: false,
        raw: false,
        set: false,
        maybe: false,
        ints: [None; MAX_INTS],
    };
    pub const OLD: Vals = Vals {
        old: true,
        ..Vals::NONE
    };
    pub const RAW: Vals = Vals {
        raw: true,
        ..Vals::NONE
    };
    pub const SET: Vals = Vals {
        set: true,
        ..Vals::NONE
    };

    pub fn int(v: i64) -> Vals {
        let mut out = Vals::NONE;
        out.ints[0] = Some(v);
        out
    }

    /// The numbers it may be, sorted.
    pub fn ints(&self) -> impl Iterator<Item = i64> + '_ {
        self.ints.iter().flatten().copied()
    }

    /// The numbers, if it can be nothing else.
    pub fn only_ints(&self) -> Option<Vec<i64>> {
        (!self.old && !self.raw && !self.set && !self.maybe).then(|| self.ints().collect())
    }

    /// The numbers its own code leaves. What callees may do on paths of their
    /// own is left out: most functions can end up almost anywhere.
    pub fn own_ints(&self) -> Option<Vec<i64>> {
        let own = Vals {
            maybe: false,
            ..*self
        };
        own.only_ints()
    }

    #[must_use]
    pub fn or(mut self, other: Vals) -> Vals {
        if self == other {
            return self;
        }
        self.old |= other.old;
        self.raw |= other.raw;
        self.set |= other.set;
        self.maybe |= other.maybe;
        let mut all: Vec<i64> = self.ints().chain(other.ints()).collect();
        all.sort_unstable();
        all.dedup();
        self.ints = [None; MAX_INTS];
        match all.len() {
            0..=MAX_INTS => all
                .into_iter()
                .zip(&mut self.ints)
                .for_each(|(v, to)| *to = Some(v)),
            _ => self.set = true,
        }
        self
    }
}

type Left = PlaceMap<Vals>;

/// One way to return.
#[derive(Debug, Clone, PartialEq)]
pub struct Out {
    /// All values if nothing is known.
    pub result: Ranges,
    /// Parameters that are known to be NULL on this way.
    pub nulls: BTreeSet<u32>,
    /// The return.
    pub at: Point,
    /// Places by parameter or global, and by [`result`] for what a returned
    /// pointer leads to. Anything not listed is as it was.
    pub left: Left,
}

#[derive(Debug, Clone, Default)]
pub struct Effects {
    pub outs: Vec<Out>,
    /// The same for callers: joined by result, and without globals.
    brief: Vec<Out>,
    /// Everything it may change that callers can see.
    pub changes: Vec<Place>,
}

/// Functions in the order in which to summarise them, callees first. Those in a
/// recursion that call later ones come a second time. More rounds cost more
/// than they tell.
pub fn once_or_twice(program: &Program) -> Vec<FnIdx> {
    let mut out = vec![];
    for scc in program.calls().bottom_up() {
        out.extend(scc);
        let place: BTreeMap<FnIdx, usize> = scc.iter().copied().zip(0..).collect();
        for (i, f) in scc.iter().enumerate() {
            let sites = program.calls().sites_in(*f).iter();
            let mut callees = sites.flat_map(|s| s.callees()).filter_map(|t| t.func.def());
            if callees.any(|g| place.get(&g).is_some_and(|j| *j > i)) {
                out.push(*f);
            }
        }
    }
    out
}

/// More different results are not told apart by callers.
const MAX_RESULTS: usize = 3;

impl Effects {
    fn new(outs: Vec<Out>) -> Effects {
        let mut brief: Vec<Out> = vec![];
        for o in &outs {
            let mut o = o.clone();
            o.left.retain(|p, _| !p.is_global());
            match brief
                .iter_mut()
                .find(|b| (&b.result, &b.nulls) == (&o.result, &o.nulls))
            {
                Some(b) => {
                    join(&mut b.left, &o.left);
                }
                None => brief.push(o),
            }
        }
        if brief.len() > MAX_RESULTS {
            let mut all = brief.remove(0);
            for o in brief {
                join(&mut all.left, &o.left);
                all.result = all.result.union(&o.result);
                all.nulls.retain(|i| o.nulls.contains(i));
            }
            brief = vec![all];
        }
        let all = outs.iter().flat_map(|o| o.left.iter());
        let all = all.filter(|(p, v)| **v != Vals::OLD && !matches!(p.root, Root::Temp(_)));
        let changes: BTreeSet<Place> = all.map(|(p, _)| p.clone()).collect();
        Effects {
            outs,
            brief,
            changes: changes.into_iter().collect(),
        }
    }
}

/// The effects of every function.
pub struct AllEffects(Vec<Arc<Effects>>);

impl AllEffects {
    pub fn new(program: &Program) -> AllEffects {
        let mut all = AllEffects(vec![Arc::default(); program.len()]);
        for f in once_or_twice(program) {
            all.0[f.0 as usize] = Arc::new(Tracker::new(program, &all, f).effects(f));
        }
        all
    }

    pub fn get(&self, f: FnIdx) -> &Arc<Effects> {
        &self.0[f.0 as usize]
    }
}

/// Stands for the object a function returns.
pub fn result() -> Place {
    Place::var(Root::Temp("the result".into())).then(Proj::Deref)
}

/// What `p` holds according to `left`.
pub fn look(left: &Left, p: &Place) -> Vals {
    let mut q = p.clone();
    loop {
        if let Some(v) = left.get(&q) {
            // The pointer on the way was replaced: another object.
            let through = p.path[q.path.len()..].contains(&Proj::Deref);
            return if through && *v != Vals::OLD {
                Vals::SET
            } else {
                *v
            };
        }
        if q.path.pop().is_none() {
            return Vals::OLD;
        }
    }
}

/// Paths followed on their own, before they are joined.
const MAX_WORLDS: usize = 4;
/// Longer access paths are not kept, nor more places than this.
const MAX_PATH: usize = 4;
const MAX_PLACES: usize = 32;

#[derive(Debug, Clone, PartialEq)]
struct World {
    /// Values of variables that hold results.
    known: BTreeMap<Place, Ranges>,
    nulls: BTreeSet<u32>,
    left: Left,
}

impl World {
    fn same(&self, other: &World) -> bool {
        (&self.known, &self.nulls) == (&other.known, &other.nulls)
    }

    fn write(&mut self, p: &Place, v: Vals) {
        self.left.kill(p);
        if p.path.len() > MAX_PATH {
            return self.blur(p);
        }
        if self.left.iter().count() >= MAX_PLACES {
            // Too much to keep: what says least goes first.
            let nothing = Vals {
                maybe: true,
                ..Vals::OLD
            };
            let weak: Vec<Place> = self
                .left
                .iter()
                .filter(|(q, v)| **v == nothing && q.path.len() > 1)
                .map(|(q, _)| q.clone())
                .collect();
            for q in &weak {
                self.left.kill(q);
                self.blur(q);
            }
            if weak.is_empty() {
                return self.blur(p);
            }
        }
        self.left.set(p.clone(), v);
    }

    /// Anything in the object `p` is part of may have changed.
    fn blur(&mut self, p: &Place) {
        let mut top = p.clone();
        top.path.truncate(1);
        let v = look(&self.left, &top);
        self.left.set(top, Vals { maybe: true, ..v });
    }
}

/// Joins two ways: a place may hold what either says.
fn join(a: &mut Left, b: &Left) -> bool {
    // What one side says about a part, the other may say about the whole.
    let missing = |a: &Left, b: &Left| -> Vec<(Place, Vals)> {
        let only = b.iter().filter(|(p, _)| a.get(p).is_none());
        only.map(|(p, _)| (p.clone(), look(a, p))).collect()
    };
    let here = missing(a, b);
    let mut b = b.clone();
    for (p, v) in missing(&b, a) {
        b.set(p, v);
    }
    let mut changed = false;
    for (p, v) in here {
        a.set(p, v);
        changed = true;
    }
    changed |= a.join_with(&b, |a, b| Some(a?.or(*b?)));
    changed
}

#[derive(Clone)]
pub struct State {
    pub aliases: Aliases,
    worlds: Vec<World>,
    /// There were too many: they are no longer told apart.
    joined: bool,
}

impl State {
    fn tidy(&mut self) {
        let mut out: Vec<World> = vec![];
        for w in std::mem::take(&mut self.worlds) {
            match out.iter_mut().find(|o| o.same(&w)) {
                Some(o) => {
                    join(&mut o.left, &w.left);
                }
                None => out.push(w),
            }
        }
        if out.len() > MAX_WORLDS || self.joined && out.len() > 1 {
            self.joined = true;
            let mut all = out.remove(0);
            all.known.clear();
            all.nulls.clear();
            for w in &out {
                join(&mut all.left, &w.left);
            }
            out = vec![all];
        }
        if self.joined {
            out[0].known.clear();
            out[0].nulls.clear();
        }
        self.worlds = out;
    }

    /// What a place may hold here, seen from the start of the function.
    pub fn holds(&self, p: &Place) -> Vals {
        let p = self.aliases.storage(p);
        let all = self.worlds.iter().map(|w| look(&w.left, &p));
        all.fold(Vals::NONE, Vals::or)
    }
}

impl Domain for State {
    fn join(&mut self, other: &Self) -> bool {
        let mut changed = self.aliases.join(&other.aliases);
        if self.joined || other.joined {
            changed |= !self.joined;
            self.joined = true;
            self.tidy();
            for w in &other.worlds {
                changed |= join(&mut self.worlds[0].left, &w.left);
            }
            return changed;
        }
        for w in &other.worlds {
            match self.worlds.iter_mut().find(|o| o.same(w)) {
                Some(o) => changed |= join(&mut o.left, &w.left),

                None => {
                    self.worlds.push(w.clone());
                    changed = true;
                }
            }
        }
        if self.worlds.len() > MAX_WORLDS {
            self.tidy();
        }
        changed
    }

    fn forget(&mut self, var: &Place) {
        self.aliases.kill(var);
        let mut merged = false;
        for w in &mut self.worlds {
            merged |= w.known.remove(var).is_some();
            w.left.kill(var);
        }
        if merged {
            self.tidy();
        }
    }
}

/// Computes [`Effects`]; as an [`Analysis`], what has happened so far.
pub struct Tracker<'a> {
    program: &'a Program,
    done: &'a AllEffects,
    /// Pointer parameters by index, unless the function changes them.
    params: BTreeMap<Place, u32>,
    /// Parameters that no longer lead to what the caller passed.
    moved: BTreeSet<Root>,
    /// Variables that are returned or tested.
    telling: BTreeSet<Place>,
}

impl<'a> Tracker<'a> {
    pub fn new(program: &'a Program, done: &'a AllEffects, f: FnIdx) -> Tracker<'a> {
        let func = program.func(f);
        let mut moved = BTreeSet::new();
        let mut telling = BTreeSet::new();
        let mut copies = vec![];
        for b in &func.blocks {
            for s in &b.stmts {
                let (StmtKind::Assign { dst, .. } | StmtKind::Call { dst: Some(dst), .. }) =
                    &s.kind
                else {
                    continue;
                };
                let Some(p) = Place::of(dst).filter(|p| p.path.is_empty()) else {
                    continue;
                };
                if let StmtKind::Assign { src, .. } = &s.kind {
                    copies.extend(Place::of(src).map(|q| (p.clone(), q)));
                }
                if matches!(p.root, Root::Param(_)) {
                    moved.insert(p.root);
                }
            }
            if let Some(e) = term_expr(&b.term) {
                walk(e, &mut |e| {
                    if let Some(p) = Place::of(e).filter(|p| p.path.is_empty() && !p.is_global()) {
                        telling.insert(p);
                    }
                });
            }
        }
        while let Some(i) = copies
            .iter()
            .position(|(p, q)| telling.contains(p) && !telling.contains(q))
        {
            let (_, q) = copies.swap_remove(i);
            telling.insert(q);
        }
        let pointers = (0..).zip(&func.params);
        let pointers = pointers.filter(|(_, p)| p.ty.kind == TyKind::Ptr);
        let pointers = pointers.map(|(i, p)| (Place::var(Root::Param(p.name.as_str().into())), i));
        Tracker {
            program,
            done,
            params: pointers.filter(|(p, _)| !moved.contains(&p.root)).collect(),
            moved,
            telling,
        }
    }

    fn values(&self, w: &World, e: &Expr) -> Ranges {
        if let Some(v) = const_int(e) {
            return Ranges::single(v);
        }
        let p = Place::of(e);
        let known = p.and_then(|p| w.known.get(&p).cloned());
        known.unwrap_or_else(Ranges::all)
    }

    pub fn effects(&self, f: FnIdx) -> Effects {
        let mut outs: Vec<Out> = vec![];
        let flow = Flow::run(self.program, f, self);
        flow.replay(self.program, f, self, |at, step, st| {
            let Step::Term(Term {
                kind: TermKind::Return { value },
                ..
            }) = step
            else {
                return;
            };
            let made = value.as_ref().and_then(Place::of);
            let made = made.map(|p| st.aliases.canonical(&p));
            let made = made.filter(|p| matches!(p.root, Root::Local(_) | Root::Temp(_)));
            for w in &st.worlds {
                let mut left = Left::default();
                for (p, v) in w.left.iter() {
                    let unchanged = *v == Vals::OLD;
                    let visible = match p.root {
                        Root::Param(_) => p.is_indirect() && !self.moved.contains(&p.root),
                        Root::Global(_) => true,
                        _ => false,
                    };
                    if visible {
                        left.set(p.clone(), *v);
                    }
                    if unchanged {
                        continue;
                    }
                    if let Some(rest) = made.as_ref().and_then(|m| p.strip_prefix(m)) {
                        if let [Proj::Deref, rest @ ..] = rest {
                            let mut q = result();
                            q.path.extend_from_slice(rest);
                            left.set(q, *v);
                        }
                    }
                    // `*out = p`: what `p` leads to is the caller's now.
                    if matches!(p.root, Root::Local(_) | Root::Temp(_)) && p.is_indirect() {
                        for q in st.aliases.locations(p) {
                            if matches!(q.root, Root::Param(_)) && !self.moved.contains(&q.root) {
                                left.set(q, *v);
                            }
                        }
                    }
                }
                let result = value.as_ref().map_or(Ranges::all(), |e| self.values(w, e));
                let nulls = w.nulls.clone();
                let same = |o: &&mut Out| (&o.result, &o.nulls, o.at) == (&result, &nulls, at);
                match outs.iter_mut().find(same) {
                    Some(o) => {
                        join(&mut o.left, &left);
                    }
                    None => outs.push(Out {
                        result,
                        nulls,
                        at,
                        left,
                    }),
                }
            }
        });
        Effects::new(outs)
    }

    /// The place in the caller for a place of the callee.
    pub fn translate(
        program: &Program,
        g: FnIdx,
        call: &Call,
        aliases: &Aliases,
        p: &Place,
    ) -> Option<Place> {
        let mut to = match &p.root {
            Root::Global(_) => return Some(p.clone()),
            Root::Param(n) => {
                let a = call.args.get(program.param_index(g, n)? as usize)?;
                Place::of(&Expr::Deref {
                    e: a.clone().into(),
                })?
            }
            Root::Temp(_) if p.path.starts_with(&result().path) && p.root == result().root => {
                Place::of(call.dst?)?.then(Proj::Deref)
            }
            _ => return None,
        };
        let [Proj::Deref, rest @ ..] = &p.path[..] else {
            return None;
        };
        to.path.extend_from_slice(rest);
        Some(aliases.storage(&to))
    }

    fn call(&self, at: Point, call: &Call, st: &mut State) {
        let program = self.program;
        let Some(site) = program.calls().site(at) else {
            return;
        };
        let dst = call.dst.and_then(Place::of);
        let new = dst.as_ref().map(|d| d.clone().then(Proj::Deref));
        let mut out: Vec<World> = vec![];
        let mut after = st.aliases.clone();
        if let Some(d) = &dst {
            after.kill(d);
        }
        let targets: Vec<&Target> = site.callees().collect();
        for t in &targets {
            let effects = match &t.func {
                FnRef::Def(g) => (*g, self.done.get(*g).clone()),
                FnRef::Lib(_) => {
                    let mut worlds = st.worlds.clone();
                    for w in &mut worlds {
                        self.library(t, call, st, w);
                    }
                    out.extend(worlds);
                    continue;
                }
            };
            let (g, effects) = effects;
            if effects.brief.is_empty() {
                out.extend(st.worlds.iter().cloned());
                continue;
            }
            for w in &st.worlds {
                for o in &effects.brief {
                    // `f(&x)` never passes NULL.
                    let given = |i: &u32| call.args.get(*i as usize).map(strip_casts);
                    let object = |i| matches!(given(i), Some(Expr::Addr { .. }));
                    if o.nulls.iter().any(object) {
                        continue;
                    }
                    let mut w2 = w.clone();
                    if let Some(d) = &dst {
                        w2.left.kill(d);
                    }
                    let mut news = vec![];
                    for (p, v) in o.left.iter() {
                        let returned = matches!(p.root, Root::Temp(_));
                        let names = if returned { &after } else { &st.aliases };
                        let Some(q) = Self::translate(program, g, call, names, p) else {
                            continue;
                        };
                        if !q.is_precise() {
                            continue;
                        }
                        let mut v = *v;
                        if v.old {
                            v = look(&w.left, &q);
                            v.maybe = true;
                        }
                        news.push((q, v));
                    }
                    for (q, v) in news {
                        w2.write(&q, v);
                    }
                    if let Some(d) = dst.as_ref().filter(|d| self.telling.contains(d)) {
                        w2.known.remove(d);
                        if !o.result.is_all() {
                            w2.known.insert(d.clone(), o.result.clone());
                        }
                    }
                    out.push(w2);
                }
            }
        }
        if targets.is_empty() {
            out = st.worlds.clone();
        }
        st.aliases = after;
        // The result itself.
        if let Some(d) = &dst {
            let d = st.aliases.storage(d);
            for w in &mut out {
                if d.is_precise() && (d.is_indirect() || d.is_global() || !d.path.is_empty()) {
                    let below = new.as_ref().and_then(|n| w.left.get(n).copied());
                    w.write(&d, Vals::SET);
                    if let (Some(n), Some(v)) = (&new, below) {
                        w.left.set(n.clone(), v);
                    }
                }
            }
        }
        if !out.is_empty() {
            st.worlds = out;
        }
        st.tidy();
    }

    fn library(&self, t: &Target, call: &Call, st: &State, w: &mut World) {
        let model = self.program.model(&t.func);
        if let Some(d) = call.dst.and_then(Place::of) {
            w.known.remove(&d);
            w.left.kill(&d);
            let heap = |m: &models::FnModel| {
                let mut a = m.allocates.iter();
                m.frees.is_empty() && a.any(|a| a.kind == "heap" && a.out.is_none())
            };
            if let Some(m) = model.filter(|m| heap(m)) {
                let v = if m.clears { Vals::int(0) } else { Vals::RAW };
                w.left.set(d.then(Proj::Deref), v);
            }
        }
        for (a, i) in call.args.iter().zip(0u32..) {
            let pointee = Place::of(&Expr::Deref {
                e: a.clone().into(),
            });
            let Some(p) = pointee.map(|p| st.aliases.storage(&p)) else {
                continue;
            };
            let into = |s: &&models::Sink| {
                s.role == SinkRole::Size && s.buffer == Some(i) && s.reads != Some(i)
            };
            let fill = model.and_then(|m| m.sinks.iter().find(into));
            let copied = model.is_some_and(|m| {
                m.flows.iter().any(|f| f.to == Some(i))
                    || m.sources.iter().any(|s| s.out == Some(i) || s.rest)
            });
            let zero = fill.is_some_and(|s| {
                let mut rest = call.args.iter().zip(0u32..);
                !copied && rest.all(|(a, j)| j == i || j == s.arg || const_int(a) == Some(0))
            });
            if zero {
                w.write(&p, Vals::int(0));
            } else if fill.is_some() || copied || matches!(strip_casts(a), Expr::Addr { .. }) {
                w.write(&p, Vals::SET);
            }
        }
    }
}

impl Analysis for Tracker<'_> {
    type State = State;

    fn entry(&self, _: FnIdx) -> State {
        State {
            aliases: Aliases::default(),
            worlds: vec![World {
                known: BTreeMap::new(),
                nulls: BTreeSet::new(),
                left: Left::default(),
            }],
            joined: false,
        }
    }

    fn stmt(&self, at: Point, stmt: &Stmt, st: &mut State) {
        match &stmt.kind {
            StmtKind::Uninit { var } => {
                let p = Place::var(Root::Local(Arc::from(var.as_str())));
                for w in &mut st.worlds {
                    w.write(&p, Vals::RAW);
                }
            }
            StmtKind::Assign { dst, src } => {
                let Some(d) = Place::of(dst) else { return };
                let to = st.aliases.storage(&d);
                let from = Place::of(src).map(|p| st.aliases.storage(&p));
                let mut again = false;
                walk(src, &mut |e| again |= Place::of(e).as_ref() == Some(&d));
                let plain = d.path.is_empty() && !d.is_global();
                for w in &mut st.worlds {
                    if plain && self.telling.contains(&d) {
                        let r = self.values(w, src);
                        w.known.remove(&d);
                        if !r.is_all() {
                            w.known.insert(d.clone(), r);
                        }
                    }
                    if !to.is_precise() {
                        continue;
                    }
                    let v = match (const_int(src), &from) {
                        (Some(v), _) => Vals::int(v),
                        (None, Some(q)) if q.is_precise() => {
                            let v = look(&w.left, q);
                            // What was there before is another place's value.
                            Vals {
                                old: false,
                                set: v.set || v.old,
                                ..v
                            }
                        }
                        _ => Vals::SET,
                    };
                    // `n = n + 1` moves it on; it was set up before.
                    let v = if again { v.or(look(&w.left, &to)) } else { v };
                    w.write(&to, v);
                }
                st.aliases.assign(&d, src);
                if plain {
                    st.tidy();
                }
            }
            StmtKind::Call { .. } => {
                let call = self.program.call(at).expect("a call");
                self.call(at, &call, st);
            }
            StmtKind::Opaque { .. } => {}
        }
    }

    fn edge(&self, edge: &Edge, st: &mut State) -> bool {
        let Some((e, allowed)) = edge.values() else {
            return true;
        };
        // A cast that remains may change the value; its sign is what counts.
        if matches!(e, Expr::Cast { ty, .. } if ty.signed == Some(false)) {
            return true;
        }
        let Some(p) = Place::of(e) else { return true };
        let param = self.params.get(&st.aliases.canonical(&p));
        let one = match allowed.as_slice() {
            [(a, b)] if a == b => Some(*a),
            _ => None,
        };
        let place = st.aliases.storage(&p);
        let object = place.is_precise() && (place.is_global() || !place.path.is_empty());
        let null = allowed == Ranges::single(0);
        st.worlds.retain_mut(|w| {
            if let Some(i) = param.filter(|_| null) {
                w.nulls.insert(*i);
            }
            if object {
                let now = look(&w.left, &place);
                if now
                    .only_ints()
                    .is_some_and(|v| !v.iter().any(|v| allowed.contains(*v)))
                {
                    return false;
                }
                // `if (c->fd != -1) close(c->fd);` leaves -1 either way.
                if let Some(v) = one {
                    w.write(&place, Vals::int(v));
                }
            }
            let Some(r) = w.known.get(&p) else {
                return true;
            };
            let now = r.intersect(&allowed);
            let possible = !now.is_empty();
            if possible {
                w.known.insert(p.clone(), now);
            }
            possible
        });
        if st.worlds.is_empty() {
            return false;
        }
        st.tidy();
        true
    }
}
