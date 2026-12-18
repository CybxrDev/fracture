//! Follows pointers through one function, and sums up what it does to its
//! caller's memory.

use super::memory::*;
use super::spot::Spot;
use crate::ir::*;
use crate::program::expr::{const_int, dereferenced, stmt_exprs, strip_casts, term_expr};
use crate::program::flow::EdgeKind;
use crate::program::models::{FnModel, NullKind, SinkRole};
use crate::program::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;

/// Outcomes kept per function.
const MAX_OUTCOMES: usize = 3;
/// Facts of each kind kept per outcome, the ones closest to the caller first.
const MAX_FACTS: usize = 16;
/// Pointers between a parameter or global and what is known about it.
const MAX_DISTANCE: usize = 2;
/// Places one expression may name. More say nothing useful.
const MAX_PLACES: usize = 4;
/// Targets guessed from their signature say too little to follow.
const MIN_CONFIDENCE: f64 = 0.5;

/// What a function does to memory its caller can see. Places start at its
/// parameters and globals; values are those at the start of the call.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Summary {
    /// Ways it can end. Empty if it never returns, or is not known yet.
    pub outcomes: Vec<Outcome>,
    /// Pointers it follows and relies on being alive.
    pub uses: BTreeMap<Spot, Use>,
    /// Returns memory it allocated.
    pub allocates: bool,
    /// Something is freed while it runs, so it is worth a closer look.
    pub sees_frees: bool,
}

#[derive(Debug, Clone, Default, PartialEq)]
pub struct Outcome {
    /// Values that lead here.
    pub given: Vec<(Spot, Ranges)>,
    pub frees: BTreeMap<Spot, Freed>,
    /// Places left with another content, or pointing to freed memory.
    pub stores: BTreeMap<Spot, Vec<Val>>,
    pub ret: Vec<(Val, Ranges)>,
    /// The result is a reference count of this object.
    pub counter: Option<Option<Spot>>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Use {
    pub at: Point,
    /// Passed on: the function that follows it, and its name for it.
    pub via: Option<(FnIdx, Spot)>,
    pub conditional: bool,
    pub confidence: f64,
}

impl Summary {
    /// The call that freed `what`: a value of the caller, a place left
    /// dangling, or the result.
    pub fn dead(&self, what: Spot) -> Option<&Dead> {
        let freed = self.outcomes.iter().find_map(|o| o.frees.get(&what));
        if let Some(f) = freed {
            return Some(&f.dead);
        }
        self.outcomes.iter().find_map(|o| {
            let vals = match what == returned() {
                true => o.ret.iter().map(|(v, _)| v).collect::<Vec<_>>(),
                false => o.stores.get(&what)?.iter().collect(),
            };
            vals.into_iter().find_map(|v| v.dead.as_ref())
        })
    }
}

/// Where the result is kept when a function returns.
pub fn returned() -> Spot {
    Spot::var(Root::Temp("#ret".into()))
}

/// Something a statement needs to be alive.
pub struct Need<'a> {
    pub vals: Vec<Val>,
    pub what: What<'a>,
}

#[derive(Clone)]
pub enum What<'a> {
    Follows(&'a Expr),
    /// Passed to this library function.
    Given(&'a Expr, FnRef),
    /// Freed by this library function.
    Freed(&'a Expr, FnRef),
    /// Followed or freed inside this project function, under this name.
    Inside {
        target: &'a Target,
        def: FnIdx,
        place: Spot,
        frees: bool,
        certain: bool,
    },
}

pub struct Tracker<'a> {
    pub program: &'a Program,
    pub summaries: &'a Summaries<Summary>,
    facts: RefCell<HashMap<FnIdx, Rc<Facts>>>,
}

/// Syntactic facts about one function.
#[derive(Default)]
struct Facts {
    statics: HashSet<String>,
    /// Fields and globals counted down in it.
    counts: HashSet<Vec<String>>,
}

/// How other code would name the same count.
fn count_key(p: &Place) -> Option<Vec<String>> {
    if let Some((r, f)) = p.field() {
        return Some(vec![r.into(), f.into()]);
    }
    match &p.root {
        Root::Global(g) => Some(vec![g.to_string()]),
        _ => None,
    }
}

/// `e - 1`, as `e`.
fn decrement(e: &Expr) -> Option<&Expr> {
    match strip_casts(e) {
        Expr::Bin { op, l, r }
            if op == "-" && const_int(r) == Some(1) || op == "+" && const_int(r) == Some(-1) =>
        {
            Some(strip_casts(l))
        }
        _ => None,
    }
}

/// The object a count is kept in.
fn owner(count: Spot) -> Option<Spot> {
    Val::live(Sym::Addr(count)).block()
}

impl<'a> Tracker<'a> {
    pub fn new(program: &'a Program, summaries: &'a Summaries<Summary>) -> Self {
        Tracker {
            program,
            summaries,
            facts: RefCell::default(),
        }
    }

    fn facts(&self, f: FnIdx) -> Rc<Facts> {
        if let Some(x) = self.facts.borrow().get(&f) {
            return x.clone();
        }
        let func = self.program.func(f);
        let mut out = Facts::default();
        for v in func.locals.iter().filter(|v| v.is_static) {
            out.statics.insert(v.name.clone());
        }
        for s in func.blocks.iter().flat_map(|b| &b.stmts) {
            match &s.kind {
                StmtKind::Assign { dst, src } if decrement(src).is_some() => {
                    out.counts
                        .extend(Place::of(dst).as_ref().and_then(count_key));
                }
                _ => {}
            }
        }
        let out = Rc::new(out);
        self.facts.borrow_mut().insert(f, out.clone());
        out
    }

    fn variable(&self, f: FnIdx, e: &Expr) -> Option<Spot> {
        let p = Place::of(e)?;
        match &p.root {
            // Shared between calls, like a global.
            Root::Local(n) if self.facts(f).statics.contains(&**n) => {
                let id = format!("{}::{n}", self.program.func(f).id);
                Some(Spot::var(Root::Global(id.into())))
            }
            _ => Some(Spot::from(&p)),
        }
    }

    /// The storage an lvalue names, with the freed pointer it goes through.
    fn locs(&self, f: FnIdx, e: &Expr, p: &Path) -> Vec<(Spot, Option<Dead>)> {
        let through = |e: &Expr, to: &dyn Fn(&Val) -> Option<Spot>| {
            let vals = self.eval(f, e, p);
            vals.into_iter()
                .filter_map(|v| Some((to(&v)?, v.dead)))
                .collect()
        };
        match e {
            Expr::Var { .. } => self.variable(f, e).map(|p| (p, None)).into_iter().collect(),
            Expr::Field { base, record, name } => {
                let mut out = self.locs(f, base, p);
                for (l, _) in &mut out {
                    *l = l.then(Proj::Field {
                        record: record.as_str().into(),
                        name: name.as_str().into(),
                    });
                }
                out
            }
            Expr::Deref { e } => few(through(e, &Val::pointee)),
            Expr::Index { base, idx } => {
                let i = const_int(idx);
                few(through(base, &|v| v.element(i)))
            }
            Expr::Cast { e, .. } => self.locs(f, e, p),
            _ => vec![],
        }
    }

    pub fn eval(&self, f: FnIdx, e: &Expr, p: &Path) -> Vec<Val> {
        let unknown = || vec![Val::live(Sym::Other)];
        if let Some(i) = const_int(e) {
            return vec![Val::int(i)];
        }
        match e {
            Expr::Cast { e, .. } => self.eval(f, e, p),
            Expr::Addr { e } => addresses(self.locs(f, e, p)),
            Expr::Bin { op, l, r } if op == "+" || op == "-" => {
                let is_ptr = |e: &Expr| {
                    let t = self.program.type_of(f, e);
                    t.is_some_and(|t| matches!(t.kind, TyKind::Ptr | TyKind::Array))
                };
                let base = match (is_ptr(l), is_ptr(r)) {
                    (true, false) => l,
                    (false, true) => r,
                    _ => return unknown(),
                };
                let mut vals = self.eval(f, base, p);
                for v in &mut vals {
                    v.sym = v.element(None).map_or(Sym::Other, address);
                }
                vals
            }
            Expr::Var { .. } | Expr::Field { .. } | Expr::Deref { .. } | Expr::Index { .. } => {
                let locs = self.locs(f, e, p);
                match self.program.type_of(f, e).map(|t| t.kind) {
                    Some(TyKind::Array) => return addresses(locs),
                    Some(TyKind::Record) => return unknown(),
                    _ => {}
                }
                let mut out: Vec<Val> = locs.iter().flat_map(|(l, _)| p.read(*l)).collect();
                if out.is_empty() {
                    return unknown();
                }
                out.sort_unstable();
                out.dedup();
                out
            }
            _ => unknown(),
        }
    }

    /// Declared type of a place, where its path tells it.
    fn type_of(&self, f: FnIdx, p: Spot) -> Option<&'a Ty> {
        let func = self.program.func(f);
        let p = p.place();
        let mut ty = match &p.root {
            Root::Param(n) => func.params.iter().find(|v| v.name == **n).map(|v| &v.ty),
            Root::Local(n) => func.locals.iter().find(|v| v.name == **n).map(|v| &v.ty),
            Root::Global(n) => self.program.global(n).map(|g| &g.ty),
            Root::Temp(_) => None,
        };
        for step in &p.path {
            ty = match step {
                Proj::Deref | Proj::Index(_) => ty.and_then(|t| t.elem.as_deref()),
                Proj::Field { record, name } => {
                    let fields = &self.program.record(record)?.fields;
                    fields.iter().find(|x| x.name == **name).map(|x| &x.ty)
                }
            };
        }
        ty
    }

    /// Writes to storage, and accounts for other names it may have.
    fn store(&self, f: FnIdx, p: &mut Path, locs: &[Spot], vals: Vec<Val>) {
        write(p, locs, vals);
        self.other_names(f, p, locs);
    }

    /// `written` may also be known under names that were not updated.
    fn other_names(&self, f: FnIdx, p: &mut Path, written: &[Spot]) {
        let (mut fields, mut types) = (BTreeSet::new(), vec![]);
        for l in written {
            let derefs = l.derefs();
            match l.last() {
                // `*link = next` may be any pointer of that type.
                Some(Proj::Deref) if l.made_by().is_some() || l.len() > 1 => {
                    types.push(self.type_of(f, *l));
                }
                Some(last @ Proj::Field { .. }) if l.made_by().is_some() || derefs > 1 => {
                    fields.insert(last);
                }
                _ => {}
            }
        }
        types.dedup();
        if fields.is_empty() && types.is_empty() {
            return;
        }
        p.may_overwrite(|q| {
            let same_field = !fields.is_empty() && q.last().is_some_and(|x| fields.contains(&x));
            (same_field
                || !types.is_empty() && {
                    let mine = self.type_of(f, q);
                    types.iter().any(|t| match (t, mine) {
                        (Some(a), Some(b)) => alike(a, b),
                        _ => true,
                    })
                })
                && !written.contains(&q)
        });
    }

    fn plain_locs(&self, f: FnIdx, e: &Expr, p: &Path) -> Vec<Spot> {
        self.locs(f, e, p).into_iter().map(|(l, _)| l).collect()
    }

    fn assign(&self, at: Point, dst: &Expr, src: &Expr, p: &mut Path) {
        let f = at.func;
        let to = self.plain_locs(f, dst, p);
        let ty = self.program.type_of(f, dst);
        if let Some(r) = ty.filter(|t| t.kind == TyKind::Record) {
            let from = self.plain_locs(f, src, p);
            let record = r.record.as_deref().and_then(|r| self.program.record(r));
            let mut parts = vec![];
            if let (Some(record), [from]) = (record, &from[..]) {
                for x in record.fields.iter().filter(|x| x.ty.kind == TyKind::Ptr) {
                    let part = Proj::Field {
                        record: record.name.as_str().into(),
                        name: x.name.as_str().into(),
                    };
                    parts.push((part.clone(), p.read((*from).then(part))));
                }
            }
            for l in &to {
                p.erase(*l);
                for (part, vals) in &parts {
                    p.write((*l).then(part.clone()), vals.clone());
                }
            }
            return;
        }
        let old = decrement(src).map(|e| self.eval(f, e, p));
        let mut vals = self.eval(f, src, p);
        let before = to.first().map(|l| p.read(*l));
        p.renew(at);
        for v in &mut vals {
            let stale = match &v.sym {
                Sym::At(q) | Sym::Addr(q) => q.made_by() == Some((at.block, at.stmt)),
                Sym::Other => true,
                Sym::Int(_) => false,
            };
            if stale {
                v.sym = match v.dead {
                    None => Sym::At(result_of(at, 0)),
                    Some(_) => Sym::Other,
                };
            }
        }
        if let (Some(old), [l]) = (old, &to[..]) {
            if before.as_ref() == Some(&old) {
                for v in old.iter().chain(&vals) {
                    if let Sym::At(q) = &v.sym {
                        p.counters.insert(*q, owner(*l));
                    }
                }
            }
        }
        self.store(f, p, &to, vals);
    }

    fn call(&self, at: Point, stmt: &Stmt, mut p: Path) -> Vec<Path> {
        let call = as_call(stmt).expect("only used for calls");
        let site = self.program.calls().site(at);
        let targets: Vec<&Target> = site.map_or(vec![], |s| s.callees().collect());
        // Arguments that are leftovers of this very call in the last round of
        // a loop lose their name.
        p.renew(at);
        let mut out = vec![];
        for t in &targets {
            let returns = self.program.may_return(&t.func);
            if !returns || t.confidence < MIN_CONFIDENCE {
                continue;
            }
            match &t.func {
                FnRef::Def(g) => out.extend(self.call_project(at, call, *g, &p)),
                FnRef::Lib(n) => out.extend(self.call_library(at, call, n, &p)),
            }
        }
        if out.is_empty() {
            // Anything may have happened.
            p.may_overwrite(|q| q.is_global() || q.derefs() > 0);
            self.finish_call(at, call, &mut p, None, &Ranges::all());
            out.push(p);
        }
        out
    }

    /// Stores the result, `None` being something new.
    fn finish_call(
        &self,
        at: Point,
        call: Call,
        p: &mut Path,
        vals: Option<Vec<Val>>,
        range: &Ranges,
    ) {
        let Some(dst) = call.dst else { return };
        let to = self.plain_locs(at.func, dst, p);
        let new = result_of(at, 0);
        let vals = vals.unwrap_or_else(|| {
            if *range == Ranges::single(0) {
                return vec![Val::int(0)];
            }
            p.limit(new, range);
            vec![Val::live(Sym::At(new))]
        });
        self.store(at.func, p, &to, vals);
    }

    fn call_library(&self, at: Point, call: Call, name: &Arc<str>, before: &Path) -> Vec<Path> {
        let f = at.func;
        let model = self.program.models.get(name);
        let none = FnModel::default();
        let m = model.unwrap_or(&none);
        let decl = self.program.decl(name);
        let mut p = before.clone();
        let freed = self.freed_args(f, call, m);
        for (i, a) in call.args.iter().enumerate() {
            let reads_only = decl
                .and_then(|d| d.params.get(i))
                .is_some_and(|t| t.s.starts_with("const "));
            if reads_only || freed.iter().any(|(e, _)| std::ptr::eq(*e, a)) {
                continue;
            }
            for v in self.eval(f, a, &p) {
                let Some(block) = v.pointee() else { continue };
                if matches!(v.sym, Sym::Addr(_)) {
                    let scalar = self.type_of(f, block);
                    let scalar =
                        scalar.is_some_and(|t| !matches!(t.kind, TyKind::Record | TyKind::Array));
                    let new = result_of(at, i as u32 + 1);
                    p.erase(block);
                    if scalar {
                        p.write(block, vec![Val::live(Sym::At(new))]);
                    }
                } else {
                    // It may have cleared the pointers in there.
                    p.may_overwrite(|q| q.starts_with(block));
                }
            }
        }
        if let Some(a) = m.decrements.and_then(|i| call.args.get(i as usize)) {
            for v in self.eval(f, a, &p) {
                if let Some(count) = v.pointee() {
                    p.counters.insert(result_of(at, 0), owner(count));
                }
            }
        }
        let same = m.returns_arg.and_then(|i| call.args.get(i as usize));
        let same = same.map(|a| self.eval(f, a, before));
        let mut range = Ranges::all();
        if m.returns_null == Some(NullKind::Never) {
            range = Ranges::single(0).complement();
        }
        let dead = Dead {
            at,
            via: None,
            counted: false,
        };
        let mut done = vec![];
        let mut paths = vec![p];
        for (arg, on_success) in freed {
            let vals = self.eval(f, arg, before);
            let held = self.plain_locs(f, arg, before);
            if on_success {
                let failed = match m.returns_null {
                    Some(_) => Ranges::single(0),
                    None => m.failure.clone(),
                };
                if !failed.is_empty() {
                    for q in &paths {
                        let mut q = q.clone();
                        self.finish_call(at, call, &mut q, None, &failed);
                        done.push(q);
                    }
                    range = failed.complement();
                }
            }
            paths = free(paths, &vals, &held, &dead, false);
        }
        for mut p in paths {
            self.finish_call(at, call, &mut p, same.clone(), &range);
            done.push(p);
        }
        done
    }

    /// Pointer arguments a library function frees, and whether only when it
    /// succeeds.
    fn freed_args<'e>(&self, f: FnIdx, call: Call<'e>, m: &FnModel) -> Vec<(&'e Expr, bool)> {
        let frees = m.frees.iter().filter(|x| !x.contents);
        frees
            .filter_map(|x| {
                let a = call.args.get(x.arg as usize)?;
                let ty = self.program.type_of(f, a);
                // File descriptors are not memory.
                let pointer = ty.is_none_or(|t| matches!(t.kind, TyKind::Ptr | TyKind::Array));
                pointer.then_some((a, x.on_success_only))
            })
            .collect()
    }

    /// Storage a callee names `place`, and the pointers held there, as seen by
    /// the caller at the call.
    fn translate(
        &self,
        f: FnIdx,
        args: &[Expr],
        g: FnIdx,
        place: Spot,
        p: &Path,
    ) -> (Vec<Spot>, Vec<Val>) {
        let place = place.place();
        let mut path = &place.path[..];
        let mut locs = match &place.root {
            Root::Param(n) => {
                let i = self.program.param_index(g, n);
                let Some(a) = i.and_then(|i| args.get(i as usize)) else {
                    return (vec![], vec![Val::live(Sym::Other)]);
                };
                if path.is_empty() {
                    return (self.plain_locs(f, a, p), self.eval(f, a, p));
                }
                match path[0] {
                    Proj::Deref => {
                        path = &path[1..];
                        let vals = self.eval(f, a, p);
                        vals.iter().filter_map(Val::pointee).collect()
                    }
                    _ => self.plain_locs(f, a, p),
                }
            }
            _ => vec![Spot::var(place.root.clone())],
        };
        for step in path {
            locs = match step {
                Proj::Deref => {
                    let vals = locs.iter().flat_map(|l| p.read(*l));
                    let to: BTreeSet<Spot> = vals.filter_map(|v| v.pointee()).collect();
                    few(to.into_iter().collect())
                }
                // Merges with an index the pointer already has.
                Proj::Index(i) => locs
                    .into_iter()
                    .filter_map(|l| Val::live(address(l)).element(*i))
                    .collect(),
                step => locs.into_iter().map(|l| l.then(step.clone())).collect(),
            };
        }
        let mut vals: Vec<Val> = locs.iter().flat_map(|l| p.read(*l)).collect();
        if vals.is_empty() {
            vals.push(Val::live(Sym::Other));
        }
        vals.sort_unstable();
        vals.dedup();
        (locs, vals)
    }

    /// Whether the callee can end this way, given what the caller knows.
    fn possible(&self, f: FnIdx, args: &[Expr], g: FnIdx, o: &Outcome, p: &Path) -> bool {
        o.given.iter().all(|(q, r)| {
            let (_, vals) = self.translate(f, args, g, *q, p);
            vals.iter().any(|v| !p.range(v).intersect(r).is_empty())
        })
    }

    fn call_project(&self, at: Point, call: Call, g: FnIdx, before: &Path) -> Vec<Path> {
        let f = at.func;
        let summary = self.summaries.get(g);
        let translate = |q: Spot| self.translate(f, call.args, g, q, before);
        let dead = |place: Spot| Dead {
            at,
            via: Some((g, place)),
            counted: false,
        };
        let possible: Vec<&Outcome> = summary
            .outcomes
            .iter()
            .filter(|o| self.possible(f, call.args, g, o, before))
            .collect();
        let mut out = vec![];
        for o in &possible {
            let mut p = before.clone();
            for (q, r) in &o.given {
                if let [Val {
                    sym: Sym::At(s),
                    dead: None,
                }] = &translate(*q).1[..]
                {
                    p.limit(*s, r);
                }
            }
            for other in &possible {
                for q in other.frees.keys().filter(|q| !o.frees.contains_key(*q)) {
                    if let [v] = &translate(*q).1[..] {
                        if let (Some(b), None) = (v.block(), &v.dead) {
                            p.spared.insert(b, (at, g, *q));
                        }
                    }
                }
            }
            let mut paths = vec![p];
            for (q, freed) in &o.frees {
                let (mut held, vals) = translate(*q);
                let within = |x: &Spot| q.derefs() > x.derefs() && q.starts_with(*x);
                if o.frees.keys().any(within) {
                    // The place goes too. Only copies elsewhere matter.
                    if vals.len() > 1 {
                        continue;
                    }
                    held.clear();
                }
                paths = free(paths, &vals, &held, &dead(*q), freed.partial);
            }
            let mut stores = vec![];
            for (n, (q, vals)) in o.stores.iter().enumerate() {
                let to = translate(*q).0;
                let part = (call.args.len() + 1 + n) as u32;
                let vals = vals
                    .iter()
                    .flat_map(|v| self.bring_back(v, result_of(at, part), &dead(*q), &translate));
                stores.push((to, vals.collect::<Vec<Val>>()));
            }
            let written: Vec<Spot> = stores.iter().flat_map(|(to, _)| to.clone()).collect();
            let new = result_of(at, 0);
            let mut ret: Vec<Val> = vec![];
            let mut limits = Ranges::empty();
            for (v, r) in &o.ret {
                let back = self.bring_back(v, new, &dead(returned()), &translate);
                if back.iter().any(|v| v.sym == Sym::At(new)) {
                    limits = limits.union(r);
                }
                ret.extend(back);
            }
            ret.sort_unstable();
            ret.dedup();
            let pointers: Vec<&Val> = ret.iter().filter(|v| !v.is_int()).collect();
            if pointers.len() > 1 && pointers.iter().all(|v| v.dead.is_none()) && related(&pointers)
            {
                // Something found in a structure.
                ret.retain(Val::is_int);
                ret.push(Val::live(Sym::At(new)));
                limits = Ranges::all();
            }
            for mut p in paths {
                for (to, vals) in &stores {
                    write(&mut p, to, vals.clone());
                }
                self.other_names(f, &mut p, &written);
                if !limits.is_empty() {
                    p.limit(new, &limits);
                }
                if let Some(owner) = &o.counter {
                    let owner = match owner {
                        Some(q) => translate(*q).1.iter().find_map(Val::block),
                        None => None,
                    };
                    p.counters.insert(new, owner);
                }
                let ret = (!ret.is_empty()).then(|| ret.clone());
                self.finish_call(at, call, &mut p, ret, &Ranges::all());
                out.push(p);
            }
        }
        if out.is_empty() {
            let mut p = before.clone();
            self.finish_call(at, call, &mut p, None, &Ranges::all());
            out.push(p);
        }
        out
    }

    /// A value a callee left behind, in the caller's terms. `new` names it if
    /// the caller has no name for it.
    fn bring_back(
        &self,
        v: &Val,
        new: Spot,
        dead: &Dead,
        translate: &dyn Fn(Spot) -> (Vec<Spot>, Vec<Val>),
    ) -> Vec<Val> {
        let mut out = match &v.sym {
            Sym::Int(_) => return vec![*v],
            Sym::At(q) if from_caller(*q) => translate(*q).1,
            Sym::Addr(l) if from_caller(*l) => {
                let to = translate(*l).0;
                to.into_iter().map(|l| Val::live(address(l))).collect()
            }
            _ => vec![Val::live(Sym::At(new))],
        };
        if v.dead.is_some() {
            for v in out.iter_mut().filter(|v| !v.is_int()) {
                v.dead.get_or_insert(*dead);
            }
        }
        out
    }

    /// Everything a statement or terminator needs to be alive.
    pub fn needs(&self, at: Point, step: Step<'a>, p: &Path) -> Vec<Need<'a>> {
        let f = at.func;
        let mut followed: Vec<&'a Expr> = vec![];
        let mut note = |e: &'a Expr| followed.push(e);
        match step {
            Step::Stmt(s) => stmt_exprs(s)
                .into_iter()
                .for_each(|e| dereferenced(e, &mut note)),
            Step::Term(t) => term_expr(t)
                .into_iter()
                .for_each(|e| dereferenced(e, &mut note)),
        }
        let mut out: Vec<Need> = followed
            .into_iter()
            .map(|e| Need {
                vals: self.eval(f, e, p),
                what: What::Follows(e),
            })
            .collect();
        let (Some(call), Some(site)) = (self.program.call(at), self.program.calls().site(at))
        else {
            return out;
        };
        for t in site.callees().filter(|t| t.confidence >= MIN_CONFIDENCE) {
            match &t.func {
                FnRef::Lib(n) => {
                    let Some(m) = self.program.models.get(n) else {
                        continue;
                    };
                    let freed = self.freed_args(f, call, m);
                    for (e, _) in &freed {
                        out.push(Need {
                            vals: self.eval(f, e, p),
                            what: What::Freed(e, t.func.clone()),
                        });
                    }
                    let mut read: BTreeSet<usize> = m.nonnull.iter().map(|i| *i as usize).collect();
                    for x in &m.flows {
                        let last = if x.rest { call.args.len() } else { 0 };
                        read.insert(x.from as usize);
                        read.extend(x.from as usize..last);
                    }
                    for x in m.sinks.iter().filter(|x| x.role == SinkRole::Format) {
                        // `%p` prints a pointer without following it.
                        let format = x.arg as usize;
                        let text = call.args.get(format).map(strip_casts);
                        if matches!(text, Some(Expr::Str { v }) if !v.contains("%p")) {
                            read.extend(format + 1..call.args.len());
                        }
                    }
                    for e in read.into_iter().filter_map(|i| call.args.get(i)) {
                        if !freed.iter().any(|(x, _)| std::ptr::eq(*x, e)) {
                            out.push(Need {
                                vals: self.eval(f, e, p),
                                what: What::Given(e, t.func.clone()),
                            });
                        }
                    }
                }
                FnRef::Def(g) => {
                    let summary = self.summaries.get(*g);
                    let mut inside = |q: Spot, frees, certain| {
                        out.push(Need {
                            vals: self.translate(f, call.args, *g, q, p).1,
                            what: What::Inside {
                                target: t,
                                def: *g,
                                place: q,
                                frees,
                                certain,
                            },
                        })
                    };
                    let mut frees: BTreeMap<Spot, bool> = BTreeMap::new();
                    let all = &summary.outcomes;
                    for o in all.iter().filter(|o| self.possible(f, call.args, *g, o, p)) {
                        for (q, x) in &o.frees {
                            let always = !x.partial && all.iter().all(|o| o.frees.contains_key(q));
                            frees.insert(*q, always);
                        }
                    }
                    for (q, u) in &summary.uses {
                        // A use before an unconditional free is only skipped
                        // for NULL.
                        let certain = !u.conditional || frees.get(q) == Some(&true);
                        inside(*q, false, certain);
                    }
                    for (q, always) in frees {
                        inside(q, true, always);
                    }
                }
            }
        }
        out
    }

    pub fn summarize(&self, f: FnIdx) -> Summary {
        let func = self.program.func(f);
        let flow = Flow::run(self.program, f, self);
        let mut uses: BTreeMap<Spot, Use> = BTreeMap::new();
        let mut avoidable: HashMap<u32, bool> = HashMap::new();
        let mut exits = State::default();
        let mut sees_frees = false;
        flow.replay(self.program, f, self, |at, step, st| {
            // The step borrows from the program, but its type does not say so.
            let step = match step {
                Step::Stmt(_) => Step::Stmt(self.program.stmt(at).expect("a statement")),
                Step::Term(_) => Step::Term(&self.program.block(at).term),
            };
            for p in &st.paths {
                sees_frees |= p.sees_frees();
                for n in self.needs(at, step, p) {
                    let (via, confidence, conditional) = match n.what {
                        What::Inside { frees: true, .. } | What::Freed(..) => continue,
                        What::Inside {
                            target,
                            def,
                            place,
                            certain,
                            ..
                        } => {
                            let inner = &self.summaries.get(def).uses[&place];
                            let c = target.confidence * inner.confidence;
                            (Some((def, place)), c, !certain)
                        }
                        _ => (None, 1.0, false),
                    };
                    for v in n.vals.iter().filter(|v| v.dead.is_none()) {
                        let Some(b) = v.block().filter(|b| from_caller(*b)) else {
                            continue;
                        };
                        let skippable = *avoidable
                            .entry(at.block)
                            .or_insert_with(|| self.program.avoidable(f, at.block));
                        let new = Use {
                            at,
                            via,
                            conditional: conditional || skippable || n.vals.len() > 1,
                            confidence,
                        };
                        match uses.get_mut(&b) {
                            Some(old) if old.conditional && !new.conditional => *old = new,
                            None => {
                                uses.insert(b, new);
                            }
                            _ => {}
                        }
                    }
                }
            }
            if let Step::Term(Term {
                kind: TermKind::Return { value },
                ..
            }) = step
            {
                for p in &st.paths {
                    exits.add(self.at_exit(f, value.as_ref(), p), MAX_OUTCOMES);
                }
            }
        });
        let mut allocates = false;
        let outcomes = exits.paths.into_iter().map(|mut p| {
            let ret = p.env.remove(&returned()).unwrap_or_default();
            allocates |= ret.iter().any(|v| match &v.sym {
                Sym::At(q) => q.is_var() && self.is_new(f, *q),
                _ => false,
            });
            let counter = ret.iter().find_map(|v| match &v.sym {
                Sym::At(q) => p.counters.get(q).cloned(),
                _ => None,
            });
            let ret = ret.into_iter().map(|v| {
                let r = p.range(&v);
                (v, r)
            });
            let ret = ret.collect();
            // Numbers matter to callers only as flags, and what is merely
            // not known any more does not matter.
            p.env.retain(|k, vals| {
                let number = self.type_of(f, *k).is_some_and(|t| t.kind != TyKind::Ptr);
                (!number || vals.iter().all(Val::is_int)) && *vals != [Val::live(Sym::Other)]
            });
            let changed = |k: Spot| p.env.contains_key(&k);
            let given = p
                .ranges
                .iter()
                .filter(|(k, _)| k.is_var() || p.freed.contains_key(*k) || changed(**k));
            let given = closest(given.map(|(k, r)| (*k, r.clone())));
            let is_dead = |vals: &[Val]| vals.iter().any(|v| v.dead.is_some());
            let (left, other): (Vec<_>, Vec<_>) =
                p.env.into_iter().partition(|(_, vals)| is_dead(vals));
            let mut stores = closest(other);
            stores.extend(closest(left));
            Outcome {
                given: given.into_iter().collect(),
                frees: closest(p.freed),
                stores,
                ret,
                counter,
            }
        });
        let outcomes = outcomes.collect();
        Summary {
            outcomes,
            uses: closest(uses),
            allocates: allocates && func.ret.kind == TyKind::Ptr,
            sees_frees,
        }
    }

    /// Whether a made-up place holds memory allocated by that statement.
    pub fn is_new(&self, f: FnIdx, p: Spot) -> bool {
        let Some((block, stmt)) = p.made_by() else {
            return false;
        };
        let at = Point {
            func: f,
            block,
            stmt,
        };
        let site = self.program.calls().site(at);
        site.is_some_and(|s| {
            s.callees().any(|t| match &t.func {
                FnRef::Def(g) => self.summaries.get(*g).allocates,
                lib => {
                    let m = self.program.model(lib);
                    m.is_some_and(|m| !m.allocates.is_empty())
                }
            })
        })
    }

    /// The part of a final state the caller can see. Frees at the end of a
    /// reference count are left out: the caller's own reference prevents them.
    fn at_exit(&self, f: FnIdx, value: Option<&Expr>, p: &Path) -> Path {
        let mut out = p.clone();
        let mut ret = value.map_or(vec![], |e| match self.program.func(f).ret.kind {
            TyKind::Record => vec![],
            _ => self.eval(f, e, p),
        });
        for v in &mut ret {
            // One spelling for everything only this function knows.
            if let (Sym::Other, None) = (&v.sym, &v.dead) {
                v.sym = Sym::At(Spot::var(Root::Temp("#other".into())));
            }
        }
        out.env.retain(|k, _| outlives(*k));
        out.env.insert(returned(), ret);
        for vals in out.env.values_mut() {
            for v in vals.iter_mut() {
                if v.dead.as_ref().is_some_and(|d| d.counted) {
                    v.dead = None;
                }
            }
        }
        out.env.retain(|k, vals| *vals != [Val::live(Sym::At(*k))]);
        out.freed.retain(|k, x| from_caller(*k) && !x.dead.counted);
        out.spared.clear();
        out.counted.clear();
        out
    }

    /// Applies what a branch says about two values.
    fn compare(&self, f: FnIdx, t: &Test, p: &mut Path) -> bool {
        let (l, r) = (self.eval(f, t.lhs, p), self.eval(f, t.rhs, p));
        let equal = match t.rel {
            Rel::Eq => true,
            Rel::Ne => false,
            _ => return true,
        };
        let known = |v: &Val| !matches!(v.sym, Sym::Other);
        if !l.iter().chain(&r).all(known) {
            return true;
        }
        for (e, mine, theirs) in [(t.lhs, &l, &r), (t.rhs, &r, &l)] {
            let [other] = &theirs[..] else { continue };
            if mine.len() > 1 {
                let mut left = mine.clone();
                left.retain(|v| (v.sym == other.sym) == equal || equal && !v.is_int());
                if left.is_empty() {
                    return false;
                }
                if let [l] = &self.plain_locs(f, e, p)[..] {
                    p.write(*l, left);
                }
            } else if !equal && mine[0].sym == other.sym {
                return false;
            }
        }
        if let ([a], [b]) = (&l[..], &r[..]) {
            // Now two names for the same thing: use the first everywhere.
            if let (true, Sym::At(_), Sym::At(q), None, None) =
                (equal && a != b, &a.sym, &b.sym, &a.dead, &b.dead)
            {
                for v in p.env.values_mut().flatten() {
                    if v == b {
                        v.sym = a.sym;
                    }
                }
                if q.made_by().is_none() || !q.is_var() {
                    let slot = p.env.entry(*q);
                    slot.or_insert_with(|| vec![*a]);
                }
            }
        }
        true
    }

    /// Whether `value` tested here is a reference count, and of what.
    fn note_count(&self, f: FnIdx, e: &Expr, vals: &[Val], p: &mut Path) {
        let facts = self.facts(f);
        let mut found = vec![];
        for v in vals {
            if let Sym::At(q) = &v.sym {
                if let Some(o) = p.counters.get(q) {
                    found.push(*o);
                } else if count_key(&q.place()).is_some_and(|k| facts.counts.contains(&k)) {
                    found.push(owner(*q));
                }
            }
        }
        for l in self.plain_locs(f, e, p) {
            if count_key(&l.place()).is_some_and(|k| facts.counts.contains(&k)) {
                found.push(owner(l));
            }
        }
        p.counted.extend(found);
    }
}

/// Frees what `vals` point to on all paths. `held` is where the pointer
/// is kept.
fn free(paths: Vec<Path>, vals: &[Val], held: &[Spot], dead: &Dead, partial: bool) -> Vec<Path> {
    let split = paths.len() < MAX_PATHS;
    let paths = paths.into_iter();
    paths
        .flat_map(|p| free_on(p, vals, held, dead, partial, split))
        .collect()
}

/// Frees on one path. If the pointer may be one of several and `split` is
/// set, each gets its own path.
fn free_on(
    p: Path,
    vals: &[Val],
    held: &[Spot],
    dead: &Dead,
    partial: bool,
    split: bool,
) -> Vec<Path> {
    let targets: Vec<&Val> = vals.iter().filter(|v| !v.is_int()).collect();
    let mut out = vec![];
    match targets[..] {
        [] => out.push(p),
        [v] => {
            let mut p = p;
            match v.block() {
                Some(b) if v.dead.is_none() => p.kill_block(b, *dead, partial),
                None if !partial => held.iter().for_each(|l| p.kill_content(*l, dead)),
                _ => {}
            }
            out.push(p);
        }
        _ if !split || related(&targets) || held.len() != 1 => {
            let mut p = p;
            if !partial {
                held.iter().for_each(|l| p.kill_content(*l, dead));
            }
            out.push(p);
        }
        _ => {
            for v in targets {
                let mut q = p.clone();
                q.write(held[0], vec![*v]);
                out.extend(free_on(
                    q,
                    std::slice::from_ref(v),
                    held,
                    dead,
                    partial,
                    false,
                ));
            }
        }
    }
    out
}

/// Nothing instead of too much.
fn few<T>(all: Vec<T>) -> Vec<T> {
    if all.len() > MAX_PLACES {
        return vec![];
    }
    all
}

/// The facts closest to the caller.
fn closest<T>(all: impl IntoIterator<Item = (Spot, T)>) -> BTreeMap<Spot, T> {
    let near = |p: Spot| p.derefs() <= MAX_DISTANCE;
    let mut all: Vec<(Spot, T)> = all.into_iter().filter(|(p, _)| near(*p)).collect();
    all.sort_by_key(|(p, _)| p.len());
    all.truncate(MAX_FACTS);
    all.into_iter().collect()
}

fn write(p: &mut Path, locs: &[Spot], vals: Vec<Val>) {
    if let [l] = locs {
        return p.write(*l, vals);
    }
    for l in locs {
        let mut all = p.read(*l);
        all.extend(vals.iter().cloned());
        p.write(*l, all);
    }
}

fn addresses(locs: Vec<(Spot, Option<Dead>)>) -> Vec<Val> {
    if locs.is_empty() {
        return vec![Val::live(Sym::Other)];
    }
    let vals = locs.into_iter().map(|(l, dead)| Val {
        sym: address(l),
        dead,
    });
    vals.collect()
}

/// Whether two pointers could point to the same type of thing.
fn alike(a: &Ty, b: &Ty) -> bool {
    a.kind == b.kind
        && match (&a.elem, &b.elem) {
            (Some(a), Some(b)) => a.kind == b.kind && a.record == b.record && a.bits == b.bits,
            _ => true,
        }
}

impl Analysis for Tracker<'_> {
    type State = State;

    fn entry(&self, _: FnIdx) -> State {
        State {
            paths: vec![Path::default()],
        }
    }

    fn stmt(&self, at: Point, stmt: &Stmt, st: &mut State) {
        match &stmt.kind {
            StmtKind::Assign { dst, src } => {
                for p in &mut st.paths {
                    self.assign(at, dst, src, p);
                }
            }
            StmtKind::Call { .. } => {
                let paths = std::mem::take(&mut st.paths);
                st.paths = paths
                    .into_iter()
                    .flat_map(|p| self.call(at, stmt, p))
                    .collect();
                st.shrink();
            }
            StmtKind::Uninit { var } => {
                let l = Spot::var(Root::Local(var.as_str().into()));
                for p in &mut st.paths {
                    p.erase(l);
                }
            }
            StmtKind::Opaque { .. } => {}
        }
    }

    fn edge(&self, edge: &Edge, st: &mut State) -> bool {
        let f = edge.from.func;
        st.paths.retain_mut(|p| {
            p.collect();
            let Some((e, allowed)) = edge.values() else {
                return match &edge.kind {
                    EdgeKind::Cond(t) => self.compare(f, t, p),
                    _ => true,
                };
            };
            let is_ptr = |t: &Ty| t.kind == TyKind::Ptr;
            if matches!(e, Expr::Cast { .. }) && !self.program.type_of(f, e).is_some_and(is_ptr) {
                // Says something about the converted value only.
                let vals = self.eval(f, e, p);
                self.note_count(f, strip_casts(e), &vals, p);
                return true;
            }
            let e = strip_casts(e);
            let vals = self.eval(f, e, p);
            let mut left = vals.clone();
            left.retain(|v| !p.range(v).intersect(&allowed).is_empty());
            self.note_count(f, e, &left, p);
            match &left[..] {
                [] => return false,
                [Val {
                    sym: Sym::At(q),
                    dead: None,
                }] if !p.limit(*q, &allowed) => {
                    return false;
                }
                _ => {}
            }
            if left.len() < vals.len() {
                if let [l] = &self.plain_locs(f, e, p)[..] {
                    let nulls = left.iter().any(|v| p.is_null(v));
                    if !nulls || left.iter().all(Val::is_int) {
                        p.write(*l, left);
                    }
                }
            }
            true
        });
        !st.paths.is_empty()
    }
}
