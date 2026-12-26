//! Follows pointers through one function, and sums up what it does to its
//! caller's memory.

use super::memory::*;
use super::spot::{Spot, Step as To};
use super::table::Table;
use super::vals::{Limits, Vals};
use crate::ir::*;
use crate::program::expr::{const_int, dereferenced, stmt_exprs, strip_casts, term_expr};
use crate::program::flow::EdgeKind;
use crate::program::models::{FnModel, NullKind, Sink, SinkRole};
use crate::program::*;
use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

/// Outcomes kept per function.
const MAX_OUTCOMES: usize = 4;
/// Facts of each kind kept per outcome, the ones closest to the caller first.
const MAX_FACTS: usize = 64;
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

#[derive(Debug, Clone, Default)]
pub struct Outcome {
    /// Values that lead here.
    pub given: Vec<(Spot, Ranges)>,
    pub frees: BTreeMap<Spot, Freed>,
    /// What must hold for each of these to be freed, if anything.
    pub when: BTreeMap<Spot, When>,
    /// Places left with another content, or pointing to freed memory.
    pub stores: BTreeMap<Spot, Vals>,
    /// Objects whose content was replaced, except for `stores`.
    pub wiped: Vec<Spot>,
    pub ret: Vec<(Val, Ranges)>,
    /// The result is a reference count of this object.
    pub counter: Option<Option<Spot>>,
}

/// Whether callers see the same. In recursion, where exactly something was
/// freed may change in every round; the first answer has the shortest path.
impl PartialEq for Outcome {
    fn eq(&self, other: &Outcome) -> bool {
        let seen = |v: &Val| (v.sym, v.dead.is_some());
        let same = |a: &Vals, b: &Vals| a == b || a.iter().map(seen).eq(b.iter().map(seen));
        let frees =
            |o: &Outcome| -> Vec<_> { o.frees.iter().map(|x| (*x.0, x.1.partial)).collect() };
        self.given == other.given
            && self.when == other.when
            && self.wiped == other.wiped
            && frees(self) == frees(other)
            && self.stores.len() == other.stores.len()
            && self
                .stores
                .iter()
                .zip(&other.stores)
                .all(|(a, b)| a.0 == b.0 && same(a.1, b.1))
            && self.ret.len() == other.ret.len()
            && self
                .ret
                .iter()
                .zip(&other.ret)
                .all(|(a, b)| seen(&a.0) == seen(&b.0) && a.1 == b.1)
            && self.counter == other.counter
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Use {
    pub at: Point,
    /// Passed on: the function that follows it, and its name for it.
    pub via: Option<(FnIdx, Spot)>,
    pub conditional: bool,
    /// What must hold for it to be followed.
    pub when: When,
    pub confidence: f64,
}

impl Outcome {
    /// Whether it frees `q` when called from here.
    fn frees(&self, q: Spot, p: &Path, translate: &dyn Fn(Spot) -> Rc<Known>) -> bool {
        let when = self.when.get(&q);
        self.frees.contains_key(&q) && when.is_none_or(|w| happens(w, p, translate))
    }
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

/// Something a statement needs to be alive.
pub struct Need<'a> {
    pub vals: Vec<Val>,
    pub what: What<'a>,
    /// What a callee needs to get there, in our terms.
    when: When,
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

/// Follows one function after the other; make a new one for each, as it keeps
/// what calls did.
pub struct Tracker<'a, 's> {
    pub program: &'a Program,
    pub summaries: &'s Summaries<Summary>,
    facts: RefCell<HashMap<FnIdx, Rc<Facts>>>,
    /// Types of places in the function looked at last.
    types: RefCell<(Option<FnIdx>, HashMap<Spot, Option<&'a Ty>, Fast>)>,
    /// Fields by record and name.
    fields: RefCell<HashMap<Box<str>, HashMap<Box<str>, To, Fast>, Fast>>,
    calls: RefCell<Calls>,
}

/// What each call did when its block was last visited. Most of the ways that
/// reach it are the same the next time.
#[derive(Default)]
struct Calls {
    last: HashMap<Point, Seen>,
    /// Places in `last`, which limits the memory it takes.
    size: usize,
}

struct Seen {
    before: Vec<Path>,
    /// Per way before.
    after: Vec<Vec<(End, Path)>>,
    /// All of `after`, merged as needed.
    merged: State,
}

impl Seen {
    fn size(&self) -> usize {
        let after = self.after.iter().flatten().map(|x| &x.1);
        let after = after.chain(&self.merged.paths);
        self.before
            .iter()
            .chain(after)
            .map(|p| 8 + p.env.len())
            .sum()
    }
}

/// Which way a call ended: the number of the callee, and of its outcome.
type End = (usize, usize);

/// Places kept in [`Calls`], of 16 bytes each.
const MAX_SEEN: usize = 2_000_000;

/// Syntactic facts about one function.
#[derive(Default)]
struct Facts {
    statics: HashSet<Name>,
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

impl<'a, 's> Tracker<'a, 's> {
    pub fn new(program: &'a Program, summaries: &'s Summaries<Summary>) -> Self {
        Tracker {
            program,
            summaries,
            facts: RefCell::default(),
            types: RefCell::default(),
            fields: RefCell::default(),
            calls: RefCell::default(),
        }
    }

    fn facts(&self, f: FnIdx) -> Rc<Facts> {
        if let Some(x) = self.facts.borrow().get(&f) {
            return x.clone();
        }
        let func = self.program.func(f);
        let mut out = Facts::default();
        for v in func.locals.iter().filter(|v| v.is_static) {
            out.statics.insert(v.name);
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

    /// The step to a field.
    fn field(&self, record: &str, name: &str) -> To {
        let mut all = self.fields.borrow_mut();
        if let Some(step) = all.get(record).and_then(|r| r.get(name)) {
            return *step;
        }
        let step = To::of(Proj::Field {
            record: record.into(),
            name: name.into(),
        });
        let fields = all.entry(record.into()).or_default();
        fields.insert(name.into(), step);
        step
    }

    fn variable(&self, f: FnIdx, e: &Expr) -> Option<Spot> {
        let p = Place::of(e)?;
        match &p.root {
            // Shared between calls, like a global.
            Root::Local(n) if self.facts(f).statics.contains(n) => {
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
                let field = self.field(record, name);
                for (l, _) in &mut out {
                    *l = l.step(field);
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

    /// Whether an lvalue may also name storage that is not known, so that
    /// `locs` misses it.
    fn leads_astray(&self, f: FnIdx, e: &Expr, p: &Path) -> bool {
        match e {
            Expr::Field { base, .. } => self.leads_astray(f, base, p),
            Expr::Cast { e, .. } => self.leads_astray(f, e, p),
            Expr::Deref { e } | Expr::Index { base: e, .. } => {
                let vals = self.eval(f, e, p);
                vals.iter().any(|v| !v.is_int() && v.pointee().is_none())
            }
            _ => false,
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
                let mut out = read_all(p, locs.iter().map(|(l, _)| *l));
                if out.is_empty() {
                    return unknown();
                }
                if self.leads_astray(f, e, p) {
                    out.push(Val::live(Sym::Other));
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
        let mut known = self.types.borrow_mut();
        if known.0 != Some(f) {
            *known = (Some(f), HashMap::default());
        }
        *known.1.entry(p).or_insert_with(|| self.find_type(f, p))
    }

    /// Whether a place follows a structure as if it were a pointer. That is a
    /// callee which casts its `void *` to a type the caller did not pass.
    fn is_nonsense(&self, f: FnIdx, p: Spot) -> bool {
        let mut at = Some(p);
        while let Some(q) = at {
            let from = q.parent();
            if matches!(q.last(), Some(Proj::Deref)) {
                let ty = from.and_then(|x| self.type_of(f, x));
                if ty.is_some_and(|t| t.kind == TyKind::Record) {
                    return true;
                }
            }
            at = from;
        }
        false
    }

    fn find_type(&self, f: FnIdx, p: Spot) -> Option<&'a Ty> {
        let func = self.program.func(f);
        let p = p.place();
        let mut ty = match &p.root {
            Root::Param(n) => func.params.iter().find(|v| v.name == *n).map(|v| &v.ty),
            Root::Local(n) => func.locals.iter().find(|v| v.name == *n).map(|v| &v.ty),
            Root::Global(n) => self.program.global(n).map(|g| &g.ty),
            Root::Temp(_) => None,
        };
        for step in &p.path {
            ty = match step {
                Proj::Deref | Proj::Index(_) => ty.and_then(|t| t.elem.as_deref()),
                Proj::Field { record, name } => {
                    let fields = &self.program.record(record)?.fields;
                    fields.iter().find(|x| x.name == *name).map(|x| &x.ty)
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

    /// Writes to storage that is not known: any of the same kind, then.
    fn stray_write(&self, f: FnIdx, p: &mut Path, dst: &Expr) {
        match strip_casts(dst) {
            Expr::Field { record, name, .. } => {
                let field = Some(self.field(record, name));
                p.may_overwrite(|q| q.last_step() == field);
            }
            Expr::Deref { .. } | Expr::Index { .. } => {
                if let Some(ty) = self.program.type_of(f, dst) {
                    p.may_overwrite(|q| self.type_of(f, q).is_none_or(|t| alike(ty, t)));
                }
            }
            _ => {}
        }
    }

    /// `written` may also be known under names that were not updated.
    fn other_names(&self, f: FnIdx, p: &mut Path, written: &[Spot]) {
        let (mut fields, mut types) = (BTreeSet::new(), vec![]);
        for l in written {
            if self.is_nonsense(f, *l) {
                continue;
            }
            let derefs = l.derefs();
            match l.last() {
                // `*link = next` may be any pointer of that type.
                Some(Proj::Deref) if l.is_made() || l.len() > 1 => {
                    types.push(self.type_of(f, *l));
                }
                Some(Proj::Field { .. }) if l.is_made() || derefs > 1 => {
                    fields.extend(l.last_step());
                }
                _ => {}
            }
        }
        types.dedup();
        if fields.is_empty() && types.is_empty() {
            return;
        }
        p.may_overwrite(|q| {
            let same_field =
                !fields.is_empty() && q.last_step().is_some_and(|x| fields.contains(&x));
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
                    parts.push((part, p.read((*from).then(part)).to_vec()));
                }
            }
            for l in &to {
                p.erase(*l);
                for (part, vals) in &parts {
                    p.write((*l).then(*part), vals.clone());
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
                Sym::Int(_) | Sym::NonZero | Sym::Negative => false,
            };
            if stale {
                v.sym = match v.dead {
                    None => Sym::At(result_of(at, 0)),
                    Some(_) => Sym::Other,
                };
            }
        }
        if let (Some(old), [l]) = (old, &to[..]) {
            if before.is_some_and(|b| b[..] == old[..]) {
                for v in old.iter().chain(&vals) {
                    if let Sym::At(q) = &v.sym {
                        p.counters.insert(*q, owner(*l));
                    }
                }
            }
        }
        let from = Place::of(src).map(|_| self.plain_locs(f, src, p));
        if to.is_empty() {
            self.stray_write(f, p, dst);
        }
        self.store(f, p, &to, vals);
        if let (Some([from]), [to]) = (from.as_deref(), &to[..]) {
            if from != to {
                p.copied(*from, *to);
            }
        }
    }

    /// The effect of a call on all ways that lead there.
    fn call_all(&self, at: Point, stmt: &Stmt, st: &mut State) {
        let calls = &mut *self.calls.borrow_mut();
        let mut old = calls.last.remove(&at);
        if let Some(seen) = &old {
            if seen.before == st.paths {
                st.clone_from(&seen.merged);
                calls.last.extend(old.map(|seen| (at, seen)));
                return;
            }
            calls.size -= seen.size();
        }
        let before = std::mem::take(&mut st.paths);
        let mut after = vec![];
        for p in &before {
            let known = old.as_mut().and_then(|seen| {
                let i = seen.before.iter().position(|q| q == p)?;
                Some(std::mem::take(&mut seen.after[i]))
            });
            // A way that was taken above is computed again; every call has at
            // least one outcome.
            let known = known.filter(|all| !all.is_empty());
            after.push(known.unwrap_or_else(|| self.call(at, stmt, p.clone())));
        }
        st.paths = after.iter().flatten().map(|x| x.1.clone()).collect();
        let tested = as_call(stmt).is_some_and(|c| c.dst.is_some());
        if tested && before.len() > 1 && st.is_crowded() {
            // What comes next may test how the call ended. How it got here is
            // older news.
            st.paths = same_ends(after.iter().flatten().cloned().collect());
        }
        // All ways a tested call ended are kept, even if they are large.
        if !tested || st.paths.len() > MAX_PATHS {
            st.shrink();
        }
        let seen = Seen {
            before,
            after,
            merged: st.clone(),
        };
        let size = seen.size();
        if calls.size + size <= MAX_SEEN {
            calls.size += size;
            calls.last.insert(at, seen);
        }
    }

    fn call(&self, at: Point, stmt: &Stmt, mut p: Path) -> Vec<(End, Path)> {
        let call = as_call(stmt).expect("only used for calls");
        let site = self.program.calls().site(at);
        let targets: Vec<&Target> = site.map_or(vec![], |s| s.callees().collect());
        // Arguments that are leftovers of this very call in the last round of
        // a loop lose their name.
        p.renew(at);
        let mut out = vec![];
        for (n, t) in targets.iter().enumerate() {
            let returns = self.program.may_return(&t.func);
            if !returns || t.confidence < MIN_CONFIDENCE {
                continue;
            }
            let ends = match &t.func {
                FnRef::Def(g) => self.call_project(at, call, *g, &p),
                FnRef::Lib(name) => {
                    let ends = self.call_library(at, call, name, &p);
                    ends.into_iter().enumerate().collect()
                }
            };
            out.extend(ends.into_iter().map(|(i, p)| ((n, i), p)));
        }
        if out.is_empty() {
            // Anything may have happened.
            p.may_overwrite(|q| q.is_global() || q.derefs() > 0);
            self.finish_call(at, call, &mut p, None, &Ranges::all());
            out.push(((0, 0), p));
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

    fn call_library(&self, at: Point, call: Call, name: &Name, before: &Path) -> Vec<Path> {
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
            let to = || -> Vec<Spot> {
                let vals = self.eval(f, a, &p);
                vals.iter().filter_map(Val::pointee).collect()
            };
            let pointer = |l: &Spot| self.type_of(f, *l).is_some_and(|t| t.kind == TyKind::Ptr);
            let gives = m.allocates.iter().any(|x| x.out == Some(i as u32));
            if let Some(to) = gives.then(to).filter(|to| to.iter().all(pointer)) {
                let new = result_of(at, i as u32 + 1);
                self.store(f, &mut p, &to, vec![Val::live(Sym::At(new))]);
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
        for x in &m.sinks {
            if let Some(whole) = self.replaces(f, call, x) {
                for v in self.eval(f, whole, &p) {
                    if let (Sym::At(_), Some(l)) = (v.sym, v.pointee()) {
                        p.wipe(l);
                    }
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
            let by = Free {
                dead,
                partial: false,
                when: &[],
            };
            paths = free(paths, &vals, &held, &held, &by);
        }
        for mut p in paths {
            self.finish_call(at, call, &mut p, same.clone(), &range);
            done.push(p);
        }
        done
    }

    /// The argument pointing to an object of which every byte is replaced:
    /// `memset(p, 0, sizeof(*p))`.
    fn replaces<'e>(&self, f: FnIdx, call: Call<'e>, x: &Sink) -> Option<&'e Expr> {
        if x.role != SinkRole::Size || x.reads == x.buffer {
            return None;
        }
        let Expr::Sizeof { v: size, .. } = strip_casts(call.args.get(x.arg as usize)?) else {
            return None;
        };
        let to = strip_casts(call.args.get(x.buffer? as usize)?);
        let ty = self.program.type_of(f, to)?.elem.as_deref()?;
        let record = self.program.record(ty.record.as_deref()?)?;
        let pointers = record.fields.iter().filter(|x| x.ty.kind == TyKind::Ptr);
        // `sizeof(p)` is a frequent mistake.
        let least = pointers.filter_map(|x| x.ty.bits).sum::<u32>() / 8;
        (*size >= u64::from(least.max(9))).then_some(to)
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
        // Some pointer on the way may lead to storage that is not known.
        let mut astray = false;
        let mut to_storage = |vals: &[Val]| -> Vec<Spot> {
            astray |= vals.iter().any(|v| !v.is_int() && v.pointee().is_none());
            vals.iter().filter_map(Val::pointee).collect()
        };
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
                        to_storage(&vals)
                    }
                    _ => self.plain_locs(f, a, p),
                }
            }
            _ => vec![Spot::var(place.root)],
        };
        for step in path {
            locs = match step {
                Proj::Deref => {
                    let vals = read_all(p, locs.iter().copied());
                    let to: BTreeSet<Spot> = to_storage(&vals).into_iter().collect();
                    few(to.into_iter().collect())
                }
                // Merges with an index the pointer already has.
                Proj::Index(i) => locs
                    .into_iter()
                    .filter_map(|l| Val::live(address(l)).element(*i))
                    .collect(),
                step => locs.into_iter().map(|l| l.then(*step)).collect(),
            };
        }
        let mut vals = read_all(p, locs.iter().copied());
        if vals.is_empty() || astray {
            vals.push(Val::live(Sym::Other));
        }
        vals.sort_unstable();
        vals.dedup();
        (locs, vals)
    }

    /// Whether a value can only point to a variable, a member or an array
    /// element. The first member does not count: its address is that of the
    /// whole object.
    fn is_part(&self, v: &Val) -> bool {
        let Sym::Addr(l) = v.sym else { return false };
        match l.last() {
            None => true,
            Some(Proj::Index(i)) => i != Some(0),
            Some(Proj::Field { record, name }) => {
                let all = self.program.record(&record).map(|r| &r.fields);
                let first = all.and_then(|f| f.first());
                // An array of things is not what the object starts as.
                first.is_some_and(|f| *f.name != *name || f.ty.kind == TyKind::Array)
            }
            Some(Proj::Deref) => false,
        }
    }

    /// Whether the callee frees an argument that can only point to a part of
    /// an object.
    fn frees_a_part(&self, f: FnIdx, args: &[Expr], g: FnIdx, o: &Outcome, p: &Path) -> bool {
        let params = &self.program.func(g).params;
        args.iter().zip(params).any(|(a, param)| {
            let place = Spot::var(Root::Param(param.name.as_str().into()));
            let vals = || self.eval(f, a, p);
            o.frees.contains_key(&place)
                && !vals().is_empty()
                && vals().iter().all(|v| self.is_part(v))
        })
    }

    /// The ways it can end, with the number of the outcome.
    fn call_project(&self, at: Point, call: Call, g: FnIdx, before: &Path) -> Vec<(usize, Path)> {
        let f = at.func;
        let summary = self.summaries.get(g);
        // Outcomes mostly speak of the same places.
        let known: RefCell<HashMap<Spot, Rc<Known>, Fast>> = RefCell::default();
        let translate = |q: Spot| -> Rc<Known> {
            if let Some(x) = known.borrow().get(&q) {
                return x.clone();
            }
            let new = Rc::new(self.translate(f, call.args, g, q, before));
            known.borrow_mut().insert(q, new.clone());
            new
        };
        let dead = |place: Spot| Dead {
            at,
            via: Some((g, place)),
            counted: false,
        };
        let possible: Vec<(usize, &Outcome)> = summary
            .outcomes
            .iter()
            .enumerate()
            .filter(|(_, o)| possible(o, before, &translate))
            .collect();
        // Part of a larger object cannot be freed by itself. If the callee
        // does not always free it, some flag tells it not to.
        let sound = |(_, o): &(usize, &Outcome)| !self.frees_a_part(f, call.args, g, o, before);
        let sound: Vec<(usize, &Outcome)> = possible.iter().copied().filter(sound).collect();
        let possible = if sound.is_empty() { possible } else { sound };
        let mut out = vec![];
        for (end, o) in &possible {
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
            for (_, other) in &possible {
                for q in other.frees.keys().filter(|q| !o.frees.contains_key(*q)) {
                    if !other.frees(*q, before, &translate) {
                        continue;
                    }
                    if let [v] = &translate(*q).1[..] {
                        if let (Some(b), None) = (v.block(), &v.dead) {
                            p.spared.insert(b, (at, g, *q));
                        }
                    }
                }
            }
            let mut paths = vec![p];
            for (q, freed) in &o.frees {
                if !o.frees(*q, before, &translate) {
                    continue;
                }
                let known = translate(*q);
                let (held, vals) = &*known;
                let mut kept = &held[..];
                let within = |x: &Spot| q.derefs() > x.derefs() && q.starts_with(*x);
                if o.frees.keys().any(within) {
                    // The place goes too. Only copies elsewhere matter.
                    if vals.len() > 1 {
                        continue;
                    }
                    kept = &[];
                }
                let when = o.when.get(q).map_or(vec![], |w| ours(w, &translate));
                let by = Free {
                    dead: dead(*q),
                    partial: freed.partial,
                    when: &when,
                };
                paths = free(paths, vals, kept, held, &by);
            }
            let mut stores = vec![];
            for (n, (q, vals)) in o.stores.iter().enumerate() {
                let to = translate(*q).0.clone();
                let part = (call.args.len() + 1 + n) as u32;
                let vals = vals.iter().map(|v| {
                    let spared = |b| o.frees.contains_key(&b) && !o.frees(b, before, &translate);
                    match v.dead.and(v.block()).is_some_and(spared) {
                        true => Val::live(v.sym),
                        false => *v,
                    }
                });
                let vals = vals
                    .flat_map(|v| self.bring_back(&v, result_of(at, part), &dead(*q), &translate));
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
            let number = self.program.func(g).ret.kind == TyKind::Int;
            if number && ret.len() > 1 {
                // One name for all, so that a test of one copy tells about the
                // others.
                let all = o.ret.iter().map(|(_, r)| r);
                limits = all.fold(Ranges::empty(), |a, r| a.union(r));
                ret = vec![Val::live(Sym::At(new))];
            }
            let pointers: Vec<&Val> = ret.iter().filter(|v| !v.is_int()).collect();
            if pointers.len() > 1 && pointers.iter().all(|v| v.dead.is_none()) && related(&pointers)
            {
                // Something found in a structure.
                ret.retain(Val::is_int);
                ret.push(Val::live(Sym::At(new)));
                limits = Ranges::all();
            }
            for mut p in paths {
                for q in &o.wiped {
                    if let [to] = translate(*q).0[..] {
                        p.wipe(to);
                    }
                }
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
                out.push((*end, p));
            }
        }
        if out.is_empty() {
            let mut p = before.clone();
            self.finish_call(at, call, &mut p, None, &Ranges::all());
            out.push((0, p));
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
        translate: &dyn Fn(Spot) -> Rc<Known>,
    ) -> Vec<Val> {
        let mut out = match &v.sym {
            Sym::Int(_) | Sym::Other => return vec![*v],
            Sym::At(q) if from_caller(*q) => translate(*q).1.clone(),
            Sym::Addr(l) if from_caller(*l) => {
                let to = &translate(*l).0;
                to.iter().map(|l| Val::live(address(*l))).collect()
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
    fn needs(&self, at: Point, step: Step<'a>, p: &Path) -> Vec<Need<'a>> {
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
                when: vec![],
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
                            when: vec![],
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
                                when: vec![],
                            });
                        }
                    }
                }
                FnRef::Def(g) => {
                    let summary = self.summaries.get(*g);
                    let known: RefCell<HashMap<Spot, Rc<Known>, Fast>> = RefCell::default();
                    let translate = |q: Spot| -> Rc<Known> {
                        if let Some(x) = known.borrow().get(&q) {
                            return x.clone();
                        }
                        let new = Rc::new(self.translate(f, call.args, *g, q, p));
                        known.borrow_mut().insert(q, new.clone());
                        new
                    };
                    let mut inside = |q: Spot, frees, certain, when| {
                        out.push(Need {
                            vals: translate(q).1.clone(),
                            what: What::Inside {
                                target: t,
                                def: *g,
                                place: q,
                                frees,
                                certain,
                            },
                            when,
                        })
                    };
                    let mut frees: BTreeMap<Spot, bool> = BTreeMap::new();
                    let all = &summary.outcomes;
                    for o in all.iter().filter(|o| possible(o, p, &translate)) {
                        for (q, x) in &o.frees {
                            if !o.frees(*q, p, &translate) {
                                continue;
                            }
                            let always = !x.partial && all.iter().all(|o| o.frees.contains_key(q));
                            frees.insert(*q, always);
                        }
                    }
                    for (q, u) in &summary.uses {
                        if !happens(&u.when, p, &translate) {
                            continue;
                        }
                        // A use before an unconditional free is only skipped
                        // for NULL.
                        let certain = !u.conditional || frees.get(q) == Some(&true);
                        inside(*q, false, certain, ours(&u.when, &translate));
                    }
                    for (q, always) in frees {
                        inside(q, true, always, vec![]);
                    }
                }
            }
        }
        out
    }

    /// What `f` does, and what there is to report about it if the summaries it
    /// relies on are final.
    pub fn summarize(&self, f: FnIdx) -> (Summary, Vec<(Point, Event<'a>)>) {
        let func = self.program.func(f);
        let mut flow = Flow::run(self.program, f, self);
        if flow.widened {
            flow = flow.refined(self.program, f, self);
        }
        let mut uses: BTreeMap<Spot, Use> = BTreeMap::new();
        let mut avoidable: HashMap<u32, bool> = HashMap::new();
        let mut exits = State::default();
        let mut sees_frees = false;
        let mut events = vec![];
        flow.replay(self.program, f, self, |at, step, st| {
            // The step borrows from the program, but its type does not say so.
            let step = match step {
                Step::Stmt(_) => Step::Stmt(self.program.stmt(at).expect("a statement")),
                Step::Term(_) => Step::Term(&self.program.block(at).term),
            };
            // The same need on every path, in order.
            let mut all: Vec<(What<'a>, ByPath)> = vec![];
            for (i, p) in st.paths.iter().enumerate() {
                sees_frees |= p.sees_frees();
                for n in self.needs(at, step, p) {
                    let what = n.what.clone();
                    let (via, confidence, conditional) = match n.what {
                        What::Inside { frees: true, .. } | What::Freed(..) => {
                            need(&mut all, what, i, n.vals);
                            continue;
                        }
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
                        let mut new = Use {
                            at,
                            via,
                            conditional: conditional || skippable || n.vals.len() > 1,
                            when: p.conditions(b, &n.when),
                            confidence,
                        };
                        match uses.get_mut(&b) {
                            Some(old) if old.conditional && !new.conditional => {
                                either(&mut new.when, &old.when);
                                *old = new;
                            }
                            Some(old) => either(&mut old.when, &new.when),
                            None => {
                                uses.insert(b, new);
                            }
                        }
                    }
                    need(&mut all, what, i, n.vals);
                }
            }
            let found = all
                .into_iter()
                .flat_map(|(what, vals)| compare(what, &vals, st));
            events.extend(found.map(|e| (at, e)));
            if let Step::Term(Term {
                kind: TermKind::Return { value },
                ..
            }) = step
            {
                for p in &st.paths {
                    let left = left_dangling(p);
                    if !left.is_empty() {
                        events.push((at, Event::Leaves(left)));
                    }
                    exits.add(Cow::Owned(self.at_exit(f, value.as_ref(), p)), MAX_OUTCOMES);
                }
            }
        });
        let mut allocates = false;
        let outcomes = exits.paths.into_iter().map(|mut p| {
            let ret = p.env.remove(returned()).map_or(vec![], |v| v.to_vec());
            allocates |= ret.iter().any(|v| match &v.sym {
                Sym::At(q) => q.is_var() && self.is_new(f, *q),
                _ => false,
            });
            let counter = ret.iter().find_map(|v| match &v.sym {
                Sym::At(q) => p.counters.get(*q).copied(),
                _ => None,
            });
            let ret = ret.into_iter().map(|v| {
                let r = p.range(&v).into_owned();
                (v, r)
            });
            let ret = ret.collect();
            // Numbers matter to callers only as flags. A pointer or an output
            // argument that is not known any more does matter: what was there
            // is gone.
            let output = |k: Spot| {
                k.ends_in_deref() && k.parent().is_some_and(|p| p.is_var() && from_caller(p))
            };
            p.env.retain(|k, vals| {
                let number = self.type_of(f, k).is_some_and(|t| t.kind != TyKind::Ptr);
                !number || output(k) || vals.iter().all(Val::is_int)
            });
            let changed = |k: Spot| p.env.contains(k);
            let given = p
                .ranges
                .iter()
                .filter(|(k, _)| from_caller(*k))
                .filter(|(k, _)| k.is_var() || p.freed.contains(*k) || changed(*k));
            let given = closest(given.map(|(k, r)| (k, (**r).clone())));
            let when = p.freed.keys().map(|k| (k, p.freed_when(k)));
            let mut when: BTreeMap<Spot, When> = when.filter(|x| !x.1.is_empty()).collect();
            let wiped = closest(p.wiped);
            // Callers cannot tell apart what they have no name for.
            let own = Sym::At(Spot::var(Root::Temp("#other".into())));
            for vals in p.env.values_mut() {
                let named = |v: &Val| match v.sym {
                    Sym::At(q) | Sym::Addr(q) => from_caller(q),
                    Sym::Int(_) => true,
                    Sym::NonZero | Sym::Negative | Sym::Other => false,
                };
                let all = *vals;
                let renamed = |v: &Val| {
                    // Another object than the freed one stays another one.
                    let same = |d: &Val| d.dead.is_some() && d.sym == v.sym;
                    let other = v.dead.is_none() && all.any_dead() && !all.iter().any(same);
                    let sym = if other { Sym::Other } else { own };
                    (!named(v)).then_some(Val { sym, ..*v })
                };
                if vals.map(renamed) {
                    let mut all = vals.to_vec();
                    all.sort_unstable();
                    all.dedup();
                    *vals = all.into();
                }
            }
            let (left, other): (Vec<_>, Vec<_>) =
                p.env.into_iter().partition(|(_, vals)| vals.any_dead());
            // A caller must not hear that something was freed without hearing
            // that its place got a new value.
            let frees = closest(p.freed);
            when.retain(|k, _| frees.contains_key(k));
            let (vital, other): (Vec<_>, Vec<_>) =
                other.into_iter().partition(|(k, _)| frees.contains_key(k));
            let mut stores = closest(other);
            stores.extend(closest(left));
            stores.extend(vital);
            Outcome {
                given: given.into_iter().collect(),
                frees,
                when,
                stores,
                wiped: wiped.into_keys().collect(),
                ret,
                counter,
            }
        });
        let outcomes = outcomes.collect();
        let summary = Summary {
            outcomes,
            uses: closest(uses),
            allocates: allocates && func.ret.kind == TyKind::Ptr,
            sees_frees,
        };
        (summary, events)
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
        out.env.retain(|k, _| outlives(k));
        out.env.insert(returned(), ret.into());
        for vals in out.env.values_mut() {
            let counted = |v: &Val| v.dead.is_some_and(|d| d.counted);
            vals.map(|v| counted(v).then_some(Val::live(v.sym)));
        }
        out.env
            .retain(|k, vals| vals[..] != [Val::live(Sym::At(k))]);
        out.freed.retain(|k, x| from_caller(k) && !x.dead.counted);
        out.spared = Table::default();
        out.counted = Table::default();
        out.forget_locals();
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
        // `p = q == own ? malloc(n) : realloc(q, n);` and then the same test
        // again: what was freed there is not `own`.
        let differs = |v: &Val| {
            v.dead
                .is_some_and(|d| self.differed_before(t.lhs, t.rhs, d.at))
        };
        let gone = |vals: &[Val]| !vals.is_empty() && vals.iter().all(differs);
        if equal && (gone(&l) || gone(&r)) {
            return false;
        }
        let known = |v: &Val| !matches!(v.sym, Sym::Other | Sym::NonZero | Sym::Negative);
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
                    p.narrow(*l, left);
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
                for vals in p.env.values_mut() {
                    vals.map(|v| (v == b).then_some(*a));
                }
                if q.made_by().is_none() || !q.is_var() {
                    p.env.insert_new(*q, (*a).into());
                }
            }
        }
        true
    }

    /// Whether every way to `at` last passed a test that showed `l` and `r` to
    /// be different.
    fn differed_before(&self, l: &Expr, r: &Expr, at: Point) -> bool {
        let func = self.program.func(at.func);
        // Whether `at` can be reached from a block without passing `by`.
        let reaches = |from: u32, by: u32| {
            let mut seen = HashSet::from([by]);
            let mut todo = vec![from];
            while let Some(b) = todo.pop() {
                if b == at.block {
                    return true;
                }
                if seen.insert(b) {
                    todo.extend(flow::successors(&func.blocks[b as usize].term.kind));
                }
            }
            false
        };
        func.blocks.iter().zip(0u32..).any(|(block, b)| {
            let TermKind::Branch { cond, then, els } = &block.term.kind else {
                return false;
            };
            let Expr::Bin { op, l: x, r: y } = strip_casts(cond) else {
                return false;
            };
            let same = (&**x, &**y) == (l, r) || (&**x, &**y) == (r, l);
            let equal = match op.as_str() {
                "==" => *then,
                "!=" => *els,
                _ => return false,
            };
            same && b != at.block && !reaches(equal, b) && !reaches(func.entry, b)
        })
    }

    /// Whether `value` tested here is a reference count, and of what.
    fn note_count(&self, f: FnIdx, e: &Expr, vals: &[Val], p: &mut Path) {
        let facts = self.facts(f);
        let mut found = vec![];
        for v in vals {
            if let Sym::At(q) = &v.sym {
                if let Some(o) = p.counters.get(*q) {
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
        for o in found {
            p.counted.insert(o, ());
        }
    }
}

/// What one expression may hold on each path, with the number of the path.
type ByPath = Vec<(usize, Vec<Val>)>;

fn need<'a>(all: &mut Vec<(What<'a>, ByPath)>, what: What<'a>, path: usize, vals: Vec<Val>) {
    match all.iter_mut().find(|(w, _)| same(w, &what)) {
        Some((_, all)) => all.push((path, vals)),
        None => all.push((what, vec![(path, vals)])),
    }
}

/// Merges ways after a call that ended the same way.
fn same_ends(after: Vec<(End, Path)>) -> Vec<Path> {
    let mut ends: BTreeMap<End, State> = BTreeMap::new();
    let number = after.iter().map(|x| x.0).collect::<BTreeSet<_>>().len();
    let places = after
        .iter()
        .map(|x| x.1.env.len())
        .max()
        .unwrap_or(0)
        .max(1);
    let all = MAX_PATHS.min((MANY_PLACES / places).max(TOLD_PATHS));
    for (end, p) in after {
        let same = ends.entry(end).or_default();
        same.add(Cow::Owned(p), (all / number).max(1));
    }
    ends.into_values().flat_map(|x| x.paths).collect()
}

/// Something worth reporting, or worth recording as satisfied. It only holds
/// what the states say; what callers and callees do is looked at later.
pub enum Event<'a> {
    /// Something freed may be used.
    Uses {
        what: What<'a>,
        dead: Dead,
        /// The pointer has other possible sources.
        mixed: bool,
        /// Not freed on other paths.
        alive: bool,
    },
    /// `call` could have freed what `expr` holds, but did not.
    Spared {
        expr: &'a Expr,
        call: Point,
        by: FnIdx,
        place: Spot,
    },
    /// Places that point to freed memory at a return.
    Leaves(Vec<(Spot, Dead)>),
}

/// Compares what is needed with what is known to be freed.
fn compare<'a>(what: What<'a>, by_path: &ByPath, st: &State) -> Vec<Event<'a>> {
    let mut deads: BTreeMap<Dead, bool> = BTreeMap::new();
    let mut alive = false;
    for (i, vals) in by_path {
        let p = &st.paths[*i];
        let live = |v: &&Val| v.dead.is_none() && !p.is_null(v);
        // The same pointer, not freed on some of the paths merged here, is not
        // another source. Two that are not known are not the same.
        let known = |v: &Val| !matches!(v.sym, Sym::Other | Sym::NonZero | Sym::Negative);
        let same = |v: &Val, d: &Val| d.dead.is_some() && d.sym == v.sym;
        let freed = |v: &Val| known(v) && vals.iter().any(|d| same(v, d));
        let spared = vals.iter().filter(live).any(freed);
        let live = vals.iter().filter(live).any(|v| !freed(v));
        for d in vals.iter().filter_map(|v| v.dead.as_ref()) {
            *deads.entry(*d).or_insert(true) &= live;
        }
        alive |= live || spared;
    }
    if deads.is_empty() {
        let What::Follows(expr) = what else {
            return vec![];
        };
        // A use of what a call could have freed, but did not on this path.
        let found = by_path.iter().find_map(|(i, vals)| {
            let mut blocks = vals.iter().filter_map(|v| v.block());
            blocks.find_map(|b| st.paths[*i].spared.get(b))
        });
        let found = found.map(|&(call, by, place)| Event::Spared {
            expr,
            call,
            by,
            place,
        });
        return found.into_iter().collect();
    }
    let deads = deads.into_iter().map(|(dead, mixed)| Event::Uses {
        what: what.clone(),
        dead,
        mixed,
        alive,
    });
    deads.collect()
}

fn left_dangling(p: &Path) -> Vec<(Spot, Dead)> {
    let dangling = p.env.iter().filter_map(|(place, vals)| {
        let dead = vals.iter().find_map(|v| v.dead)?;
        (!dead.counted && !p.in_freed_block(place)).then_some((place, dead))
    });
    dangling.collect()
}

fn same(a: &What, b: &What) -> bool {
    match (a, b) {
        (What::Follows(a), What::Follows(b)) => std::ptr::eq(*a, *b),
        (What::Given(a, f), What::Given(b, g)) | (What::Freed(a, f), What::Freed(b, g)) => {
            std::ptr::eq(*a, *b) && f == g
        }
        (
            What::Inside {
                def: a,
                place: p,
                frees: x,
                ..
            },
            What::Inside {
                def: b,
                place: q,
                frees: y,
                ..
            },
        ) => a == b && p == q && x == y,
        _ => false,
    }
}

/// Storage that a callee has a name for, and the pointers held there.
type Known = (Vec<Spot>, Vec<Val>);

/// Whether what a callee does under some conditions can happen in this call.
fn happens(when: &When, p: &Path, translate: &dyn Fn(Spot) -> Rc<Known>) -> bool {
    when.iter().all(|(q, r)| {
        let known = translate(*q);
        known.1.iter().any(|v| p.range(v).meets(r))
    })
}

/// The conditions of a callee that are about what our own caller passed on.
fn ours(when: &When, translate: &dyn Fn(Spot) -> Rc<Known>) -> When {
    let passed = |(q, r): &(Spot, Limits)| match translate(*q).1[..] {
        [Val {
            sym: Sym::At(s),
            dead: None,
        }] if s.is_var() && from_caller(s) => Some((s, *r)),
        _ => None,
    };
    when.iter().filter_map(passed).collect()
}

/// Whether a callee can end this way, given what the caller knows.
fn possible(o: &Outcome, p: &Path, translate: &dyn Fn(Spot) -> Rc<Known>) -> bool {
    o.given.iter().all(|(q, r)| {
        let known = translate(*q);
        known.1.iter().any(|v| p.range(v).meets(r))
    })
}

/// What frees something: whether only perhaps, and what must hold for it.
struct Free<'a> {
    dead: Dead,
    partial: bool,
    when: &'a [(Spot, Limits)],
}

/// Frees what `vals` point to on all paths. `held` is where the pointer
/// is kept, unless that place is freed too; `through` is where it was found.
fn free(paths: Vec<Path>, vals: &[Val], held: &[Spot], through: &[Spot], by: &Free) -> Vec<Path> {
    let split = paths.len() < MAX_PATHS;
    let paths = paths.into_iter();
    paths
        .flat_map(|p| free_on(p, vals, held, through, by, split))
        .collect()
}

/// Frees on one path. If the pointer may be one of several and `split` is
/// set, each gets its own path.
fn free_on(
    p: Path,
    vals: &[Val],
    held: &[Spot],
    through: &[Spot],
    by: &Free,
    split: bool,
) -> Vec<Path> {
    let Free {
        dead,
        partial,
        when,
    } = by;
    let targets: Vec<&Val> = vals.iter().filter(|v| !v.is_int()).collect();
    let mut out = vec![];
    match targets[..] {
        [] => out.push(p),
        [v] => {
            let mut p = p;
            match v.block() {
                Some(b) if v.dead.is_none() => p.kill_block(b, *dead, *partial, through, when),
                None if !*partial => held.iter().for_each(|l| p.kill_content(*l, dead)),
                _ => {}
            }
            out.push(p);
        }
        _ if !split || related(&targets) || held.len() != 1 => {
            let mut p = p;
            if !*partial {
                held.iter().for_each(|l| p.kill_content(*l, dead));
            }
            out.push(p);
        }
        _ => {
            for v in targets {
                let mut q = p.clone();
                q.narrow(held[0], vec![*v]);
                let one = std::slice::from_ref(v);
                out.extend(free_on(q, one, held, through, by, false));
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

fn read_all(p: &Path, locs: impl Iterator<Item = Spot>) -> Vec<Val> {
    let mut out = vec![];
    locs.for_each(|l| out.extend_from_slice(&p.read(l)));
    out
}

fn write(p: &mut Path, locs: &[Spot], vals: Vec<Val>) {
    if let [l] = locs {
        return p.write(*l, vals);
    }
    // One of them has the new value. That the others may still have the old one
    // is not worth following: what a program frees, it has just unlinked.
    let mut all = vals;
    all.push(Val::live(Sym::Other));
    for l in locs {
        p.write(*l, all.clone());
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

impl Analysis for Tracker<'_, '_> {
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
                self.call_all(at, stmt, st);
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

    fn leave(&self, st: &mut State) {
        st.paths.iter_mut().for_each(Path::collect);
    }

    fn edge(&self, edge: &Edge, st: &mut State) -> bool {
        let f = edge.from.func;
        st.paths.retain_mut(|p| {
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
            left.retain(|v| p.range(v).meets(&allowed));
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
            // A number that is one of several, or unknown, but not zero.
            let number = |e| {
                self.program
                    .type_of(f, e)
                    .is_some_and(|t| t.kind == TyKind::Int)
            };
            if !allowed.contains(0) && number(e) {
                let lone = matches!(
                    left[..],
                    [Val {
                        sym: Sym::At(_),
                        ..
                    }]
                );
                let below = allowed.as_slice().iter().all(|(_, hi)| *hi < 0);
                for v in left.iter_mut().filter(|v| !lone && !v.is_int()) {
                    if v.sym != Sym::Negative {
                        v.sym = if below { Sym::Negative } else { Sym::NonZero };
                    }
                }
                left.sort_unstable();
                left.dedup();
            }
            if left != vals {
                if let [l] = &self.plain_locs(f, e, p)[..] {
                    let nulls = left.iter().any(|v| p.is_null(v));
                    if !nulls || left.iter().all(Val::is_int) {
                        p.narrow(*l, left);
                    }
                }
            }
            true
        });
        !st.paths.is_empty()
    }
}
