//! The maker's side: which fields of a new object are set on each path when
//! the function that made it gives it away.
//!
//! A path is followed on its own as long as it has set other fields than the
//! rest, so that `if (ret != 0) free(p)` only concerns the paths that failed.

use super::super::facts::{self, FieldId, Names, Origins};
use crate::ir::*;
use crate::program::consts::{self, Ints};
use crate::program::expr::{const_int, stmt_exprs, strip_casts, term_expr, walk};
use crate::program::flow::edges;
use crate::program::models::SinkRole;
use crate::program::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;
use std::sync::Arc;

/// Fields of a record, one bit each. Fields after the 128th count as set.
pub type Mask = u128;
pub type RecId = u32;

/// Paths followed on their own, before they are joined.
const MAX_PATHS: usize = 8;

/// A record type, by its fields.
pub struct Shape {
    pub name: String,
    pub fields: Vec<String>,
    ids: Vec<FieldId>,
    /// Records embedded in it, and the bit of their field.
    parts: Vec<(String, Mask)>,
    /// Fields that can be judged as a whole: no arrays, of which often only
    /// the used part is set, and no unions. None if files disagree on what
    /// the record is.
    pub judged: Mask,
    /// Fields that lead to another object of the same type.
    pub links: Mask,
}

impl Shape {
    fn new(program: &Program, names: &Names, record: &Record) -> Shape {
        let mut out = Shape {
            name: record.name.clone(),
            fields: vec![],
            ids: vec![],
            parts: vec![],
            judged: 0,
            links: 0,
        };
        for (f, i) in record.fields.iter().zip(0..) {
            out.fields.push(f.name.clone());
            out.ids.push(names.field(&record.name, &f.name));
            if i >= 128 {
                continue;
            }
            let bit = 1 << i;
            if let Some(r) = &f.ty.record {
                out.parts.push((r.clone(), bit));
            }
            let elem = f.ty.elem.as_ref();
            if f.ty.kind == TyKind::Ptr
                && elem.is_some_and(|e| e.record.as_ref() == Some(&out.name))
            {
                out.links |= bit;
            }
            let whole = match f.ty.kind {
                TyKind::Int | TyKind::Float | TyKind::Ptr => true,
                TyKind::Record => {
                    let known = f.ty.record.as_ref().and_then(|r| program.record(r));
                    !is_union(&f.ty) && known.is_some()
                }
                _ => false,
            };
            if whole && !f.name.is_empty() && !program.is_ambiguous(&record.name) {
                out.judged |= bit;
            }
        }
        out
    }

    pub fn bit(&self, name: &str) -> Mask {
        let i = self.fields.iter().position(|f| f == name);
        i.filter(|i| *i < 128).map_or(0, |i| 1 << i)
    }

    /// The fields in a sorted list of numbers.
    fn among(&self, ids: &[FieldId]) -> Mask {
        let found = self
            .ids
            .iter()
            .zip(0..128)
            .filter(|(x, _)| facts::has(ids, **x));
        found.fold(0, |m, (_, i)| m | 1 << i)
    }

    /// What a write to this field of this record sets, if it is made to such
    /// an object or something in it. All of it if it is seen as another type.
    fn covered(&self, record: &str, name: &str) -> Mask {
        if record == self.name {
            return self.bit(name);
        }
        let inside = self.parts.iter().filter(|(r, _)| r == record);
        match inside.fold(0, |m, (_, bit)| m | bit) {
            0 => !0,
            m => m,
        }
    }
}

fn is_union(t: &Ty) -> bool {
    t.s.trim_start_matches("const ").starts_with("union")
}

/// The record a pointer type leads to.
pub fn pointee(t: &Ty) -> Option<&str> {
    let e = t.elem.as_ref().filter(|_| t.kind == TyKind::Ptr)?;
    let r = e.record.as_deref().filter(|_| e.kind == TyKind::Record)?;
    (!is_union(e)).then_some(r)
}

/// What somebody writes in the object a pointer leads to, on some path.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Fill {
    pub all: bool,
    pub fields: BTreeSet<FieldId>,
}

impl Fill {
    fn add(&mut self, other: &Fill) {
        self.all |= other.all;
        self.fields.extend(&other.fields);
    }
}

/// New memory a function hands to its caller.
#[derive(Debug, Clone, PartialEq)]
pub struct Given {
    /// Not known for wrappers around an allocator.
    pub rec: Option<RecId>,
    pub obj: Obj,
    /// It comes from an allocator that keeps memory itself.
    pub pool: bool,
    /// Where the type was chosen.
    pub origin: Option<Point>,
    /// What it is instead if the caller passes NULL for this parameter:
    /// `if (from != NULL) memcpy(new, from, size);`.
    pub without: BTreeMap<u32, Obj>,
}

#[derive(Debug, Clone, Default, PartialEq)]
pub struct Summary {
    pub fills: Vec<Fill>,
    pub gives: Option<Given>,
}

/// An object on one path.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Obj {
    /// Set on all paths, and on some.
    pub all: Mask,
    pub any: Mask,
    /// Others may have it.
    pub shared: bool,
    /// Only other new objects lead to it.
    within: BTreeSet<Key>,
    /// Fields known to hold a constant.
    pub consts: BTreeMap<u32, i64>,
}

impl Obj {
    fn join(&mut self, o: &Obj) {
        self.all &= o.all;
        self.any |= o.any;
        self.shared |= o.shared;
        self.within.extend(&o.within);
        self.consts.retain(|k, v| o.consts.get(k) == Some(v));
    }

    fn fill(&mut self) {
        self.all = !0;
        self.any = !0;
        self.consts.clear();
    }
}

/// The call that made it. The last flag is set for what earlier rounds of a
/// loop made.
type Key = (u32, u32, bool);
/// `None` stands for objects that are not followed. Empty for NULL.
type Held = BTreeSet<Option<Key>>;

#[derive(Clone, Default)]
pub struct Path {
    objs: BTreeMap<Key, Obj>,
    holds: PlaceMap<Held>,
    ints: Ints,
    /// Pointer parameters found to be NULL.
    missing: BTreeSet<u32>,
}

impl Path {
    fn absorb(&mut self, o: &Path) -> bool {
        let before = self.objs.clone();
        for (k, v) in &o.objs {
            match self.objs.get_mut(k) {
                Some(mine) => mine.join(v),
                None => {
                    self.objs.insert(*k, v.clone());
                }
            }
        }
        let mut changed = before != self.objs;
        changed |= self.holds.join_with(&o.holds, |a, b| {
            let mut all = a.or(b)?.clone();
            match (a, b) {
                (Some(_), Some(b)) => all.extend(b),
                _ => {
                    all.insert(None);
                }
            }
            Some(all)
        });
        let before = self.missing.len();
        self.missing.retain(|i| o.missing.contains(i));
        changed |= self.missing.len() != before;
        changed | consts::join(&mut self.ints, &o.ints)
    }

    /// The objects a place may lead into, with the rest of the place, and
    /// whether it may be another one.
    fn resolve<'p>(&self, p: &'p Place) -> Option<(&Held, &'p [Proj])> {
        if self.holds.is_empty() {
            return None;
        }
        let through = |x: &Proj| matches!(x, Proj::Deref | Proj::Index(_));
        for k in (0..p.path.len()).rev().filter(|k| through(&p.path[*k])) {
            let holder = Place {
                root: p.root.clone(),
                path: p.path[..k].to_vec(),
            };
            if let Some(h) = self.holds.get(&holder) {
                return Some((h, &p.path[k + 1..]));
            }
        }
        None
    }

    fn each(&mut self, held: &Held, f: impl Fn(&mut Obj)) {
        for k in held.iter().flatten() {
            if let Some(o) = self.objs.get_mut(k) {
                f(o);
            }
        }
    }

    /// The objects that others can get to, or that are returned.
    fn known(&self, returned: &Held) -> BTreeSet<Key> {
        let shared = self.objs.iter().filter(|(_, o)| o.shared).map(|(k, _)| *k);
        let mut out: BTreeSet<Key> = shared.chain(returned.iter().flatten().copied()).collect();
        loop {
            let more = self
                .objs
                .iter()
                .filter(|(_, o)| !o.within.is_disjoint(&out));
            let more: Vec<Key> = more.map(|(k, _)| *k).filter(|k| !out.contains(k)).collect();
            if more.is_empty() {
                return out;
            }
            out.extend(more);
        }
    }

    fn drop_objects(&mut self, held: &Held) {
        for k in held.iter().flatten() {
            self.objs.remove(k);
        }
    }
}

#[derive(Clone)]
pub struct State {
    paths: Vec<Path>,
    /// There were too many.
    joined: bool,
}

impl Domain for State {
    fn join(&mut self, other: &Self) -> bool {
        let mut changed = other.joined && !self.joined;
        self.joined |= other.joined;
        for q in &other.paths {
            let joined = self.joined;
            let same = self.paths.iter_mut().find(|p| joined || p.objs == q.objs);
            match same {
                Some(p) => changed |= p.absorb(q),
                None => {
                    self.paths.push(q.clone());
                    changed = true;
                }
            }
        }
        if self.paths.len() > MAX_PATHS || self.joined && self.paths.len() > 1 {
            let rest = self.paths.split_off(1);
            rest.iter().for_each(|p| {
                self.paths[0].absorb(p);
            });
            self.joined = true;
            changed = true;
        }
        changed
    }

    fn forget(&mut self, var: &Place) {
        for p in &mut self.paths {
            p.holds.kill(var);
            p.ints.kill(var);
        }
    }
}

/// What everybody needs to know about records, functions and models.
pub struct World<'a> {
    pub program: &'a Program,
    pub names: &'a Names,
    pub traits: &'a Summaries<Rc<facts::Summary>>,
    shapes: RefCell<(HashMap<String, RecId>, Vec<Rc<Shape>>)>,
}

/// The first field after the pointer, if the place is in the object itself.
pub fn top_field<'p>(program: &Program, rest: &'p [Proj]) -> Option<(&'p Arc<str>, &'p Arc<str>)> {
    let Some(Proj::Field { record, name }) = rest.first() else {
        return None;
    };
    let mut last = (record, name);
    for p in &rest[1..] {
        match p {
            Proj::Deref => return None,
            Proj::Field { record, name } => last = (record, name),
            // Elements of an array are part of it; those behind a pointer
            // are not.
            Proj::Index(_) => {
                let fields = program.record(last.0).map(|r| &r.fields);
                let field = fields.and_then(|f| f.iter().find(|f| f.name == **last.1));
                if field.is_some_and(|f| f.ty.kind == TyKind::Ptr) {
                    return None;
                }
            }
        }
    }
    Some((record, name))
}

/// Where the pointer to the object ends that a place is in: after it comes
/// `Deref` or an index, then only parts of the object.
pub fn object_at(program: &Program, p: &Place) -> Option<usize> {
    let through = |x: &Proj| matches!(x, Proj::Deref | Proj::Index(_));
    (0..p.path.len())
        .rev()
        .filter(|k| through(&p.path[*k]))
        .find(|k| {
            let rest = &p.path[k + 1..];
            let direct = p.path[*k] == Proj::Deref || *k == 0;
            direct && (rest.is_empty() || top_field(program, rest).is_some())
        })
}

pub fn fills_argument(m: &models::FnModel, i: u32) -> bool {
    let into =
        |s: &models::Sink| s.role == SinkRole::Size && s.buffer == Some(i) && s.reads != Some(i);
    m.sinks.iter().any(into)
        || m.flows.iter().any(|f| f.to == Some(i))
        || m.sources.iter().any(|s| s.out == Some(i) || s.rest)
}

/// `memset(&p->x, 0, sizeof *p - offsetof(..))`: this argument is where a
/// library function starts writing a size that is not that of the argument.
fn runs_on(program: &Program, call: &Call, t: &Target, i: u32) -> bool {
    let sinks = program.model(&t.func).into_iter().flat_map(|m| &m.sinks);
    let mut sizes = sinks
        .filter(|s| s.role == SinkRole::Size && s.buffer == Some(i) && s.reads != Some(i))
        .filter_map(|s| call.args.get(s.arg as usize));
    sizes.any(|e| !matches!(strip_casts(e), Expr::Sizeof { .. }))
}

impl<'a> World<'a> {
    pub fn new(
        program: &'a Program,
        names: &'a Names,
        traits: &'a Summaries<Rc<facts::Summary>>,
    ) -> World<'a> {
        World {
            program,
            names,
            traits,
            shapes: RefCell::default(),
        }
    }

    fn record(&self, name: &str) -> Option<RecId> {
        let mut shapes = self.shapes.borrow_mut();
        if let Some(id) = shapes.0.get(name) {
            return Some(*id);
        }
        let shape = Shape::new(self.program, self.names, self.program.record(name)?);
        let id = shapes.1.len() as RecId;
        shapes.1.push(Rc::new(shape));
        shapes.0.insert(name.to_string(), id);
        Some(id)
    }

    pub fn shape(&self, r: RecId) -> Rc<Shape> {
        self.shapes.borrow().1[r as usize].clone()
    }

    /// The fields of a record that somebody writes.
    pub fn covered(&self, shape: &Shape, fill: &Fill) -> Mask {
        if fill.all {
            return !0;
        }
        fill.fields.iter().fold(0, |m, f| {
            let (record, name) = self.names.field_name(*f);
            m | shape.covered(&record, &name)
        })
    }

    /// What a function writes in the objects its variables point to, itself
    /// or in what it calls, whatever the path.
    pub fn fills(&self, f: FnIdx, done: &Summaries<Rc<Summary>>) -> HashMap<Root, Fill> {
        let program = self.program;
        let func = program.func(f);
        let o = Origins::new(f, func);
        let mut out: HashMap<Root, Fill> = HashMap::new();
        let mut note = |e: &Expr| {
            let Some(p) = Place::of(e).filter(|p| !p.path.is_empty()) else {
                return;
            };
            let p = o.canon(p);
            let through = matches!(p.path.first(), Some(Proj::Deref | Proj::Index(_)));
            if p.is_global() || !through {
                return;
            }
            let rest = &p.path[1..];
            if rest.iter().all(|x| matches!(x, Proj::Index(_))) {
                out.entry(p.root).or_default().all = true;
            } else if let Some((record, name)) = top_field(program, rest) {
                let id = self.names.field(record, name);
                out.entry(p.root).or_default().fields.insert(id);
            }
        };
        let mut passed: Vec<(Root, Fill)> = vec![];
        for b in &func.blocks {
            for (s, stmt) in b.stmts.iter().zip(0..) {
                for e in stmt_exprs(s) {
                    // Whoever gets the address may write there.
                    walk(e, &mut |e| {
                        if let Expr::Addr { e } = e {
                            note(e);
                        }
                    });
                }
                match &s.kind {
                    StmtKind::Assign { dst, .. } => note(dst),
                    StmtKind::Call { dst, args, .. } => {
                        dst.iter().for_each(&mut note);
                        let at = Point {
                            func: f,
                            block: b.id,
                            stmt,
                        };
                        for (a, i) in args.iter().zip(0..) {
                            if let Expr::Addr { e } = strip_casts(a) {
                                let call = as_call(s).expect("a call");
                                let site = program.calls().site(at);
                                let mut callees = site.into_iter().flat_map(|s| s.callees());
                                let p = Place::of(e).map(|p| o.canon(p));
                                if let Some(p) = p.filter(|p| !p.is_global() && p.is_indirect()) {
                                    if callees.any(|t| runs_on(program, &call, t, i)) {
                                        let all = Fill {
                                            all: true,
                                            ..Fill::default()
                                        };
                                        passed.push((p.root, all));
                                    }
                                }
                                continue;
                            }
                            let Some(p) = Place::of(strip_casts(a)).map(|p| o.canon(p)) else {
                                continue;
                            };
                            if p.path.is_empty() && !p.is_global() {
                                passed.push((p.root, self.filled_by(at, i, done)));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        for (root, fill) in passed {
            out.entry(root).or_default().add(&fill);
        }
        out
    }

    /// What a call writes in the object its `i`-th argument points to.
    fn filled_by(&self, at: Point, i: u32, done: &Summaries<Rc<Summary>>) -> Fill {
        let mut out = Fill::default();
        let site = self.program.calls().site(at);
        let mut known = false;
        for t in site.into_iter().flat_map(|s| s.callees()) {
            known = true;
            match (done.of(&t.func), self.program.model(&t.func)) {
                (Some(s), _) => {
                    if let Some(fill) = s.fills.get(i as usize) {
                        out.add(fill);
                    }
                }
                (_, Some(m)) => out.all |= fills_argument(m, i),
                _ => out.all = true,
            }
        }
        out.all |= !known;
        out
    }

    pub fn summarize(&self, f: FnIdx, done: &Summaries<Rc<Summary>>) -> Rc<Summary> {
        let func = self.program.func(f);
        let mut fills = self.fills(f, done);
        let mut gives = None;
        if func.ret.kind == TyKind::Ptr {
            let maker = Maker::new(self, done, f);
            if !maker.sites.is_empty() {
                gives = maker.gives();
            }
            // `p = free_list ? pop() : malloc(n); memset(p, 0, n);`
            if gives.is_none() && pointee(&func.ret).is_none() {
                let o = Origins::new(f, func);
                let clean = |at: &Point| {
                    let g = maker.sites.get(&(at.block, at.stmt));
                    g.is_some_and(|g| g.obj.all == !0)
                };
                let cleared = |e: &Expr| {
                    let made = Place::of(strip_casts(e)).map(|p| o.made_by(&p).to_vec());
                    if made.is_some_and(|m| !m.is_empty() && m.iter().all(clean)) {
                        return true;
                    }
                    let p = Place::of(strip_casts(e)).map(|p| o.canon(p));
                    p.filter(|p| p.path.is_empty())
                        .and_then(|p| fills.get(&p.root))
                        .is_some_and(|x| x.all)
                };
                let returns = func.blocks.iter().filter_map(|b| match &b.term.kind {
                    TermKind::Return { value: Some(e) } => Some(e),
                    _ => None,
                });
                let mut returns = returns.filter(|e| const_int(e) != Some(0)).peekable();
                if returns.peek().is_some() && returns.all(cleared) {
                    let mut obj = Obj::default();
                    obj.fill();
                    gives = Some(Given {
                        rec: None,
                        obj,
                        pool: true,
                        origin: None,
                        without: BTreeMap::new(),
                    });
                }
            }
        }
        let params = func.params.iter();
        let fills = params.map(|p| {
            let root = Root::Param(p.name.as_str().into());
            fills.remove(&root).unwrap_or_default()
        });
        Rc::new(Summary {
            fills: fills.collect(),
            gives,
        })
    }
}

/// `sizeof` one object, perhaps with something behind it.
fn is_one(e: &Expr) -> bool {
    match strip_casts(e) {
        Expr::Sizeof { .. } => true,
        Expr::Bin { op, l, r } if op == "+" => is_one(l) || is_one(r),
        _ => false,
    }
}

/// Where a new object goes.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum To {
    /// The field is read right here, perhaps after others got the object.
    Read(Mask, bool),
    Argument(FnIdx, u32),
    Stored(Place),
    Returned,
}

/// An object given away, with the fields that are not set then.
#[derive(Debug, Clone)]
pub struct Gift {
    pub to: To,
    pub at: Point,
    /// Not set on some path, and on every path.
    pub unset: Mask,
    pub surely: Mask,
    pub consts: BTreeMap<u32, i64>,
}

/// What the caller learns from the result.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Outcome {
    Nothing,
    Constant(i64),
    /// Handed on right after a test that it is not zero.
    NotZero,
    Other,
}

/// A new object and what became of it.
#[derive(Debug, Clone)]
pub struct Made {
    pub at: Point,
    pub origin: Point,
    pub rec: RecId,
    pub pool: bool,
    pub gifts: Vec<Gift>,
    /// When the function returns: the same as in [`Gift`].
    pub unset: Mask,
    pub surely: Mask,
    pub consts: BTreeMap<u32, i64>,
    /// How the function returns, with what is not set then.
    exits: BTreeSet<(Outcome, Mask)>,
    /// The function returns while others have it.
    pub remains: bool,
    /// Handed to the caller, who can go on setting fields.
    pub to_caller: bool,
}

impl Made {
    /// Whether the result tells the caller that the field is not set.
    pub fn told(&self, field: Mask) -> bool {
        let with = |unset: bool| {
            let exits = self
                .exits
                .iter()
                .filter(move |x| (x.1 & field != 0) == unset);
            exits.map(|x| x.0).collect::<BTreeSet<_>>()
        };
        let (bad, good) = (with(true), with(false));
        // Zero is success, and there is more than one kind of failure. One is
        // left out: it is success as often as not.
        let failure = |o: &Outcome| match o {
            Outcome::Constant(v) => *v < 0 || *v > 1,
            o => *o == Outcome::NotZero,
        };
        let zero = good.contains(&Outcome::Constant(0));
        !good.is_empty() && (bad.is_disjoint(&good) || zero && bad.iter().all(failure))
    }
}

/// Follows the objects that one function makes.
pub struct Maker<'a> {
    world: &'a World<'a>,
    done: &'a Summaries<Rc<Summary>>,
    f: FnIdx,
    sites: HashMap<(u32, u32), Given>,
}

impl<'a> Maker<'a> {
    pub fn new(world: &'a World<'a>, done: &'a Summaries<Rc<Summary>>, f: FnIdx) -> Maker<'a> {
        let mut out = Maker {
            world,
            done,
            f,
            sites: HashMap::new(),
        };
        let saves = |s: &CallSite| {
            let mut models = s.callees().filter_map(|t| world.program.model(&t.func));
            models.any(|m| m.jump == Some(models::Jump::Save))
        };
        // Where control can jump back to, paths are not what they seem.
        if world.program.calls().sites_in(f).iter().any(saves) {
            return out;
        }
        for s in world.program.calls().sites_in(f) {
            if let Some(g) = out.site(s) {
                out.sites.insert((s.at.block, s.at.stmt), g);
            }
        }
        out
    }

    pub fn is_idle(&self) -> bool {
        self.sites.values().all(|g| g.rec.is_none())
    }

    /// Whether the only ways into the block prove that the variable is not
    /// zero.
    fn not_zero(&self, mut block: u32, e: &Expr) -> bool {
        let program = self.world.program;
        let Some(p) = Place::of(strip_casts(e)) else {
            return false;
        };
        let blocks = &program.func(self.f).blocks;
        for _ in 0..4 {
            let into = |b: u32| edges(program, self.f, b).into_iter();
            let mut ways = (0..blocks.len() as u32)
                .flat_map(into)
                .filter(|x| x.to == block);
            let (Some(way), None) = (ways.next(), ways.next()) else {
                return false;
            };
            let proof = way.values();
            if let Some((_, r)) =
                proof.filter(|(x, _)| Place::of(strip_casts(x)).as_ref() == Some(&p))
            {
                return !r.contains(0);
            }
            block = way.from.block;
        }
        false
    }

    fn site(&self, site: &CallSite) -> Option<Given> {
        let program = self.world.program;
        let call = program.call(site.at)?;
        let dst = call.dst?;
        let mut given: Option<Given> = None;
        let mut unknown = site.callees().next().is_none();
        for t in site.callees() {
            let one = match (self.done.of(&t.func), program.model(&t.func)) {
                (Some(s), _) => s.gives.clone(),
                (_, Some(m)) => {
                    let heap = |a: &models::Allocates| a.kind == "heap" && a.out.is_none();
                    let mut obj = Obj::default();
                    if m.clears {
                        obj.fill();
                    }
                    (m.frees.is_empty() && m.allocates.iter().any(heap)).then_some(Given {
                        rec: None,
                        obj,
                        pool: false,
                        origin: None,
                        without: BTreeMap::new(),
                    })
                }
                _ => None,
            };
            match (one, &mut given) {
                (None, _) => unknown = true,
                (Some(g), None) => given = Some(g),
                (Some(g), Some(old)) => {
                    // One that clears the memory makes it unclear.
                    if g.obj.all == !0 || old.obj.all == !0 {
                        old.obj.fill();
                    }
                    unknown |= g.rec != old.rec;
                    old.obj.join(&g.obj);
                    old.pool |= g.pool;
                    for (i, o) in &g.without {
                        old.without
                            .entry(*i)
                            .and_modify(|x| x.join(o))
                            .or_insert(o.clone());
                    }
                }
            }
        }
        // `alloc(n, sizeof *p)` makes an array.
        let many = |a: &Expr| {
            let t = program.type_of(self.f, strip_casts(a));
            let number = t.is_some_and(|t| t.kind == TyKind::Int);
            const_int(a).is_none() && !is_one(a) && (number || matches!(a, Expr::Bin { .. }))
        };
        let mut one = call.args.iter().any(is_one) && !call.args.iter().any(many);
        let known = given.filter(|_| !unknown);
        // Told the size by the caller: then the type here is as good.
        let sizes = call.args.iter().filter(|a| self.is_size(a)).count();
        one |= sizes == 1 && known.is_some() && !call.args.iter().any(is_one);
        let mut given = match known {
            Some(g) => g,
            None if self.is_pool(site, &call, one) => Given {
                rec: None,
                obj: Obj::default(),
                pool: true,
                origin: None,
                without: BTreeMap::new(),
            },
            None => return None,
        };
        // Of its own parameters, this function's callers know what they pass.
        for (i, obj) in std::mem::take(&mut given.without) {
            let arg = call.args.get(i as usize);
            match arg.map(|a| {
                (
                    self.param(a),
                    const_int(a) == Some(0) || *strip_casts(a) == Expr::Null,
                )
            }) {
                Some((_, true)) => given.obj.join(&obj),
                Some((Some(own), _)) => {
                    given.without.insert(own, obj);
                }
                _ => {}
            }
        }
        if given.rec.is_none() && one {
            given.rec = self
                .type_of(site.at, dst)
                .and_then(pointee)
                .and_then(|r| self.world.record(r));
            given.origin = Some(site.at);
        }
        Some(given)
    }

    /// `p = get(pool, sizeof(*p))` or `get(pool, size)`, where `get` returns a
    /// pointer without a type: an allocator, whatever it does inside.
    fn is_pool(&self, site: &CallSite, call: &Call, one: bool) -> bool {
        let program = self.world.program;
        let func = program.func(self.f);
        let plain = |t: &Ty| {
            let e = t.elem.as_ref().filter(|_| t.kind == TyKind::Ptr);
            e.is_some_and(|e| e.kind == TyKind::Void || e.bits == Some(8))
        };
        let known = |t: &Target| t.func.def().is_some() && t.via != Via::Signature;
        let object = |a: &Expr| {
            let t = program.type_of(self.f, strip_casts(a));
            let to = call.dst.and_then(|d| self.type_of(site.at, d));
            t.and_then(pointee).is_some() && t.and_then(pointee) == to.and_then(pointee)
        };
        // Copying and searching functions are given an object as well.
        site.callees().count() == 1
            && site.callees().all(known)
            && site
                .callees()
                .all(|t| program.return_type(&t.func).is_some_and(plain))
            && (one || plain(&func.ret) && call.args.iter().any(|a| self.is_size(a)))
            && !call.args.iter().any(object)
            && !call.args.iter().any(|a| {
                let t = program.type_of(self.f, strip_casts(a));
                matches!(strip_casts(a), Expr::Addr { .. }) || t.is_some_and(plain)
            })
    }

    /// The pointer parameter this is, if it is never changed.
    fn param(&self, e: &Expr) -> Option<u32> {
        let Expr::Var {
            scope: Scope::Param,
            name,
        } = strip_casts(e)
        else {
            return None;
        };
        let func = self.world.program.func(self.f);
        let i = func.params.iter().position(|p| p.name == *name)?;
        let this = |x: &Expr| matches!(x, Expr::Var { scope: Scope::Param, name: n } if n == name);
        let mut changed = false;
        for s in func.blocks.iter().flat_map(|b| &b.stmts) {
            match &s.kind {
                StmtKind::Assign { dst, .. } => changed |= this(dst),
                StmtKind::Call { dst, .. } => changed |= dst.as_ref().is_some_and(this),
                _ => {}
            }
            for e in stmt_exprs(s) {
                walk(e, &mut |x| {
                    if let Expr::Addr { e } = x {
                        changed |= this(e);
                    }
                });
            }
        }
        (func.params[i].ty.kind == TyKind::Ptr && !changed).then_some(i as u32)
    }

    /// An unsigned number the caller passed.
    fn is_size(&self, a: &Expr) -> bool {
        let a = strip_casts(a);
        let param = matches!(
            a,
            Expr::Var {
                scope: Scope::Param,
                ..
            }
        );
        let ty = self.world.program.type_of(self.f, a);
        param && ty.is_some_and(|t| t.kind == TyKind::Int && t.signed == Some(false))
    }

    /// The type of the variable a call result ends in.
    fn type_of(&self, at: Point, dst: &'a Expr) -> Option<&'a Ty> {
        let program = self.world.program;
        let own = program.type_of(self.f, dst);
        if own.and_then(pointee).is_some()
            || !matches!(
                dst,
                Expr::Var {
                    scope: Scope::Temp,
                    ..
                }
            )
        {
            return own;
        }
        let b = program.block(at);
        for s in &b.stmts[at.stmt as usize + 1..] {
            if let StmtKind::Assign { dst: to, src } = &s.kind {
                if strip_casts(src) == dst {
                    return program.type_of(self.f, to);
                }
            }
        }
        match &b.term.kind {
            TermKind::Return { value: Some(e) } if strip_casts(e) == dst => {
                Some(&program.func(self.f).ret)
            }
            _ => own,
        }
    }

    fn shape(&self, k: &Key) -> Option<Rc<Shape>> {
        let rec = self.sites.get(&(k.0, k.1))?.rec?;
        Some(self.world.shape(rec))
    }

    /// `linked` are the objects whose address is written.
    fn write(&self, path: &mut Path, p: &Place, value: Option<i64>, linked: &Held) {
        let program = self.world.program;
        let resolved = path.resolve(p).map(|(h, rest)| (h.clone(), rest));
        if let Some((held, rest)) = &resolved {
            for k in held.iter().flatten() {
                let whole = rest.iter().all(|x| matches!(x, Proj::Index(_)));
                let bits = match (whole, top_field(program, rest), self.shape(k)) {
                    (true, ..) => !0,
                    (_, Some((r, n)), Some(shape)) => shape.covered(r, n),
                    // More than an allocator: it has its own idea of it.
                    (_, Some(_), None) => !0,
                    _ => 0,
                };
                let Some(o) = path.objs.get_mut(k) else {
                    continue;
                };
                o.all |= bits;
                o.any |= bits;
                if bits != 0 {
                    let i = bits.trailing_zeros();
                    match value.filter(|_| rest.len() == 1 && bits.count_ones() == 1) {
                        Some(v) => {
                            o.consts.insert(i, v);
                        }
                        None => o.consts.retain(|k, _| bits >> k & 1 == 0),
                    }
                }
            }
            if !held.contains(&None) {
                return;
            }
        }
        // Perhaps one that others have, reached another way.
        let Some(k) = object_at(program, p) else {
            return;
        };
        let Some((r, n)) = top_field(program, &p.path[k + 1..]) else {
            return;
        };
        for (k, o) in path.objs.iter_mut().filter(|(_, o)| o.shared) {
            if linked.contains(&Some(*k)) {
                continue;
            }
            if let Some(shape) = self.shape(k).filter(|s| s.name == **r) {
                let bits = shape.bit(n);
                o.all |= bits;
                o.any |= bits;
                o.consts.retain(|k, _| bits >> k & 1 == 0);
            }
        }
    }

    /// `dst = value` for a pointer.
    fn store(&self, path: &mut Path, dst: &Expr, value: Option<Held>, null: bool) {
        let Some(p) = Place::of(dst) else { return };
        let held = value.unwrap_or_default();
        self.write(path, &p, null.then_some(0), &held);
        // Reached only through other new objects?
        let inside = path.resolve(&p).map(|r| r.0.clone());
        let inside = inside.filter(|h| !h.contains(&None));
        path.holds.kill(&p);
        path.ints.kill(&p);
        if held.iter().any(|k| k.is_some()) {
            match inside {
                Some(h) => path.each(&held, |o| o.within.extend(h.iter().flatten())),
                None if shares(&p) => path.each(&held, |o| o.shared = true),
                None => {}
            }
            if p.is_precise() {
                path.holds.set(p, held);
            }
        } else if null && p.is_precise() && p.path.is_empty() {
            path.holds.set(p, Held::new());
        }
    }

    /// Fields whose address is taken may be set by whoever gets it.
    fn addresses(&self, path: &mut Path, e: &Expr) {
        if path.objs.is_empty() {
            return;
        }
        let mut found = vec![];
        walk(e, &mut |e| {
            if let Expr::Addr { e } = e {
                found.extend(Place::of(e).filter(|p| !p.path.is_empty()));
            }
        });
        for p in found {
            self.write(path, &p, None, &Held::new());
        }
    }

    fn call(&self, path: &mut Path, at: Point, call: Call) {
        let program = self.world.program;
        let site = program.calls().site(at);
        let mut result = None;
        for (a, i) in call.args.iter().zip(0..) {
            let a = strip_casts(a);
            if let Expr::Addr { e } = a {
                // The variable itself may change, or what it points to.
                let Some(p) = Place::of(e) else { continue };
                let mut callees = site.into_iter().flat_map(|s| s.callees());
                if callees.any(|t| runs_on(program, &call, t, i)) {
                    if let Some(held) = path.resolve(&p).map(|r| r.0.clone()) {
                        path.each(&held, Obj::fill);
                    }
                }
                if let Some(held) = path.holds.get(&p).cloned() {
                    path.drop_objects(&held);
                }
                path.holds.kill(&p);
                path.ints.kill(&p);
                continue;
            }
            let Some(held) = Place::of(a).and_then(|p| path.holds.get(&p).cloned()) else {
                continue;
            };
            let targets = || site.into_iter().flat_map(|s| s.callees());
            let frees = targets().any(|t| match self.world.traits.of(&t.func) {
                Some(s) => s.params.get(i as usize).is_some_and(|p| p.frees),
                None => program.model(&t.func).is_some_and(|m| {
                    let gone = |x: &models::Frees| x.arg == i && !x.contents;
                    m.frees.iter().any(gone)
                }),
            });
            if frees {
                path.drop_objects(&held);
                continue;
            }
            let fill = self.world.filled_by(at, i, self.done);
            let ours = targets().any(|t| t.func.def().is_some());
            for k in held.iter().flatten() {
                let bits = match self.shape(k) {
                    Some(shape) => self.world.covered(&shape, &fill),
                    None if fill.all => !0,
                    None => 0,
                };
                if let Some(o) = path.objs.get_mut(k) {
                    o.all |= bits;
                    o.any |= bits;
                    o.consts.retain(|k, _| bits >> k & 1 == 0);
                    o.shared |= ours;
                }
            }
            let returned = targets().any(|t| {
                let m = program.model(&t.func);
                m.is_some_and(|m| m.returns_arg == Some(i))
            });
            if returned {
                result = Some(held);
            }
        }
        // `s->priv = p; init(s);`: set by way of what leads to it.
        for t in site.into_iter().flat_map(|s| s.callees()) {
            let Some(summary) = self.world.traits.of(&t.func) else {
                continue;
            };
            for (k, o) in path.objs.iter_mut().filter(|(_, o)| o.shared) {
                let Some(shape) = self.shape(k) else { continue };
                for p in &summary.params {
                    let bits = shape.among(&p.writes);
                    o.all |= bits;
                    o.any |= bits;
                    o.consts.retain(|k, _| bits >> k & 1 == 0);
                }
            }
        }
        if site.is_some_and(|s| s.callees().any(|t| t.func.def().is_some())) {
            path.holds.retain(|p, h| !(p.is_global() && h.is_empty()));
        }
        let new = self.sites.get(&(at.block, at.stmt));
        if let Some(g) = new {
            let key = (at.block, at.stmt, false);
            let old = (at.block, at.stmt, true);
            if let Some(o) = path.objs.remove(&key) {
                match path.objs.get_mut(&old) {
                    Some(x) => x.join(&o),
                    None => {
                        path.objs.insert(old, o);
                    }
                }
                for held in path.holds.values_mut() {
                    if held.remove(&Some(key)) {
                        held.insert(Some(old));
                    }
                }
                for o in path.objs.values_mut() {
                    if o.within.remove(&key) {
                        o.within.insert(old);
                    }
                }
            }
            path.objs.insert(key, g.obj.clone());
            result = Some(Held::from([Some(key)]));
        }
        if let Some(dst) = call.dst {
            self.store(path, dst, result, false);
            if new.is_none() {
                if let (Some(p), Some(vals)) = (Place::of(dst), program.call_results(at)) {
                    path.ints.set(p, vals);
                }
            }
        }
    }

    /// The value of a field of a new object, if it is known.
    fn constant(&self, path: &Path, p: &Place) -> Option<i64> {
        let (held, rest) = path.resolve(p)?;
        let [Some(k)] = held.iter().copied().collect::<Vec<_>>()[..] else {
            return None;
        };
        let [Proj::Field { record, name }] = rest else {
            return None;
        };
        let shape = self.shape(&k).filter(|s| s.name == **record)?;
        let bit = shape.bit(name);
        path.objs
            .get(&k)?
            .consts
            .get(&bit.trailing_zeros())
            .copied()
    }

    fn run(&self) -> Flow<State> {
        Flow::run(self.world.program, self.f, self)
    }

    fn held(path: &Path, e: &Expr) -> Option<Held> {
        path.holds.get(&Place::of(strip_casts(e))?).cloned()
    }

    fn gives(&self) -> Option<Given> {
        let mut out: Option<Given> = None;
        // What comes back only where an argument is missing.
        let mut without: Vec<(u32, Given)> = vec![];
        let (mut other, mut old) = (false, false);
        self.run()
            .replay(self.world.program, self.f, self, |_, step, st| {
                let Step::Term(t) = step else { return };
                let TermKind::Return { value: Some(e) } = &t.kind else {
                    return;
                };
                for path in &st.paths {
                    let Some(p) = Place::of(strip_casts(e)) else {
                        other |= const_int(e) != Some(0);
                        continue;
                    };
                    // One made earlier, or taken from a list of free ones,
                    // is no better: its maker is this function too.
                    let Some(held) = path.holds.get(&p) else {
                        old = true;
                        continue;
                    };
                    for k in held {
                        let found = k.and_then(|k| Some((k, path.objs.get(&k)?)));
                        let Some((k, obj)) = found else {
                            old = true;
                            continue;
                        };
                        let site = &self.sites[&(k.0, k.1)];
                        if let Some(i) = path.missing.first() {
                            let given = Given {
                                obj: obj.clone(),
                                ..site.clone()
                            };
                            without.push((*i, given));
                            continue;
                        }
                        match &mut out {
                            None => {
                                out = Some(Given {
                                    obj: obj.clone(),
                                    ..site.clone()
                                })
                            }
                            Some(g) => {
                                other |= g.rec != site.rec;
                                g.obj.join(obj);
                                g.pool |= site.pool;
                            }
                        }
                    }
                }
            });
        for (i, g) in without {
            match &mut out {
                None => out = Some(g),
                Some(all) => {
                    other |= g.rec != all.rec;
                    all.pool |= g.pool;
                    // Only a copy is worth telling apart. A field set only if
                    // there is an argument for it is a mistake like others.
                    if all.obj.all != !0 {
                        all.obj.join(&g.obj);
                        continue;
                    }
                    let known = all.without.entry(i);
                    known.and_modify(|o| o.join(&g.obj)).or_insert(g.obj);
                }
            }
        }
        let mut out = out.filter(|_| !other)?;
        if old {
            out.obj.consts.clear();
        }
        Some(out)
    }

    /// The objects this function makes and gives away.
    pub fn made(&self) -> Vec<Made> {
        let program = self.world.program;
        let gives = self.done.get(self.f).gives.is_some();
        let mut out: BTreeMap<(u32, u32), Made> = BTreeMap::new();
        for (k, g) in &self.sites {
            // Memory that was cleared has nothing unset.
            let Some(rec) = g.rec.filter(|_| g.obj.all != !0) else {
                continue;
            };
            let at = Point {
                func: self.f,
                block: k.0,
                stmt: k.1,
            };
            out.insert(
                *k,
                Made {
                    at,
                    origin: g.origin.unwrap_or(at),
                    rec,
                    pool: g.pool,
                    gifts: vec![],
                    unset: 0,
                    surely: !0,
                    consts: BTreeMap::new(),
                    exits: BTreeSet::new(),
                    remains: false,
                    to_caller: false,
                },
            );
        }
        if out.is_empty() {
            return vec![];
        }
        let give = |out: &mut BTreeMap<(u32, u32), Made>, path: &Path, held: &Held, to: To, at| {
            for k in held.iter().flatten() {
                let (Some(m), Some(o)) = (out.get_mut(&(k.0, k.1)), path.objs.get(k)) else {
                    continue;
                };
                let old = m.gifts.iter_mut().find(|g| g.at == at && g.to == to);
                match old {
                    Some(g) => {
                        g.unset |= !o.all;
                        g.surely &= !o.any;
                        g.consts.retain(|k, v| o.consts.get(k) == Some(v));
                    }
                    None => m.gifts.push(Gift {
                        to: to.clone(),
                        at,
                        unset: !o.all,
                        surely: !o.any,
                        consts: o.consts.clone(),
                    }),
                }
            }
        };
        let flow = self.run();
        flow.replay(program, self.f, self, |at, step, st| {
            for path in &st.paths {
                if path.objs.is_empty() {
                    continue;
                }
                let mut reads = |e: &Expr, written: bool| {
                    fields_read(e, written, &mut |e| {
                        let Some(p) = Place::of(e) else { return };
                        let Some((held, rest)) = path.resolve(&p) else {
                            return;
                        };
                        let Some((r, n)) = top_field(program, rest) else {
                            return;
                        };
                        let [Some(k)] = held.iter().copied().collect::<Vec<_>>()[..] else {
                            return;
                        };
                        let shape = self.shape(&k).filter(|s| s.name == **r);
                        let bit = shape.map_or(0, |s| s.bit(n));
                        if let Some(o) = path.objs.get(&k).filter(|o| bit & !o.all != 0) {
                            give(&mut out, path, held, To::Read(bit, o.shared), at);
                        }
                    });
                };
                let stmt = match step {
                    Step::Stmt(s) => s,
                    Step::Term(t) => {
                        term_expr(t).into_iter().for_each(|e| reads(e, false));
                        if let TermKind::Return { value } = &t.kind {
                            let held = value.as_ref().and_then(|e| Self::held(path, e));
                            let held = held.unwrap_or_default();
                            give(&mut out, path, &held, To::Returned, at);
                            let outcome = match value {
                                None => Outcome::Nothing,
                                Some(e) => {
                                    let none = Aliases::default();
                                    let vals = consts::eval(program, self.f, e, &path.ints, &none);
                                    let null = Self::held(path, e).is_some_and(|h| h.is_empty());
                                    match vals.as_deref() {
                                        _ if null || const_int(e) == Some(0) => {
                                            Outcome::Constant(0)
                                        }
                                        Some([v]) => Outcome::Constant(*v),
                                        _ if self.not_zero(at.block, e) => Outcome::NotZero,
                                        _ => Outcome::Other,
                                    }
                                }
                            };
                            let known = path.known(&held);
                            for (k, o) in &path.objs {
                                let returned = held.contains(&Some(*k));
                                let Some(m) = out.get_mut(&(k.0, k.1)) else {
                                    continue;
                                };
                                if !known.contains(k) {
                                    continue;
                                }
                                m.exits.insert((outcome, !o.all));
                                m.to_caller |= returned && gives;
                                if m.remains {
                                    m.consts.retain(|k, v| o.consts.get(k) == Some(v));
                                } else {
                                    m.consts = o.consts.clone();
                                }
                                m.remains = true;
                                m.unset |= !o.all;
                                // Of older ones only the last write is known.
                                if !k.2 {
                                    m.surely &= !o.any;
                                }
                            }
                        }
                        continue;
                    }
                };
                match &stmt.kind {
                    StmtKind::Assign { dst, src } => {
                        reads(src, false);
                        reads(dst, true);
                        if let (Some(held), Some(p)) = (Self::held(path, src), Place::of(dst)) {
                            if shares(&p) {
                                give(&mut out, path, &held, To::Stored(p), at);
                            }
                        }
                    }
                    StmtKind::Call { dst, args, callee } => {
                        args.iter().for_each(|a| reads(a, false));
                        if let Callee::Indirect { expr } = callee {
                            reads(expr, false);
                        }
                        dst.iter().for_each(|d| reads(d, true));
                        for (a, i) in args.iter().zip(0..) {
                            let Some(held) = Self::held(path, a) else {
                                continue;
                            };
                            let site = program.calls().site(at);
                            let callees = site.into_iter().flat_map(|s| s.callees());
                            for t in callees.filter(|t| t.via != Via::Signature) {
                                if let Some(g) = t.func.def() {
                                    give(&mut out, path, &held, To::Argument(g, i), at);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        });
        // `s->x = make()`: stored before anything can be set.
        for m in out.values_mut() {
            let dst = program.call(m.at).and_then(|c| c.dst).and_then(Place::of);
            if let Some(p) = dst.filter(shares) {
                m.gifts.push(Gift {
                    to: To::Stored(p),
                    at: m.at,
                    unset: m.unset,
                    surely: m.surely,
                    consts: m.consts.clone(),
                });
            }
        }
        out.into_values().collect()
    }
}

/// Whether others can find what is stored there.
fn shares(p: &Place) -> bool {
    p.is_global() || p.is_indirect() || p.field().is_some()
}

/// Calls `f` with every field whose value is used.
pub fn fields_read<'e>(e: &'e Expr, written: bool, f: &mut dyn FnMut(&'e Expr)) {
    match e {
        Expr::Field { base, .. } => {
            if !written {
                f(e);
            }
            inside(base, f);
        }
        Expr::Addr { e } => inside(e, f),
        Expr::Deref { e } => fields_read(e, false, f),
        Expr::Index { base, idx } => {
            // For an array this is not its value, but arrays are not judged.
            fields_read(base, false, f);
            fields_read(idx, false, f);
        }
        Expr::Un { e, .. } | Expr::Cast { e, .. } => fields_read(e, false, f),
        Expr::Bin { l, r, .. } => {
            fields_read(l, false, f);
            fields_read(r, false, f);
        }
        _ => {}
    }
}

/// The same for the part of a place that is only passed through.
fn inside<'e>(e: &'e Expr, f: &mut dyn FnMut(&'e Expr)) {
    match e {
        Expr::Field { base, .. } => inside(base, f),
        Expr::Index { base, idx } => {
            inside(base, f);
            fields_read(idx, false, f);
        }
        Expr::Deref { e } => fields_read(e, false, f),
        _ => {}
    }
}

impl Analysis for Maker<'_> {
    type State = State;

    fn entry(&self, _: FnIdx) -> State {
        State {
            paths: vec![Path::default()],
            joined: false,
        }
    }

    fn stmt(&self, at: Point, stmt: &Stmt, state: &mut State) {
        for path in &mut state.paths {
            for e in stmt_exprs(stmt) {
                self.addresses(path, e);
            }
            match &stmt.kind {
                StmtKind::Assign { dst, src } => {
                    let held = Self::held(path, src);
                    let null = strip_casts(src) == &Expr::Null;
                    let none = Aliases::default();
                    let vals = consts::eval(self.world.program, self.f, src, &path.ints, &none);
                    let single = vals.as_ref().filter(|v| v.len() == 1).map(|v| v[0]);
                    if let (Some(p), None, Some(v)) = (Place::of(dst), &held, single) {
                        self.write(path, &p, Some(v), &Held::new());
                        path.holds.kill(&p);
                        path.ints.kill(&p);
                    } else {
                        self.store(path, dst, held, null);
                    }
                    if let (Some(p), Some(v)) = (Place::of(dst), vals) {
                        // Only variables: what is behind pointers may change.
                        if p.path.is_empty() && !p.is_global() {
                            path.ints.set(p, v);
                        }
                    }
                }
                StmtKind::Call { .. } => {
                    self.call(path, at, as_call(stmt).expect("a call"));
                }
                StmtKind::Uninit { var } => {
                    let p = Place::var(Root::Local(var.as_str().into()));
                    path.holds.kill(&p);
                    path.ints.kill(&p);
                }
                StmtKind::Opaque { .. } => {}
            }
        }
    }

    fn edge(&self, edge: &Edge, state: &mut State) -> bool {
        let none = Aliases::default();
        state.paths.retain_mut(|path| {
            if let Some((e, allowed)) = edge.values() {
                // A field that the maker set to a constant.
                let (whole, mask) = match strip_casts(e) {
                    Expr::Bin { op, l, r } if op == "&" => (strip_casts(l), const_int(r)),
                    e => (e, Some(!0)),
                };
                if let (Some(p), Some(mask)) = (Place::of(whole), mask) {
                    if let Some(v) = self.constant(path, &p) {
                        return allowed.contains(v & mask);
                    }
                }
                if allowed == Ranges::single(0) {
                    path.missing.extend(self.param(e));
                }
                if let Some(p) = Place::of(strip_casts(e)) {
                    if let Some(held) = path.holds.get(&p).cloned() {
                        if allowed == Ranges::single(0) {
                            // Never made.
                            path.drop_objects(&held);
                            path.holds.set(p, Held::new());
                        } else if held.is_empty() && !allowed.contains(0) {
                            return false;
                        }
                        return true;
                    }
                }
            }
            consts::edge(self.world.program, edge, &mut path.ints, &none)
        });
        !state.paths.is_empty()
    }
}
