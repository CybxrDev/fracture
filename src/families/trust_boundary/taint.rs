//! Follows values through one function: sources, intervals, comparisons.
//! What leaves a function (arguments, fields, results) is recorded as a
//! [`Link`], so that [`super::trace`] can connect functions afterwards.

use super::fields::Fields;
use super::objects::{Objects, Slot};
use super::reads::{exposed, Reads};
use super::value::*;
use crate::ir::*;
use crate::program::expr::{const_int, short, show, strip_casts, walk};
use crate::program::flow::EdgeKind;
use crate::program::models::SinkRole;
use crate::program::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::sync::Arc;

/// A call through a pointer that may run more functions than this is followed
/// into some of them only.
const MAX_TARGETS: usize = 32;

/// A source, together with the function it belongs to if it is a parameter.
pub type Node = (Option<FnIdx>, Src);

pub fn node(f: FnIdx, s: &Src) -> Node {
    (s.is_own().then_some(f), s.clone())
}

/// Data moving from one source name to another.
#[derive(Debug, Clone)]
pub struct Link {
    pub bounds: Bounds,
    /// It passed a comparison that is good enough for what goes with it.
    pub trusted: bool,
    pub confidence: f64,
}

/// What a value was compared with.
#[derive(Debug, Clone, Default)]
pub struct Check {
    pub text: String,
    pub constant: Option<Num>,
    pub places: BTreeSet<Place>,
    pub sources: BTreeSet<Src>,
    /// The space left between two pointers, a modulo, or a mask.
    pub natural: bool,
    pub sizeof: bool,
    /// Subtracted, unchecked, from the limit: that may wrap.
    pub under: BTreeSet<Src>,
    /// The comparison happens in this callee.
    pub callee: Option<FnIdx>,
}

/// Where untrusted data enters.
#[derive(Debug, Clone)]
pub struct Origin {
    pub kind: String,
    pub text: String,
}

/// Program-wide results that grow while functions are analysed.
#[derive(Default)]
pub struct Shared {
    pub links: BTreeMap<(Node, Node, Point), Link>,
    pub checks: BTreeMap<(Point, u32), Check>,
    pub origins: BTreeMap<Src, Origin>,
    /// Integers put together from bytes, with the statement that does it and
    /// how sure it is that this is where they come from.
    pub decoded: BTreeMap<Src, (Point, f64)>,
    /// Results that are not always decoded.
    mixed: BTreeSet<Src>,
    /// Results that say how much a call put into a buffer.
    counts: BTreeSet<Src>,
    /// What the names a function gives to its own intermediate values stand
    /// for. A caller sees through them, so that a helper does not pass what
    /// one caller gave it on to all others.
    names: BTreeMap<Src, Val>,
    /// Untrusted content a function writes through its parameters.
    outs: BTreeMap<(FnIdx, u32), Val>,
    /// Parameters a function writes through at all.
    writes: HashSet<(FnIdx, u32)>,
    /// Parameters a function compares with an upper limit or makes room for.
    vets: HashSet<(FnIdx, u32)>,
    /// Numbers the fields that calls may write: see [`Src::Call`].
    slots: BTreeMap<(u32, Slot, bool), u32>,
}

/// Slots of [`Src::Call`] from here on are fields written by the call.
const FIELDS: u32 = 1 << 17;

#[derive(Debug, Clone, Default, PartialEq)]
pub struct Summary {
    ret: Option<Abs>,
    outs: Vec<Val>,
    writes: Vec<bool>,
    vets: Vec<bool>,
    /// What the fields of the objects behind parameters hold at the end. Only
    /// for parameters that may stand for a closed object.
    fields: BTreeMap<(u32, Slot), Abs>,
    /// The fields of the caller's objects that any of this is made of.
    needs: BTreeSet<(u32, Slot)>,
    /// If it does nothing but read.
    pub reads: Option<Reads>,
}

/// What a call hands to a function.
struct Given<'a> {
    args: &'a [Abs],
    /// Fields of the objects behind the arguments.
    fields: &'a BTreeMap<(u32, Slot), Abs>,
}

impl Given<'_> {
    /// What a name of the called function stands for, if it comes from the
    /// caller.
    fn get(&self, s: &Src) -> Option<&Val> {
        match s {
            Src::Param(i) => self.args.get(*i as usize).map(|a| &a.val),
            Src::ParamMem(i) => self.args.get(*i as usize).map(|a| &a.mem),
            Src::ParamField(i, s) => self.fields.get(&(*i, s.clone())).map(|a| &a.val),
            Src::ParamFieldMem(i, s) => self.fields.get(&(*i, s.clone())).map(|a| &a.mem),
            _ => None,
        }
    }
}

pub struct Taint<'a> {
    pub program: &'a Program,
    pub summaries: &'a Summaries<Summary>,
    pub shared: &'a RefCell<Shared>,
    /// See [`State::built`].
    pub built: Arc<HashSet<String>>,
    /// Arrays nobody writes to: their content is the program's own.
    pub tables: &'a HashSet<Name>,
    pub objects: &'a Objects,
    pub fields: &'a Fields,
}

/// Global arrays that are constant, or defined here and only ever read
/// element by element.
pub fn tables(program: &Program) -> HashSet<Name> {
    /// Notes arrays used in any other way. `read`: only an element of `e` is
    /// looked at.
    fn uses(e: &Expr, read: bool, out: &mut HashSet<Name>) {
        match e {
            Expr::Var {
                scope: Scope::Global,
                name,
            } if !read => {
                out.insert(*name);
            }
            Expr::Index { base, idx } => {
                uses(base, read, out);
                uses(idx, true, out);
            }
            Expr::Field { base, .. } => uses(base, read, out),
            Expr::Deref { e } => uses(e, true, out),
            Expr::Un { e, .. } | Expr::Cast { e, .. } => uses(e, read, out),
            Expr::Addr { e } => uses(e, false, out),
            Expr::Bin { l, r, .. } => {
                uses(l, read, out);
                uses(r, read, out);
            }
            _ => {}
        }
    }
    let mut used = HashSet::new();
    for (f, func) in program.functions() {
        // An element that is a number is read; anything else may be kept.
        let number = |e: &Expr| {
            let t = program.type_of(f, e);
            t.is_some_and(|t| matches!(t.kind, TyKind::Int | TyKind::Float))
        };
        for b in &func.blocks {
            for s in &b.stmts {
                match &s.kind {
                    StmtKind::Assign { dst, src } => {
                        uses(dst, false, &mut used);
                        uses(src, number(src), &mut used);
                    }
                    StmtKind::Call { dst, args, .. } => {
                        dst.iter().for_each(|d| uses(d, false, &mut used));
                        args.iter().for_each(|a| uses(a, number(a), &mut used));
                    }
                    _ => {}
                }
            }
        }
    }
    let array = |g: &&Global| g.ty.kind == TyKind::Array;
    let fixed = |g: &&Global| {
        g.ty.s.starts_with("const ") || !g.is_extern && !used.contains(&Name::from(&*g.id))
    };
    let all = program.globals().filter(array).filter(fixed);
    all.map(|g| g.id.as_str().into()).collect()
}

/// The structures that hold pointers, directly or in one of their parts.
pub fn built(program: &Program) -> Arc<HashSet<String>> {
    fn within(p: &Program, ty: &Ty, depth: u32) -> bool {
        match ty.kind {
            TyKind::Ptr => true,
            TyKind::Array => ty.elem.as_ref().is_some_and(|e| within(p, e, depth)),
            TyKind::Record => {
                let r = ty.record.as_ref().and_then(|r| p.record(r));
                let mut fields = r.iter().flat_map(|r| &r.fields);
                depth < 6 && fields.any(|f| within(p, &f.ty, depth + 1))
            }
            _ => false,
        }
    }
    let mut out = HashSet::new();
    for r in program.records() {
        if r.fields.iter().any(|f| within(program, &f.ty, 0)) {
            out.insert(r.name.clone());
        }
    }
    Arc::new(out)
}

fn strip_offset(e: &Expr) -> &Expr {
    let mut e = strip_casts(e);
    while let Expr::Bin { op, l, .. } = e {
        if op != "+" && op != "-" {
            break;
        }
        e = strip_casts(l);
    }
    e
}

/// `size` bytes minus a constant offset.
fn shrink(size: Option<Val>, by: Option<Num>) -> Option<Val> {
    let by = by.unwrap_or(0);
    Some(size?.each(|b| (b.lo, b.hi) = (b.lo - by, b.hi - by)))
}

impl<'a> Taint<'a> {
    pub fn is_pointer(&self, f: FnIdx, e: &Expr) -> bool {
        self.program
            .type_of(f, e)
            .is_some_and(|t| matches!(t.kind, TyKind::Ptr | TyKind::Array))
    }

    fn int_ty(&self, f: FnIdx, e: &Expr) -> Option<IntTy> {
        number_type(self.program, f, e)
    }

    /// Size in bytes of one element behind a pointer or in an array.
    pub fn element(&self, f: FnIdx, base: &Expr) -> Option<Num> {
        let e = self.program.type_of(f, base)?.elem.as_deref()?;
        match e.kind {
            TyKind::Int | TyKind::Float => Some(Num::from(e.bits?.div_ceil(8))),
            TyKind::Ptr => Some(8),
            TyKind::Void => Some(1),
            _ => None,
        }
    }

    fn holds_bytes(&self, f: FnIdx, ptr: &Expr) -> bool {
        let elem = self.program.type_of(f, ptr).and_then(|t| t.elem.as_deref());
        elem.is_some_and(|t| t.kind == TyKind::Void || t.kind == TyKind::Int && t.bits == Some(8))
    }

    /// Size in bytes of a variable, where its type tells.
    fn size_of(&self, f: FnIdx, e: &Expr) -> Option<Num> {
        let t = self.program.type_of(f, e)?;
        match t.kind {
            TyKind::Int => Some(Num::from(t.bits?.div_ceil(8))),
            // `x[1]` at the end of a structure is usually longer.
            TyKind::Array if t.len? > 1 => Some(Num::from(t.len?) * self.element(f, e)?),
            _ => None,
        }
    }

    fn link(&self, to: Node, from: Node, at: Point, link: Link) {
        if to == from {
            return;
        }
        let links = &mut self.shared.borrow_mut().links;
        match links.get_mut(&(to.clone(), from.clone(), at)) {
            Some(old) => {
                old.bounds.join(&link.bounds);
                old.trusted &= link.trusted;
                old.confidence = old.confidence.max(link.confidence);
            }
            None => {
                links.insert((to, from, at), link);
            }
        }
    }

    /// Links a name to everything in `v`.
    fn link_all(&self, at: Point, to: Node, v: &Val, near: &Near, confidence: f64) {
        let room = near.size.as_ref().map(|z| z.hull().0);
        for (s, b) in v.sources() {
            let fits = b.lo >= 0 && !b.neg && room.is_some_and(|r| b.hi <= r);
            let mut bounds = b.clone();
            if near.size.as_ref().is_some_and(|z| z.0.contains_key(s)) {
                // Room was made for this many. For a negative number there
                // would have been none to be had.
                bounds.lo = bounds.lo.max(0);
                bounds.hi = bounds.hi.max(0);
                bounds.neg = false;
            }
            let link = Link {
                bounds,
                trusted: fits || b.check(|c| self.good_check(c, s, near)).is_some(),
                confidence,
            };
            self.link(to.clone(), node(at.func, s), at, link);
        }
    }

    /// Whether a comparison relates a value from `s` to the buffers near it:
    /// the actual destination, or the input that is left.
    pub fn good_check(&self, id: &CheckId, s: &Src, near: &Near) -> bool {
        let shared = self.shared.borrow();
        let Some(c) = shared.checks.get(&(id.at, id.side)) else {
            return false;
        };
        if id.wraps {
            return false;
        }
        if c.callee.is_some() {
            // It made room in the very object that will hold the number.
            let same = |p: &Place| near.places.iter().any(|q| q != p && q.is_within(p));
            return near.stored && c.places.iter().any(same);
        }
        let known = near.size.as_ref();
        let numeric = known.map(|v| v.hull().0).filter(|n| *n > 0);
        if c.natural || c.sources.contains(&Src::Span) {
            return true;
        }
        if c.sizeof && numeric.is_none() {
            return true;
        }
        if near.companions(&c.places) {
            return true;
        }
        // What the comparison says about a value taken from `s` itself is
        // nothing new.
        if c.sources.contains(s) {
            return false;
        }
        let in_size =
            |x: &Src| *x != Src::Plain && known.is_some_and(|k| k.sources().any(|(y, _)| y == x));
        let received = |x: &Src| matches!(x, Src::Call(at, 0) if self.is_source(*at));
        let sibling = |x: &Src| matches!(x, Src::Param(_)) && near.from_param;
        // A getter for a field next to the buffer.
        let beside = |x: &Src| match x {
            Src::Field(s) | Src::ParamField(_, s)
                if c.places.iter().all(|p| p.field().is_none()) =>
            {
                let mut fields = near.places.iter().filter_map(Place::field);
                fields.any(|f| f.0 == s.record())
            }
            _ => false,
        };
        c.sources
            .iter()
            .any(|x| in_size(x) || received(x) || sibling(x) || beside(x))
    }

    /// True for calls whose result says how much input arrived.
    fn is_source(&self, at: Point) -> bool {
        self.program.calls().site(at).is_some_and(|s| {
            s.callees().any(|t| match &t.func {
                FnRef::Lib(_) => self
                    .program
                    .model(&t.func)
                    .is_some_and(|m| m.sources.iter().any(|s| s.out.is_some())),
                FnRef::Def(g) => self.summaries.get(*g).outs.iter().any(|v| v.has_sources()),
            })
        })
    }

    /// Gives `v` a name of its own.
    fn name(&self, at: Point, name: &Src, v: &Val, confidence: f64) {
        self.link_all(at, node(at.func, name), v, &Near::default(), confidence);
        let shared = &mut self.shared.borrow_mut();
        let known = shared.names.entry(name.clone()).or_default();
        for (s, b) in v.sources().filter(|(s, _)| *s != name) {
            known.add(s.clone(), b);
        }
    }

    /// Replaces the names a callee made up by what they stand for: its
    /// parameters, fields, globals, and the places where data enters.
    fn unfold(&self, v: &Val) -> Val {
        let shared = self.shared.borrow();
        let mut out = Val::default();
        let mut seen: BTreeSet<Src> = BTreeSet::new();
        let mut todo: Vec<(Src, Bounds)> =
            v.0.iter().map(|(s, b)| (s.clone(), b.clone())).collect();
        while let Some((s, b)) = todo.pop() {
            match shared.names.get(&s) {
                Some(inner) if !shared.origins.contains_key(&s) => {
                    if seen.insert(s) {
                        todo.extend(inner.0.iter().map(|(s, x)| (s.clone(), b.over(x))));
                    }
                }
                _ => {
                    out.add(s, &b);
                }
            }
        }
        out
    }

    /// What a name made up here or in a callee stands for.
    pub fn stands_for(&self, s: &Src) -> BTreeSet<Src> {
        let v = self.unfold(&Val::of(s.clone(), Bounds::unknown()));
        v.0.into_keys().collect()
    }

    /// Where `v` was decoded, if it is nothing but decoded integers.
    fn decoding(&self, v: &Val) -> Option<(Point, f64)> {
        let shared = self.shared.borrow();
        let mut all = v.sources().map(|(s, _)| shared.decoded.get(s).copied());
        let first = all.next()??;
        all.all(|d| d.is_some()).then_some(first)
    }

    fn mark_decoded(&self, name: Src, by: Point, confidence: f64) {
        let shared = &mut self.shared.borrow_mut();
        if shared.mixed.contains(&name) {
            return;
        }
        let old = shared.decoded.entry(name).or_insert((by, confidence));
        old.1 = old.1.max(confidence);
    }

    /// Whether a value depends on what the caller of `f` passes.
    fn is_passed(&self, s: &Src) -> bool {
        if s.is_own() {
            return true;
        }
        self.unfold(&Val::of(s.clone(), Bounds::unknown()))
            .0
            .keys()
            .any(Src::is_own)
    }

    /// `v` is put where other functions may see it under the name `s`.
    fn publish(&self, at: Point, s: &Src, v: &Val, near: &Near) {
        self.link_all(at, node(at.func, s), v, near, 1.0);
        let (i, slot, mem) = match s {
            Src::ParamField(i, slot) => (*i, slot, false),
            Src::ParamFieldMem(i, slot) => (*i, slot, true),
            _ => return,
        };
        // If only some callers pass an object others can reach, what depends
        // on the caller is put there by the call.
        let mut v = v.clone();
        if self.objects.of(at.func).params[i as usize].closed {
            v.0.retain(|s, _| !self.is_passed(s));
        }
        for h in self.objects.homes((at.func, i), slot) {
            let to = if mem { Src::FieldMem(h) } else { Src::Field(h) };
            self.link_all(at, (None, to), &v, near, 1.0);
        }
    }

    /// A value read from memory that has no name of its own.
    fn read(&self, at: Point, content: &Val) -> Val {
        if !content.has_sources() {
            return Val::plain(-INF, INF);
        }
        self.name(at, &Src::Read(at), content, 1.0);
        Val::of(Src::Read(at), Bounds::unknown())
    }

    fn look(&self, p: &Place, st: &State) -> Loaded {
        let mut l = st.load(p);
        if l.built {
            // Unless it was read from outside as a whole.
            let shared = self.shared.borrow();
            l.outer.0.retain(|s, _| shared.origins.contains_key(s));
        }
        let table = |s: &Src| matches!(s, Src::GlobalMem(g) if self.tables.contains(g));
        l.outer.0.retain(|s, _| !table(s));
        l
    }

    fn load(&self, at: Point, e: &Expr, p: &Place, st: &State) -> Abs {
        let p = &st.facts.owned(p);
        let l = self.look(p, st);
        let mut a = l.abs;
        if l.outer.has_sources() && matches!(p.path.last(), Some(Proj::Field { .. })) {
            // Read from this object. Others of its type hold something else.
            let part = Src::Part(at.func, Arc::new(p.clone()));
            self.name(at, &part, &l.outer, 1.0);
            a.val.add(part, &Bounds::unknown());
            if self.is_pointer(at.func, e) {
                // What is written there later does not change the rest.
                a.mem.join(&copied(&l.outer));
            }
        } else if a.val.0.is_empty() {
            a.val = self.read(at, &l.outer);
            if self.is_pointer(at.func, e) {
                a.mem.join(&l.outer);
            }
        }
        if self.is_pointer(at.func, e) && a.origin.is_none() {
            a.origin = Some(st.aliases.canonical(p));
        }
        a
    }

    pub fn eval(&self, at: Point, e: &Expr, st: &State) -> Abs {
        let f = at.func;
        match e {
            Expr::Int { v } => Abs::int(Val::plain((*v).into(), (*v).into())),
            Expr::Sizeof { v, .. } => Abs::int(Val::plain((*v).into(), (*v).into())),
            Expr::Null => Abs::int(Val::plain(0, 0)),
            Expr::Str { v } => Abs {
                size: Some(Val::plain(v.len() as Num + 1, v.len() as Num + 1)),
                ..Abs::unknown()
            },
            Expr::Var { .. } | Expr::Deref { .. } | Expr::Field { .. } | Expr::Index { .. } => {
                let buffer = match e {
                    Expr::Deref { e } => Some(&**e),
                    Expr::Index { base, .. } => Some(&**base),
                    _ => None,
                };
                let mut a = match Place::of(e) {
                    Some(p) => self.load(at, e, &p, st),
                    None => match buffer {
                        Some(b) => Abs::int(self.read(at, &self.eval(at, b, st).mem)),
                        None => Abs::unknown(),
                    },
                };
                if let Some(size) = self.size_of(f, e) {
                    if self.is_pointer(f, e) {
                        a.size = Some(Val::plain(size, size));
                    }
                }
                let ty = self.program.type_of(f, e).and_then(int_type);
                if let Some(ty) = ty {
                    let (lo, hi) = range_of(ty);
                    a.val = a.val.each(|b| {
                        let neg = b.neg;
                        b.meet(lo, hi);
                        b.neg = neg;
                    });
                }
                if let Some((lo, hi)) = self.fields.of(e) {
                    // Whatever was stored there is in this range.
                    a.val = a.val.each(|b| {
                        b.meet(lo, hi);
                        (b.neg, b.wrapped) = (false, false);
                    });
                }
                if let (Some(b), Some((8, _)), None) = (buffer, ty, &a.part) {
                    a.part = self.eval(at, b, st).origin.map(|buffer| Part {
                        buffer,
                        shifts: BTreeSet::from([0]),
                    });
                }
                a
            }
            Expr::Addr { e: x } => {
                if let Expr::Index { base, idx } = &**x {
                    let mut a = self.eval(at, base, st);
                    let offset = const_int(idx).map(Num::from);
                    let size = self.element(f, base).unwrap_or(1);
                    a.size = shrink(a.size, offset.map(|o| o * size));
                    return a;
                }
                let Some(p) = Place::of(x) else {
                    return Abs::unknown();
                };
                let mut a = self.load(at, x, &p, st);
                a.mem.join(&Val(a
                    .val
                    .sources()
                    .map(|(s, b)| (s.clone(), b.clone()))
                    .collect()));
                Abs {
                    val: Val::plain(1, INF),
                    mem: a.mem,
                    size: self.size_of(f, x).map(|n| Val::plain(n, n)),
                    origin: Some(p),
                    part: None,
                }
            }
            Expr::Cast { ty, e } => {
                let mut a = self.eval(at, e, st);
                if let Some(ty) = int_type(ty) {
                    a.val = a.val.each(|b| convert(b, ty));
                }
                a
            }
            Expr::Un { op, e: x } if op == "-" => {
                let mut a = self.eval(at, x, st);
                a.val = a.val.each(|b| {
                    (b.lo, b.hi) = (-b.hi, -b.lo);
                    (b.raw, b.floor) = (false, 0);
                });
                Abs::int(a.val)
            }
            Expr::Un { op, .. } if op == "!" => Abs::int(Val::plain(0, 1)),
            Expr::Un { e: x, .. } => {
                let (lo, hi) = self.int_ty(f, x).map_or((-INF, INF), range_of);
                let v = self.eval(at, x, st).val;
                Abs::int(v.each(|b| {
                    (b.raw, b.floor) = (false, 0);
                    (b.lo, b.hi) = (lo, hi);
                }))
            }
            Expr::Bin { op, l, r } => self.binary(at, op, l, r, st),
            _ => Abs::unknown(),
        }
    }

    fn binary(&self, at: Point, op: &str, l: &Expr, r: &Expr, st: &State) -> Abs {
        let f = at.func;
        if Rel::parse(op).is_some() {
            return Abs::int(Val::plain(0, 1));
        }
        if op == "+" && self.is_pointer(f, r) && !self.is_pointer(f, l) {
            return self.binary(at, op, r, l, st);
        }
        if self.is_pointer(f, l) {
            if self.is_pointer(f, r) {
                return Abs::int(Val::of(Src::Span, Bounds::new(-INF, INF)));
            }
            let mut a = self.eval(at, l, st);
            let by = const_int(r).map(Num::from);
            let by = by.map(|n| if op == "-" { -n } else { n } * self.element(f, l).unwrap_or(1));
            a.size = shrink(a.size, by);
            a.val = Val::plain(1, INF);
            return a;
        }
        let (a, b) = (self.eval(at, l, st), self.eval(at, r, st));
        let ty = self.int_ty(
            f,
            &Expr::Bin {
                op: op.into(),
                l: l.clone().into(),
                r: r.clone().into(),
            },
        );
        if let Some(k) = remainder(op, l, r, st) {
            return self.binary(at, "%", l, &Expr::Int { v: k }, st);
        }
        let part = decode_step(op, &a, &b);
        let mut val = arithmetic(op, &a.val, &b.val, ty);
        if let (Some(k), true) = (st.gap(strip_casts(l), strip_casts(r)), op == "-") {
            val = val.each(|b| b.hi = b.hi.min(k).max(b.lo));
        }
        if let (Some(k), true) = (st.gap(strip_casts(r), strip_casts(l)), op == "-") {
            // `r <= l`, so nothing negative comes out.
            if k <= 0 {
                val = val.each(|b| {
                    (b.lo, b.neg) = (b.lo.max(-k), false);
                    b.hi = b.hi.max(b.lo);
                });
            }
        }
        let shared = a.val.sources().any(|(s, _)| b.val.0.contains_key(s));
        // `x >> (32 - n)` keeps the top `n` bits: the program chose how many.
        let top_bits = matches!(strip_casts(r), Expr::Bin { op, l, r }
            if op == "-" && const_int(l) == ty.map(|t| i64::from(t.0)) && const_int(r).is_none());
        if op == ">>" && top_bits && !shared && ty.is_some_and(|t| !t.1) {
            val = Val::plain(0, INF);
        }
        let mixed = |v: &Val| v.hull().0 != v.hull().1;
        if op == "^" && ty.is_some_and(|t| t.0 > 8) && mixed(&a.val) && mixed(&b.val) {
            // Hashing or encryption: nobody means a size or an index by it.
            val.0.retain(|s, _| *s == Src::Plain);
            if val.0.is_empty() {
                let (lo, hi) = ty.map_or((-INF, INF), range_of);
                val = Val::plain(lo, hi);
            }
            return Abs::int(val);
        }
        // `m - x % m`, what is missing to the next multiple, is positive.
        let rest = matches!(strip_casts(r), Expr::Bin { op, r: m, .. } if op == "%" && strip_casts(m) == strip_casts(l));
        if op == "-" && rest {
            val = val.each(|b| (b.lo, b.neg) = (0, false));
        }
        if op == "%" || op == "&" {
            // What it is reduced by limits the result.
            let id = CheckId {
                at,
                side: 1,
                wraps: false,
            };
            if val.has_sources() {
                let mut c = self.describe(at, r, st);
                c.natural = true;
                self.shared.borrow_mut().checks.insert((at, 1), c);
                val = val.each(|b| {
                    b.checks.insert(id);
                });
            }
        }
        let bytes = |p: &Option<Part>| p.as_ref().map_or(0, |p| p.shifts.len());
        if bytes(&part) > bytes(&a.part).max(bytes(&b.part)).max(1) {
            let read = Src::Read(at);
            let fresh = !val.sources().any(|(s, _)| *s == read) || val.sources().count() > 1;
            if fresh {
                self.name(at, &read, &val, 1.0);
            }
            let (lo, hi) = val.hull();
            self.mark_decoded(read.clone(), at, 1.0);
            val = Val::of(read, Bounds::new(lo, hi));
        }
        Abs {
            val,
            part,
            ..Abs::default()
        }
    }

    /// Describes the limit `e` of a comparison.
    fn describe(&self, at: Point, e: &Expr, st: &State) -> Check {
        let mut c = Check {
            text: label(self.program, at, e),
            constant: const_int(e).map(Num::from),
            ..Check::default()
        };
        walk(e, &mut |x| match x {
            Expr::Sizeof { .. } => c.sizeof = true,
            Expr::Var { .. } | Expr::Field { .. } => {
                if let Some(p) = Place::of(x) {
                    c.places.insert(st.aliases.canonical(&p));
                    c.places.insert(p);
                }
            }
            _ => {}
        });
        let limit = self.eval(at, e, st).val;
        c.natural = self.is_pointer(at.func, e);
        // What limits the limit also limits what is below it.
        let shared = self.shared.borrow();
        let passed = |b: &Bounds| -> Vec<&Check> {
            let sound = b.checks.iter().filter(|c| !c.wraps);
            sound
                .filter_map(|c| shared.checks.get(&(c.at, c.side)))
                .collect()
        };
        let natural = |b: &Bounds| passed(b).iter().any(|c| c.natural);
        c.natural |= limit.has_sources() && limit.sources().all(|(_, b)| natural(b));
        if limit.0.len() == 1 {
            for l in limit.sources().flat_map(|(_, b)| passed(b)) {
                if l.callee.is_none() && l.under.is_empty() {
                    c.places.extend(l.places.iter().cloned());
                    c.sizeof |= l.sizeof;
                }
            }
        }
        c.sources = limit.0.into_keys().collect();
        c.sources.remove(&Src::Plain);
        c
    }

    /// Whether `l op r` may wrap because of an unchecked operand.
    fn may_wrap(&self, at: Point, e: &Expr, st: &State) -> bool {
        self.eval(at, e, st).val.sources().any(|(_, b)| b.wrapped)
    }

    /// Learns that the value of `e` lies in `[lo, hi]`, through `check` if
    /// that limits it from above.
    fn learn(
        &self,
        at: Point,
        e: &Expr,
        (lo, hi): (Num, Num),
        check: Option<CheckId>,
        st: &mut State,
        depth: u32,
    ) {
        // A comparison says nothing new about a constant.
        if depth > 6 || self.constant(at, e, st).is_some() {
            return;
        }
        let f = at.func;
        let again = |e: &Expr, r: (Num, Num), check, st: &mut State| {
            self.learn(at, e, r, check, st, depth + 1)
        };
        let wrapped = |c: Option<CheckId>| c.map(|c| CheckId { wraps: true, ..c });
        match e {
            Expr::Cast { ty, e: x } => {
                let (Some(to), Some(from)) = (int_type(ty), self.int_ty(f, x)) else {
                    return;
                };
                let (tmin, tmax) = range_of(to);
                let (min, max) = range_of(from);
                let now = self.eval(at, x, st).val;
                let small = now.hull().0 >= tmin && now.hull().1 <= tmax;
                if small && now.sources().all(|(_, b)| !b.neg) || min >= tmin && max <= tmax {
                    again(x, (lo, hi), check, st);
                } else if to.0 >= from.0
                    && from.1
                    && !to.1
                    && check.is_none()
                    && lo > 0
                    && lo <= max
                {
                    // `(unsigned)x >= c`: `x` is negative or at least `c`.
                    self.raise_floor(at, x, lo, st);
                } else if to.0 >= from.0 {
                    // The sign changes: negative values became huge ones, or
                    // huge values negative.
                    if (from.1 || lo >= 0) && hi <= max {
                        again(x, (lo.max(0), hi), check, st);
                    } else {
                        again(x, (-INF, INF), wrapped(check), st);
                    }
                } else {
                    again(x, (-INF, INF), wrapped(check), st);
                }
            }
            Expr::Bin { op, l, r } => {
                let k = self.constant(at, r, st);
                let wraps = matches!(op.as_str(), "+" | "*" | "<<") && self.may_wrap(at, e, st);
                let check = if wraps { wrapped(check) } else { check };
                match (op.as_str(), k) {
                    ("+", _) if self.is_pointer(f, l) => {
                        let far = self.eval(at, r, st).val.hull().1 > 1 << 47;
                        let check = if far { wrapped(check) } else { check };
                        again(r, (-INF, INF), check, st);
                    }
                    ("+", _) if wraps => {
                        again(l, (-INF, INF), check, st);
                        again(r, (-INF, INF), check, st);
                    }
                    ("+", Some(k)) => again(l, (lo - k, hi - k), check, st),
                    ("-", Some(k)) => again(l, (lo + k, hi + k), check, st),
                    ("+", None) if check.is_some() => {
                        again(l, (-INF, hi), check, st);
                        again(r, (-INF, hi), check, st);
                    }
                    ("-", None) if check.is_some() && !self.is_pointer(f, l) => {
                        again(l, (-INF, INF), check, st)
                    }
                    ("*", _) if wraps => again(l, (-INF, INF), check, st),
                    ("*" | "/" | ">>" | "%", Some(k)) if check.is_some() || lo > 0 => {
                        if let Some(r) = divided(op, k, (lo, hi)) {
                            again(l, r, check, st)
                        }
                    }
                    ("*", None) if check.is_some() => {
                        again(l, (-INF, INF), check, st);
                        again(r, (-INF, INF), check, st);
                    }
                    // The upper bits are zero.
                    ("&", Some(k)) if (lo, hi) == (0, 0) && check.is_some() => {
                        let k = k as u64;
                        let low = (1 << k.trailing_zeros().min(63)) - 1;
                        let top = self.eval(at, l, st).val.hull().1;
                        let rest = !(k | low) as Num;
                        if k != 0 && low > 0 && (rest == 0 || top < rest & -rest) {
                            again(l, (-INF, low as Num), check, st)
                        }
                    }
                    _ => {}
                }
            }
            _ => {
                let Some(p) = Place::of(e).filter(Place::is_precise) else {
                    return;
                };
                let p = st.facts.owned(&p);
                if self.is_pointer(f, e) {
                    return;
                }
                // An unsigned number that passed is really that small, even if
                // it was negative before.
                let real = check.is_some_and(|c| !c.wraps)
                    && self
                        .int_ty(f, e)
                        .is_some_and(|t| !t.1 && hi < range_of(t).1);
                let mut a = self.eval(at, e, st);
                for (s, b) in a.val.0.iter_mut() {
                    b.meet(lo, hi);
                    b.neg &= !real;
                    if check.is_some() {
                        b.checks.extend(check);
                        if let Src::Param(i) = s {
                            self.shared.borrow_mut().vets.insert((f, *i));
                        }
                    }
                }
                for n in st.aliases.names(&p) {
                    if n.is_precise() {
                        st.set(n, a.clone());
                    }
                }
                if let Some(def) = st.defs.get(&p).cloned() {
                    again(&def, (lo, hi), check, st);
                }
                if let Some(s) = st.measures.get(&p).cloned() {
                    let mut l = st.load(&s).abs;
                    l.mem = l.mem.each(|b| {
                        b.meet(0, hi);
                        b.checks.extend(check);
                    });
                    st.set(s, l);
                }
            }
        }
    }

    /// Learns that `e` is at least `lo`, unless it is negative.
    fn raise_floor(&self, at: Point, e: &Expr, lo: Num, st: &mut State) {
        let Some(p) = Place::of(e).filter(Place::is_precise) else {
            return;
        };
        let p = st.facts.owned(&p);
        let mut a = self.eval(at, e, st);
        a.val = a.val.each(|b| b.floor = b.floor.max(lo));
        for n in st.aliases.names(&p) {
            if n.is_precise() {
                st.set(n, a.clone());
            }
        }
    }

    /// `small <= large` (or `<`) holds.
    fn ordered(
        &self,
        at: Point,
        small: &Expr,
        large: &Expr,
        strict: bool,
        side: u32,
        st: &mut State,
    ) {
        let f = at.func;
        let limit = self.eval(at, large, st);
        let less = Num::from(strict);
        if let Some(k) = self.constant(at, small, st).filter(|k| *k >= 0) {
            self.learn(at, large, (k + less, INF), None, st, 0);
        }
        self.learn_rest(at, small, large, less, st);
        let mut info = self.describe(at, large, st);
        if let Expr::Bin { op, l, r } = strip_casts(large) {
            if op == "-" && !self.is_pointer(f, l) {
                let sub = self.eval(at, r, st).val;
                let unsigned = self.int_ty(f, l).is_some_and(|t| !t.1);
                if unsigned {
                    let loose = sub.sources().filter(|(_, b)| b.unchecked());
                    info.under = loose.map(|(s, _)| s.clone()).collect();
                }
            }
            // `p <= end - n` limits `n`, and so does `x <= total - n`.
            if op == "-" && self.is_pointer(f, l) {
                let rest = CheckId {
                    at,
                    side: side + 4,
                    wraps: self.eval(at, r, st).val.hull().1 > 1 << 47,
                };
                let c = self.describe(at, l, st);
                self.shared.borrow_mut().checks.insert((at, side + 4), c);
                self.learn(at, r, (-INF, INF), Some(rest), st, 0);
            }
        }
        let id = CheckId {
            at,
            side,
            wraps: false,
        };
        self.note_check(at, side, info);
        let hi = limit.val.hull().1;
        // A counter limited by an untrusted value is as large as that value.
        let place = Place::of(strip_casts(small)).filter(|p| p.is_precise());
        if let (Some(p), true) = (place, limit.val.has_sources()) {
            let old = self.eval(at, small, st).val;
            let counter = self.constant(at, small, st).is_none()
                && !self.is_pointer(f, small)
                && !old.0.contains_key(&Src::Span)
                && old.sources().all(|(s, _)| limit.val.0.contains_key(s));
            if counter {
                let (olo, ohi) = old.hull();
                let mut new = Val::default();
                for (s, b) in limit.val.sources() {
                    let mut b = Bounds {
                        checks: b.checks.clone(),
                        either: b.either.clone(),
                        limit: b.hi - less,
                        measured: b.measured,
                        ..Bounds::new(olo.max(0), (b.hi - less).min(ohi).max(0))
                    };
                    b.checks.insert(id);
                    if let Some(own) = old.0.get(s).or(old.0.get(&Src::Plain)) {
                        b.checks.extend(&own.checks);
                    }
                    new.add(s.clone(), &b);
                }
                for n in st.aliases.names(&p) {
                    if n.is_precise() {
                        st.set(n, Abs::int(new.clone()));
                    }
                }
                return;
            }
        }
        self.learn(at, small, (-INF, (hi - less).min(INF)), Some(id), st, 0);
    }

    /// The value of a constant, or of a number variable that never holds
    /// anything else.
    fn constant(&self, at: Point, e: &Expr, st: &State) -> Option<Num> {
        if let Some(k) = const_int(e) {
            return Some(k.into());
        }
        let p = Place::of(e).filter(|p| p.path.is_empty() && st.facts.is_fixed(&p.root))?;
        st.constant(&p).filter(|_| !self.is_pointer(at.func, e))
    }

    /// Remembers how far two variables are apart. After
    /// `for (i = 0; i < n - K; i += K)`, at most `K` are left: `n - K <= i`
    /// and `n <= i + K` say so.
    fn learn_rest(&self, at: Point, small: &Expr, large: &Expr, less: Num, st: &mut State) {
        let variable = |e: &Expr| {
            let p = Place::of(e).filter(|_| !matches!(e, Expr::Cast { .. }));
            p.is_some_and(|p| p.is_precise()) && !self.is_pointer(at.func, e)
        };
        if variable(small) && variable(large) {
            st.learn_gap(small, large, -less);
            return;
        }
        let split = |e: &Expr, sign: &str| match strip_casts(e) {
            Expr::Bin { op, l, r } if op == sign => {
                Some((strip_casts(l).clone(), self.constant(at, r, st)?))
            }
            _ => None,
        };
        let (a, b, k) = match (split(small, "-"), split(large, "+")) {
            (Some((a, k)), None) => {
                // `n - K` below zero would be a huge number.
                if self.eval(at, small, st).val.0.values().any(|b| b.neg) {
                    return;
                }
                (a, strip_casts(large).clone(), k)
            }
            (None, Some((b, k))) => (strip_casts(small).clone(), b, k),
            _ => return,
        };
        if k > 0 && variable(&a) && variable(&b) {
            st.learn_gap(&a, &b, k - less);
        }
    }

    fn note_check(&self, at: Point, side: u32, c: Check) {
        let checks = &mut self.shared.borrow_mut().checks;
        match checks.get_mut(&(at, side)) {
            Some(old) => {
                old.places.extend(c.places);
                old.sources.extend(c.sources);
                old.under.extend(c.under);
            }
            None => {
                checks.insert((at, side), c);
            }
        }
    }

    /// Names of buffers a value may be used with.
    pub fn near(&self, at: Point, buffers: &[&Expr], st: &State) -> Near {
        let mut out = Near::default();
        for b in buffers {
            let a = self.eval(at, b, st);
            if let Some(p) = Place::of(strip_offset(b)) {
                out.places.insert(st.aliases.canonical(&p));
                out.places.insert(p);
            }
            if let Expr::Addr { e } = strip_casts(b) {
                out.places.extend(Place::of(e));
            }
            let from_param = |p: &Place| matches!(p.root, Root::Param(_)) && p.path.is_empty();
            out.from_param |= a.origin.as_ref().is_some_and(from_param)
                || a.mem.sources().any(|(s, _)| matches!(s, Src::ParamMem(_)))
                    && a.origin.as_ref().is_none_or(|p| p.path.is_empty());
            out.places.extend(a.origin);
            out.content.extend(a.mem.0.into_keys());
            if out.size.is_none() {
                out.size = a.size;
            }
        }
        out
    }

    /// Untrusted data `v` is written through the pointer `to`.
    fn store_through(&self, at: Point, to: &Expr, v: &Val, st: &mut State) {
        if !v.has_sources() {
            return;
        }
        let v = &Val(v.sources().map(|(s, b)| (s.clone(), b.clone())).collect());
        let to = strip_offset(to);
        let (target, direct) = match to {
            Expr::Addr { e } => match &**e {
                Expr::Index { base, .. } => (&**base, false),
                e => (e, true),
            },
            e => (e, false),
        };
        let Some(p) = Place::of(target) else {
            return;
        };
        let p = st.facts.owned(&p);
        if direct
            && !matches!(self.program.type_of(at.func, target), Some(t) if matches!(t.kind, TyKind::Record | TyKind::Array | TyKind::Ptr))
        {
            let (lo, hi) = self.int_ty(at.func, target).map_or((-INF, INF), range_of);
            let v = v.clone().each(|b| b.meet(lo, hi));
            self.store(at, &p, Abs::int(v), st);
            return;
        }
        let mut a = self.eval(at, target, st);
        let same = pointed(&a.mem);
        for s in &same {
            self.taint_content(at, s, v);
        }
        if let Some(s) = st.owner(&p) {
            self.taint_content(at, &s, v);
        }
        a.mem.join(v);
        for s in same {
            a.mem.0.entry(s).and_modify(|b| b.raw = true);
        }
        for n in st.aliases.names(&p) {
            if n.is_precise() {
                st.set(n, a.clone());
            }
        }
    }

    /// Other functions may see `v` under the name `s`.
    fn taint_content(&self, at: Point, s: &Src, v: &Val) {
        match s {
            Src::ParamMem(i) => {
                // A pointer to `const` promises that nothing is written.
                let p = self.program.func(at.func).params.get(*i as usize);
                let to = p.and_then(|p| p.ty.elem.as_deref());
                if to.is_some_and(|t| t.s.starts_with("const ")) {
                    return;
                }
                let mut v = v.clone();
                v.0.remove(s);
                let shared = &mut self.shared.borrow_mut();
                shared.outs.entry((at.func, *i)).or_default().join(&v);
            }
            Src::FieldMem(..) | Src::GlobalMem(_) | Src::ParamFieldMem(..) => {
                self.publish(at, s, v, &Near::default())
            }
            _ => {}
        }
    }

    /// `p = a`, for a variable, field or element.
    fn store(&self, at: Point, p: &Place, a: Abs, st: &mut State) {
        let p = &st.facts.owned(p);
        if p.is_indirect() || p.path.iter().any(|x| matches!(x, Proj::Index(_))) {
            if let Root::Param(n) = &p.root {
                if let Some(i) = st.params.iter().position(|x| x == n) {
                    let shared = &mut self.shared.borrow_mut();
                    shared.writes.insert((at.func, i as u32));
                }
            }
        }
        // Fields next to this one: `b->data` for `b->len`.
        let mut near = Near::default();
        if p.field().is_some() {
            near.stored = true;
            near.places.insert(p.clone());
            near.places.insert(st.aliases.canonical(p));
        }
        if let Some(s) = st.shared(p) {
            self.publish(at, &s, &a.val, &near);
            if let (Some(s), false) = (st.owner(p), a.mem.0.is_empty()) {
                self.publish(at, &s, &a.mem, &near);
            }
            if let Some(size) = &a.size {
                let shared = &mut self.shared.borrow_mut();
                for (s, _) in size.sources() {
                    if let Src::Param(i) = s {
                        shared.vets.insert((at.func, *i));
                    }
                }
            }
        } else if !p.path.is_empty() && a.val.has_sources() {
            // One element or pointee of something shared.
            if let Some(s) = st.owner(p) {
                self.taint_content(at, &s, &a.val);
            }
            let container = Place {
                root: p.root,
                path: p.path[..p.path.len() - 1].to_vec(),
            };
            let mut c = st.load(&container).abs;
            for s in pointed(&c.mem) {
                self.taint_content(at, &s, &a.val);
            }
            c.mem.join(&Val(a
                .val
                .sources()
                .map(|(s, b)| {
                    (
                        s.clone(),
                        Bounds {
                            checks: BTreeSet::new(),
                            either: BTreeSet::new(),
                            ..b.clone()
                        },
                    )
                })
                .collect()));
            st.set(container, c);
        }
        let locations = st.aliases.locations(p);
        st.kill(p);
        for l in locations {
            if l.is_precise() {
                st.set(l, a.clone());
            }
        }
    }

    /// Value of `src` as stored into, or passed as, a `ty`. The frontend drops
    /// casts between pointers, so a byte that becomes a wider integer without
    /// a conversion was really read as that integer: `*(uint32_t *)p`.
    fn eval_as(&self, at: Point, src: &Expr, ty: Option<&Ty>, st: &State) -> Abs {
        let mut a = self.eval(at, src, st);
        let Some(ty) = ty.and_then(int_type) else {
            return a;
        };
        let buffer = match src {
            Expr::Deref { e } => Some(&**e),
            Expr::Index { base, .. } => Some(&**base),
            _ => None,
        };
        let from = self.program.type_of(at.func, src).and_then(int_type);
        let table = buffer.is_some_and(|b| {
            let p = Place::of(strip_offset(b));
            p.is_some_and(|p| matches!(&p.root, Root::Global(g) if self.tables.contains(g)))
        });
        if let (Some(b), Some((8, _)), true, false) = (buffer, from, ty.0 > 8, table) {
            let mem = self.eval(at, b, st).mem;
            return Abs::int(self.decoded(at, &mem, ty));
        }
        a.val = a.val.each(|b| convert(b, ty));
        a
    }

    /// An integer taken whole out of a byte buffer.
    fn decoded(&self, at: Point, mem: &Val, ty: IntTy) -> Val {
        self.read(at, mem);
        self.mark_decoded(Src::Read(at), at, 1.0);
        let (lo, hi) = range_of(ty);
        Val::of(Src::Read(at), Bounds::new(lo, hi))
    }

    fn call(&self, at: Point, stmt: &Stmt, st: &mut State) {
        let StmtKind::Call { dst, args, .. } = &stmt.kind else {
            return;
        };
        let program = self.program;
        let f = at.func;
        let earlier = self.read_before(at, args, st);
        let read = earlier.clone().or_else(|| self.new_read(at, args, st));
        let targets: Vec<&Target> = match program.calls().site(at) {
            Some(s) => s.callees().take(MAX_TARGETS).collect(),
            None => vec![],
        };
        let abs: Vec<Abs> = args
            .iter()
            .enumerate()
            .map(|(i, a)| {
                let ty = targets.first().and_then(|t| match &t.func {
                    FnRef::Def(g) => program.func(*g).params.get(i).map(|p| &p.ty),
                    FnRef::Lib(n) => program.decl(n).and_then(|d| d.params.get(i)),
                });
                self.eval_as(at, a, ty, st)
            })
            .collect();

        // Hand the arguments to project functions.
        for t in &targets {
            let FnRef::Def(g) = t.func else { continue };
            for (i, a) in abs.iter().enumerate().take(program.func(g).params.len()) {
                let i = i as u32;
                if a.val.has_sources() {
                    let others: Vec<&Expr> =
                        args.iter().filter(|x| self.is_pointer(f, x)).collect();
                    let near = self.near(at, &others, st);
                    let pair = Place::of(strip_casts(&args[i as usize]))
                        .is_some_and(|p| near.companions(&BTreeSet::from([p])));
                    let measured = Place::of(strip_casts(&args[i as usize]));
                    let measured = measured.and_then(|p| st.measures.get(&p));
                    let own_length = measured.is_some_and(|s| {
                        let mut bytes = others.iter().filter(|x| self.holds_bytes(f, x));
                        bytes.all(|x| Place::of(strip_casts(x)).as_ref() == Some(s))
                    });
                    if !pair && !own_length && !self.same_result(&a.val, &near) {
                        let to = (Some(g), Src::Param(i));
                        self.link_all(at, to, &a.val, &near, t.confidence);
                    }
                }
                // The fields of a structure with pointers are handed on one by
                // one: it is not an image of bytes from outside.
                let mut mem = a.mem.clone();
                if self.is_built(f, &args[i as usize]) {
                    let shared = self.shared.borrow();
                    mem.0.retain(|s, _| shared.origins.contains_key(s));
                }
                let to = (Some(g), Src::ParamMem(i));
                self.link_all(at, to, &mem, &Near::default(), t.confidence);
            }
        }

        let objects: Vec<Option<Place>> = args.iter().map(|a| self.object(f, a, st)).collect();
        let before = self.before(at, &targets, &objects, st);

        // What the call may overwrite.
        let written = |i: u32| {
            targets.is_empty()
                || targets.iter().any(|t| match &t.func {
                    FnRef::Def(g) => {
                        let w = &self.summaries.get(*g).writes;
                        w.get(i as usize).copied().unwrap_or(true)
                    }
                    lib => program.model(lib).is_none_or(|m| {
                        m.flows.iter().any(|x| x.to == Some(i))
                            || m.sources
                                .iter()
                                .any(|x| x.out.is_some_and(|o| o == i || x.rest && i > o))
                            || m.allocates.iter().any(|x| x.out == Some(i))
                    }),
                })
        };
        let project = targets.is_empty() || targets.iter().any(|t| t.func.def().is_some());
        for (a, i) in args.iter().zip(0..) {
            if !written(i) {
                continue;
            }
            match strip_casts(a) {
                Expr::Addr { e } => {
                    if let Some(p) = Place::of(e) {
                        st.kill(&p);
                        st.aliases.kill(&p);
                    }
                }
                e => {
                    if let Some(p) = Place::of(e) {
                        if let Root::Param(n) = &p.root {
                            if let Some(i) = st.params.iter().position(|x| x == n) {
                                self.shared.borrow_mut().writes.insert((f, i as u32));
                            }
                        }
                        if project {
                            st.kill(&p.then(Proj::Deref));
                        }
                    }
                }
            }
        }
        if project {
            st.vals.retain(|p, _| !p.is_global());
            st.defs.retain(|p, _| !p.is_global());
        }
        st.aliases.call(stmt, project);

        let given = Given {
            args: &abs,
            fields: &before.fields,
        };
        self.write_fields(at, &targets, &objects, &before, &given, st);

        let mut result: Option<Abs> = None;
        let mut give = |a: Abs| match &mut result {
            Some(r) => {
                r.join(&a);
            }
            None => result = Some(a),
        };
        let mut measured = None;
        for t in &targets {
            match &t.func {
                FnRef::Lib(name) => {
                    let returns = program.return_type(&t.func);
                    let pointer = returns.is_some_and(|t| t.kind == TyKind::Ptr);
                    let Some(m) = program.model(&t.func) else {
                        let own = Bounds::unknown();
                        give(Abs::int(Val::of(Src::Call(at, 0), own)));
                        continue;
                    };
                    let mut ret = Abs::int(Val::of(Src::Call(at, 0), Bounds::unknown()));
                    for s in &m.sources {
                        let leaf = |slot| {
                            let origin = Origin {
                                kind: s.kind.clone(),
                                text: format!("`{name}`"),
                            };
                            let src = Src::Call(at, slot);
                            self.shared.borrow_mut().origins.insert(src.clone(), origin);
                            Val::of(src, Bounds::unknown())
                        };
                        if s.out.is_some() && !pointer {
                            let count = Src::Call(at, 0);
                            self.shared.borrow_mut().counts.insert(count);
                        }
                        match s.out {
                            None if pointer => ret.mem = leaf(1 << 16),
                            None => ret.val = leaf(1 << 16),
                            Some(o) => {
                                let last = if s.rest { args.len() as u32 } else { o + 1 };
                                for i in o..last {
                                    if let Some(a) = args.get(i as usize) {
                                        self.store_through(at, a, &leaf(i + 1), st);
                                    }
                                }
                            }
                        }
                    }
                    // Reading text by a format is not decoding.
                    let parses = m.sinks.iter().any(|s| s.role == SinkRole::Format);
                    for x in &m.flows {
                        let last = if x.rest {
                            args.len() as u32
                        } else {
                            x.from + 1
                        };
                        for i in x.from..last {
                            let (Some(e), Some(a)) = (args.get(i as usize), abs.get(i as usize))
                            else {
                                continue;
                            };
                            let from_memory = self.is_pointer(f, e) || !a.mem.0.is_empty();
                            match x.to {
                                Some(o) => {
                                    let Some(to) = args.get(o as usize) else {
                                        continue;
                                    };
                                    if let Some((p, ty)) = self.integer_target(f, to) {
                                        if ty.0 > 8
                                            && !parses
                                            && self.holds_bytes(f, strip_casts(e))
                                        {
                                            let v = self.decoded(at, &a.mem, ty);
                                            self.store(at, &p, Abs::int(v), st);
                                            continue;
                                        }
                                    }
                                    let v = if from_memory { &a.mem } else { &a.val };
                                    self.store_through(at, to, &copied(v), st);
                                    self.copy_object(at, to, e, st);
                                }
                                None if pointer => {
                                    let fresh = !m.allocates.is_empty();
                                    ret.mem = a.mem.clone().each(|b| {
                                        b.raw &= !fresh;
                                        b.checks.clear();
                                        b.either.clear();
                                    });
                                    ret.origin = a.origin.clone();
                                }
                                None if from_memory => {
                                    if a.mem.has_sources() {
                                        self.name(at, &Src::Call(at, 0), &a.mem, 1.0);
                                    }
                                }
                                None => {
                                    ret.val = a.val.clone().each(|b| {
                                        *b = Bounds {
                                            checks: std::mem::take(&mut b.checks),
                                            either: std::mem::take(&mut b.either),
                                            ..Bounds::new(-INF, INF)
                                        }
                                    })
                                }
                            }
                        }
                    }
                    if let Some(a) = m.returns_arg.and_then(|i| abs.get(i as usize)) {
                        ret = a.clone();
                    }
                    if let Some(i) = m.measures {
                        if let Some(a) = abs.get(i as usize) {
                            ret = Abs::int(a.mem.clone().each(|b| {
                                (b.lo, b.hi) = (0, b.hi.min(1 << 40));
                                b.raw = false;
                                b.measured = true;
                            }));
                            measured = args.get(i as usize).and_then(Place::of);
                        }
                        if ret.val.0.is_empty() {
                            ret.val = Val::plain(0, 1 << 40);
                        }
                    }
                    if m.allocates.iter().any(|a| a.out.is_none()) {
                        let sizes = m.sinks.iter().filter(|s| s.role == SinkRole::AllocSize);
                        let size = sizes
                            .filter_map(|s| abs.get(s.arg as usize))
                            .map(|a| a.val.clone())
                            .reduce(|a, b| arithmetic("*", &a, &b, Some((64, false))));
                        if size.is_some() {
                            ret = Abs {
                                size,
                                ..Abs::unknown()
                            };
                        }
                    }
                    give(ret);
                }
                FnRef::Def(g) => {
                    let s = self.summaries.get(*g);
                    if let Some(r) = &s.ret {
                        // A function that also hands out content returns how
                        // much, wherever it keeps that number.
                        let getter = !s.outs.iter().any(Val::has_sources);
                        if !getter && self.is_count(r, s) {
                            let count = Src::Call(at, 0);
                            self.shared.borrow_mut().counts.insert(count.clone());
                            give(Abs {
                                val: Val::of(count, Bounds::unknown()),
                                ..Abs::default()
                            });
                        } else {
                            give(self.instantiate(at, r, getter, &given, t.confidence));
                        }
                    } else {
                        give(Abs::int(Val::of(Src::Call(at, 0), Bounds::unknown())));
                    }
                    for (v, i) in s.outs.iter().zip(0u32..) {
                        let Some(a) = args.get(i as usize) else { break };
                        if v.has_sources() {
                            let v = self.name_result(at, (i + 1, false), v, &given, t.confidence);
                            self.store_through(at, a, &v, st);
                        }
                    }
                    for (a, i) in args.iter().zip(0u32..) {
                        let vetted = s.vets.get(i as usize) == Some(&true);
                        let sized = s.ret.as_ref().and_then(|r| r.size.as_ref());
                        if !vetted || sized.is_some_and(|z| z.0.contains_key(&Src::Param(i))) {
                            continue;
                        }
                        let side = 16 + i;
                        let others = args.iter().filter(|x| self.is_pointer(f, x));
                        let objects = others.filter_map(|x| match strip_casts(x) {
                            Expr::Addr { e } => Place::of(e),
                            e => Place::of(e),
                        });
                        let names = objects.flat_map(|p| [st.aliases.canonical(&p), p]);
                        let c = Check {
                            text: format!("a test inside `{}`", program.func(*g).name),
                            callee: Some(*g),
                            places: names.collect(),
                            ..Check::default()
                        };
                        self.note_check(at, side, c);
                        let id = CheckId {
                            at,
                            side,
                            wraps: false,
                        };
                        self.learn(at, a, (-INF, INF), Some(id), st, 0);
                    }
                }
            }
        }
        let Some(dst) = dst else { return };
        let mut a = result.unwrap_or_else(Abs::unknown);
        if let Some(r) = &earlier {
            a = st.load(&r.value).abs;
        }
        if let Some(ty) = self.program.type_of(f, dst).and_then(int_type) {
            a.val = a.val.each(|b| {
                if b.lo <= -INF || b.hi >= INF {
                    let (lo, hi) = range_of(ty);
                    b.meet(lo, hi);
                } else {
                    convert(b, ty);
                }
            });
        }
        self.written(at, dst, st);
        if let Some(p) = Place::of(dst) {
            self.store(at, &p, a, st);
            st.aliases.kill(&p);
            if let Some(r) = read.filter(|r| earlier.is_none() || st.reads.contains(r)) {
                self.holds_read(at, dst, &r, st);
            }
            if let Some(s) = measured {
                st.measures.set(p, s);
            }
        }
    }

    /// Whether a pointer leads to a structure that holds pointers.
    fn is_built(&self, f: FnIdx, e: &Expr) -> bool {
        let to = match strip_casts(e) {
            Expr::Addr { e } => self.program.type_of(f, e),
            e => self.program.type_of(f, e).and_then(|t| t.elem.as_deref()),
        };
        let record = to.filter(|t| t.kind == TyKind::Record);
        record.is_some_and(|t| t.record.as_ref().is_some_and(|r| self.built.contains(r)))
    }

    /// The object a pointer argument points to.
    fn object(&self, f: FnIdx, e: &Expr, st: &State) -> Option<Place> {
        let p = match strip_casts(e) {
            Expr::Addr { e } => Place::of(e)?,
            e if self.is_pointer(f, e) => Place::of(e)?.then(Proj::Deref),
            _ => return None,
        };
        Some(st.facts.owned(&p)).filter(Place::is_precise)
    }

    /// Looks up what a call needs to know about the objects it is given, and
    /// tells the called functions what is in those they cannot find out about.
    fn before(
        &self,
        at: Point,
        targets: &[&Target],
        objects: &[Option<Place>],
        st: &State,
    ) -> Before {
        let mut out = Before::default();
        for (t, g) in targets.iter().filter_map(|t| Some((t, t.func.def()?))) {
            let s = self.summaries.get(g);
            for key in s.needs.iter().chain(s.fields.keys()) {
                if out.fields.contains_key(key) {
                    continue;
                }
                let (i, slot) = key;
                let a = match objects.get(*i as usize).and_then(Option::as_ref) {
                    Some(o) => {
                        let p = inside(o, slot.path());
                        let l = self.look(&p, st);
                        let mut a = l.abs;
                        a.val.join(&l.outer);
                        out.names.insert(key.clone(), st.aliases.names(&p));
                        a
                    }
                    None => Abs {
                        val: Val::of(Src::Field(slot.clone()), Bounds::unknown()),
                        mem: Val::of(Src::FieldMem(slot.clone()), Bounds::unknown()),
                        ..Abs::default()
                    },
                };
                out.fields.insert(key.clone(), a);
            }
            let params = self.program.func(g).params.len();
            for (o, i) in objects.iter().zip(0u32..).take(params) {
                let Some(o) = o.as_ref().filter(|o| st.facts.followed(o)) else {
                    continue;
                };
                for (p, slot, a) in st.fields(o) {
                    let near = Near {
                        places: BTreeSet::from([p]),
                        stored: true,
                        ..Near::default()
                    };
                    let to = (Some(g), Src::ParamField(i, slot.clone()));
                    self.link_all(at, to, &a.val, &near, t.confidence);
                    let to = (Some(g), Src::ParamFieldMem(i, slot));
                    self.link_all(at, to, &a.mem, &near, t.confidence);
                }
            }
        }
        // Project functions say which fields they write.
        if !targets.is_empty() && targets.iter().all(|t| t.func.def().is_some()) {
            for o in objects.iter().flatten() {
                if st.facts.followed(o) {
                    out.kept
                        .extend(st.fields(o).map(|(p, _, a)| (p, a.clone())));
                }
            }
        }
        out
    }

    /// Carries out what the called functions do to the fields of the objects
    /// they are given.
    fn write_fields(
        &self,
        at: Point,
        targets: &[&Target],
        objects: &[Option<Place>],
        before: &Before,
        given: &Given,
        st: &mut State,
    ) {
        for (p, a) in &before.kept {
            st.vals.set(p.clone(), a.clone());
        }
        let called: Vec<(&&Target, &Summary)> = targets
            .iter()
            .filter_map(|t| Some((t, self.summaries.get(t.func.def()?))))
            .collect();
        let written: BTreeSet<&(u32, Slot)> =
            called.iter().flat_map(|(_, s)| s.fields.keys()).collect();
        for key in written {
            let (i, slot) = key;
            let object = objects.get(*i as usize).and_then(Option::as_ref);
            let place = object.map(|o| inside(o, slot.path()));
            let followed = object.is_some_and(|o| st.facts.followed(o));
            let old = &before.fields[key];
            let own = Src::ParamField(*i, slot.clone());
            let mut new: Option<Abs> = None;
            let mut same = true;
            for (t, s) in &called {
                let a = match s.fields.get(key) {
                    Some(a) => {
                        let kept = a.val.0.len() == 1
                            && a.val.0.get(&own).is_some_and(|b| b.raw && b.unchecked());
                        same &= kept;
                        let mut a = a.clone();
                        if !followed {
                            // The rest is known without this call.
                            a.val.0.retain(|s, _| self.is_passed(s) && *s != own);
                            let own = Src::ParamFieldMem(*i, slot.clone());
                            a.mem.0.retain(|s, _| self.is_passed(s) && *s != own);
                        }
                        let number = |mem| {
                            let shared = &mut self.shared.borrow_mut().slots;
                            let next = FIELDS + shared.len() as u32;
                            *shared.entry((*i, slot.clone(), mem)).or_insert(next)
                        };
                        let c = t.confidence;
                        let mut b = Abs {
                            val: self.name_result(at, (number(false), true), &a.val, given, c),
                            mem: self.name_result(at, (number(true), true), &a.mem, given, c),
                            ..Abs::default()
                        };
                        let from = a.val.0.iter().next().filter(|_| a.val.0.len() == 1);
                        b.size = match (from, &a.size) {
                            (Some((Src::Param(k), x)), _) if x.raw => {
                                given.args.get(*k as usize).and_then(|a| a.size.clone())
                            }
                            (_, Some(z)) => {
                                Some(self.name_result(at, (number(false), true), z, given, c))
                            }
                            _ if kept => old.size.clone(),
                            _ => None,
                        };
                        b
                    }
                    None => old.clone(),
                };
                match &mut new {
                    Some(n) => {
                        n.join(&a);
                    }
                    None => new = Some(a),
                }
            }
            let Some(mut a) = new else { continue };
            if !followed {
                let name = match &place {
                    Some(p) => (st.shared(p), st.owner(p)),
                    None => (
                        Some(Src::Field(slot.clone())),
                        Some(Src::FieldMem(slot.clone())),
                    ),
                };
                let near = Near {
                    places: place.into_iter().collect(),
                    stored: true,
                    ..Near::default()
                };
                if let (Some(s), true) = (name.0, a.val.has_sources()) {
                    self.publish(at, &s, &a.val, &near);
                }
                if let (Some(s), true) = (name.1, a.mem.has_sources()) {
                    self.publish(at, &s, &a.mem, &near);
                }
                continue;
            }
            let p = place.expect("a followed object has a place");
            if !same {
                self.store(at, &p, a, st);
                continue;
            }
            // The same pointer or number as before, but the memory there may
            // have changed.
            a.val = old.val.clone();
            a.size = old.size.clone();
            a.origin = old.origin.clone();
            if let Some(s) = st.owner(&p) {
                self.publish(at, &s, &a.mem, &Near::default());
            }
            for n in before.names.get(key).into_iter().flatten() {
                if n.is_precise() && (*n == p || !n.is_indirect()) {
                    st.set(n.clone(), a.clone());
                }
            }
        }
    }

    /// The same for a copy through pointers: `memcpy(&a, b, sizeof a)`.
    fn copy_object(&self, at: Point, to: &Expr, from: &Expr, st: &mut State) {
        let f = at.func;
        let record = |e: &Expr| {
            let t = match strip_casts(e) {
                Expr::Addr { e } => self.program.type_of(f, e)?,
                e => self.program.type_of(f, e)?.elem.as_deref()?,
            };
            t.record.clone().filter(|_| t.kind == TyKind::Record)
        };
        let Some(r) = record(to).filter(|r| record(from).as_ref() == Some(r)) else {
            return;
        };
        if let (Some(to), Some(from)) = (self.object(f, to, st), self.object(f, from, st)) {
            if st.facts.followed(&to) || st.facts.followed(&from) {
                self.copy_fields(at, &to, &from, &r, st, 0);
            }
        }
    }

    /// `to = from` for whole structures.
    fn copy_fields(
        &self,
        at: Point,
        to: &Place,
        from: &Place,
        record: &str,
        st: &mut State,
        depth: u32,
    ) {
        let Some(r) = self.program.record(record) else {
            return;
        };
        if r.fields.len() > 24 || depth > 2 {
            return;
        }
        for x in &r.fields {
            let field = Proj::Field {
                record: record.into(),
                name: x.name.as_str().into(),
            };
            let (to, from) = (to.clone().then(field), from.clone().then(field));
            if let (TyKind::Record, Some(inner)) = (x.ty.kind, &x.ty.record) {
                self.copy_fields(at, &to, &from, inner, st, depth + 1);
                continue;
            }
            let l = self.look(&from, st);
            let mut a = l.abs;
            if a.val.0.is_empty() {
                a.val = self.read(at, &l.outer);
            }
            self.store(at, &to, a, st);
        }
    }

    /// Whether a number and the content of a buffer were handed out by one
    /// call: the one describes the other.
    fn same_result(&self, number: &Val, buffer: &Near) -> bool {
        let calls = |s: &Src| match s {
            Src::Call(at, n) if *n > 0 => Some(*at),
            _ => None,
        };
        let from: BTreeSet<Point> = buffer.content.iter().filter_map(calls).collect();
        let shared = self.shared.borrow();
        let same = |s: &Src| {
            calls(s).is_some_and(|at| from.contains(&at)) && !shared.decoded.contains_key(s)
        };
        let mut all = number
            .sources()
            .map(|(s, b)| match (s, shared.names.get(s)) {
                (Src::Read(_) | Src::Part(..), Some(v)) => v.sources().all(|(s, _)| same(s)),
                // The length of a string is no answer of the call.
                _ => !b.measured && same(s),
            });
        !from.is_empty() && all.next() == Some(true) && all.all(|same| same)
    }

    /// Whether a function that hands out content returns how much of it. It
    /// does if it returns what another such call did, or the length of the
    /// string it wrote, and never a number found in the content.
    fn is_count(&self, ret: &Abs, s: &Summary) -> bool {
        let shared = self.shared.borrow();
        let written = |i: &u32| s.outs.get(*i as usize).is_some_and(Val::has_sources);
        let mut count = false;
        for (s, b) in ret.val.sources() {
            if shared.decoded.contains_key(s) {
                return false;
            }
            count |= shared.counts.contains(s)
                || matches!(s, Src::ParamMem(i) if b.measured && written(i));
        }
        count
    }

    /// The integer variable `&x` points to.
    fn integer_target(&self, f: FnIdx, e: &Expr) -> Option<(Place, IntTy)> {
        let Expr::Addr { e } = strip_casts(e) else {
            return None;
        };
        Some((Place::of(e)?, int_type(self.program.type_of(f, e)?)?))
    }

    /// Gives data produced inside a callee the name of this call, and keeps
    /// what it got from the arguments.
    fn name_result(
        &self,
        at: Point,
        (slot, getter): (u32, bool),
        v: &Val,
        given: &Given,
        confidence: f64,
    ) -> Val {
        let mut out = Val::default();
        let mut inner = Val::default();
        for (s, b) in &v.0 {
            let passed = match s {
                s if s.is_own() => given.get(s),
                Src::Plain => {
                    out.add(Src::Plain, b);
                    continue;
                }
                // What a getter returns keeps its name.
                Src::Field(..) | Src::Global(_) | Src::Span if getter => {
                    out.add(s.clone(), b);
                    continue;
                }
                _ => {
                    let one = Val::of(s.clone(), b.clone());
                    for (s, b) in self.unfold(&one).0 {
                        if s.is_own() {
                            inner.join_over(given.get(&s), &b);
                        } else {
                            inner.add(s, &b);
                        }
                    }
                    continue;
                }
            };
            out.join_over(passed, b);
        }
        let decoded = self.decoding(v);
        if decoded.is_some() && inner.0.is_empty() {
            inner = Val::plain(-INF, INF);
        }
        if !inner.0.is_empty() {
            let name = Src::Call(at, slot);
            self.name(at, &name, &inner, confidence);
            match decoded {
                Some((by, sure)) => self.mark_decoded(name.clone(), by, sure * confidence),
                None => {
                    // One of several functions that may run here.
                    let shared = &mut self.shared.borrow_mut();
                    shared.decoded.remove(&name);
                    shared.mixed.insert(name.clone());
                }
            }
            let mut b = inner.0.values().next().expect("not empty").clone();
            inner.0.values().for_each(|x| {
                b.join(x);
            });
            // Its raw interval is the inner source's, which the link knows.
            out.add(name, &b);
        }
        out
    }

    fn instantiate(&self, at: Point, r: &Abs, getter: bool, given: &Given, confidence: f64) -> Abs {
        let content = |v: &Val| {
            let mut out = Val::default();
            for (s, b) in self.unfold(v).0 {
                if s.is_own() {
                    given.get(&s).map(|v| out.join(v));
                } else {
                    out.add(s, &b);
                }
            }
            out
        };
        let val = if r.val.0.iter().all(|(s, b)| *s == Src::Plain && b.hi >= INF) {
            Val::of(Src::Call(at, 0), Bounds::unknown())
        } else {
            self.name_result(at, (0, getter), &r.val, given, confidence)
        };
        let origin = r.mem.0.keys().find_map(|s| match s {
            Src::ParamMem(i) => given.args.get(*i as usize)?.origin.clone(),
            _ => None,
        });
        Abs {
            val,
            mem: content(&r.mem),
            size: r
                .size
                .as_ref()
                .map(|z| self.name_result(at, (0, true), z, given, confidence)),
            origin,
            part: None,
        }
    }

    /// Analyses a function for its callers. `visit` sees every statement with
    /// the state before it.
    pub fn summarize(&self, f: FnIdx, mut visit: impl FnMut(Point, Step, &State)) -> Summary {
        let func = self.program.func(f);
        let flow = Flow::run(self.program, f, self);
        let mut ret: Option<Abs> = None;
        let mut fields: Option<BTreeMap<(u32, Slot), Abs>> = None;
        flow.replay(self.program, f, self, |at, step, st| {
            let returned = match &step {
                Step::Term(Term {
                    kind: TermKind::Return { value },
                    ..
                }) => Some(value),
                _ => None,
            };
            visit(at, step, st);
            let Some(value) = returned else { return };
            self.join_fields(st, &mut fields);
            let Some(e) = value else { return };
            let mut a = self.eval_as(at, e, Some(&func.ret), st);
            a.origin = None;
            a.part = None;
            // A returned NULL says nothing about the buffer.
            if func.ret.kind == TyKind::Ptr && const_int(e) == Some(0) {
                return;
            }
            match &mut ret {
                Some(r) => {
                    r.join(&a);
                }
                None => ret = Some(a),
            }
        });
        let fields = fields.unwrap_or_default();
        let params = 0..func.params.len() as u32;
        let outs: Vec<Val> = {
            let shared = self.shared.borrow();
            let out = |i| shared.outs.get(&(f, i)).cloned().unwrap_or_default();
            params.clone().map(out).collect()
        };
        let mut needs = BTreeSet::new();
        for a in ret.iter().chain(fields.values()) {
            for v in [&a.val, &a.mem].into_iter().chain(&a.size) {
                self.needs(v, &mut needs);
            }
        }
        outs.iter().for_each(|v| self.needs(v, &mut needs));
        let shared = self.shared.borrow();
        Summary {
            ret,
            outs,
            fields,
            needs,
            writes: params
                .clone()
                .map(|i| shared.writes.contains(&(f, i)) || shared.outs.contains_key(&(f, i)))
                .collect(),
            vets: params.map(|i| shared.vets.contains(&(f, i))).collect(),
            reads: Reads::of(self.program, f, self.summaries),
        }
    }

    fn needs(&self, v: &Val, out: &mut BTreeSet<(u32, Slot)>) {
        for s in self.unfold(v).0.into_keys() {
            if let Src::ParamField(i, s) | Src::ParamFieldMem(i, s) = s {
                out.insert((i, s));
            }
        }
    }

    /// Adds what the fields of the parameters' objects hold at one return.
    fn join_fields(&self, st: &State, all: &mut Option<BTreeMap<(u32, Slot), Abs>>) {
        let mut now: BTreeMap<(u32, Slot), Abs> = BTreeMap::new();
        for (name, i) in st.params.iter().zip(0u32..) {
            if !st.facts.params[i as usize].closed {
                continue;
            }
            let object = Place::var(Root::Param(*name)).then(Proj::Deref);
            if !st.facts.followed(&object) {
                continue;
            }
            for (_, slot, a) in st.fields(&object) {
                let mut a = Abs::clone(a);
                a.origin = None;
                a.part = None;
                now.insert((i, slot), a);
            }
        }
        let Some(all) = all else {
            *all = Some(now);
            return;
        };
        let untouched = |(i, s): &(u32, Slot)| Abs {
            val: Val::of(Src::ParamField(*i, s.clone()), Bounds::unknown()),
            mem: Val::of(Src::ParamFieldMem(*i, s.clone()), Bounds::unknown()),
            ..Abs::default()
        };
        for (k, a) in all.iter_mut() {
            a.join(&now.remove(k).unwrap_or_else(|| untouched(k)));
        }
        for (k, mut a) in now {
            a.join(&untouched(&k));
            all.insert(k, a);
        }
    }
}

/// `n = n * k`: the new value of a variable in terms of what it was computed
/// from before. `None` if that is not known.
fn without(src: &Expr, var: &Expr, def: Option<&Expr>) -> Option<Expr> {
    let mut uses = 0;
    walk(src, &mut |x| uses += u32::from(x == var));
    if uses == 0 {
        return Some(src.clone());
    }
    let def = def?;
    let Expr::Bin { op, l, r } = src else {
        return None;
    };
    (uses == 1 && **l == *var).then(|| Expr::Bin {
        op: op.clone(),
        l: def.clone().into(),
        r: r.clone(),
    })
}

/// `k`, if `l - r` is what remains of `l` after whole blocks of `k` were taken
/// away: `r` is `l / k * k`.
fn remainder(op: &str, l: &Expr, r: &Expr, st: &State) -> Option<i64> {
    if op != "-" {
        return None;
    }
    let def = |e: &Expr| -> Expr {
        let p = Place::of(e);
        let def = p.and_then(|p| st.defs.get(&p).cloned());
        def.map_or(strip_casts(e).clone(), |d| strip_casts(&d).clone())
    };
    let Expr::Bin {
        op,
        l: blocks,
        r: k,
    } = def(r)
    else {
        return None;
    };
    let Expr::Bin {
        op: inner,
        l: whole,
        r: by,
    } = def(&blocks)
    else {
        return None;
    };
    let (k, by) = (const_int(&k)?, const_int(&by)?);
    let same = strip_casts(&whole) == strip_casts(l) && k == by && k > 0;
    match (op.as_str(), inner.as_str()) {
        ("*", "/") if same => Some(k),
        ("<<", ">>") if same && k < 63 => Some(1 << k),
        _ => None,
    }
}

/// The memory a pointer points to, by its names. Whatever else is known about
/// the content was only copied there.
fn pointed(mem: &Val) -> Vec<Src> {
    let same = mem.sources().filter(|(_, b)| b.raw);
    same.map(|(s, _)| s.clone()).collect()
}

/// Content that is now somewhere else, too: writing there does not change
/// where it came from.
fn copied(content: &Val) -> Val {
    content.clone().each(|b| b.raw = false)
}

/// What is known about the arguments' objects before a call.
#[derive(Default)]
struct Before {
    fields: BTreeMap<(u32, Slot), Abs>,
    /// Where else the same value was held.
    names: BTreeMap<(u32, Slot), Vec<Place>>,
    /// Facts that last unless the called functions say otherwise.
    kept: Vec<(Place, Arc<Abs>)>,
}

/// A field of the object `p`.
fn inside(p: &Place, path: &[Proj]) -> Place {
    let mut p = p.clone();
    p.path.extend_from_slice(path);
    p
}

/// C-like text of an expression, with what a temporary stands for.
pub fn label(program: &Program, at: Point, e: &Expr) -> String {
    let e = strip_casts(e);
    if let Expr::Var {
        scope: Scope::Temp, ..
    } = e
    {
        for s in program.block(at).stmts[..at.stmt as usize].iter().rev() {
            match &s.kind {
                StmtKind::Assign { dst, src } if dst == e => return show(strip_casts(src)),
                StmtKind::Call {
                    dst: Some(dst),
                    callee,
                    ..
                } if dst == e => {
                    return match callee {
                        Callee::Direct { func } => format!("{}(...)", short(func)),
                        Callee::Indirect { expr } => format!("{}(...)", show(expr)),
                    }
                }
                _ => {}
            }
        }
        return "a value computed here".into();
    }
    show(e)
}

/// Buffers that a size or index goes with.
#[derive(Debug, Clone, Default)]
pub struct Near {
    pub places: BTreeSet<Place>,
    pub size: Option<Val>,
    /// One of them is a parameter, whose size another parameter may give.
    pub from_param: bool,
    /// Where their content comes from.
    pub content: BTreeSet<Src>,
    /// The number is stored in a field here, not used as a size.
    pub stored: bool,
}

impl Near {
    /// True if a place lies in the same structure as one of the buffers.
    pub fn companions(&self, others: &BTreeSet<Place>) -> bool {
        others.iter().any(|a| {
            self.places.iter().any(|b| {
                a != b
                    && a.root == b.root
                    && !a.path.is_empty()
                    && !b.path.is_empty()
                    && a.field().is_some()
                    && b.field().is_some()
            })
        })
    }
}

/// Where `x` lies if `x op k` lies in a range and does not wrap.
fn divided(op: &str, k: Num, (lo, hi): (Num, Num)) -> Option<(Num, Num)> {
    let by = match op {
        ">>" if (0..64).contains(&k) => 1 << k,
        "*" | "/" | "%" if k > 0 => k,
        _ => return None,
    };
    // The result has the sign of `x`, so nothing is learnt from less than 1.
    let least = |x: Num| if lo > 0 { x } else { -INF };
    let most = |x: Num| if hi < INF { x } else { INF };
    match op {
        "*" => Some((least((lo + k - 1) / k), most(hi / k))),
        "%" => (lo > 0).then_some((lo, INF)),
        _ if lo <= 0 && hi >= INF => None,
        _ => Some((
            least(lo.min(1 << 64) * by),
            most(hi.min(1 << 64) * by + by - 1),
        )),
    }
}

/// `n << 8`, `a | b`, `a + b` on bytes of one buffer.
fn decode_step(op: &str, a: &Abs, b: &Abs) -> Option<Part> {
    match op {
        "<<" => {
            let p = a.part.clone()?;
            let (lo, hi) = b.val.hull();
            let by = u32::try_from(lo)
                .ok()
                .filter(|by| lo == hi && by % 8 == 0)?;
            let shifts = p.shifts.iter().map(|s| s + by).filter(|s| *s < 64);
            Some(Part {
                shifts: shifts.collect(),
                buffer: p.buffer,
            })
        }
        "|" | "+" | "^" => match (&a.part, &b.part) {
            (Some(x), Some(y)) if x.buffer == y.buffer && x.shifts.is_disjoint(&y.shifts) => {
                Some(Part {
                    buffer: x.buffer.clone(),
                    shifts: x.shifts.union(&y.shifts).copied().collect(),
                })
            }
            // An accumulator that is still empty.
            (Some(x), None) if !b.val.has_sources() => Some(x.clone()),
            (None, Some(y)) if !a.val.has_sources() => Some(y.clone()),
            _ => None,
        },
        "&" => a.part.clone().or(b.part.clone()),
        _ => None,
    }
}

/// Integer arithmetic in type `ty`.
pub fn arithmetic(op: &str, a: &Val, b: &Val, ty: Option<IntTy>) -> Val {
    let (min, max) = ty.map_or((-INF, INF), range_of);
    // The other operand counts as moderate unless it is known: only what an
    // untrusted value does on its own is held against it.
    let moderate = |v: &Val| {
        let (lo, hi) = v.hull();
        if lo == hi {
            return (lo, hi);
        }
        let some = match op {
            "*" => 1 << 10,
            _ => (max / 4).max(1),
        };
        (lo.max(0).min(some), hi.min(some).max(0))
    };
    let mut out = Val::default();
    let mut each = |v: &Val, other: &Val, left: bool| {
        let o = moderate(other);
        let fixed = o.0 == o.1;
        for (s, x) in v.sources() {
            let mut n = Bounds {
                raw: false,
                floor: 0,
                ..x.clone()
            };
            if op == "-" && !left && x.measured {
                // Less the length of a string that is there.
                continue;
            }
            let mut own = (x.lo, x.hi);
            // `x % n` is below `n`, which has nothing to do with `x`.
            let positive = own.0 >= 0 && !x.neg || min == 0;
            if op == "%" && left && !fixed && !other.0.contains_key(s) && positive {
                continue;
            }
            // What a negative number became is reduced like any other.
            let reduced = match op {
                ">>" | "/" => left && fixed && o.0 > 0,
                "%" => left,
                "&" => other.hull().0 >= 0,
                _ => false,
            };
            if reduced && (min == 0 || op == "%") {
                if n.neg && min == 0 {
                    own = (min, max);
                }
                n.neg = false;
            }
            n.limit = match op {
                "+" if x.limit < INF => x.limit + o.1,
                _ => INF,
            };
            (n.lo, n.hi) = if left {
                compute(op, own, o)
            } else {
                compute(op, o, own)
            };
            if op == "-" {
                if !fixed && x.lo >= 0 {
                    // Usually a relation this analysis cannot see holds.
                    n.lo = if left || !x.unchecked() {
                        0
                    } else {
                        n.lo.min(0)
                    };
                }
                if left && !fixed {
                    n.hi = x.hi;
                }
            }
            let over = n.hi > max || n.lo < min && op != "-";
            n.wrapped |= over && matches!(op, "+" | "*") && x.unchecked() && !x.measured;
            if n.lo < 0 && min == 0 {
                n.neg = true;
            }
            if n.lo < min || n.hi > max {
                let keep_sign = n.lo >= 0 && !(own.1 > max / 2 && own.0 < 0);
                (n.lo, n.hi) = (if keep_sign && !n.wrapped { n.lo } else { min }, max);
            }
            out.add(s.clone(), &n);
        }
    };
    if !matches!(op, "<<" | ">>" | "/" | "%") || a.has_sources() {
        each(a, b, true);
    }
    if matches!(op, "+" | "-" | "*" | "|" | "^" | "&") {
        each(b, a, false);
    }
    for v in [a, b] {
        if let Some(x) = v.0.get(&Src::Span) {
            out.add(Src::Span, x);
        }
    }
    if out.0.is_empty() {
        let mut n = compute(op, a.hull(), b.hull());
        if n.0 < min || n.1 > max {
            n = (min, max);
        }
        out = Val::plain(n.0, n.1);
    }
    out
}

impl Analysis for Taint<'_> {
    type State = State;

    fn entry(&self, f: FnIdx) -> State {
        let func = self.program.func(f);
        let start = Point {
            func: f,
            block: func.entry,
            stmt: 0,
        };
        let params: Vec<Name> = func.params.iter().map(|p| p.name.as_str().into()).collect();
        let argv = super::argv::is_main(func).then(|| (params[1], start));
        if argv.is_some() {
            let origin = Origin {
                kind: "command line".into(),
                text: "the command line".into(),
            };
            let shared = &mut self.shared.borrow_mut();
            shared.origins.insert(Src::Call(start, ARGV), origin);
        }
        State {
            vals: PlaceMap::default(),
            aliases: Aliases::default(),
            defs: PlaceMap::default(),
            measures: PlaceMap::default(),
            gaps: vec![],
            params: params.into(),
            built: self.built.clone(),
            reads: vec![],
            exposed: Arc::new(exposed(self.program, f)),
            facts: self.objects.of(f).clone(),
            argv,
        }
    }

    fn stmt(&self, at: Point, stmt: &Stmt, st: &mut State) {
        self.outdate(at, stmt, st);
        match &stmt.kind {
            StmtKind::Assign { dst, src } => {
                let ty = self.program.type_of(at.func, dst);
                let whole = ty.filter(|t| t.kind == TyKind::Record);
                if let Some(record) = whole.and_then(|t| t.record.as_ref()) {
                    if let (Some(to), Some(from)) = (Place::of(dst), Place::of(src)) {
                        let a = self.eval(at, src, st);
                        self.store(at, &to, a, st);
                        let (to, from) = (st.facts.owned(&to), st.facts.owned(&from));
                        if st.facts.followed(&to) || st.facts.followed(&from) {
                            self.copy_fields(at, &to, &from, record, st, 0);
                        }
                        st.aliases.assign(&to, src);
                        return;
                    }
                }
                let a = self.eval_as(at, src, ty, st);
                let Some(p) = Place::of(dst) else {
                    if let Expr::Deref { e } | Expr::Index { base: e, .. } = dst {
                        self.store_through(at, e, &a.val, st);
                    }
                    return;
                };
                let before = st.defs.get(&p).cloned();
                let kept = st.shared(&p).and(st.owner(&p));
                let buffer = self.is_pointer(at.func, src) && self.holds_bytes(at.func, src);
                self.store(at, &p, a, st);
                st.aliases.assign(&p, src);
                if matches!(src, Expr::Cast { ty, .. } if ty.kind == TyKind::Int) {
                    // Not the same number: `defs` relates the two.
                    st.aliases.kill(&p);
                }
                // Two names for one buffer: later writes through either count.
                if let (Some(owner), Some(q), true) = (kept, Place::of(src), buffer) {
                    let mut a = self.eval(at, src, st);
                    let v = Val::of(owner, Bounds::unknown());
                    for s in pointed(&a.mem) {
                        self.taint_content(at, &s, &v);
                    }
                    a.mem.join(&v);
                    if q.is_precise() {
                        st.set(q, a);
                    }
                }
                let arithmetic = matches!(src, Expr::Bin { op, .. } if Rel::parse(op).is_none())
                    || matches!(src, Expr::Cast { .. });
                let private = matches!(p.root, Root::Local(_) | Root::Temp(_)) && p.path.is_empty();
                if arithmetic && private {
                    if let Some(def) = without(src, dst, before.as_deref()) {
                        st.defs.set(p, Arc::new(def));
                    }
                }
            }
            StmtKind::Call { .. } => self.call(at, stmt, st),
            StmtKind::Uninit { var } => {
                let p = Place::var(Root::Local(var.as_str().into()));
                st.kill(&p);
            }
            StmtKind::Opaque { .. } => {}
        }
    }

    fn edge(&self, edge: &Edge, st: &mut State) -> bool {
        let at = edge.from;
        let f = at.func;
        match &edge.kind {
            EdgeKind::Always => {}
            EdgeKind::Case { value, values } => {
                let (Some(lo), Some(hi)) = (values.as_slice().first(), values.as_slice().last())
                else {
                    return true;
                };
                if lo.0 > i64::MIN && hi.1 < i64::MAX {
                    self.note_check(
                        at,
                        0,
                        Check {
                            text: "the cases of a switch".into(),
                            natural: true,
                            ..Check::default()
                        },
                    );
                    let id = CheckId {
                        at,
                        side: 0,
                        wraps: false,
                    };
                    self.learn(at, value, (lo.0.into(), hi.1.into()), Some(id), st, 0);
                }
            }
            EdgeKind::Cond(t) => {
                let constant = |e: &Expr| {
                    let k = const_int(e)?;
                    Some(match t.unsigned {
                        true => Num::from(k as u64),
                        false => Num::from(k),
                    })
                };
                let (l, r) = (t.lhs, t.rhs);
                let (l, rel, r) = match (constant(l), constant(r)) {
                    (Some(_), None) => (r, t.rel.flip(), l),
                    _ => (l, t.rel, r),
                };
                if let Some(k) = constant(r) {
                    if self.is_pointer(f, l) {
                        return true;
                    }
                    let floor = if t.unsigned { 0 } else { -INF };
                    let (range, upper) = match rel {
                        Rel::Lt => ((floor, k - 1), true),
                        Rel::Le => ((floor, k), true),
                        Rel::Gt => ((k + 1, INF), false),
                        Rel::Ge => ((k, INF), false),
                        Rel::Eq => ((k, k), true),
                        Rel::Ne => {
                            if k == 0 && self.eval(at, l, st).val.hull().0 == 0 {
                                ((1, INF), false)
                            } else {
                                return true;
                            }
                        }
                    };
                    let mut check = None;
                    if upper {
                        let mut c = self.describe(at, r, st);
                        c.constant = Some(range.1);
                        self.note_check(at, 0, c);
                        check = Some(CheckId {
                            at,
                            side: 0,
                            wraps: false,
                        });
                    }
                    self.learn(at, l, range, check, st, 0);
                    if let (Rel::Eq, Some(p)) = (rel, Place::of(l)) {
                        st.is_now(&p, k);
                    }
                    return true;
                }
                match rel {
                    Rel::Lt | Rel::Le => self.ordered(at, l, r, rel == Rel::Lt, 0, st),
                    Rel::Gt | Rel::Ge => self.ordered(at, r, l, rel == Rel::Gt, 1, st),
                    Rel::Eq => {
                        for (small, large, side) in [(l, r, 0), (r, l, 1)] {
                            let (lo, hi) = self.eval(at, large, st).val.hull();
                            let c = self.describe(at, large, st);
                            self.note_check(at, side, c);
                            let id = CheckId {
                                at,
                                side,
                                wraps: false,
                            };
                            self.learn(at, small, (lo, hi), Some(id), st, 0);
                        }
                    }
                    Rel::Ne => {}
                }
            }
        }
        true
    }
}
