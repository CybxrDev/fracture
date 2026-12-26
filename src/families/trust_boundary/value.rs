//! What the trust-boundary family knows about a value: where it may come
//! from, the interval it lies in, and which comparisons it has passed.

use super::objects::{Facts, Named, Slot, MAX_DEPTH};
use super::reads::Read;
use crate::ir::{Expr, Name, Ty, TyKind};
use crate::program::*;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::sync::Arc;

pub type Num = i128;
/// Stands for "no limit"; far outside every integer type.
pub const INF: Num = 1 << 70;

/// Differences known at one place. More are not needed.
const MAX_GAPS: usize = 8;
/// Variables looked at to tell which of two paths was taken.
const MAX_FLAGS: usize = 4;

/// Slot of [`Src::Call`] for the strings `main` gets.
pub const ARGV: u32 = u32::MAX;

/// Where a value or the content of memory comes from. Parameters belong to
/// the function being analysed; everything else has a program-wide meaning.
/// Whether a source is untrusted is decided at the end, by [`super::trace`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Src {
    /// Computed from constants or something not followed.
    Plain,
    /// The distance between two pointers: what is left of a buffer.
    Span,
    /// Read from memory by the statement here.
    Read(Point),
    /// A field of an object that was filled as a whole.
    Part(FnIdx, Arc<Place>),
    /// Produced by the call here: 0 is its result, `i + 1` what it wrote
    /// through argument `i`.
    Call(Point, u32),
    Param(u32),
    /// A field of the object the parameter points to.
    ParamField(u32, Slot),
    /// A field of an object that may be reached from anywhere.
    Field(Slot),
    Global(Name),
    /// What the parameter, field or global points to or contains.
    ParamMem(u32),
    ParamFieldMem(u32, Slot),
    FieldMem(Slot),
    GlobalMem(Name),
}

impl Src {
    /// Whether the name only has a meaning inside one function.
    pub fn is_own(&self) -> bool {
        use Src::*;
        matches!(
            self,
            Param(_) | ParamMem(_) | ParamField(..) | ParamFieldMem(..)
        )
    }
}

/// A comparison (or masking) that limited a value from above. Details are in
/// `Shared::checks`, under `(at, side)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct CheckId {
    pub at: Point,
    pub side: u32,
    /// The value was compared after arithmetic that may have wrapped.
    pub wraps: bool,
}

/// What is known about a value if it comes from one particular source.
#[derive(Debug, Clone, PartialEq)]
pub struct Bounds {
    pub lo: Num,
    pub hi: Num,
    /// The last upper limit learnt. Loops widen `hi` to this at once.
    pub limit: Num,
    /// If it is not negative, it is at least this.
    pub floor: Num,
    /// Still the source's own value, not something computed from it.
    pub raw: bool,
    /// Was negative, or below what was subtracted, before it became unsigned.
    pub neg: bool,
    /// The length of a string that is there.
    pub measured: bool,
    /// Computed by unchecked arithmetic that can wrap.
    pub wrapped: bool,
    pub checks: BTreeSet<CheckId>,
    /// If paths with different checks met: one of these was passed on each.
    /// Room is often tested on one path and made by a callee on the other.
    pub either: BTreeSet<CheckId>,
}

/// More alternatives than this say nothing.
const MAX_EITHER: usize = 4;

impl Bounds {
    pub fn new(lo: Num, hi: Num) -> Bounds {
        Bounds {
            lo,
            hi,
            limit: INF,
            floor: 0,
            raw: false,
            neg: false,
            measured: false,
            wrapped: false,
            checks: BTreeSet::new(),
            either: BTreeSet::new(),
        }
    }

    pub fn unknown() -> Bounds {
        Bounds {
            raw: true,
            ..Bounds::new(-INF, INF)
        }
    }

    pub fn join(&mut self, o: &Bounds) -> bool {
        if self == o {
            return false;
        }
        let old = self.clone();
        self.lo = self.lo.min(o.lo);
        self.hi = self.hi.max(o.hi);
        self.limit = self.limit.max(o.limit);
        self.floor = self.floor.min(o.floor);
        self.raw &= o.raw;
        self.neg |= o.neg;
        self.measured &= o.measured;
        self.wrapped |= o.wrapped;
        self.checks.retain(|c| o.checks.contains(c));
        let implied = |either: &BTreeSet<CheckId>, b: &Bounds| {
            !b.checks.is_disjoint(either) || !b.either.is_empty() && b.either.is_subset(either)
        };
        if self.either.is_empty() || !implied(&self.either, o) {
            self.either.clear();
            let (a, b) = (old.passed(), o.passed());
            let few = a.union(b).count() <= MAX_EITHER;
            if self.checks.is_empty() && !a.is_empty() && !b.is_empty() && few {
                self.either = a.union(b).copied().collect();
            }
        }
        *self != old
    }

    /// The checks passed on every path, or else those of which one was.
    pub fn passed(&self) -> &BTreeSet<CheckId> {
        match self.checks.is_empty() {
            true => &self.either,
            false => &self.checks,
        }
    }

    /// Whether nothing at all was compared.
    pub fn unchecked(&self) -> bool {
        self.passed().is_empty()
    }

    /// The first check that `enough` accepts. If only one of several was
    /// passed, it must accept them all.
    pub fn check(&self, enough: impl Fn(&CheckId) -> bool) -> Option<CheckId> {
        let one = self.checks.iter().find(|c| enough(c)).copied();
        one.or_else(|| {
            let first = self.either.first().copied()?;
            self.either.iter().all(enough).then_some(first)
        })
    }

    /// The same bounds for something computed from, or made up of, a value
    /// that has the bounds `inner`.
    pub fn over(&self, inner: &Bounds) -> Bounds {
        let mut out = if self.raw {
            let mut b = inner.clone();
            b.meet(self.lo, self.hi);
            b.neg |= self.neg;
            b.measured |= self.measured;
            b
        } else {
            let mut b = self.clone();
            b.neg |= inner.neg;
            b.wrapped |= inner.wrapped;
            b
        };
        out.checks.extend(self.checks.iter().chain(&inner.checks));
        if out.either.is_empty() {
            out.either.clone_from(&self.either);
        }
        out
    }

    /// Narrows to `[lo, hi]`, which is known to contain the value.
    pub fn meet(&mut self, lo: Num, hi: Num) {
        if lo > self.hi || hi < self.lo {
            (self.lo, self.hi) = (lo, hi);
        } else {
            self.lo = self.lo.max(lo);
            self.hi = self.hi.min(hi);
        }
        self.limit = self.limit.min(hi);
        if lo >= 0 {
            self.neg = false;
        }
        if self.lo >= 0 && self.floor <= self.hi {
            self.lo = self.lo.max(self.floor);
        }
    }
}

/// At most this many sources are kept per value.
const MAX_SOURCES: usize = 8;

/// A value as a set of alternatives, one per source.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct Val(pub BTreeMap<Src, Bounds>);

impl Val {
    pub fn plain(lo: Num, hi: Num) -> Val {
        Val::of(Src::Plain, Bounds::new(lo, hi))
    }

    pub fn of(s: Src, b: Bounds) -> Val {
        Val(BTreeMap::from([(s, b)]))
    }

    pub fn add(&mut self, s: Src, b: &Bounds) -> bool {
        match self.0.get_mut(&s) {
            Some(old) => old.join(b),
            None => {
                let last = self.0.keys().next_back();
                if self.0.len() >= MAX_SOURCES && last.is_some_and(|l| s > *l) {
                    return false;
                }
                self.0.insert(s, b.clone());
                if self.0.len() > MAX_SOURCES {
                    self.0.pop_last();
                }
                true
            }
        }
    }

    pub fn join(&mut self, o: &Val) -> bool {
        o.0.iter()
            .fold(false, |c, (s, b)| self.add(s.clone(), b) | c)
    }

    /// Adds what is known about `v` after something with the bounds `b` was
    /// made of it.
    pub fn join_over(&mut self, v: Option<&Val>, b: &Bounds) {
        for (s, own) in v.iter().flat_map(|v| &v.0) {
            self.add(s.clone(), &b.over(own));
        }
    }

    /// Everything that may turn out to be untrusted.
    pub fn sources(&self) -> impl Iterator<Item = (&Src, &Bounds)> {
        self.0
            .iter()
            .filter(|(s, _)| !matches!(s, Src::Plain | Src::Span))
    }

    pub fn has_sources(&self) -> bool {
        self.sources().next().is_some()
    }

    pub fn hull(&self) -> (Num, Num) {
        let lo = self.0.values().map(|b| b.lo).min().unwrap_or(-INF);
        let hi = self.0.values().map(|b| b.hi).max().unwrap_or(INF);
        (lo, hi)
    }

    pub fn each(mut self, mut f: impl FnMut(&mut Bounds)) -> Val {
        self.0.values_mut().for_each(&mut f);
        self
    }

    fn is_unknown(&self) -> bool {
        self.0
            .iter()
            .all(|(s, b)| *s == Src::Plain && b.lo <= -INF && b.hi >= INF && b.unchecked())
    }
}

/// Bytes of one buffer, shifted into place: an integer being decoded.
#[derive(Debug, Clone, PartialEq)]
pub struct Part {
    pub buffer: Place,
    pub shifts: BTreeSet<u32>,
}

#[derive(Debug, Clone, PartialEq, Default)]
pub struct Abs {
    pub val: Val,
    /// What it points to or, for arrays and structures, contains.
    pub mem: Val,
    /// For pointers: size in bytes of what it points into, if known.
    pub size: Option<Val>,
    /// For pointers: the pointer it was computed from.
    pub origin: Option<Place>,
    pub part: Option<Part>,
}

impl Abs {
    pub fn int(val: Val) -> Abs {
        Abs {
            val,
            ..Abs::default()
        }
    }

    pub fn unknown() -> Abs {
        Abs::int(Val::plain(-INF, INF))
    }

    pub fn is_unknown(&self) -> bool {
        self.val.is_unknown()
            && self.mem.0.is_empty()
            && self.size.is_none()
            && self.origin.is_none()
            && self.part.is_none()
    }

    pub fn join(&mut self, o: &Abs) -> bool {
        let mut changed = self.val.join(&o.val) | self.mem.join(&o.mem);
        match (&mut self.size, &o.size) {
            (Some(a), Some(b)) => changed |= a.join(b),
            (Some(_), None) => {
                self.size = None;
                changed = true;
            }
            _ => {}
        }
        if self.origin.is_some() && self.origin != o.origin {
            self.origin = None;
            changed = true;
        }
        // An accumulator starts as a constant, so one side is enough.
        match (&mut self.part, &o.part) {
            (Some(a), Some(b)) => {
                if b.buffer < a.buffer {
                    a.buffer = b.buffer.clone();
                    changed = true;
                }
                for s in &b.shifts {
                    changed |= a.shifts.insert(*s);
                }
            }
            (None, Some(b)) => {
                self.part = Some(b.clone());
                changed = true;
            }
            _ => {}
        }
        changed
    }

    fn widen(&mut self, old: &Abs) {
        for (new, old) in [(&mut self.val, &old.val), (&mut self.mem, &old.mem)] {
            for (s, b) in new.0.iter_mut() {
                let Some(o) = old.0.get(s) else { continue };
                if b.lo < o.lo {
                    b.lo = -INF;
                }
                if b.hi > o.hi {
                    b.hi = if b.hi <= b.limit { b.limit } else { INF };
                }
            }
        }
        if self.size != old.size && old.size.is_some() {
            self.size = None;
        }
    }
}

/// `a - b` is at most `most`. A loop that handles whole blocks of `most`
/// leaves such a rest.
#[derive(Clone, PartialEq)]
pub struct Gap {
    a: Expr,
    b: Expr,
    most: Num,
    /// If not empty, this is only known if one of these variables has this
    /// value. `if (short) { err = 1; break; }` leaves a loop as well.
    when: Vec<(Place, Num)>,
}

#[derive(Clone)]
pub struct State {
    /// Absent means [`State::identity`].
    pub vals: PlaceMap<Arc<Abs>>,
    pub aliases: Aliases,
    /// Arithmetic a variable was computed from, while its operands last.
    pub defs: PlaceMap<Arc<Expr>>,
    /// Variables holding the length of the string in a place.
    pub measures: PlaceMap<Place>,
    pub gaps: Vec<Gap>,
    pub params: Arc<[Name]>,
    /// Structures that hold pointers. They are not an image of bytes from
    /// outside: the program filled in each field itself.
    pub built: Arc<HashSet<String>>,
    /// Earlier calls whose result is still what calling again would give.
    pub reads: Vec<Arc<Read>>,
    /// Variables that can be written without being named.
    pub exposed: Arc<HashSet<Root>>,
    /// Which objects the places belong to.
    pub facts: Arc<Facts>,
    /// In `main`: its second parameter and where it is.
    pub argv: Option<(Name, Point)>,
}

/// Pointers followed by a path, roughly: `[i]` counts only at the start,
/// because later on it is usually an array inside a structure.
fn hops(path: &[Proj]) -> usize {
    let derefs = path.iter().filter(|p| **p == Proj::Deref).count();
    derefs + usize::from(matches!(path.first(), Some(Proj::Index(_))))
}

/// What reading a place yields. Values that come out of memory shared under
/// one name (`outer`) still need a source of their own.
pub struct Loaded {
    pub abs: Abs,
    pub outer: Val,
    /// The memory holds a structure with pointers.
    pub built: bool,
}

impl State {
    fn param(&self, name: &Name) -> Option<u32> {
        self.params.iter().position(|p| p == name).map(|i| i as u32)
    }

    /// The name under which other functions know the content of the storage
    /// around `p`: the closest field, else the variable itself.
    pub fn owner(&self, p: &Place) -> Option<Src> {
        let field = |x: &Proj| matches!(x, Proj::Field { .. });
        if let Some(i) = p.path.iter().rposition(field) {
            return self.content(p, i);
        }
        match &p.root {
            Root::Param(n) => self.param(n).map(Src::ParamMem),
            Root::Global(g) => Some(Src::GlobalMem(*g)),
            _ => None,
        }
    }

    /// The same for the content of the field that is step `i` of the path.
    fn content(&self, p: &Place, i: usize) -> Option<Src> {
        match self.facts.name(&p.root, &p.path[..=i])? {
            Named::Private => None,
            Named::Param(i, s) => Some(Src::ParamFieldMem(i, s)),
            Named::Shared(s) => Some(Src::FieldMem(s)),
        }
    }

    /// The name under which other functions know the variable `p` itself.
    pub fn shared(&self, p: &Place) -> Option<Src> {
        match (p.path.last(), &p.root) {
            (Some(Proj::Field { .. }), _) => match self.facts.name(&p.root, &p.path)? {
                Named::Private => None,
                Named::Param(i, s) => Some(Src::ParamField(i, s)),
                Named::Shared(s) => Some(Src::Field(s)),
            },
            (None, Root::Global(g)) => Some(Src::Global(*g)),
            _ => None,
        }
    }

    /// Whether a path leads into a structure that holds pointers.
    fn is_built(&self, path: &[Proj]) -> bool {
        path.iter()
            .any(|x| matches!(x, Proj::Field { record, .. } if self.built.contains(&**record)))
    }

    /// What a place holds if nothing happened to it in this function.
    pub fn identity(&self, p: &Place) -> Loaded {
        let src = |s: Src| Val::of(s, Bounds::unknown());
        let mut out = Loaded {
            abs: Abs::default(),
            outer: Val::default(),
            built: false,
        };
        if let (Root::Param(n), Some((argv, at))) = (&p.root, &self.argv) {
            if n == argv {
                match p.path.len() {
                    0 => {}
                    1 => out.abs.mem = src(Src::Call(*at, ARGV)),
                    _ => out.outer = src(Src::Call(*at, ARGV)),
                }
                return out;
            }
        }
        // Memory written as a whole taints everything inside it.
        for (i, step) in p.path.iter().enumerate() {
            let rest = &p.path[i + 1..];
            let inside = !rest.is_empty() && hops(rest) <= 1 && !self.is_built(rest);
            if let (Proj::Field { .. }, true) = (step, inside) {
                if let Some(s) = self.content(p, i) {
                    out.outer.add(s, &Bounds::unknown());
                }
            }
        }
        if !p.path.is_empty() && hops(&p.path) <= 1 && !self.is_built(&p.path) {
            match &p.root {
                Root::Param(n) => {
                    if let Some(i) = self.param(n) {
                        out.outer.add(Src::ParamMem(i), &Bounds::unknown());
                    }
                }
                Root::Global(g) => {
                    let s = Src::GlobalMem(*g);
                    out.outer.add(s, &Bounds::unknown());
                }
                _ => {}
            }
        }
        if let Some(s) = self.shared(p) {
            out.abs = Abs {
                val: src(s),
                mem: self.owner(p).map(src).unwrap_or_default(),
                ..Abs::default()
            };
        } else if let (Root::Param(n), true) = (&p.root, p.path.is_empty()) {
            if let Some(i) = self.param(n) {
                out.abs = Abs {
                    val: src(Src::Param(i)),
                    mem: src(Src::ParamMem(i)),
                    ..Abs::default()
                };
            }
        }
        if out.abs.val.0.is_empty() && out.outer.0.is_empty() {
            out.abs.val = Val::plain(-INF, INF);
        }
        out
    }

    pub fn load(&self, p: &Place) -> Loaded {
        let whole = |a: &Abs| Loaded {
            abs: a.clone(),
            outer: Val::default(),
            built: false,
        };
        if let Some(a) = self.vals.get(p) {
            return whole(a);
        }
        let names = self.aliases.names(p);
        if let Some(a) = names.iter().find_map(|n| self.vals.get(n)) {
            return whole(a);
        }
        let mut out = self.identity(p);
        for q in &names {
            for n in (0..q.path.len()).rev() {
                if let Some(a) = self.vals.get_at(q.root, &q.path[..n]) {
                    if !a.mem.0.is_empty() && hops(&q.path[n..]) <= 1 {
                        out.outer = a.mem.clone();
                        out.built = self.is_built(&q.path[n..]);
                        if out.abs.val.is_unknown() {
                            out.abs.val = Val::default();
                        }
                        return out;
                    }
                    break;
                }
            }
        }
        out
    }

    /// What is known about the fields of an object, down to other objects.
    pub fn fields<'a>(
        &'a self,
        object: &'a Place,
    ) -> impl Iterator<Item = (Place, Slot, &'a Arc<Abs>)> + 'a {
        self.vals.iter().filter_map(move |(p, a)| {
            let path = p
                .strip_prefix(object)
                .filter(|x| (1..=MAX_DEPTH).contains(&x.len()))?;
            let all = path.iter().all(|x| matches!(x, Proj::Field { .. }));
            all.then(|| (p.clone(), Slot::new(path), a))
        })
    }

    /// Forgets facts that depend on the storage `p`.
    pub fn kill(&mut self, p: &Place) {
        let locations = self.aliases.locations(p);
        for l in &locations {
            self.vals.kill(l);
            self.measures.kill(l);
            self.defs.kill(l);
        }
        let hit = |q: &Place| locations.iter().any(|l| q.is_within(l));
        self.measures.retain(|_, q| !hit(q));
        let reads = |e: &Expr| {
            let mut reads = false;
            expr::walk(e, &mut |x| {
                if let Expr::Var { .. } | Expr::Field { .. } | Expr::Deref { .. } = x {
                    reads |= Place::of(x).is_some_and(|q| hit(&q));
                }
            });
            reads
        };
        self.defs.retain(|_, e| !reads(e));
        self.keep_gaps(|g| !reads(&g.a) && !reads(&g.b), hit);
    }

    /// The most that `a - b` can be, if a comparison told.
    pub fn gap(&self, a: &Expr, b: &Expr) -> Option<Num> {
        let known = self.gaps.iter().find(|g| g.a == *a && g.b == *b);
        known.filter(|g| g.when.is_empty()).map(|g| g.most)
    }

    /// Learns that `a - b` is at most `k`.
    pub fn learn_gap(&mut self, a: &Expr, b: &Expr, k: Num) {
        if let Some(g) = self.gaps.iter_mut().find(|g| g.a == *a && g.b == *b) {
            g.most = if g.when.is_empty() { g.most.min(k) } else { k };
            g.when.clear();
        } else {
            if self.gaps.len() == MAX_GAPS {
                self.gaps.remove(0);
            }
            self.gaps.push(Gap {
                a: a.clone(),
                b: b.clone(),
                most: k,
                when: vec![],
            });
        }
    }

    /// The variable `p` turns out to be `k`.
    pub fn is_now(&mut self, p: &Place, k: Num) {
        for g in &mut self.gaps {
            if g.when.iter().any(|(q, x)| q == p && *x == k) {
                g.when.clear();
            }
        }
    }

    /// Keeps the gaps that pass, and forgets the variables that were `hit`.
    fn keep_gaps(&mut self, pass: impl Fn(&Gap) -> bool, hit: impl Fn(&Place) -> bool) {
        self.gaps.retain_mut(|g| {
            let before = g.when.len();
            g.when.retain(|(p, _)| !hit(p));
            pass(g) && (before == 0 || !g.when.is_empty())
        });
    }

    /// The value of a variable of this function that holds a constant.
    pub fn constant(&self, p: &Place) -> Option<Num> {
        let v = &self.vals.get(p)?.val;
        let b = v.0.get(&Src::Plain).filter(|_| v.0.len() == 1)?;
        (b.lo == b.hi).then_some(b.lo)
    }

    /// What tells this path from another: variables that hold one constant
    /// here and another one there.
    fn flags(&self, other: &Self) -> Vec<(Place, Num)> {
        let own = self.vals.iter().filter(|(p, _)| {
            let local = matches!(p.root, Root::Local(_) | Root::Temp(_));
            local && p.path.is_empty()
        });
        let differ = own.filter_map(|(p, _)| {
            let k = self.constant(p)?;
            (other.constant(p)? != k).then(|| (p.clone(), k))
        });
        differ.take(MAX_FLAGS).collect()
    }

    /// What `g`, known on this path, says if the other one may have been
    /// taken, which knows nothing about it.
    fn weaken(&self, g: &Gap, other: &Self) -> Option<Gap> {
        let when = match g.when.is_empty() {
            true => self.flags(other),
            false => {
                let excluded = |(p, k): &&(Place, Num)| other.constant(p).is_some_and(|x| x != *k);
                g.when.iter().filter(excluded).cloned().collect()
            }
        };
        (!when.is_empty()).then(|| Gap { when, ..g.clone() })
    }

    /// Keeps what both paths know, or what one knows if it can be told later
    /// which one was taken.
    fn join_gaps(&mut self, other: &Self) -> bool {
        if self.gaps.is_empty() && other.gaps.is_empty() {
            return false;
        }
        let same = |g: &Gap, all: &[Gap]| all.iter().find(|o| o.a == g.a && o.b == g.b).cloned();
        let mut new = vec![];
        for g in &self.gaps {
            new.extend(match same(g, &other.gaps) {
                Some(o) if o.when.is_empty() || g.when.is_empty() || o.when == g.when => {
                    let when = if g.when.is_empty() {
                        o.when
                    } else {
                        g.when.clone()
                    };
                    let most = g.most.max(o.most);
                    Some(Gap {
                        when,
                        most,
                        ..g.clone()
                    })
                }
                Some(_) => None,
                None => self.weaken(g, other),
            });
        }
        for o in &other.gaps {
            if same(o, &self.gaps).is_none() && new.len() < MAX_GAPS {
                new.extend(other.weaken(o, self));
            }
        }
        let changed = new != self.gaps;
        self.gaps = new;
        changed
    }

    /// Whether nothing is known about a place unless it is recorded.
    fn starts_unknown(&self, p: &Place) -> bool {
        if !matches!(p.root, Root::Local(_) | Root::Temp(_)) {
            return false;
        }
        let known = |n: usize| self.vals.get_at(p.root, &p.path[..n]).is_some();
        p.path.is_empty()
            || !(0..p.path.len()).any(known)
                && self.facts.name(&p.root, &p.path) == Some(Named::Private)
    }

    pub fn set(&mut self, p: Place, a: Abs) {
        if a.is_unknown() && self.starts_unknown(&p) {
            self.vals.remove(&p);
        } else {
            self.vals.set(p, Arc::new(a));
        }
    }

    fn merge(&mut self, other: &Self, widen: bool) -> bool {
        let mut changed = self.aliases.join(&other.aliases);
        changed |= self.join_reads(other);
        changed |= self.join_gaps(other);
        changed |= self.defs.join_with(&other.defs, |_, _| None);
        changed |= self.measures.join_with(&other.measures, |_, _| None);
        if self.vals.shares(&other.vals) {
            return changed;
        }
        let missing = |p: &Place| {
            let mut l = self.identity(p);
            l.abs.val.join(&l.outer);
            l.abs
        };
        let mut news = vec![];
        let kept = |p: &Place| self.reads.iter().any(|r| r.value == *p);
        for (p, mine) in self.vals.iter() {
            let theirs = other.vals.get(p);
            // Comparing is cheaper than joining, and most are the same.
            if theirs.is_some_and(|t| Arc::ptr_eq(t, mine) || **t == **mine) {
                continue;
            }
            let mut new = Abs::clone(mine);
            let joined = match theirs {
                Some(theirs) => new.join(theirs),
                None => new.join(&missing(p)),
            };
            if joined {
                if widen {
                    new.widen(mine);
                }
                if new != **mine {
                    news.push((p.clone(), new));
                }
            }
        }
        for (p, theirs) in other.vals.iter() {
            let gone = other.reads.iter().any(|r| r.value == *p) && !kept(p);
            if self.vals.get(p).is_none() && !gone {
                let mut new = missing(p);
                new.join(theirs);
                news.push((p.clone(), new));
            }
        }
        changed |= !news.is_empty();
        for (p, a) in news {
            // Kept even if it says nothing, or the join would not settle.
            self.vals.set(p, Arc::new(a));
        }
        changed
    }
}

impl Domain for State {
    fn join(&mut self, other: &Self) -> bool {
        self.merge(other, false)
    }

    fn widen(&mut self, other: &Self) -> bool {
        self.merge(other, true)
    }

    fn forget(&mut self, var: &Place) {
        self.forget_reads(var);
        self.vals.kill(var);
        self.aliases.kill(var);
        self.defs.kill(var);
        self.measures.kill(var);
        let about = |e: &Expr| Place::of(e).is_some_and(|p| p.is_within(var));
        self.keep_gaps(|g| !about(&g.a) && !about(&g.b), |p| p.is_within(var));
    }
}

/// Bits and signedness of an integer type.
pub type IntTy = (u32, bool);

pub fn int_type(t: &Ty) -> Option<IntTy> {
    match t.kind {
        TyKind::Int => Some((t.bits?, t.signed == Some(true))),
        _ => None,
    }
}

/// The integer type an expression has, also for arithmetic.
pub fn number_type(program: &Program, f: FnIdx, e: &Expr) -> Option<IntTy> {
    match e {
        Expr::Int { .. } => Some((32, true)),
        Expr::Sizeof { .. } => Some((64, false)),
        Expr::Un { op, e } if op != "!" => number_type(program, f, e),
        Expr::Bin { op, .. } if Rel::parse(op).is_some() => Some((32, true)),
        Expr::Bin { l, r, .. } => match **l {
            Expr::Int { .. } => number_type(program, f, r),
            _ => number_type(program, f, l),
        },
        _ => int_type(program.type_of(f, e)?),
    }
}

pub fn range_of((bits, signed): IntTy) -> (Num, Num) {
    let bits = bits.clamp(1, 64);
    if signed {
        (-(1 << (bits - 1)), (1 << (bits - 1)) - 1)
    } else {
        (0, (1 << bits) - 1)
    }
}

/// Converts to an integer type, as C does.
pub fn convert(b: &mut Bounds, ty: IntTy) {
    let (min, max) = range_of(ty);
    if b.lo >= min && b.hi <= max {
        return;
    }
    b.floor = 0;
    if b.measured {
        b.meet(min.max(0), max);
        return;
    }
    if ty.0 <= 16 && !ty.1 {
        // So narrow that what a negative number becomes is no surprise.
        (b.lo, b.hi) = (min, max);
        (b.raw, b.neg) = (false, false);
        return;
    }
    if b.lo < 0 && !ty.1 {
        b.neg = true;
        if b.hi <= max && b.hi >= 0 {
            // `hi` still holds for the values that were not negative.
            b.lo = 0;
            return;
        }
    }
    if b.hi > max || ty.1 {
        b.raw = false;
    }
    (b.lo, b.hi) = (min, max);
}

/// Interval arithmetic, before any wrapping.
pub fn compute(op: &str, (al, ah): (Num, Num), (bl, bh): (Num, Num)) -> (Num, Num) {
    let cap = |x: Num| x.clamp(-INF, INF);
    let constant = bl == bh;
    let bits_up_to = |x: Num| ((x.max(0) as u128 + 1).next_power_of_two() - 1) as Num;
    let (lo, hi) = match op {
        "+" => (al + bl, ah + bh),
        "-" => (al - bh, ah - bl),
        "*" => {
            let (al, ah, bl, bh) = (cap(al), cap(ah), cap(bl), cap(bh));
            let all = [(al, bl), (al, bh), (ah, bl), (ah, bh)].map(|(x, y)| x.saturating_mul(y));
            (
                all[0].min(all[1]).min(all[2]).min(all[3]),
                *all.iter().max().unwrap(),
            )
        }
        "/" if constant && bl > 0 => (al / bl, ah / bl),
        "<<" if constant && (0..64).contains(&bl) => (
            cap(al).saturating_mul(1 << bl),
            cap(ah).saturating_mul(1 << bl),
        ),
        ">>" if constant && (0..64).contains(&bl) => (al >> bl, ah >> bl),
        ">>" | "/" if al >= 0 => (0, ah),
        "%" if bl > 0 && al >= 0 => (0, ah.min(bh - 1)),
        "%" if bl > 0 => (-(bh - 1), bh - 1),
        "&" if al >= 0 && bl >= 0 => (0, ah.min(bh)),
        "&" if bl >= 0 => (0, bh),
        "&" if al >= 0 => (0, ah),
        "|" | "^" if al >= 0 && bl >= 0 => (0, bits_up_to(ah.max(bh))),
        _ => (-INF, INF),
    };
    (cap(lo), cap(hi))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn intervals_are_never_too_small() {
        assert_eq!(compute("+", (0, 255), (16, 16)), (16, 271));
        assert_eq!(compute("-", (0, 255), (16, 16)), (-16, 239));
        assert_eq!(compute("*", (-2, 3), (4, 5)), (-10, 15));
        assert_eq!(compute("<<", (0, 255), (8, 8)), (0, 65280));
        assert_eq!(compute("|", (0, 65280), (0, 255)), (0, 65535));
        assert_eq!(compute(">>", (0, 65535), (8, 8)), (0, 255));
        assert_eq!(compute("&", (-INF, INF), (63, 63)), (0, 63));
        assert_eq!(compute("%", (-5, 500), (64, 64)), (-63, 63));
        assert_eq!(compute("*", (0, INF), (8, 8)), (0, INF));
    }

    #[test]
    fn a_negative_number_becomes_huge_when_unsigned() {
        let mut b = Bounds::new(-10, 100);
        convert(&mut b, (64, false));
        assert!(b.neg && b.hi == 100);
        let mut b = Bounds::new(0, 1 << 31);
        convert(&mut b, (32, true));
        assert_eq!((b.lo, b.hi), range_of((32, true)));
        let mut b = Bounds::new(0, 300);
        convert(&mut b, (8, false));
        assert_eq!((b.lo, b.hi), (0, 255));
    }
}
