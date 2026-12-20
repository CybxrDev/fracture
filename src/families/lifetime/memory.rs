//! What is known about memory on one way through a function: which value each
//! place holds, and which of those values point to freed memory.
//!
//! Values are symbolic. `At(p->next)` is whatever `p->next` held when the
//! function started, so two variables holding it are aliases by construction,
//! and a caller can translate it. Results of calls and arithmetic are named
//! after their statement, as the initial content of a made-up temporary.
//!
//! "Freed" is recorded where a value is held, not on the value: after paths
//! merge, a copy kept only on the path that did not free stays alive.

use super::spot::{Kind, Spot};
use super::vals::Vals;
use crate::program::*;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

/// Ways through a function kept apart at one point, and the number of known
/// places above which there are fewer.
pub const MAX_PATHS: usize = 6;
const MANY_PLACES: usize = 160;
/// Different values kept for one place.
const MAX_VALUES: usize = 5;
/// Pointers followed from a variable before values become unknown.
const MAX_DEREFS: usize = 4;
/// Places known per path. Beyond this the remote ones are forgotten.
const MAX_PLACES: usize = 200;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Sym {
    /// A constant; NULL is 0.
    Int(i64),
    /// What this place held at the start.
    At(Spot),
    /// The address of a place. `&*p` is `At(p)`, never this.
    Addr(Spot),
    /// Unknown, but not zero.
    NonZero,
    Other,
}

/// Why a value points to freed memory.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Dead {
    /// The call that freed it, in the function being looked at.
    pub at: Point,
    /// If that calls a project function: what it freed, in its own terms.
    pub via: Option<(FnIdx, Spot)>,
    /// Freed because a reference count ran out.
    pub counted: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Val {
    pub sym: Sym,
    pub dead: Option<Dead>,
}

impl Val {
    pub fn live(sym: Sym) -> Val {
        Val { sym, dead: None }
    }

    pub fn int(v: i64) -> Val {
        Val::live(Sym::Int(v))
    }

    pub fn is_int(&self) -> bool {
        matches!(self.sym, Sym::Int(_))
    }

    /// The pointer to the start of the block this points into.
    pub fn block(&self) -> Option<Spot> {
        match self.sym {
            Sym::At(p) => Some(p),
            Sym::Addr(l) => l.block(),
            _ => None,
        }
    }

    /// The storage this points to.
    pub fn pointee(&self) -> Option<Spot> {
        match self.sym {
            Sym::At(p) => (p.derefs() < MAX_DEREFS).then(|| p.then(Proj::Deref)),
            Sym::Addr(l) => Some(l),
            _ => None,
        }
    }

    /// The storage of element `i` of what this points to.
    pub fn element(&self, i: Option<i64>) -> Option<Spot> {
        let to = self.pointee()?;
        let inside = match self.sym {
            Sym::Addr(l) => matches!(l.last(), Some(Proj::Index(_))),
            _ => false,
        };
        Some(match (inside, i) {
            (true, Some(0)) => to,
            (true, _) => to.parent()?.then(Proj::Index(None)),
            (false, Some(0)) if matches!(self.sym, Sym::At(_)) => to,
            (false, _) => to.then(Proj::Index(i)),
        })
    }
}

/// The address of a place, as a value.
pub fn address(l: Spot) -> Sym {
    match l.parent() {
        Some(p) if l.ends_in_deref() => Sym::At(p),
        _ => Sym::Addr(l),
    }
}

/// The made-up place naming the result of a statement.
pub fn result_of(at: Point, part: u32) -> Spot {
    let name = format!("#{}.{}.{part}", at.block, at.stmt);
    Spot::var(Root::Temp(name.into()))
}

/// Where the result is kept when a function returns.
pub fn returned() -> Spot {
    Spot::var(Root::Temp("#ret".into()))
}

/// Whether a caller can name what this place held at the start.
pub fn from_caller(p: Spot) -> bool {
    matches!(p.kind(), Kind::Param | Kind::Global)
}

/// Whether this storage exists outside the function.
pub fn outlives(p: Spot) -> bool {
    match p.kind() {
        Kind::Param => p.derefs() > 0,
        Kind::Global => true,
        _ => false,
    }
}

/// Whether `p` is storage inside `whole`, which it need not follow a pointer
/// to reach. An unknown index matches any.
fn within(p: Spot, whole: Spot) -> bool {
    if p == whole {
        return true;
    }
    if p.derefs() != whole.derefs() || p.len() < whole.len() {
        return false;
    }
    let part = p.prefixes().nth(p.len() - whole.len()).expect("is longer");
    part == whole || {
        let any = |i| matches!(i, Some(Proj::Index(None)));
        let index = |i| matches!(i, Some(Proj::Index(_)));
        let mut pairs = part.prefixes().zip(whole.prefixes());
        pairs.all(|(a, b)| {
            let (x, y) = (a.last(), b.last());
            match (&x, &y) {
                (None, None) => a == b,
                _ => x == y || index(x.clone()) && index(y.clone()) && (any(x) || any(y)),
            }
        })
    }
}

/// Whether one value was found by following pointers from another, as when a
/// loop advances along a list.
pub fn related(vals: &[&Val]) -> bool {
    let blocks: Vec<Spot> = vals.iter().filter_map(|v| v.block()).collect();
    blocks.len() < vals.len()
        || blocks.iter().any(|a| {
            let deeper = |b: &Spot| a.derefs() > b.derefs() && a.starts_with(*b);
            blocks.iter().any(deeper)
        })
}

#[derive(Debug, Clone, PartialEq)]
pub struct Freed {
    pub dead: Dead,
    /// Only on some of the ways that were merged here.
    pub partial: bool,
}

/// One way through the function, or several that freed the same things.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Path {
    /// Only what differs from the start.
    pub env: BTreeMap<Spot, Vals>,
    /// Limits on the values places held at the start.
    pub ranges: BTreeMap<Spot, Ranges>,
    /// Blocks that were freed, by the pointer to them.
    pub freed: BTreeMap<Spot, Freed>,
    /// Values that came out of decrementing a count, with the object holding
    /// the count (`None`: a variable).
    pub counters: BTreeMap<Spot, Option<Spot>>,
    /// Objects whose count was tested.
    pub counted: BTreeSet<Option<Spot>>,
    /// Values a call would have freed had it ended differently: the call, the
    /// callee, and its name for them.
    pub spared: BTreeMap<Spot, (Point, FnIdx, Spot)>,
    /// Ownership handed over on some of the ways merged here: two places
    /// (smaller first) that may each point into a block, never both at once.
    /// Freeing it through one leaves the pointer in the other alive.
    apart: BTreeSet<(Spot, Spot, Spot)>,
}

/// What `apart` holds for two places and a block.
fn pair(a: Spot, b: Spot, block: Spot) -> (Spot, Spot, Spot) {
    (a.min(b), a.max(b), block)
}

/// A place, and what it holds on two ways if that is not the same.
type Differ = (Spot, Option<Vals>, Option<Vals>);

/// The blocks a place may point into on the first way but not the second.
fn moved((k, mine, theirs): &Differ) -> impl Iterator<Item = (Spot, Spot)> {
    let (k, theirs) = (*k, *theirs);
    let holds = move |b: Spot| match theirs {
        Some(vals) => vals.iter().any(|v| v.block() == Some(b)),
        None => k == b && !unset(k),
    };
    let vals: &'static [Val] = mine.map_or(&[], Vals::all);
    let blocks = vals.iter().filter_map(Val::block);
    blocks.filter(move |b| !holds(*b)).map(move |b| (k, b))
}

/// A variable missing from a path was never assigned on it.
fn unset(k: Spot) -> bool {
    k.is_var() && matches!(k.kind(), Kind::Local | Kind::Temp)
}

fn tidied(mut vals: Vec<Val>) -> Vals {
    tidy(&mut vals);
    vals.into()
}

fn tidy(vals: &mut Vec<Val>) {
    tidy_with(vals, |v| matches!(v.sym, Sym::Int(i) if i != 0));
}

/// Sorts values and limits their number. `nonzero` tells which cannot be zero.
fn tidy_with(vals: &mut Vec<Val>, nonzero: impl Fn(&Val) -> bool) {
    vals.sort_unstable();
    vals.dedup();
    if vals.len() > MAX_VALUES {
        let nonzero = |v: &Val| v.sym == Sym::NonZero || v.dead.is_some() || nonzero(v);
        let rest = match vals.iter().all(nonzero) {
            true => Sym::NonZero,
            false => Sym::Other,
        };
        let mut kept: Vec<Val> = vals.iter().filter(|v| v.dead.is_some()).cloned().collect();
        kept.truncate(MAX_VALUES - 1);
        kept.push(Val::live(rest));
        kept.sort_unstable();
        *vals = kept;
    }
}

impl Path {
    pub fn read(&self, l: Spot) -> Vals {
        if let Some(v) = self.env.get(&l) {
            return *v;
        }
        let unknown = l.is_var() && matches!(l.kind(), Kind::Local | Kind::Temp);
        Val::live(if unknown || !l.is_precise() {
            Sym::Other
        } else {
            Sym::At(l)
        })
        .into()
    }

    /// Replaces the content of storage and forgets its parts.
    pub fn write(&mut self, l: Spot, mut vals: Vec<Val>) {
        self.erase(l);
        if !l.is_precise() {
            return;
        }
        tidy(&mut vals);
        if vals != [Val::live(Sym::At(l))] {
            self.env.insert(l, vals.into());
        }
    }

    pub fn erase(&mut self, l: Spot) {
        if l.may_overlap() {
            self.env.retain(|k, _| !within(*k, l));
            self.apart
                .retain(|(a, b, _)| !within(*a, l) && !within(*b, l));
        } else {
            self.env.remove(&l);
            self.apart.retain(|(a, b, _)| *a != l && *b != l);
        }
    }

    /// Whether `k` may point into `block`.
    fn holds(&self, k: Spot, block: Spot) -> bool {
        match self.env.get(&k) {
            Some(vals) => vals.iter().any(|v| v.block() == Some(block)),
            None => k == block && !unset(k),
        }
    }

    /// `to` was just given what `from` holds.
    pub fn copied(&mut self, from: Spot, to: Spot) {
        let theirs = self.apart.iter().filter_map(|(a, b, block)| {
            let other = match from {
                _ if from == *a => b,
                _ if from == *b => a,
                _ => return None,
            };
            (*other != to).then(|| pair(*other, to, *block))
        });
        let new: Vec<_> = theirs.collect();
        self.apart.extend(new);
    }

    /// Fewer values of `l` are possible than was thought.
    pub fn narrow(&mut self, l: Spot, vals: Vec<Val>) {
        let block = vals.first().and_then(Val::block);
        let sure = block.filter(|b| vals.iter().all(|v| v.block() == Some(*b)));
        if let Some(block) = sure {
            // So it was not handed over.
            for (a, b, x) in &self.apart {
                if *x != block || *a != l && *b != l {
                    continue;
                }
                let other = if *a == l { b } else { a };
                if let Some(theirs) = self.env.get_mut(other) {
                    let left = |v: &Val| v.block() != Some(block);
                    let vals: Vec<Val> = theirs.iter().filter(|v| left(v)).copied().collect();
                    if !vals.is_empty() {
                        *theirs = vals.into();
                    }
                }
            }
        }
        let pairs = self.apart.clone();
        self.write(l, vals);
        self.apart = pairs;
    }

    pub fn range(&self, v: &Val) -> Ranges {
        if v.dead.is_some() {
            return Ranges::single(0).complement();
        }
        match &v.sym {
            Sym::Int(i) => Ranges::single(*i),
            Sym::At(p) => self.ranges.get(p).cloned().unwrap_or_else(Ranges::all),
            Sym::Addr(_) | Sym::NonZero => Ranges::single(0).complement(),
            Sym::Other => Ranges::all(),
        }
    }

    pub fn is_null(&self, v: &Val) -> bool {
        self.is_zero(v) == Some(true)
    }

    /// `None` if it may or may not be.
    fn is_zero(&self, v: &Val) -> Option<bool> {
        match &v.sym {
            _ if v.dead.is_some() => Some(false),
            Sym::Int(i) => Some(*i == 0),
            Sym::At(p) => {
                let r = self.ranges.get(p)?;
                match r.contains(0) {
                    false => Some(false),
                    true => (r.as_slice() == [(0, 0)]).then_some(true),
                }
            }
            Sym::Addr(_) | Sym::NonZero => Some(false),
            Sym::Other => None,
        }
    }

    /// Records that the initial content of `p` is in `r`; false if impossible.
    pub fn limit(&mut self, p: Spot, r: &Ranges) -> bool {
        let old = self.ranges.get(&p).cloned().unwrap_or_else(Ranges::all);
        let new = old.intersect(r);
        if new.is_empty() {
            return false;
        }
        if new == Ranges::single(0) {
            let this = Sym::At(p);
            for vals in self.env.values_mut() {
                vals.map(|v| (v.sym == this && v.dead.is_none()).then_some(Val::int(0)));
            }
            if p.made_by().is_none() || !p.is_var() {
                let slot = self.env.entry(p);
                slot.or_insert_with(|| Val::int(0).into());
            }
        }
        if !new.is_all() {
            self.ranges.insert(p, new);
        }
        true
    }

    /// `at` runs again: what it produced before gets no name of its own.
    pub fn renew(&mut self, at: Point) {
        let id = Some((at.block, at.stmt));
        let old = |p: &Spot| p.made_by() == id;
        self.env.retain(|k, _| !old(k));
        let nonzero = |p: &Spot| self.ranges.get(p).is_some_and(|r| !r.contains(0));
        for vals in self.env.values_mut() {
            let changed = vals.map(|v| match &v.sym {
                Sym::At(p) | Sym::Addr(p) if old(p) => Some(Val {
                    sym: match nonzero(p) {
                        true => Sym::NonZero,
                        false => Sym::Other,
                    },
                    ..*v
                }),
                _ => None,
            });
            if changed {
                *vals = tidied(vals.to_vec());
            }
        }
        self.ranges.retain(|k, _| !old(k));
        self.freed.retain(|k, _| !old(k));
        self.counters
            .retain(|k, o| !old(k) && !o.as_ref().is_some_and(old));
        self.counted.retain(|o| !o.as_ref().is_some_and(old));
        self.spared.retain(|k, _| !old(k));
        self.apart
            .retain(|(a, b, block)| ![a, b, block].into_iter().any(old));
    }

    /// Whether freeing this block now is the end of a reference count.
    fn is_counted(&self, block: Spot) -> bool {
        self.counted.iter().any(|o| match o {
            Some(o) => block.starts_with(*o),
            None => block.is_global(),
        })
    }

    /// Marks every copy of a pointer into `block` as pointing to freed
    /// memory. `partial`: it may also still be alive. `through`: where the
    /// pointer that was freed is kept, if known.
    pub fn kill_block(&mut self, block: Spot, mut dead: Dead, partial: bool, through: &[Spot]) {
        dead.counted |= self.is_counted(block);
        if !partial {
            // What was in there no longer matters.
            let gone = |k: Spot| k.derefs() > block.derefs() && k.starts_with(block);
            self.env.retain(|k, _| !gone(*k));
        }
        let kept_somewhere = block.is_precise() && !block.is_var() || from_caller(block);
        if kept_somewhere && !self.inside_freed(block) {
            let start = Val::live(Sym::At(block));
            self.env.entry(block).or_insert(start.into());
        }
        let mut handed_over = false;
        for (k, vals) in self.env.iter_mut() {
            let mut elsewhere = through.iter().map(|l| pair(*l, *k, block));
            if !through.is_empty() && elsewhere.all(|p| self.apart.contains(&p)) {
                handed_over = true;
                continue;
            }
            let before = *vals;
            let hit = |v: &Val| v.dead.is_none() && v.block() == Some(block);
            let changed = vals.map(|v| {
                let dead = Some(dead);
                hit(v).then_some(Val { dead, ..*v })
            });
            if changed {
                let alive = before.iter().filter(|v| partial && hit(v));
                *vals = tidied(vals.iter().chain(alive).copied().collect());
            }
        }
        let new = Freed {
            dead,
            partial: partial || handed_over,
        };
        self.freed.entry(block).or_insert(new);
        self.limit(block, &Ranges::single(0).complement());
    }

    /// Marks only what one place holds.
    pub fn kill_content(&mut self, l: Spot, dead: &Dead) {
        let mut vals = self.read(l).to_vec();
        for v in vals.iter_mut().filter(|v| !v.is_int()) {
            v.dead.get_or_insert(*dead);
        }
        if l.is_precise() {
            self.env.insert(l, tidied(vals));
        }
    }

    /// The content of matching storage may have been replaced unseen. Places
    /// whose initial value is still in use must not follow its fate.
    pub fn may_overwrite(&mut self, matches: impl Fn(Spot) -> bool) {
        let mut gone = BTreeSet::new();
        for v in self.env.values().flat_map(|v| v.iter()) {
            let mut check = |p: Spot| {
                let shared = outlives(p) || !p.is_var();
                if shared && matches(p) && !self.env.contains_key(&p) {
                    gone.insert(p);
                }
            };
            match &v.sym {
                Sym::At(p) => check(*p),
                Sym::Addr(_) => v.block().into_iter().for_each(check),
                _ => {}
            }
        }
        for (k, vals) in &self.env {
            let shared = outlives(*k) || !k.is_var();
            // Still what it was at the start is the same as not mentioned.
            let old = vals.any_dead() || vals.contains(&Val::live(Sym::At(*k)));
            if shared && old && matches(*k) {
                gone.insert(*k);
            }
        }
        for p in gone {
            self.env.insert(p, Val::live(Sym::Other).into());
        }
    }

    /// Whether anything was freed, or could have been by a call.
    pub fn sees_frees(&self) -> bool {
        !self.freed.is_empty() || !self.spared.is_empty() || self.env.values().any(|v| v.any_dead())
    }

    /// Drops what nothing refers to any more.
    pub fn collect(&mut self) {
        let mut used: BTreeSet<(u32, u32)> = BTreeSet::new();
        for v in self.env.values().flat_map(|v| v.iter()) {
            if let Sym::At(p) | Sym::Addr(p) = &v.sym {
                used.extend(p.made_by());
            }
        }
        let keep = |p: Spot| p.made_by().is_none_or(|m| used.contains(&m));
        self.env.retain(|k, v| keep(*k) || v.any_dead());
        if self.env.len() > MAX_PLACES {
            // The remote ones first, and those that were freed last.
            let mut all: Vec<Spot> = self.env.keys().copied().collect();
            all.sort_by_key(|k| (!self.freed.contains_key(k), k.len(), *k));
            for k in all.drain(MAX_PLACES..) {
                self.env.remove(&k);
                // Without its new content, it would look dangling.
                self.freed.remove(&k);
            }
        }
        self.ranges.retain(|k, _| keep(*k));
        self.counters.retain(|k, _| keep(*k));
        self.spared.retain(|k, _| keep(*k));
        if !self.apart.is_empty() {
            let mut apart = std::mem::take(&mut self.apart);
            apart.retain(|(a, b, block)| self.holds(*a, *block) && self.holds(*b, *block));
            self.apart = apart;
        }
    }

    /// Whether `p` is only reachable through something else that was freed.
    fn inside_freed(&self, p: Spot) -> bool {
        let mut pointers = p.prefixes().filter(|s| s.ends_in_deref());
        pointers.any(|s| s.parent().is_some_and(|b| self.freed.contains_key(&b)))
    }

    /// Whether the storage is part of a freed block.
    pub fn in_freed_block(&self, p: Spot) -> bool {
        self.inside_freed(p)
            || self.env.values().filter(|v| v.any_dead()).any(|v| {
                v.iter().any(|v| {
                    let block = v.block().filter(|_| v.dead.is_some());
                    block.is_some_and(|b| p.derefs() > b.derefs() && p.starts_with(b))
                })
            })
    }

    /// Whether `p` is NULL here, or only reachable through a NULL pointer.
    fn has_nothing(&self, p: Spot) -> bool {
        self.null_at_start(p) || self.is_nowhere(p)
    }

    fn null_at_start(&self, p: Spot) -> bool {
        self.ranges
            .get(&p)
            .is_some_and(|r| r.as_slice() == [(0, 0)])
    }

    /// Whether this storage does not exist here: a pointer to it is NULL.
    fn is_nowhere(&self, p: Spot) -> bool {
        let mut through = p.prefixes().filter(|s| s.ends_in_deref());
        through.any(|s| s.parent().is_some_and(|b| self.null_at_start(b)))
    }

    /// What `self` freed and `other` did not, except where there was nothing
    /// to free.
    fn freed_beyond(&self, other: &Path, differ: &[Differ]) -> usize {
        let values = self
            .freed
            .keys()
            .filter(|p| from_caller(**p))
            .filter(|p| {
                !other.freed.contains_key(*p) && !other.has_nothing(**p) && !self.inside_freed(**p)
            })
            .count();
        let places = differ.iter().filter(|(_, vals, theirs)| {
            let any_dead = |vals: &Option<Vals>| vals.is_some_and(|v| v.any_dead());
            if !any_dead(vals) || any_dead(theirs) {
                return false;
            }
            let mut dead = vals.iter().flat_map(|v| v.iter());
            !dead
                .by_ref()
                .filter(|v| v.dead.is_some())
                .all(|v| v.block().is_some_and(|b| other.has_nothing(b)))
        });
        values + places.count()
    }

    /// A variable holds a copy of a pointer on one path, and a new object on
    /// the other: freeing it means different things.
    fn copies_differ(differ: &[Differ]) -> usize {
        let new = |v: &Val| matches!(&v.sym, Sym::At(p) if p.is_var() && p.made_by().is_some());
        let old = |v: &Val| v.block().is_some_and(|b| from_caller(b) || !b.is_var());
        let vars = differ.iter().filter(|(k, ..)| k.is_var());
        vars.filter(|(_, a, b)| match (a.as_deref(), b.as_deref()) {
            (Some([a]), Some([b])) => new(a) && old(b) || old(a) && new(b),
            _ => false,
        })
        .count()
    }

    /// Something was given away on one path only, and a variable tells which:
    /// `*out = p; r = 0;`. What is freed later may depend on that variable.
    fn told_apart(&self, other: &Path, mine: &[Differ], theirs: &[Differ]) -> usize {
        // Given to the caller counts most.
        let gave = |differ: &[Differ]| {
            let new = |b: Spot| b.is_var() && b.made_by().is_some();
            let moved = differ.iter().flat_map(moved).filter(|(_, b)| new(*b));
            let moved = moved.map(|(k, _)| if outlives(k) { 8 } else { 1 });
            // Or freed there and kept here.
            let dead = |v: &Option<Vals>| v.is_some_and(|v| v.any_dead());
            let killed = differ.iter().filter(|(_, a, b)| dead(a) != dead(b));
            moved.chain(killed.map(|_| 2)).max()
        };
        let weight = gave(mine).max(gave(theirs)).unwrap_or(0);
        let tells = weight > 0
            && self
                .env
                .iter()
                .filter(|(k, _)| k.is_var())
                .any(|(k, mine)| {
                    let theirs = other.env.get(k);
                    theirs.is_some_and(|theirs| {
                        let mut mine = mine.iter();
                        !theirs.is_empty()
                            && mine.all(|a| theirs.iter().all(|b| self.never_equal(a, other, b)))
                    })
                });
        weight * usize::from(tells)
    }

    /// Whether a value here cannot be the number that `b` is on the other way.
    fn never_equal(&self, a: &Val, other: &Path, b: &Val) -> bool {
        let zero = |a: &Val| a.sym == Sym::Int(0);
        let known = |p: &Path, v: &Val| match v.sym {
            Sym::Other => v.dead.is_some(),
            Sym::At(q) => v.dead.is_some() || p.ranges.contains_key(&q),
            _ => true,
        };
        match (a.sym, b.sym) {
            (Sym::Int(i), Sym::Int(j)) => i != j,
            _ if !known(self, a) || !known(other, b) => false,
            _ if zero(a) => other.is_zero(b) == Some(false),
            _ if zero(b) => self.is_zero(a) == Some(false),
            _ => self.range(a).intersect(&other.range(b)).is_empty(),
        }
    }

    fn distance(&self, other: &Path) -> usize {
        let mine = self.differ(other);
        let theirs: Vec<Differ> = mine.iter().map(|(k, a, b)| (*k, *b, *a)).collect();
        self.freed_beyond(other, &mine)
            + other.freed_beyond(self, &theirs)
            + Path::copies_differ(&mine)
            + self.told_apart(other, &mine, &theirs)
            + usize::from(self.result_tells(other, &mine))
    }

    /// For ways a function ends: they left something else in some place of the
    /// caller, and the result tells which.
    fn result_tells(&self, other: &Path, differ: &[Differ]) -> bool {
        let ret = |p: &Path| {
            let all = p.env.get(&returned())?.iter().map(|v| p.range(v));
            all.reduce(|a, b| a.union(&b))
        };
        let wrote = |(k, a, b): &Differ| outlives(*k) && a != b;
        differ.iter().any(wrote)
            && match (ret(self), ret(other)) {
                (Some(a), Some(b)) => a.intersect(&b).is_empty(),
                _ => false,
            }
    }

    /// Places known to hold something else here than on the other way.
    fn differ(&self, other: &Path) -> Vec<Differ> {
        let mut out = vec![];
        let (mut a, mut b) = (self.env.iter().peekable(), other.env.iter().peekable());
        loop {
            let order = match (a.peek(), b.peek()) {
                (None, None) => return out,
                (Some(_), None) => Ordering::Less,
                (None, Some(_)) => Ordering::Greater,
                (Some((k, _)), Some((l, _))) => k.cmp(l),
            };
            let mine = order.is_le().then(|| a.next()).flatten();
            let theirs = order.is_ge().then(|| b.next()).flatten();
            let place = mine.or(theirs).expect("one is there").0;
            let (mine, theirs) = (mine.map(|x| *x.1), theirs.map(|x| *x.1));
            if mine != theirs {
                out.push((*place, mine, theirs));
            }
        }
    }

    /// The made-up places for results that some place holds or leads to.
    fn results_held(&self) -> BTreeSet<Spot> {
        let vals = self.env.values().flat_map(|v| v.iter());
        let made = vals.filter_map(|v| match v.sym {
            Sym::At(p) | Sym::Addr(p) => p.made_by().map(|_| p.root()),
            _ => None,
        });
        made.collect()
    }

    /// The pairs of places that never point into the same block at once, on
    /// this way or the other.
    fn apart_on_both(&self, other: &Path) -> BTreeSet<(Spot, Spot, Spot)> {
        let apart = |p: &Path, (a, b, block): (Spot, Spot, Spot)| {
            p.apart.contains(&(a, b, block)) || !(p.holds(a, block) && p.holds(b, block))
        };
        // Known pairs, and those where one way moved the pointer.
        let mut all: BTreeSet<_> = self.apart.union(&other.apart).copied().collect();
        let mine = self.differ(other);
        let theirs: Vec<Differ> = mine.iter().map(|(k, a, b)| (*k, *b, *a)).collect();
        for (differ, q) in [(&mine, other), (&theirs, self)] {
            let moved: BTreeMap<Spot, Vec<Spot>> =
                differ
                    .iter()
                    .flat_map(moved)
                    .fold(BTreeMap::new(), |mut all, (k, block)| {
                        all.entry(block).or_insert_with(Vec::new).push(k);
                        all
                    });
            if moved.is_empty() {
                continue;
            }
            let held = q.env.iter().flat_map(|(x, vals)| {
                let blocks = vals.iter().filter_map(Val::block);
                blocks.map(|b| (*x, b))
            });
            // A place not mentioned holds what it held at the start.
            let start = moved.keys().filter(|b| q.holds(**b, **b));
            for (x, block) in held.chain(start.map(|b| (*b, *b))) {
                for k in moved.get(&block).into_iter().flatten() {
                    if *k != x {
                        all.insert(pair(*k, x, block));
                    }
                }
            }
        }
        all.retain(|x| apart(self, *x) && apart(other, *x));
        all
    }

    /// Merges another way into this one; returns whether this changed.
    fn merge(&mut self, other: &Path) -> bool {
        let mut changed = false;
        let apart = self.apart_on_both(other);
        // What is known about a value says nothing about paths without it.
        let same = self.ranges == other.ranges;
        let (mine, theirs) = match same {
            true => Default::default(),
            false => (self.results_held(), other.results_held()),
        };
        let held = |k: &Spot, by: &BTreeSet<_>| k.made_by().is_none() || by.contains(&k.root());
        let mut ranges = BTreeMap::new();
        let both = self.ranges.keys().chain(other.ranges.keys());
        for k in both.filter(|_| !same) {
            let r = match (self.ranges.get(k), other.ranges.get(k)) {
                (Some(a), Some(b)) if a == b => a.clone(),
                // Where nothing holds the value, it was tested and dropped.
                (Some(a), Some(_)) if held(k, &mine) && !held(k, &theirs) => a.clone(),
                (Some(_), Some(b)) if held(k, &theirs) && !held(k, &mine) => b.clone(),
                (Some(a), Some(b)) => a.union(b),
                (Some(a), None) if !held(k, &theirs) => a.clone(),
                (None, Some(b)) if !held(k, &mine) => b.clone(),
                _ => continue,
            };
            if !r.is_all() {
                ranges.insert(*k, r);
            }
        }
        if same {
            ranges.clone_from(&self.ranges);
        }
        let nonzero = |v: &Val| match v.sym {
            Sym::Int(i) => i != 0,
            Sym::At(p) => ranges.get(&p).is_some_and(|r| !r.contains(0)),
            _ => false,
        };
        let start = |k: Spot| Val::live(Sym::At(k));
        // Found to be NULL, not made so: still what it was at the start.
        let found_null = |p: &Path, k: Spot, vals: &Vals| {
            vals[..] == [Val::int(0)] && !unset(k) && p.null_at_start(k)
        };
        let mut dropped = vec![];
        for k in self.env.keys().filter(|k| !other.env.contains_key(k)) {
            if found_null(self, *k, &self.env[k]) {
                dropped.push(*k);
            }
        }
        changed |= !dropped.is_empty();
        for k in dropped.drain(..) {
            self.env.remove(&k);
        }
        for (k, vals) in &mut self.env {
            let mut all = vec![];
            match other.env.get(k) {
                Some(theirs) if theirs == vals => continue,
                Some(theirs) => all.extend(theirs.iter().filter(|v| !vals.contains(v))),
                None if unset(*k) || other.is_nowhere(*k) => continue,
                None if vals.contains(&start(*k)) => {}
                None => all.push(start(*k)),
            }
            if !all.is_empty() {
                all.extend(vals.iter());
                tidy_with(&mut all, nonzero);
                let all = Vals::from(all);
                changed |= all != *vals;
                *vals = all;
            }
            if vals[..] == [start(*k)] {
                dropped.push(*k);
            }
        }
        for (k, theirs) in &other.env {
            if self.env.contains_key(k) || found_null(other, *k, theirs) {
                continue;
            }
            let mut vals = *theirs;
            if !unset(*k) && !self.is_nowhere(*k) {
                let mut all = vals.to_vec();
                all.push(start(*k));
                tidy_with(&mut all, nonzero);
                vals = all.into();
            }
            if vals[..] != [start(*k)] {
                self.env.insert(*k, vals);
                changed = true;
            }
        }
        for k in dropped {
            self.env.remove(&k);
        }

        for (k, o) in &other.freed {
            match self.freed.get(k) {
                Some(f) => {
                    let new = Freed {
                        partial: f.partial || o.partial,
                        dead: f.dead.min(o.dead),
                    };
                    if new != *f {
                        changed = true;
                        self.freed.insert(*k, new);
                    }
                }
                None => {
                    let mut f = o.clone();
                    f.partial |= !self.has_nothing(*k);
                    self.freed.insert(*k, f);
                    changed = true;
                }
            }
        }
        for (k, f) in &mut self.freed {
            if !f.partial && !other.freed.contains_key(k) && !other.has_nothing(*k) {
                f.partial = true;
                changed = true;
            }
        }
        if ranges != self.ranges {
            self.ranges = ranges;
            changed = true;
        }
        for (k, o) in &other.counters {
            if !self.counters.contains_key(k) {
                self.counters.insert(*k, *o);
                changed = true;
            }
        }
        let before = self.counted.len();
        self.counted.retain(|o| other.counted.contains(o));
        changed |= self.counted.len() != before;
        for (k, o) in &other.spared {
            if !self.spared.contains_key(k) {
                self.spared.insert(*k, *o);
                changed = true;
            }
        }
        if apart != self.apart {
            self.apart = apart;
            changed = true;
        }
        changed
    }
}

#[derive(Debug, Clone, Default)]
pub struct State {
    pub paths: Vec<Path>,
}

impl State {
    /// Adds a way through, merging it with one that freed the same things, or
    /// with the most similar if there are too many. Returns whether anything
    /// changed.
    pub fn add(&mut self, p: Path, max: usize) -> bool {
        let max = max.min(MANY_PLACES / p.env.len().max(1)).max(1);
        if self.paths.contains(&p) {
            return false;
        }
        let near = |p: &Path, all: &[Path]| {
            let all = all.iter().enumerate();
            all.map(|(i, q)| (q.distance(p), i)).min()
        };
        let nearest = near(&p, &self.paths);
        match nearest {
            Some((0, i)) => return self.paths[i].merge(&p),
            Some((d, i)) if self.paths.len() >= max => {
                // Two of the others may be more alike.
                let pairs = (1..self.paths.len())
                    .filter_map(|j| near(&self.paths[j], &self.paths[..j]).map(|(d, i)| (d, i, j)));
                match pairs.min().filter(|(e, ..)| *e < d) {
                    None => return self.paths[i].merge(&p),
                    Some((_, i, j)) => {
                        let q = std::mem::replace(&mut self.paths[j], p);
                        self.paths[i].merge(&q);
                    }
                }
            }
            _ => self.paths.push(p),
        }
        true
    }

    pub fn shrink(&mut self) {
        let size: usize = self.paths.iter().map(|p| p.env.len()).sum();
        if self.paths.len() > MAX_PATHS || self.paths.len() > 1 && size > MANY_PLACES {
            for p in std::mem::take(&mut self.paths) {
                self.add(p, MAX_PATHS);
            }
        }
    }
}

impl Domain for State {
    fn join(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for p in &other.paths {
            changed |= self.add(p.clone(), MAX_PATHS);
        }
        changed
    }

    /// Loops that keep finding new combinations get a single path.
    fn widen(&mut self, other: &Self) -> bool {
        let all = std::mem::take(&mut self.paths);
        let mut changed = all.len() > 1;
        for p in all {
            self.add(p, 1);
        }
        for p in &other.paths {
            changed |= self.add(p.clone(), 1);
        }
        changed
    }

    fn forget(&mut self, var: &Place) {
        let var = Spot::from(var);
        for p in &mut self.paths {
            p.erase(var);
        }
    }
}
