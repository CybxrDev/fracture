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

use super::spot::Step as To;
use super::spot::{Kind, Spot};
use super::table::{both, Table};
use super::vals::{Limits, Vals};
use crate::program::*;
use std::borrow::Cow;
use std::collections::BTreeSet;
use std::rc::Rc;

/// Ways through a function kept apart at one point, and the number of known
/// places above which there are fewer.
pub const MAX_PATHS: usize = 6;
pub const MANY_PLACES: usize = 160;
/// Ways kept apart however many places are known, if a variable tells which of
/// them freed or gave away something.
pub const TOLD_PATHS: usize = 3;
/// Ways kept apart in loops that do not settle, on the same condition.
const WIDE_PATHS: usize = 2;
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
    /// Unknown, but less than zero, as many error codes are.
    Negative,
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
            Sym::At(p) => (p.derefs() < MAX_DEREFS).then(|| p.step(To::DEREF)),
            Sym::Addr(l) => Some(l),
            _ => None,
        }
    }

    /// The storage of element `i` of what this points to.
    pub fn element(&self, i: Option<i64>) -> Option<Spot> {
        let to = self.pointee()?;
        let inside = match self.sym {
            Sym::Addr(l) => l.ends_in_index(),
            _ => false,
        };
        Some(match (inside, i) {
            (true, Some(0)) => to,
            (true, _) => to.parent()?.step(To::SOMEWHERE),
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

/// Whether `b` is a pointer `a` that was moved on to another element.
fn moved_on(a: Sym, b: Sym) -> bool {
    let Sym::Addr(to) = b else { return false };
    let array = to
        .parent()
        .filter(|_| to.last_step() == Some(To::SOMEWHERE));
    array.is_some_and(|x| a == address(x) || a == Sym::Addr(x.then(Proj::Index(Some(0)))))
}

/// The made-up place naming the result of a statement.
pub fn result_of(at: Point, part: u32) -> Spot {
    Spot::result((at.block, at.stmt, part))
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
    p.derefs() == whole.derefs()
        && p.len() >= whole.len()
        && p.kind() == whole.kind()
        && p.prefix(whole.len()).may_be(whole)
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

/// Values that parameters and globals must have had at the start for something
/// to happen: `if (all) free(x->name);`.
pub type When = Vec<(Spot, Limits)>;

/// What is needed for either of two things to happen.
pub fn either(a: &mut When, b: &When) {
    a.retain_mut(|(k, r)| {
        let Some((_, other)) = b.iter().find(|x| x.0 == *k) else {
            return false;
        };
        *r = r.union(other).into();
        !r.is_all()
    });
}

/// What is needed if both must hold.
fn and(a: &mut When, k: Spot, r: Limits) {
    match a.iter_mut().find(|x| x.0 == k) {
        Some((_, old)) => *old = old.intersect(&r).into(),
        None => a.push((k, r)),
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Freed {
    pub dead: Dead,
    /// Only on some of the ways that were merged here.
    pub partial: bool,
}

/// One way through the function, or several that freed the same things.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Path {
    /// Only what differs from the start.
    pub env: Table<Spot, Vals>,
    /// Limits on the values places held at the start.
    pub ranges: Table<Spot, Limits>,
    /// Blocks that were freed, by the pointer to them.
    pub freed: Table<Spot, Freed>,
    /// What had to hold for a block of the caller to be freed. Merged ways
    /// keep this, while `ranges` only has what holds on all of them.
    when: Table<Spot, Rc<When>>,
    /// Values that came out of decrementing a count, with the object holding
    /// the count (`None`: a variable).
    pub counters: Table<Spot, Option<Spot>>,
    /// Objects whose count was tested.
    pub counted: Table<Option<Spot>, ()>,
    /// Values a call would have freed had it ended differently: the call, the
    /// callee, and its name for them.
    pub spared: Table<Spot, (Point, FnIdx, Spot)>,
    /// Ownership handed over on some of the ways merged here: two places
    /// (smaller first) that may each point into a block, never both at once.
    /// Freeing it through one leaves the pointer in the other alive.
    apart: Rc<Table<Apart, ()>>,
    /// `p = copy ? dup(q) : q`: a variable and a block it only points into if
    /// an argument or a global had these values, or a local variable, such
    /// as `must_free`, has them now. Kept where the ways merge.
    only: Rc<Table<(Spot, Spot), When>>,
    /// Objects of the caller whose whole content was replaced, so that what
    /// the caller knows about their members no longer holds.
    pub wiped: Table<Spot, ()>,
}

/// What it costs to forget which way gave something new to the caller, or freed
/// what another kept.
const GIVEN: usize = 8;

/// Two places and a block.
type Apart = (Spot, Spot, Spot);

/// What `apart` holds for two places and a block.
fn pair(a: Spot, b: Spot, block: Spot) -> Apart {
    (a.min(b), a.max(b), block)
}

/// A place, and what it holds on two ways if that is not the same.
type Differ = (Spot, Option<Vals>, Option<Vals>);

/// The blocks a place may point into on the first way but not the second.
fn moved(k: Spot, mine: Option<Vals>, theirs: Option<Vals>) -> impl Iterator<Item = (Spot, Spot)> {
    let holds = move |b: Spot| match theirs {
        Some(vals) => vals.blocks().contains(&b),
        None => k == b && !unset(k),
    };
    let blocks = mine.map_or(&[][..], Vals::blocks).iter().copied();
    blocks.filter(move |b| !holds(*b)).map(move |b| (k, b))
}

/// A variable of the function's own, which may say what another one holds.
fn is_flag(k: Spot) -> bool {
    k.is_var() && k.kind() == Kind::Local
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

/// What a place holds after some rounds of a loop, and one more. Names it had
/// before are kept, and once it may hold anything, only freed ones are added:
/// otherwise new names could push out old ones for ever.
fn grown(old: &Vals, new: &Vals) -> Vals {
    let other = Val::live(Sym::Other);
    let lost = old.iter().any(|v| !new.contains(v));
    if !lost && !old.contains(&other) {
        return *new;
    }
    let mut all = old.to_vec();
    if all.len() == MAX_VALUES && !old.contains(&other) {
        let far = |v: &Val| (v.dead.is_none(), v.block().map_or(0, |b| b.len()));
        all.sort_by_key(far);
        all.pop();
    }
    if !old.contains(&other) {
        all.push(other);
    }
    for v in new.iter().filter(|v| v.dead.is_some() && !old.contains(v)) {
        if all.len() < MAX_VALUES {
            all.push(*v);
        }
    }
    all.sort_unstable();
    all.into()
}

/// Sorts values and limits their number. `nonzero` tells which cannot be zero.
fn tidy_with(vals: &mut Vec<Val>, nonzero: impl Fn(&Val) -> bool) {
    vals.sort_unstable();
    vals.dedup();
    if vals.len() > MAX_VALUES {
        let negative = |v: &Val| match v.sym {
            Sym::Int(i) => i < 0,
            sym => sym == Sym::Negative,
        };
        let nonzero = |v: &Val| {
            matches!(v.sym, Sym::NonZero | Sym::Negative) || v.dead.is_some() || nonzero(v)
        };
        let rest = match () {
            _ if vals.iter().all(negative) => Sym::Negative,
            _ if vals.iter().all(nonzero) => Sym::NonZero,
            _ => Sym::Other,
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
        if let Some(v) = self.env.get(l) {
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
            self.env.retain(|k, _| !within(k, l));
            self.keep_apart(|(a, b, _)| !within(a, l) && !within(b, l));
            self.keep_only(|(k, _)| !within(k, l));
            self.forget_flag(l);
        } else {
            self.env.remove(l);
            self.keep_apart(|(a, b, _)| a != l && b != l);
            self.keep_only(|(k, _)| k != l);
            self.forget_flag(l);
        }
    }

    /// A local variable changes: what was known if it had some value is not
    /// any more.
    fn forget_flag(&mut self, l: Spot) {
        let about = |w: &When| w.iter().any(|(k, _)| *k == l);
        if is_flag(l) && self.only.values().any(about) {
            Rc::make_mut(&mut self.only).retain_mut(|_, w| {
                w.retain(|(k, _)| *k != l);
                !w.is_empty()
            });
        }
    }

    /// The function ends: its variables hold nothing any more.
    pub fn forget_locals(&mut self) {
        self.keep_only(|(k, _)| outlives(k));
        if !self.only.is_empty() {
            Rc::make_mut(&mut self.only).retain_mut(|_, w| {
                w.retain(|(k, _)| from_caller(*k));
                !w.is_empty()
            });
        }
    }

    /// The same for what a variable holds under a condition.
    fn keep_only(&mut self, keep: impl Fn((Spot, Spot)) -> bool) {
        if !self.only.keys().all(&keep) {
            Rc::make_mut(&mut self.only).retain(|x, _| keep(x));
        }
    }

    /// `p` was found to be in `r`, at the start or, for a local variable, now:
    /// variables no longer hold what they only hold otherwise.
    fn rule_out(&mut self, p: Spot, r: &Ranges) {
        let excluded = |w: &When| w.iter().any(|(k, x)| *k == p && !x.meets(r));
        let gone = self.only.iter().filter(|(_, w)| excluded(w));
        let gone: Vec<(Spot, Spot)> = gone.map(|x| x.0).collect();
        for (k, block) in gone {
            let left = self.read(k).to_vec().into_iter();
            let left: Vec<Val> = left.filter(|v| v.block() != Some(block)).collect();
            if !left.is_empty() {
                self.env.insert(k, left.into());
            }
        }
    }

    /// Under what conditions variables hold what they do if the two merge.
    fn only_on_both(&self, other: &Path, differ: &[Differ]) -> Rc<Table<(Spot, Spot), When>> {
        // Arguments and globals that tell which way was taken, or did before.
        let told =
            both(&self.ranges, &other.ranges).filter(|(k, ..)| k.is_var() && from_caller(*k));
        let told = told.filter(|(_, a, b)| match (a, b) {
            (Some(a), Some(b)) => !a.meets(b),
            _ => false,
        });
        // And local variables that hold different numbers.
        let flags = differ.iter().filter(|(k, a, b)| {
            let (true, Some(a), Some(b)) = (is_flag(*k), a, b) else {
                return false;
            };
            a.iter().all(Val::is_int) && b.iter().all(|x| x.is_int() && !a.contains(x))
        });
        let before = self.only.values().chain(other.only.values()).flatten();
        let mut telling: Vec<Spot> = told
            .map(|x| x.0)
            .chain(flags.map(|x| x.0))
            .chain(before.map(|x| x.0))
            .collect();
        telling.sort_unstable();
        telling.dedup();
        if telling.is_empty() {
            return self.only.clone();
        }
        let known = |p: &Path| -> When {
            let value = |k: Spot| match is_flag(k) {
                true => p.number(k),
                false => p.ranges.get(k).copied(),
            };
            let all = telling.iter();
            all.filter_map(|k| Some((*k, value(*k)?))).collect()
        };
        let (mine, theirs) = (known(self), known(other));
        let mut out = Table::default();
        let on = |p: &Path, told: &When, k: Spot, b: Spot| -> Option<When> {
            p.holds(k, b).then(|| {
                let mut when = p.only.get((k, b)).cloned().unwrap_or_default();
                told.iter().for_each(|(q, r)| and(&mut when, *q, *r));
                when
            })
        };
        let changed = differ.iter().copied();
        let changed = changed.filter(|(k, ..)| k.is_var() && !telling.contains(k));
        // What both hold, neither can lose for being on the other way.
        let changed = changed.flat_map(|(k, a, b)| moved(k, a, b).chain(moved(k, b, a)));
        let starts = differ.iter().filter(|(k, a, b)| {
            k.is_var() && !unset(*k) && a.is_none() != b.is_none() && !telling.contains(k)
        });
        let starts = starts.map(|(k, ..)| (*k, *k));
        let known = self.only.keys().chain(other.only.keys());
        let mut pairs: Vec<(Spot, Spot)> = known.chain(changed).chain(starts).collect();
        pairs.sort_unstable();
        pairs.dedup();
        for (k, b) in pairs {
            let when = match (on(self, &mine, k, b), on(other, &theirs, k, b)) {
                (Some(mut a), Some(b)) => {
                    either(&mut a, &b);
                    a
                }
                (a, b) => a.or(b).unwrap_or_default(),
            };
            if !when.is_empty() {
                out.insert((k, b), when);
            }
        }
        Rc::new(out)
    }

    /// The numbers a local variable may hold, if that is a few constants.
    fn number(&self, k: Spot) -> Option<Limits> {
        let vals = self.env.get(k)?;
        let ints = vals.iter().map(|v| match v.sym {
            Sym::Int(i) => Some((i, i)),
            _ => None,
        });
        let ints: Option<Vec<(i64, i64)>> = ints.collect();
        Some(Ranges::new(ints?).into())
    }

    /// Drops the pairs for which `keep` is false. The list is often shared
    /// with other ways, so it is only copied if there are any.
    fn keep_apart(&mut self, keep: impl Fn(Apart) -> bool) {
        if self.apart.keys().all(&keep) {
            return;
        }
        Rc::make_mut(&mut self.apart).retain(|x, _| keep(x));
    }

    /// Whether `k` may point into `block`.
    fn holds(&self, k: Spot, block: Spot) -> bool {
        match self.env.get(k) {
            Some(vals) => vals.blocks().contains(&block),
            None => k == block && !unset(k),
        }
    }

    /// `to` was just given what `from` holds.
    pub fn copied(&mut self, from: Spot, to: Spot) {
        let theirs = self.apart.keys().filter_map(|(a, b, block)| {
            let other = match from {
                _ if from == a => b,
                _ if from == b => a,
                _ => return None,
            };
            (other != to).then(|| pair(other, to, block))
        });
        let new: Vec<_> = theirs.collect();
        let only = self.only.iter().filter(|((k, _), _)| *k == from);
        let only: Vec<_> = only.map(|((_, b), w)| ((to, b), w.clone())).collect();
        for (x, w) in only {
            Rc::make_mut(&mut self.only).insert(x, w);
        }
        for x in new {
            if !self.apart.contains(x) {
                Rc::make_mut(&mut self.apart).insert(x, ());
            }
        }
    }

    /// Fewer values of `l` are possible than was thought.
    pub fn narrow(&mut self, l: Spot, vals: Vec<Val>) {
        let block = vals.first().and_then(Val::block);
        let sure = block.filter(|b| vals.iter().all(|v| v.block() == Some(*b)));
        if let Some(block) = sure {
            // So it was not handed over.
            for (a, b, x) in self.apart.keys() {
                if x != block || a != l && b != l {
                    continue;
                }
                let other = if a == l { b } else { a };
                if let Some(theirs) = self.env.get_mut(other) {
                    let left = |v: &Val| v.block() != Some(block);
                    let vals: Vec<Val> = theirs.iter().filter(|v| left(v)).copied().collect();
                    if !vals.is_empty() {
                        *theirs = vals.into();
                    }
                }
            }
        }
        let (pairs, only) = (self.apart.clone(), self.only.clone());
        self.write(l, vals);
        self.apart = pairs;
        self.only = only;
        if is_flag(l) && !self.only.is_empty() {
            let all = self.read(l);
            let all = all.iter().map(|v| self.range(v).into_owned());
            if let Some(r) = all.reduce(|a, b| a.union(&b)) {
                self.rule_out(l, &r);
            }
        }
    }

    pub fn range(&self, v: &Val) -> Cow<'static, Ranges> {
        if let (Sym::At(p), None) = (v.sym, v.dead) {
            if let Some(r) = self.ranges.get(p) {
                return Cow::Borrowed(r.ranges());
            }
        }
        if v.dead.is_some() {
            return Cow::Owned(Ranges::single(0).complement());
        }
        Cow::Owned(match &v.sym {
            Sym::Int(i) => Ranges::single(*i),
            Sym::At(_) => Ranges::all(),
            Sym::Addr(_) | Sym::NonZero => Ranges::single(0).complement(),
            Sym::Negative => Ranges::new([(i64::MIN, -1)]),
            Sym::Other => Ranges::all(),
        })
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
                let r = self.ranges.get(*p)?;
                match r.contains(0) {
                    false => Some(false),
                    true => (r.as_slice() == [(0, 0)]).then_some(true),
                }
            }
            Sym::Addr(_) | Sym::NonZero | Sym::Negative => Some(false),
            Sym::Other => None,
        }
    }

    /// Records that the initial content of `p` is in `r`; false if impossible.
    pub fn limit(&mut self, p: Spot, r: &Ranges) -> bool {
        let new = match self.ranges.get(p) {
            Some(old) => old.intersect(r),
            None => r.clone(),
        };
        if new.is_empty() {
            return false;
        }
        if !self.only.is_empty() {
            self.rule_out(p, &new);
        }
        if new == Ranges::single(0) {
            let this = Sym::At(p);
            for vals in self.env.values_mut() {
                vals.map(|v| (v.sym == this && v.dead.is_none()).then_some(Val::int(0)));
            }
            if p.made_by().is_none() || !p.is_var() {
                self.env.insert_new(p, Val::int(0).into());
            }
        }
        if !new.is_all() {
            self.ranges.insert(p, new.into());
        }
        true
    }

    /// `at` runs again: what it produced before gets no name of its own.
    pub fn renew(&mut self, at: Point) {
        let id = Some((at.block, at.stmt));
        let old = |p: Spot| p.is_made() && p.made_by() == id;
        let stale = |vals: &Vals| vals.makers().iter().any(|m| Some(*m) == id);
        self.env.retain(|k, _| !old(k));
        let ranges = &self.ranges;
        let nonzero = |p: Spot| ranges.get(p).is_some_and(|r| !r.contains(0));
        for vals in self.env.values_mut().filter(|v| stale(v)) {
            let changed = vals.map(|v| match &v.sym {
                Sym::At(p) | Sym::Addr(p) if old(*p) => Some(Val {
                    sym: match nonzero(*p) {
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
        self.counters.retain(|k, o| !old(k) && !o.is_some_and(old));
        self.counted.retain(|o, _| !o.is_some_and(old));
        self.spared.retain(|k, _| !old(k));
        self.keep_apart(|(a, b, block)| ![a, b, block].into_iter().any(old));
        self.keep_only(|(k, block)| !old(k) && !old(block));
    }

    /// What this way has found out about the arguments and globals, with
    /// `more` that must hold for what is done to `block` now.
    pub fn conditions(&self, block: Spot, more: &[(Spot, Limits)]) -> When {
        let mut out: When = vec![];
        let told = self.ranges.iter().filter(|(k, _)| k.is_var());
        for (k, r) in told.map(|(k, r)| (k, *r)).chain(more.iter().copied()) {
            // That a pointer which is followed is not NULL goes without saying.
            if from_caller(k) && !block.starts_with(k) {
                and(&mut out, k, r);
            }
        }
        out
    }

    /// What had to hold for this block to be freed.
    pub fn freed_when(&self, block: Spot) -> When {
        self.when.get(block).map_or(vec![], |w| w.to_vec())
    }

    /// Whether freeing this block now is the end of a reference count.
    fn is_counted(&self, block: Spot) -> bool {
        self.counted.keys().any(|o| match o {
            Some(o) => block.starts_with(o),
            None => block.is_global(),
        })
    }

    /// Marks every copy of a pointer into `block` as pointing to freed
    /// memory. `partial`: it may also still be alive. `through`: where the
    /// pointer that was freed is kept, if known.
    pub fn kill_block(
        &mut self,
        block: Spot,
        mut dead: Dead,
        partial: bool,
        through: &[Spot],
        when: &[(Spot, Limits)],
    ) {
        dead.counted |= self.is_counted(block);
        if !partial {
            // What was in there no longer matters.
            let gone = |k: Spot| k.derefs() > block.derefs() && k.starts_with(block);
            self.env.retain(|k, _| !gone(k));
        }
        let kept_somewhere = block.is_precise() && !block.is_var() || from_caller(block);
        if kept_somewhere && !self.inside_freed(block) {
            let start = Val::live(Sym::At(block));
            self.env.insert_new(block, start.into());
        }
        let mut handed_over = false;
        for (k, vals) in self.env.iter_mut() {
            let mut elsewhere = through.iter().map(|l| pair(*l, k, block));
            let apart = !through.is_empty() && !self.apart.is_empty();
            if apart && elsewhere.all(|p| self.apart.contains(p)) {
                handed_over = true;
                continue;
            }
            if !vals.blocks().contains(&block) {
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
        let before = self.freed.get(block).map(|f| f.partial);
        if from_caller(block) && before != Some(false) {
            let mut when = self.conditions(block, when);
            // The variable holds it only under some condition.
            if let [l] = through {
                let more = self.only.get((*l, block)).into_iter().flatten();
                let more = more.filter(|(k, _)| from_caller(*k));
                more.for_each(|(k, r)| and(&mut when, *k, *r));
            }
            if before.is_some() {
                either(&mut when, &self.freed_when(block));
            }
            match when.is_empty() {
                true => self.when.remove(block),
                false => {
                    self.when.insert(block, when.into());
                    None
                }
            };
        }
        self.freed.insert_new(block, new);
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
                if shared && !gone.contains(&p) && !self.env.contains(p) && matches(p) {
                    gone.insert(p);
                }
            };
            match &v.sym {
                Sym::At(p) => check(*p),
                Sym::Addr(_) => v.block().into_iter().for_each(check),
                _ => {}
            }
        }
        for (k, vals) in self.env.iter() {
            let shared = outlives(k) || !k.is_var();
            // Still what it was at the start is the same as not mentioned.
            let old = vals.any_dead() || vals.contains(&Val::live(Sym::At(k)));
            if shared && old && matches(k) {
                gone.insert(k);
            }
        }
        for p in gone {
            self.env.insert(p, Val::live(Sym::Other).into());
        }
    }

    /// The whole content of an object was replaced.
    pub fn wipe(&mut self, l: Spot) {
        self.may_overwrite(|q| q.starts_with(l));
        if outlives(l) && l.is_precise() {
            self.wiped.insert(l, ());
        }
    }

    /// Whether anything was freed, or could have been by a call.
    pub fn sees_frees(&self) -> bool {
        !self.freed.is_empty() || !self.spared.is_empty() || self.env.values().any(|v| v.any_dead())
    }

    /// Drops what nothing refers to any more.
    pub fn collect(&mut self) {
        let mut used: Vec<(u32, u32)> = vec![];
        used.extend(self.env.values().flat_map(|v| v.makers()));
        used.sort_unstable();
        used.dedup();
        let keep = |p: Spot| p.made_by().is_none_or(|m| used.binary_search(&m).is_ok());
        self.env.retain(|k, v| keep(k) || v.any_dead());
        if self.env.len() > MAX_PLACES {
            // The remote ones first, and those that were freed last.
            let key = |k: Spot| (!self.freed.contains(k), k.len(), k);
            let mut all: Vec<_> = self.env.keys().map(key).collect();
            let first = *all.select_nth_unstable(MAX_PLACES).1;
            let gone: Vec<Spot> = all.iter().filter(|x| **x >= first).map(|x| x.2).collect();
            self.env.retain(|k, _| {
                let freed = !self.freed.contains(k);
                (freed, k.len(), k) < first
            });
            for k in gone {
                // Without its new content, it would look dangling.
                self.freed.remove(k);
            }
        }
        self.ranges.retain(|k, _| keep(k));
        self.counters.retain(|k, _| keep(k));
        self.spared.retain(|k, _| keep(k));
        if !self.apart.is_empty() {
            let apart = std::mem::take(&mut self.apart);
            let holds = |(a, b, block)| self.holds(a, block) && self.holds(b, block);
            let all = apart.keys().all(holds);
            self.apart = match all {
                true => apart,
                false => {
                    let left = apart.keys().filter(|x| holds(*x));
                    Rc::new(Table::sorted(left.map(|x| (x, ())).collect()))
                }
            };
        }
    }

    /// Whether `p` is only reachable through something else that was freed.
    fn inside_freed(&self, p: Spot) -> bool {
        let mut pointers = p.prefixes().filter(|s| s.ends_in_deref());
        pointers.any(|s| s.parent().is_some_and(|b| self.freed.contains(b)))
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
        self.ranges.get(p).is_some_and(|r| r.as_slice() == [(0, 0)])
    }

    /// Whether this storage does not exist here: a pointer to it is NULL.
    fn is_nowhere(&self, p: Spot) -> bool {
        let mut through = p.prefixes().filter(|s| s.ends_in_deref());
        through.any(|s| s.parent().is_some_and(|b| self.null_at_start(b)))
    }

    /// What only one of the two freed, except where the other had nothing to
    /// free.
    fn freed_on_one(&self, other: &Path) -> usize {
        let only = both(&self.freed, &other.freed).filter(|(p, a, b)| {
            let (by, not) = match (a, b) {
                (Some(_), None) => (self, other),
                (None, Some(_)) => (other, self),
                _ => return false,
            };
            from_caller(*p) && !not.has_nothing(*p) && !by.inside_freed(*p)
        });
        only.count()
    }

    /// The same for a place that holds something else on the other way.
    fn dead_beyond(vals: Option<Vals>, other: &Path, theirs: Option<Vals>) -> bool {
        let Some(vals) = vals.filter(|v| v.any_dead()) else {
            return false;
        };
        let mut dead = vals.iter().filter(|v| v.dead.is_some());
        !theirs.is_some_and(Vals::any_dead)
            && !dead.all(|v| v.block().is_some_and(|b| other.has_nothing(b)))
    }

    /// A variable holds a copy of a pointer on one path, and a new object on
    /// the other: freeing it means different things. So it does if the copy is
    /// of a new object, and the other path does not know which one it is.
    fn copies_differ(&self, other: &Path, (k, a, b): &Differ) -> bool {
        let new = |v: &Val| matches!(&v.sym, Sym::At(p) if p.is_var() && p.is_made());
        let old = |v: &Val| v.block().is_some_and(|b| from_caller(b) || !b.is_var());
        let copy = |p: &Path, v: &Val| {
            let mut places = p.env.iter();
            new(v) && places.any(|(q, vals)| q != *k && vals.contains(v))
        };
        let unclear = |all: &[Val]| match all {
            [v] => v.sym == Sym::Other,
            _ => !all.iter().any(Val::is_int),
        };
        match (a.as_deref(), b.as_deref()) {
            _ if !k.is_var() => false,
            (Some([a]), Some([b])) if new(a) && old(b) || old(a) && new(b) => true,
            (Some([a]), Some(all)) if unclear(all) => copy(self, a),
            (Some(all), Some([b])) if unclear(all) => copy(other, b),
            _ => false,
        }
    }

    /// Something was given away on one path only, and a variable tells which:
    /// `*out = p; r = 0;`. What is freed later may depend on that variable.
    fn told_apart(&self, other: &Path, differ: &[Differ]) -> usize {
        let counts = |p: &Path, vals: &Option<Vals>| {
            let mut blocks = vals.map_or(&[][..], Vals::blocks).iter();
            blocks.any(|b| p.counters.contains(*b))
        };
        // Given to the caller counts most.
        let gave = |(k, mine, theirs): &Differ| {
            let new = |b: Spot| b.is_var() && b.is_made();
            let mut all = moved(*k, *mine, *theirs).chain(moved(*k, *theirs, *mine));
            let dead = |v: &Option<Vals>| v.is_some_and(|v| v.any_dead());
            match all.any(|(_, b)| new(b)) {
                true if outlives(*k) && !counts(self, mine) && !counts(other, theirs) => GIVEN,
                // Or freed there and kept here.
                _ if dead(mine) != dead(theirs) => GIVEN,
                moved => usize::from(moved),
            }
        };
        let weight = differ.iter().map(gave).max().unwrap_or(0);
        let tells = weight > 0
            && both(&self.env, &other.env).any(|(k, mine, theirs)| {
                if !k.is_var() {
                    return false;
                }
                // Whether something was given to the caller may depend on a
                // parameter that only one way changed or found to be NULL.
                let asked = weight >= GIVEN && k.kind() == Kind::Param;
                let start = |p: &Path| asked.then(|| p.read(k));
                let mine = mine.copied().or_else(|| start(self));
                let theirs = theirs.copied().or_else(|| start(other));
                let (Some(mine), Some(theirs)) = (mine, theirs) else {
                    return false;
                };
                let differs = |a| theirs.iter().all(|b| self.never_equal(a, other, b));
                !theirs.is_empty() && mine.iter().all(differs)
            });
        weight * usize::from(tells)
    }

    /// Whether merging the two would lose which way freed or gave something.
    fn tells(&self, other: &Path) -> bool {
        self.told_apart(other, &self.differ(other)) >= GIVEN
    }

    /// Whether a value here cannot be the number that `b` is on the other way.
    fn never_equal(&self, a: &Val, other: &Path, b: &Val) -> bool {
        let zero = |a: &Val| a.sym == Sym::Int(0);
        let known = |p: &Path, v: &Val| match v.sym {
            Sym::Other => v.dead.is_some(),
            Sym::At(q) => v.dead.is_some() || p.ranges.contains(q),
            _ => true,
        };
        match (a.sym, b.sym) {
            (Sym::Int(i), Sym::Int(j)) => i != j,
            // Where the pointer was moved on, the first element is done with.
            (x, y) if moved_on(x, y) || moved_on(y, x) => true,
            _ if !known(self, a) || !known(other, b) => false,
            _ if zero(a) => other.is_zero(b) == Some(false),
            _ if zero(b) => self.is_zero(a) == Some(false),
            _ => !self.range(a).meets(&other.range(b)),
        }
    }

    /// How much is lost by merging the two ways; `None` if that is not below
    /// `limit`.
    fn distance(&self, other: &Path, limit: usize) -> Option<usize> {
        let mut sum = self.freed_on_one(other);
        if sum >= limit {
            return None;
        }
        let differ = self.differ(other);
        for d @ (_, a, b) in &differ {
            sum += usize::from(Path::dead_beyond(*a, other, *b))
                + usize::from(Path::dead_beyond(*b, self, *a))
                + usize::from(self.copies_differ(other, d));
        }
        if sum >= limit {
            return None;
        }
        sum += usize::from(self.result_tells(other, &differ));
        sum += self.told_apart(other, &differ);
        (sum < limit).then_some(sum)
    }

    /// For ways a function ends: they left something else in some place of the
    /// caller, and the result tells which.
    fn result_tells(&self, other: &Path, differ: &[Differ]) -> bool {
        let result = returned();
        let (Some(mine), Some(theirs)) = (self.env.get(result), other.env.get(result)) else {
            return false;
        };
        let range = |p: &Path, vals: &Vals| {
            let all = vals.iter().map(|v| p.range(v));
            all.reduce(|a, b| Cow::Owned(a.union(&b)))
        };
        differ.iter().any(|(k, ..)| outlives(*k))
            && match (range(self, mine), range(other, theirs)) {
                (Some(a), Some(b)) => !a.meets(&b),
                _ => false,
            }
    }

    /// Places known to hold something else here than on the other way.
    fn differ(&self, other: &Path) -> Vec<Differ> {
        both(&self.env, &other.env)
            .filter(|(_, mine, theirs)| mine != theirs)
            .map(|(k, mine, theirs)| (k, mine.copied(), theirs.copied()))
            .collect()
    }

    /// Which of these results, which are sorted, some place holds or leads to.
    fn results_held(&self, asked: &[Spot]) -> Vec<bool> {
        let mut held = vec![false; asked.len()];
        if !asked.is_empty() {
            for r in self.env.values().flat_map(|v| v.results()) {
                if let Ok(i) = asked.binary_search(r) {
                    held[i] = true;
                }
            }
        }
        held
    }

    /// The pairs of places that never point into the same block at once, on
    /// this way or the other.
    fn apart_on_both(&self, other: &Path, differ: &[Differ]) -> Rc<Table<Apart, ()>> {
        let moved_here: Vec<_> = differ
            .iter()
            .flat_map(|(k, a, b)| moved(*k, *a, *b))
            .collect();
        let moved_there: Vec<_> = differ
            .iter()
            .flat_map(|(k, a, b)| moved(*k, *b, *a))
            .collect();
        let never = |p: &Path, (a, b, block): Apart| !(p.holds(a, block) && p.holds(b, block));
        // Known pairs, and those where one way moved the pointer.
        let same = Rc::ptr_eq(&self.apart, &other.apart) || self.apart == other.apart;
        if same && moved_here.is_empty() && moved_there.is_empty() {
            return self.apart.clone();
        }
        let mut new: Vec<Apart> = vec![];
        for (mut moved, p, q) in [(moved_here, self, other), (moved_there, other, self)] {
            if moved.is_empty() {
                continue;
            }
            // `k` points into the block on way `p` but not on way `q`, where
            // `x` does. So only `p` could have both.
            moved.sort_unstable_by_key(|(k, block)| (*block, *k));
            let mut with = |x: Spot, block: Spot| {
                let first = moved.partition_point(|(_, b)| *b < block);
                let these = moved[first..].iter().take_while(|(_, b)| *b == block);
                let mut these = these.filter(|(k, _)| *k != x).peekable();
                if these.peek().is_none() {
                    return;
                }
                let on_p = p.holds(x, block);
                for (k, _) in these {
                    let x = pair(*k, x, block);
                    if !on_p || p.apart.contains(x) {
                        new.push(x);
                    }
                }
            };
            for (x, vals) in q.env.iter() {
                for b in vals.blocks() {
                    with(x, *b);
                }
            }
            // A place not mentioned holds what it held at the start.
            let mut last = None;
            for (_, b) in &moved {
                if last.replace(*b) != Some(*b) && q.holds(*b, *b) {
                    with(*b, *b);
                }
            }
        }
        if same {
            new.retain(|x| !self.apart.contains(*x));
            if new.is_empty() {
                return self.apart.clone();
            }
        }
        let known = both(&self.apart, &other.apart).filter(|(x, a, b)| {
            same || (a.is_some() || never(self, *x)) && (b.is_some() || never(other, *x))
        });
        let mut all: Vec<Apart> = known.map(|x| x.0).collect();
        if !new.is_empty() {
            all.append(&mut new);
            all.sort_unstable();
            all.dedup();
        }
        Rc::new(Table::sorted(all.into_iter().map(|x| (x, ())).collect()))
    }

    /// Merges another way into this one; returns whether this changed.
    fn merge(&mut self, other: &Path) -> bool {
        let mut changed = false;
        let differ = self.differ(other);
        let apart = self.apart_on_both(other, &differ);
        let only = self.only_on_both(other, &differ);
        // What is known about a value says nothing about paths without it.
        let same = self.ranges == other.ranges;
        let mut asked: Vec<Spot> = vec![];
        if !same {
            let differ = both(&self.ranges, &other.ranges).filter(|(_, a, b)| a != b);
            let made = differ.map(|x| x.0).filter(|k| k.is_made());
            asked.extend(made.map(Spot::root));
            asked.sort_unstable();
            asked.dedup();
        }
        let (mine, theirs) = (self.results_held(&asked), other.results_held(&asked));
        let held = |k: Spot, by: &[bool]| {
            !k.is_made() || asked.binary_search(&k.root()).is_ok_and(|i| by[i])
        };
        let mut ranges = vec![];
        for (k, a, b) in both(&self.ranges, &other.ranges).filter(|_| !same) {
            let r = match (a, b) {
                (Some(a), Some(b)) if a == b => *a,
                // Where nothing holds the value, it was tested and dropped.
                (Some(a), Some(_)) if held(k, &mine) && !held(k, &theirs) => *a,
                (Some(_), Some(b)) if held(k, &theirs) && !held(k, &mine) => *b,
                (Some(a), Some(b)) => a.union(b).into(),
                (Some(a), None) if !held(k, &theirs) => *a,
                (None, Some(b)) if !held(k, &mine) => *b,
                _ => continue,
            };
            if !r.is_all() {
                ranges.push((k, r));
            }
        }
        let mut ranges = Table::sorted(ranges);
        if same {
            ranges.clone_from(&self.ranges);
        }
        let nonzero = |v: &Val| match v.sym {
            Sym::Int(i) => i != 0,
            Sym::At(p) => ranges.get(p).is_some_and(|r| !r.contains(0)),
            _ => false,
        };
        let start = |k: Spot| Val::live(Sym::At(k));
        // Found to be NULL, not made so: still what it was at the start.
        let found_null = |p: &Path, k: Spot, vals: &Vals| {
            vals[..] == [Val::int(0)] && !unset(k) && p.null_at_start(k)
        };
        // What is known of a place on one way only, together with what it held
        // at the start.
        let or_start = |k: Spot, vals: &Vals| {
            let mut all = vals.to_vec();
            all.push(start(k));
            tidy_with(&mut all, nonzero);
            Vals::from(all)
        };
        let mut env = Vec::with_capacity(self.env.len().max(other.env.len()));
        for (k, mine, theirs) in both(&self.env, &other.env).filter(|_| !differ.is_empty()) {
            let vals = match (mine, theirs) {
                (Some(mine), Some(theirs)) if mine == theirs => {
                    env.push((k, *mine));
                    continue;
                }
                (Some(mine), Some(theirs)) => {
                    let new = theirs.iter().filter(|v| !mine.contains(v)).copied();
                    let mut all: Vec<Val> = new.collect();
                    if all.is_empty() {
                        *mine
                    } else {
                        all.extend(mine.iter());
                        tidy_with(&mut all, nonzero);
                        let all = Vals::from(all);
                        changed |= all != *mine;
                        all
                    }
                }
                (Some(mine), None) => {
                    if found_null(self, k, mine) {
                        changed = true;
                        continue;
                    }
                    if unset(k) || other.is_nowhere(k) {
                        env.push((k, *mine));
                        continue;
                    }
                    if mine.contains(&start(k)) {
                        *mine
                    } else {
                        let all = or_start(k, mine);
                        changed |= all != *mine;
                        all
                    }
                }
                (None, Some(theirs)) => {
                    if found_null(other, k, theirs) {
                        continue;
                    }
                    let vals = match unset(k) || self.is_nowhere(k) {
                        true => *theirs,
                        false => or_start(k, theirs),
                    };
                    changed |= vals[..] != [start(k)];
                    vals
                }
                (None, None) => continue,
            };
            if vals[..] != [start(k)] {
                env.push((k, vals));
            }
        }
        if !differ.is_empty() {
            self.env = Table::sorted(env);
        }

        for (k, o) in other.when.iter() {
            if !self.freed.contains(k) {
                self.when.insert(k, o.clone());
            }
        }
        self.when.retain_mut(|k, mine| {
            if !other.freed.contains(k) {
                return true;
            }
            let theirs = other.when.get(k);
            if theirs != Some(mine) {
                let mut all = mine.to_vec();
                either(&mut all, theirs.map_or(&vec![], |w| &**w));
                changed |= all != **mine;
                *mine = all.into();
            }
            !mine.is_empty()
        });
        for (k, o) in other.freed.iter() {
            match self.freed.get(k) {
                Some(f) => {
                    let new = Freed {
                        partial: f.partial || o.partial,
                        dead: f.dead.min(o.dead),
                    };
                    if new != *f {
                        changed = true;
                        self.freed.insert(k, new);
                    }
                }
                None => {
                    let mut f = *o;
                    f.partial |= !self.has_nothing(k);
                    self.freed.insert(k, f);
                    changed = true;
                }
            }
        }
        for (k, f) in self.freed.iter_mut() {
            if !f.partial && !other.freed.contains(k) && !other.has_nothing(k) {
                f.partial = true;
                changed = true;
            }
        }
        if ranges != self.ranges {
            self.ranges = ranges;
            changed = true;
        }
        for (k, o) in other.counters.iter() {
            changed |= self.counters.insert_new(k, *o);
        }
        let before = self.counted.len();
        self.counted.retain(|o, _| other.counted.contains(o));
        changed |= self.counted.len() != before;
        for (k, o) in other.spared.iter() {
            changed |= self.spared.insert_new(k, *o);
        }
        let before = self.wiped.len();
        self.wiped.retain(|k, _| other.wiped.contains(k));
        changed |= self.wiped.len() != before;
        if !Rc::ptr_eq(&apart, &self.apart) && apart != self.apart {
            self.apart = apart;
            changed = true;
        }
        if only != self.only {
            self.only = only;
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
    pub fn add(&mut self, p: Cow<Path>, max: usize) -> bool {
        let told = max.min(TOLD_PATHS);
        let max = max.min(MANY_PLACES / p.env.len().max(1)).max(1);
        if self.paths.contains(&*p) {
            return false;
        }
        // The smallest distance below `limit`, and the first path that has it.
        let near = |p: &Path, all: &[Path], limit: usize| {
            let mut best = None;
            for (i, q) in all.iter().enumerate() {
                let limit = best.map_or(limit, |(d, _)| d);
                if limit == 0 {
                    break;
                }
                best = q.distance(p, limit).map(|d| (d, i)).or(best);
            }
            best
        };
        match near(&p, &self.paths, usize::MAX) {
            Some((0, i)) => return self.paths[i].merge(&p),
            Some((d, i))
                if self.paths.len() >= max
                    && (d < GIVEN || self.paths.len() >= told || !self.paths[i].tells(&p)) =>
            {
                // Two of the others may be more alike.
                let pairs = (1..self.paths.len()).filter_map(|j| {
                    near(&self.paths[j], &self.paths[..j], d).map(|(d, i)| (d, i, j))
                });
                match pairs.min() {
                    None => return self.paths[i].merge(&p),
                    Some((_, i, j)) => {
                        let q = std::mem::replace(&mut self.paths[j], p.into_owned());
                        self.paths[i].merge(&q);
                    }
                }
            }
            _ => self.paths.push(p.into_owned()),
        }
        true
    }

    /// Whether there are more ways than are kept.
    pub fn is_crowded(&self) -> bool {
        let size: usize = self.paths.iter().map(|p| p.env.len()).sum();
        self.paths.len() > MAX_PATHS || self.paths.len() > 1 && size > MANY_PLACES
    }

    pub fn shrink(&mut self) {
        if self.is_crowded() {
            for p in std::mem::take(&mut self.paths) {
                self.add(Cow::Owned(p), MAX_PATHS);
            }
        }
    }
}

impl Domain for State {
    fn join(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for p in &other.paths {
            changed |= self.add(Cow::Borrowed(p), MAX_PATHS);
        }
        changed
    }

    /// Loops that keep finding new combinations get few ways, which only grow.
    fn widen(&mut self, other: &Self) -> bool {
        let before = self.paths.clone();
        for p in std::mem::take(&mut self.paths) {
            self.add(Cow::Owned(p), WIDE_PATHS);
        }
        let start = self.paths.clone();
        for p in &other.paths {
            let near = self.paths.iter().enumerate();
            let near = near.filter_map(|(i, q)| Some((q.distance(p, usize::MAX)?, i)));
            match near.min() {
                Some((d, i))
                    if d < GIVEN || self.paths.len() >= WIDE_PATHS || !self.paths[i].tells(p) =>
                {
                    self.paths[i].merge(p);
                }
                _ => self.paths.push(p.clone()),
            }
        }
        for (old, new) in start.iter().zip(&mut self.paths) {
            for (k, vals) in new.env.iter_mut() {
                if let Some(old) = old.env.get(k) {
                    *vals = grown(old, vals);
                }
            }
        }
        self.paths != before
    }

    fn forget(&mut self, var: &Place) {
        let var = Spot::from(var);
        for p in &mut self.paths {
            p.erase(var);
        }
    }
}
