//! Interned [`Place`]s. This family keeps many of them per path and compares
//! them all the time, so each is a number here.

use super::vals::Fast;
use crate::program::{Place, Proj, Root};
use std::cell::RefCell;
use std::collections::HashMap;
use std::fmt;

/// A [`Place`], cheap to copy and compare. Ordered by first mention, which is
/// deterministic because the analysis is.
///
/// The upper half is the number. The lower half repeats what is asked most
/// often about a place, so that answering needs no lookup; see [`Bits`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Spot(u64);

/// Layout of the lower half: 2 bits kind, 4 flags, 10 bits dereferences, 16
/// bits steps.
struct Bits;

impl Bits {
    /// The last step is a dereference.
    const DEREF: u64 = 1 << 2;
    const PRECISE: u64 = 1 << 3;
    const INDEXED: u64 = 1 << 4;
    /// Starts from the result of a statement.
    const MADE: u64 = 1 << 5;
    const DEREFS: u32 = 6;
    const MAX_DEREFS: u64 = 0x3ff;
    const LEN: u32 = 16;
    const MAX_LEN: u64 = 0xffff;
}

/// A step from one place to another, cheap to copy and compare.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Step(u32);

/// What does not fit into a [`Spot`].
#[derive(Clone, Copy)]
struct Info {
    parent: Option<Spot>,
    /// The variable it starts from.
    root: Spot,
    /// The pointer to the block of memory this is in.
    block: Option<Spot>,
    /// The last step; `None` for variables.
    step: Option<Step>,
    /// Some place inside this one, without following a pointer, was named.
    has_parts: bool,
    made_by: Option<(u32, u32)>,
}

/// What kind of variable a place starts from.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Param,
    Local,
    Temp,
    Global,
}

#[derive(Default)]
struct Interner {
    infos: Vec<Info>,
    roots: HashMap<Root, Spot, Fast>,
    /// The variables, by the number of their spot.
    root_names: HashMap<u32, Root, Fast>,
    steps: Vec<Proj>,
    step_ids: HashMap<Proj, Step, Fast>,
    next: HashMap<(Spot, Step), Spot, Fast>,
    results: HashMap<(u32, u32, u32), Spot, Fast>,
}

impl Interner {
    fn step(&mut self, p: Proj) -> Step {
        if let Some(s) = self.step_ids.get(&p) {
            return *s;
        }
        let new = Step(self.steps.len() as u32);
        self.steps.push(p.clone());
        self.step_ids.insert(p, new);
        new
    }

    fn info(&self, s: Spot) -> &Info {
        &self.infos[s.index()]
    }
}

thread_local! {
    static ALL: RefCell<Interner> = RefCell::new({
        let mut all = Interner::default();
        assert_eq!(all.step(Proj::Deref), Step::DEREF);
        assert_eq!(all.step(Proj::Index(None)), Step::SOMEWHERE);
        all
    });
}

/// Reads "#block.stmt.part".
fn parse_made_by(r: &Root) -> Option<(u32, u32)> {
    let Root::Temp(n) = r else { return None };
    let mut parts = n.strip_prefix('#')?.split('.');
    Some((parts.next()?.parse().ok()?, parts.next()?.parse().ok()?))
}

impl Step {
    pub const DEREF: Step = Step(0);
    /// To an unknown element.
    pub const SOMEWHERE: Step = Step(1);

    pub fn of(p: Proj) -> Step {
        ALL.with_borrow_mut(|all| all.step(p))
    }

    pub fn proj(self) -> Proj {
        ALL.with_borrow(|all| all.steps[self.0 as usize].clone())
    }
}

impl From<&Place> for Spot {
    fn from(p: &Place) -> Spot {
        let root = Spot::var(p.root.clone());
        p.path.iter().fold(root, |s, step| s.then(step.clone()))
    }
}

impl Spot {
    fn index(self) -> usize {
        (self.0 >> 32) as usize
    }

    fn has(self, flag: u64) -> bool {
        self.0 & flag != 0
    }

    pub fn var(root: Root) -> Spot {
        ALL.with_borrow_mut(|all| {
            if let Some(s) = all.roots.get(&root) {
                return *s;
            }
            let kind = match root {
                Root::Param(_) => Kind::Param,
                Root::Local(_) => Kind::Local,
                Root::Temp(_) => Kind::Temp,
                Root::Global(_) => Kind::Global,
            };
            let made_by = parse_made_by(&root);
            let id = all.infos.len() as u32;
            let made = if made_by.is_some() { Bits::MADE } else { 0 };
            let new = Spot(u64::from(id) << 32 | kind as u64 | Bits::PRECISE | made);
            all.infos.push(Info {
                parent: None,
                root: new,
                block: None,
                step: None,
                has_parts: false,
                made_by,
            });
            all.root_names.insert(id, root.clone());
            all.roots.insert(root, new);
            new
        })
    }

    /// The made-up variable "#block.stmt.part".
    pub fn result(key: (u32, u32, u32)) -> Spot {
        if let Some(s) = ALL.with_borrow(|all| all.results.get(&key).copied()) {
            return s;
        }
        let name = format!("#{}.{}.{}", key.0, key.1, key.2);
        let new = Spot::var(Root::Temp(name.into()));
        ALL.with_borrow_mut(|all| all.results.insert(key, new));
        new
    }

    pub fn then(self, p: Proj) -> Spot {
        self.step(Step::of(p))
    }

    /// Like [`then`](Self::then).
    pub fn step(self, step: Step) -> Spot {
        ALL.with_borrow_mut(|all| {
            if let Some(s) = all.next.get(&(self, step)) {
                return *s;
            }
            let p = &all.steps[step.0 as usize];
            let deref = *p == Proj::Deref;
            let mut flags = self.0 & (Bits::PRECISE | Bits::INDEXED | Bits::MADE | 3);
            if deref {
                flags |= Bits::DEREF;
            }
            if let Proj::Index(i) = p {
                flags |= Bits::INDEXED;
                if i.is_none() {
                    flags &= !Bits::PRECISE;
                }
            }
            let len = (self.len() as u64 + 1).min(Bits::MAX_LEN);
            let derefs = (self.derefs() as u64 + u64::from(deref)).min(Bits::MAX_DEREFS);
            let id = all.infos.len() as u64;
            let new = Spot(id << 32 | len << Bits::LEN | derefs << Bits::DEREFS | flags);
            all.infos[self.index()].has_parts |= !deref;
            let up = *all.info(self);
            all.infos.push(Info {
                parent: Some(self),
                block: if deref { Some(self) } else { up.block },
                step: Some(step),
                has_parts: false,
                ..up
            });
            all.next.insert((self, step), new);
            new
        })
    }

    fn info(self) -> Info {
        ALL.with_borrow(|all| *all.info(self))
    }

    pub fn kind(self) -> Kind {
        match self.0 & 3 {
            0 => Kind::Param,
            1 => Kind::Local,
            2 => Kind::Temp,
            _ => Kind::Global,
        }
    }

    /// Without the last step.
    pub fn parent(self) -> Option<Spot> {
        if self.is_var() {
            return None;
        }
        self.info().parent
    }

    /// The last step.
    pub fn last(self) -> Option<Proj> {
        self.last_step().map(Step::proj)
    }

    pub fn last_step(self) -> Option<Step> {
        if self.is_var() {
            return None;
        }
        self.info().step
    }

    pub fn is_var(self) -> bool {
        self.len() == 0
    }

    pub fn len(self) -> usize {
        (self.0 >> Bits::LEN & Bits::MAX_LEN) as usize
    }

    pub fn derefs(self) -> usize {
        (self.0 >> Bits::DEREFS & Bits::MAX_DEREFS) as usize
    }

    /// Whether the last step follows a pointer.
    pub fn ends_in_deref(self) -> bool {
        self.has(Bits::DEREF)
    }

    /// See [`Place::is_precise`].
    pub fn is_precise(self) -> bool {
        self.has(Bits::PRECISE)
    }

    /// Whether some step goes to an element.
    pub fn is_indexed(self) -> bool {
        self.has(Bits::INDEXED)
    }

    /// Whether the last step goes to an element.
    pub fn ends_in_index(self) -> bool {
        self.is_indexed() && matches!(self.last(), Some(Proj::Index(_)))
    }

    /// Whether other places may overlap this one.
    pub fn may_overlap(self) -> bool {
        self.is_indexed() || self.info().has_parts
    }

    pub fn is_global(self) -> bool {
        self.kind() == Kind::Global
    }

    /// Whether it starts from the result of a statement.
    pub fn is_made(self) -> bool {
        self.has(Bits::MADE)
    }

    /// For the made-up places standing for the result of a statement: its
    /// block and number.
    pub fn made_by(self) -> Option<(u32, u32)> {
        if !self.is_made() {
            return None;
        }
        self.info().made_by
    }

    /// This place and those it is part of, longest first.
    pub fn prefixes(self) -> impl Iterator<Item = Spot> {
        std::iter::successors(Some(self), |s| s.parent())
    }

    /// The variable it starts from.
    pub fn root(self) -> Spot {
        if self.is_var() {
            return self;
        }
        self.info().root
    }

    /// The prefix with this many steps; there must be that many.
    pub fn prefix(self, len: usize) -> Spot {
        if self.len() == len {
            return self;
        }
        ALL.with_borrow(|all| {
            let mut s = self;
            while s.len() > len {
                s = all.info(s).parent.expect("has steps left");
            }
            s
        })
    }

    /// Whether this may be `other`, which has as many steps: the same but for
    /// indexes that are not known.
    pub fn may_be(self, other: Spot) -> bool {
        if self == other {
            return true;
        }
        // Without an index in both, only the same steps match.
        if !self.is_indexed() || !other.is_indexed() {
            return false;
        }
        ALL.with_borrow(|all| {
            let (mut a, mut b) = (all.info(self), all.info(other));
            if a.root != b.root {
                return false;
            }
            while let (Some(x), Some(y)) = (a.step, b.step) {
                let index = |s: Step| matches!(all.steps[s.0 as usize], Proj::Index(_));
                let any = x == Step::SOMEWHERE || y == Step::SOMEWHERE;
                if x != y && !(any && index(x) && index(y)) {
                    return false;
                }
                let (Some(p), Some(q)) = (a.parent, b.parent) else {
                    break;
                };
                if p == q {
                    return true;
                }
                (a, b) = (all.info(p), all.info(q));
            }
            true
        })
    }

    /// Whether this is `other`, or reached through it.
    pub fn starts_with(self, other: Spot) -> bool {
        // Kind and dereferences tell most of them apart.
        self.len() >= other.len()
            && self.derefs() >= other.derefs()
            && self.0 & 3 == other.0 & 3
            && self.prefix(other.len()) == other
    }

    /// The pointer to the block of memory this is in.
    pub fn block(self) -> Option<Spot> {
        if self.derefs() == 0 {
            return None;
        }
        self.info().block
    }

    pub fn place(self) -> Place {
        ALL.with_borrow(|all| {
            let mut path = vec![];
            let mut info = all.info(self);
            while let (Some(step), Some(parent)) = (info.step, info.parent) {
                path.push(all.steps[step.0 as usize].clone());
                info = all.info(parent);
            }
            path.reverse();
            Place {
                root: all.root_names[&(info.root.index() as u32)].clone(),
                path,
            }
        })
    }
}

impl fmt::Debug for Spot {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{self}")
    }
}

impl fmt::Display for Spot {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        self.place().fmt(f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn field(name: &str) -> Proj {
        Proj::Field {
            record: "r".into(),
            name: name.into(),
        }
    }

    #[test]
    fn a_spot_tells_the_same_as_its_place() {
        let p = Spot::var(Root::Param("p".into()));
        let steps = [Proj::Deref, field("a"), Proj::Index(None), Proj::Deref];
        let whole = steps.iter().fold(p, |s, step| s.then(step.clone()));
        assert_eq!(whole.place().path, steps);
        assert_eq!((whole.len(), whole.derefs()), (4, 2));
        assert!(whole.ends_in_deref() && whole.is_indexed() && !whole.is_precise());
        assert!(p.is_var() && p.is_precise() && !p.is_made());
        assert_eq!((whole.root(), whole.block()), (p, whole.parent()));
        assert_eq!(whole.prefix(1).block(), Some(p));
        assert!(whole.starts_with(whole.prefix(2)) && !whole.prefix(2).starts_with(whole));
        assert_eq!(Spot::from(&whole.place()), whole);
    }

    #[test]
    fn results_are_named_after_their_statement() {
        let s = Spot::result((3, 4, 1));
        assert_eq!(s, Spot::var(Root::Temp("#3.4.1".into())));
        assert_eq!(s.then(Proj::Deref).made_by(), Some((3, 4)));
    }

    #[test]
    fn unknown_indexes_match_any() {
        let at = |i| {
            let a = Spot::var(Root::Local("a".into()));
            a.then(Proj::Index(i)).then(field("f"))
        };
        assert!(at(None).may_be(at(Some(1))) && at(Some(1)).may_be(at(None)));
        assert!(at(Some(1)).may_be(at(Some(1))) && !at(Some(1)).may_be(at(Some(2))));
        let other = Spot::var(Root::Local("b".into())).then(Proj::Index(None));
        assert!(!at(None).may_be(other.then(field("f"))));
        assert!(!at(None).may_be(other.prefix(0).then(field("f")).then(field("f"))));
    }
}
