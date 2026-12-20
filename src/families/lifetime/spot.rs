//! Interned [`Place`]s. This family keeps many of them per path and compares
//! them all the time, so each is a number here.

use crate::program::{Place, Proj, Root};
use std::cell::RefCell;
use std::collections::HashMap;
use std::fmt;

/// A [`Place`], cheap to copy and compare. Ordered by first mention, which is
/// deterministic because the analysis is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Spot(u32);

#[derive(Clone, Copy)]
struct Info {
    parent: Option<Spot>,
    root: Kind,
    len: u16,
    derefs: u16,
    /// The last step is a dereference.
    deref: bool,
    precise: bool,
    indexed: bool,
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
    /// The variable, or the last step.
    names: Vec<Result<Root, Proj>>,
    roots: HashMap<Root, Spot>,
    steps: HashMap<(Spot, Proj), Spot>,
}

thread_local! {
    static ALL: RefCell<Interner> = RefCell::default();
}

/// Reads "#block.stmt.part".
fn parse_made_by(r: &Root) -> Option<(u32, u32)> {
    let Root::Temp(n) = r else { return None };
    let mut parts = n.strip_prefix('#')?.split('.');
    Some((parts.next()?.parse().ok()?, parts.next()?.parse().ok()?))
}

impl From<&Place> for Spot {
    fn from(p: &Place) -> Spot {
        let root = Spot::var(p.root.clone());
        p.path.iter().fold(root, |s, step| s.then(step.clone()))
    }
}

impl Spot {
    pub fn var(root: Root) -> Spot {
        ALL.with_borrow_mut(|all| {
            if let Some(s) = all.roots.get(&root) {
                return *s;
            }
            let new = Spot(all.infos.len() as u32);
            all.infos.push(Info {
                parent: None,
                root: match root {
                    Root::Param(_) => Kind::Param,
                    Root::Local(_) => Kind::Local,
                    Root::Temp(_) => Kind::Temp,
                    Root::Global(_) => Kind::Global,
                },
                len: 0,
                derefs: 0,
                deref: false,
                precise: true,
                indexed: false,
                has_parts: false,
                made_by: parse_made_by(&root),
            });
            all.names.push(Ok(root.clone()));
            all.roots.insert(root, new);
            new
        })
    }

    pub fn then(self, step: Proj) -> Spot {
        ALL.with_borrow_mut(|all| {
            let key = (self, step);
            if let Some(s) = all.steps.get(&key) {
                return *s;
            }
            let new = Spot(all.infos.len() as u32);
            let up = all.infos[self.0 as usize];
            let deref = key.1 == Proj::Deref;
            all.infos[self.0 as usize].has_parts |= !deref;
            all.infos.push(Info {
                parent: Some(self),
                len: up.len + 1,
                derefs: up.derefs + u16::from(deref),
                deref,
                precise: up.precise && key.1 != Proj::Index(None),
                indexed: up.indexed || matches!(key.1, Proj::Index(_)),
                has_parts: false,
                ..up
            });
            all.names.push(Err(key.1.clone()));
            all.steps.insert(key, new);
            new
        })
    }

    fn info(self) -> Info {
        ALL.with_borrow(|all| all.infos[self.0 as usize])
    }

    pub fn kind(self) -> Kind {
        self.info().root
    }

    /// Without the last step.
    pub fn parent(self) -> Option<Spot> {
        self.info().parent
    }

    /// The last step.
    pub fn last(self) -> Option<Proj> {
        ALL.with_borrow(|all| all.names[self.0 as usize].as_ref().err().cloned())
    }

    pub fn is_var(self) -> bool {
        self.info().len == 0
    }

    pub fn len(self) -> usize {
        self.info().len.into()
    }

    pub fn derefs(self) -> usize {
        self.info().derefs.into()
    }

    /// Whether the last step follows a pointer.
    pub fn ends_in_deref(self) -> bool {
        self.info().deref
    }

    /// See [`Place::is_precise`].
    pub fn is_precise(self) -> bool {
        self.info().precise
    }

    /// Whether other places may overlap this one.
    pub fn may_overlap(self) -> bool {
        let info = self.info();
        info.indexed || info.has_parts
    }

    pub fn is_global(self) -> bool {
        self.kind() == Kind::Global
    }

    /// For the made-up places standing for the result of a statement: its
    /// block and number.
    pub fn made_by(self) -> Option<(u32, u32)> {
        self.info().made_by
    }

    /// This place and those it is part of, longest first.
    pub fn prefixes(self) -> impl Iterator<Item = Spot> {
        std::iter::successors(Some(self), |s| s.parent())
    }

    /// The variable it starts from.
    pub fn root(self) -> Spot {
        self.prefixes().last().expect("starts with itself")
    }

    /// Whether this is `other`, or reached through it.
    pub fn starts_with(self, other: Spot) -> bool {
        self.prefixes().any(|s| s == other)
    }

    /// The pointer to the block of memory this is in.
    pub fn block(self) -> Option<Spot> {
        self.prefixes().find(|s| s.ends_in_deref())?.parent()
    }

    pub fn place(self) -> Place {
        ALL.with_borrow(|all| {
            let mut path = vec![];
            let mut cur = self;
            loop {
                match &all.names[cur.0 as usize] {
                    Err(step) => path.push(step.clone()),
                    Ok(root) => {
                        path.reverse();
                        return Place {
                            root: root.clone(),
                            path,
                        };
                    }
                }
                cur = all.infos[cur.0 as usize].parent.expect("not a root");
            }
        })
    }
}

impl fmt::Display for Spot {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        self.place().fmt(f)
    }
}
