//! Interned lists of values. States are copied and compared all the time and
//! mostly hold the same few lists, so each distinct list is stored once.

use super::memory::{Sym, Val};
use super::spot::Spot;
use crate::program::{Fast, Ranges};
use std::cell::RefCell;
use std::collections::HashSet;
use std::hash::{Hash, Hasher};
use std::ops::Deref;

/// The values one place may hold. Cheap to copy and compare. Lists live until
/// the program ends; a scan of a large project makes some ten thousands.
#[derive(Debug, Clone, Copy)]
pub struct Vals(&'static List);

#[derive(Debug, PartialEq, Eq)]
struct List {
    vals: Box<[Val]>,
    dead: bool,
    /// The blocks they point into, without duplicates.
    blocks: Box<[Spot]>,
    /// The results of statements they start from, without duplicates.
    results: Box<[Spot]>,
    /// Those statements, by block and number.
    makers: Box<[(u32, u32)]>,
}

impl Hash for List {
    fn hash<H: Hasher>(&self, h: &mut H) {
        self.vals.hash(h);
    }
}

impl std::borrow::Borrow<[Val]> for &'static List {
    fn borrow(&self) -> &[Val] {
        &self.vals
    }
}

thread_local! {
    static ALL: RefCell<HashSet<&'static List, Fast>> = RefCell::default();
    static RANGES: RefCell<HashSet<&'static Ranges, Fast>> = RefCell::default();
}

impl From<&[Val]> for Vals {
    fn from(vals: &[Val]) -> Vals {
        ALL.with_borrow_mut(|all| {
            if let Some(known) = all.get(vals) {
                return Vals(known);
            }
            let mut blocks: Vec<Spot> = vec![];
            for b in vals.iter().filter_map(Val::block) {
                if !blocks.contains(&b) {
                    blocks.push(b);
                }
            }
            let mut results: Vec<Spot> = vec![];
            for v in vals {
                if let Sym::At(p) | Sym::Addr(p) = v.sym {
                    if p.is_made() && !results.contains(&p.root()) {
                        results.push(p.root());
                    }
                }
            }
            let new: &'static List = Box::leak(Box::new(List {
                makers: results.iter().filter_map(|r| r.made_by()).collect(),
                results: results.into(),
                blocks: blocks.into(),
                vals: vals.into(),
                dead: vals.iter().any(|v| v.dead.is_some()),
            }));
            all.insert(new);
            Vals(new)
        })
    }
}

impl From<Vec<Val>> for Vals {
    fn from(vals: Vec<Val>) -> Vals {
        vals[..].into()
    }
}

impl From<Val> for Vals {
    fn from(v: Val) -> Vals {
        std::slice::from_ref(&v).into()
    }
}

impl Vals {
    /// Whether one of them points to freed memory.
    pub fn any_dead(self) -> bool {
        self.0.dead
    }

    /// The blocks they may point into.
    pub fn blocks(self) -> &'static [Spot] {
        &self.0.blocks
    }

    /// The results of statements they are or lead on from.
    pub fn results(self) -> &'static [Spot] {
        &self.0.results
    }

    /// The statements whose results they are or lead on from, by block and
    /// number.
    pub fn makers(self) -> &'static [(u32, u32)] {
        &self.0.makers
    }

    /// Changes the values for which `change` returns another one.
    pub fn map(&mut self, change: impl Fn(&Val) -> Option<Val>) -> bool {
        if !self.iter().any(|v| change(v).is_some()) {
            return false;
        }
        let new: Vec<Val> = self.iter().map(|v| change(v).unwrap_or(*v)).collect();
        *self = new.into();
        true
    }
}

impl Deref for Vals {
    type Target = [Val];

    fn deref(&self) -> &[Val] {
        &self.0.vals
    }
}

impl PartialEq for Vals {
    fn eq(&self, other: &Vals) -> bool {
        std::ptr::eq(self.0, other.0)
    }
}

impl Eq for Vals {}

/// Interned [`Ranges`], for the same reason.
#[derive(Debug, Clone, Copy)]
pub struct Limits(&'static Ranges);

impl From<Ranges> for Limits {
    fn from(r: Ranges) -> Limits {
        RANGES.with_borrow_mut(|all| {
            if let Some(known) = all.get(&r) {
                return Limits(known);
            }
            let new: &'static Ranges = Box::leak(Box::new(r));
            all.insert(new);
            Limits(new)
        })
    }
}

impl Limits {
    pub fn ranges(self) -> &'static Ranges {
        self.0
    }
}

impl Deref for Limits {
    type Target = Ranges;

    fn deref(&self) -> &Ranges {
        self.0
    }
}

impl PartialEq for Limits {
    fn eq(&self, other: &Limits) -> bool {
        std::ptr::eq(self.0, other.0)
    }
}

impl Eq for Limits {}
