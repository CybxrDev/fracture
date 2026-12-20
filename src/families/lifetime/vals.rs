//! Interned lists of values. States are copied and compared all the time and
//! mostly hold the same few lists, so each distinct list is stored once.

use super::memory::Val;
use std::cell::RefCell;
use std::collections::HashSet;
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::ops::Deref;

/// The values one place may hold. Cheap to copy and compare. Lists live until
/// the program ends; a scan of a large project makes some ten thousands.
#[derive(Debug, Clone, Copy)]
pub struct Vals(&'static List);

#[derive(Debug, PartialEq, Eq)]
struct List {
    vals: Box<[Val]>,
    dead: bool,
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

/// Fast, and good enough for small keys that nobody chooses on purpose.
#[derive(Default)]
struct Mix(u64);

impl Hasher for Mix {
    fn write(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.write_u64(u64::from(*b));
        }
    }

    fn write_u32(&mut self, n: u32) {
        self.write_u64(n.into());
    }

    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }

    fn write_isize(&mut self, n: isize) {
        self.write_u64(n as u64);
    }

    fn write_i64(&mut self, n: i64) {
        self.write_u64(n as u64);
    }

    fn finish(&self) -> u64 {
        // The table uses the top bits and the bottom ones.
        self.0 ^ self.0 >> 32
    }
}

thread_local! {
    static ALL: RefCell<HashSet<&'static List, BuildHasherDefault<Mix>>> = RefCell::default();
}

impl From<&[Val]> for Vals {
    fn from(vals: &[Val]) -> Vals {
        ALL.with_borrow_mut(|all| {
            if let Some(known) = all.get(vals) {
                return Vals(known);
            }
            let new: &'static List = Box::leak(Box::new(List {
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

    pub fn all(self) -> &'static [Val] {
        &self.0.vals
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
