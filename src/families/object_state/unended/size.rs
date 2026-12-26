//! Numbers of bytes as sums of things that are not known, so that `n + 1` can
//! be compared with `n`.

use crate::program::Place;
use std::collections::BTreeMap;

/// Something with a value that is not known here.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Atom {
    Place(Place),
    /// The length of the string stored there.
    Length(Place),
    /// Any other expression: its text and what it reads.
    Text(String, Vec<Place>),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Default)]
pub struct Size {
    pub plus: i64,
    pub terms: BTreeMap<Atom, i64>,
}

/// Longer sums are given up.
const MAX_TERMS: usize = 4;

impl Size {
    pub fn constant(plus: i64) -> Size {
        Size {
            plus,
            terms: BTreeMap::new(),
        }
    }

    pub fn of(a: Atom) -> Size {
        Size {
            plus: 0,
            terms: BTreeMap::from([(a, 1)]),
        }
    }

    pub fn known(&self) -> Option<i64> {
        self.terms.is_empty().then_some(self.plus)
    }

    /// `self + factor * other`
    pub fn add(&self, other: &Size, factor: i64) -> Option<Size> {
        let mut out = self.clone();
        out.plus = out.plus.checked_add(other.plus.checked_mul(factor)?)?;
        for (a, n) in &other.terms {
            let slot = out.terms.entry(a.clone()).or_default();
            *slot = slot.checked_add(n.checked_mul(factor)?)?;
        }
        out.terms.retain(|_, n| *n != 0);
        (out.terms.len() <= MAX_TERMS).then_some(out)
    }

    pub fn times(&self, other: &Size) -> Option<Size> {
        match (self.known(), other.known()) {
            (Some(k), _) => Size::default().add(other, k),
            (_, Some(k)) => Size::default().add(self, k),
            _ => None,
        }
    }

    /// `self - other`, if that is a number.
    pub fn minus(&self, other: &Size) -> Option<i64> {
        self.add(other, -1)?.known()
    }

    pub fn places(&self) -> impl Iterator<Item = &Place> {
        self.terms.keys().flat_map(|a| match a {
            Atom::Place(p) | Atom::Length(p) => std::slice::from_ref(p),
            Atom::Text(_, all) => &all[..],
        })
    }

    /// The same sum with places named differently; `None` if one has no name.
    pub fn renamed(&self, to: impl Fn(&Atom) -> Option<Size>) -> Option<Size> {
        let start = Size::constant(self.plus);
        self.terms
            .iter()
            .try_fold(start, |sum, (a, n)| sum.add(&to(a)?, *n))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::Root;

    #[test]
    fn sums_compare_if_the_unknown_parts_cancel() {
        let n = |s: &str| Size::of(Atom::Place(Place::var(Root::Local(s.into()))));
        let more = n("n").add(&Size::constant(1), 1).unwrap();
        assert_eq!(more.minus(&n("n")), Some(1));
        assert_eq!(more.minus(&n("m")), None);
        let twice = n("n").times(&Size::constant(2)).unwrap();
        assert_eq!(twice.minus(&n("n").add(&n("n"), 1).unwrap()), Some(0));
        assert_eq!(n("n").times(&n("m")), None);
    }
}
