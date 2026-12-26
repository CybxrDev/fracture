//! Sets of integers as sorted, disjoint, inclusive ranges.

/// A set of `i64` values. Used for what a branch edge says about a value, and
/// handy for any family that reasons about returned or accepted constants.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub struct Ranges(Vec<(i64, i64)>);

impl Ranges {
    pub fn empty() -> Self {
        Self::default()
    }

    pub fn all() -> Self {
        Ranges(vec![(i64::MIN, i64::MAX)])
    }

    pub fn single(v: i64) -> Self {
        Ranges(vec![(v, v)])
    }

    /// Builds a set from inclusive ranges in any order, overlapping or not.
    /// Ranges with `lo > hi` are ignored.
    pub fn new(parts: impl IntoIterator<Item = (i64, i64)>) -> Self {
        let mut parts: Vec<_> = parts.into_iter().filter(|(lo, hi)| lo <= hi).collect();
        parts.sort_unstable();
        let mut out: Vec<(i64, i64)> = Vec::with_capacity(parts.len());
        for (lo, hi) in parts {
            match out.last_mut() {
                Some(last) if lo <= last.1.saturating_add(1) => last.1 = last.1.max(hi),
                _ => out.push((lo, hi)),
            }
        }
        Ranges(out)
    }

    pub fn as_slice(&self) -> &[(i64, i64)] {
        &self.0
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn is_all(&self) -> bool {
        self.0 == [(i64::MIN, i64::MAX)]
    }

    pub fn contains(&self, v: i64) -> bool {
        self.0.iter().any(|&(lo, hi)| lo <= v && v <= hi)
    }

    /// True when every value of `self` is in `other`.
    pub fn is_subset(&self, other: &Ranges) -> bool {
        let inside = |&(lo, hi): &(i64, i64)| other.0.iter().any(|&(a, b)| a <= lo && hi <= b);
        self.0.iter().all(inside)
    }

    /// Whether they have a value in common.
    pub fn meets(&self, other: &Ranges) -> bool {
        let meets = |&(lo, hi): &(i64, i64)| other.0.iter().any(|&(a, b)| a <= hi && lo <= b);
        self.0.iter().any(meets)
    }

    pub fn union(&self, other: &Ranges) -> Ranges {
        if self == other {
            return self.clone();
        }
        Ranges::new(self.0.iter().chain(&other.0).copied())
    }

    pub fn intersect(&self, other: &Ranges) -> Ranges {
        let parts = self.0.iter().flat_map(|&(al, ah)| {
            let with = other.0.iter();
            with.map(move |&(bl, bh)| (al.max(bl), ah.min(bh)))
        });
        // Sorted and apart, as the ranges of both sides are.
        Ranges(parts.filter(|(lo, hi)| lo <= hi).collect())
    }

    pub fn complement(&self) -> Ranges {
        let mut out = Vec::with_capacity(self.0.len() + 1);
        let mut next = Some(i64::MIN);
        for &(lo, hi) in &self.0 {
            if let Some(n) = next {
                if n < lo {
                    out.push((n, lo - 1));
                }
            }
            next = hi.checked_add(1);
        }
        if let Some(n) = next {
            out.push((n, i64::MAX));
        }
        Ranges(out)
    }

    /// Values in `self` and not in `other`.
    pub fn minus(&self, other: &Ranges) -> Ranges {
        self.intersect(&other.complement())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn set_operations() {
        let a = Ranges::new([(5, 9), (-1, -1), (0, 2)]);
        assert_eq!(a.as_slice(), [(-1, 2), (5, 9)]);
        assert_eq!(
            a.complement().as_slice(),
            [(i64::MIN, -2), (3, 4), (10, i64::MAX)]
        );
        assert_eq!(a.complement().complement(), a);
        assert_eq!(Ranges::all().complement(), Ranges::empty());
        assert_eq!(Ranges::empty().complement(), Ranges::all());
        assert_eq!(
            a.minus(&Ranges::single(0)).as_slice(),
            [(-1, -1), (1, 2), (5, 9)]
        );
        assert!(a.meets(&Ranges::new([(3, 5)])) && !a.meets(&Ranges::new([(3, 4)])));
        assert!(Ranges::single(-1).is_subset(&a) && !Ranges::single(3).is_subset(&a));
    }
}
