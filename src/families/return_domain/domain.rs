//! What a function returns and which of it means failure: its [`Domain`]. Also
//! the sets of integers this family talks about, and text for them.

use crate::program::{FnRef, Point, ProgramSet, Ranges};
use std::collections::BTreeMap;

pub fn negatives() -> Ranges {
    Ranges::new([(i64::MIN, -1)])
}

pub fn positives() -> Ranges {
    Ranges::new([(1, i64::MAX)])
}

pub fn non_negatives() -> Ranges {
    Ranges::new([(0, i64::MAX)])
}

pub fn overlap(a: &Ranges, b: &Ranges) -> bool {
    a.meets(b)
}

/// One value stands for a set in messages and questions: the one nearest 0.
pub fn sample(r: &Ranges) -> i64 {
    let near = |&(lo, hi): &(i64, i64)| if hi < 0 { hi } else { lo.max(0) };
    let all = r.as_slice().iter().map(near);
    all.min_by_key(|v| v.unsigned_abs()).unwrap_or(0)
}

/// Some values a function returns, all from one place.
#[derive(Debug, Clone, PartialEq)]
pub struct Item {
    pub vals: Ranges,
    /// Where the value is chosen: the return, or the assignment of a constant
    /// to the variable returned.
    pub at: Point,
    /// The return.
    pub ret: Point,
    /// The callee whose result this is.
    pub via: Option<FnRef>,
    /// Only returned after something failed.
    pub error: bool,
    /// Of the whole chain of calls it comes through, as are the next two.
    pub confidence: f64,
    pub steps: u32,
    pub programs: ProgramSet,
    /// Only returned if these parameters, by index, have one of these values.
    pub given: Given,
}

pub type Given = BTreeMap<usize, Ranges>;

impl Item {
    /// Whether a call with these arguments can return it. Arguments that are
    /// missing may be anything.
    pub fn possible(&self, args: &[Ranges]) -> bool {
        let mut given = self.given.iter();
        given.all(|(i, r)| args.get(*i).is_none_or(|a| a.is_empty() || overlap(a, r)))
    }

    /// Also returned under other conditions: only what both need remains.
    fn also_given(&mut self, other: &Given) {
        self.given.retain(|i, r| {
            let both = other.get(i).map(|o| r.union(o));
            *r = both.unwrap_or_else(Ranges::all);
            !r.is_all()
        });
    }
}

/// What a function returns and what it means.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Domain {
    /// Empty for library functions.
    pub items: Vec<Item>,
    pub fail: Ranges,
    /// Positive values returned after failures by a function that otherwise
    /// uses negative ones. Often a deliberate third outcome.
    pub odd: Ranges,
    /// Known values that do not mean failure.
    pub ok: Ranges,
    /// It may return other values too.
    pub unsure: bool,
    /// Returns less, equal or greater, like `strcmp`.
    pub ordering: bool,
    /// The normal outcome is 0, so positive values are something special.
    pub zero_is_normal: bool,
}

impl Domain {
    pub fn may_succeed_with(&self, set: &Ranges) -> bool {
        overlap(&self.ok, set) || self.unsure && overlap(set, &non_negatives())
    }

    /// Whether it answers yes or no, apart from failures.
    pub fn is_verdict(&self) -> bool {
        let answers = Ranges::new([(0, 1)]);
        !self.unsure && self.ok.contains(1) && self.ok.is_subset(&answers)
    }

    /// Failure values whose set is open-ended ("some negative number").
    pub fn is_vague(set: &Ranges) -> bool {
        set.as_slice()
            .iter()
            .any(|(lo, hi)| hi.abs_diff(*lo) > 4096)
    }

    /// The most certain way to return `v` in one of these programs, if called
    /// with these arguments.
    pub fn item(&self, v: i64, programs: &ProgramSet, args: &[Ranges]) -> Option<&Item> {
        let with = self.items.iter().filter(|i| i.possible(args));
        let with = with.filter(|i| i.vals.contains(v) && i.programs.meets(programs));
        with.reduce(|a, b| {
            let better = (b.error, b.confidence, a.steps)
                .partial_cmp(&(a.error, a.confidence, b.steps))
                .expect("finite");
            if better.is_gt() {
                b
            } else {
                a
            }
        })
    }

    /// Failure values that can come back in one of these programs from a call
    /// with these arguments.
    pub fn failures_in(&self, programs: &ProgramSet, args: &[Ranges]) -> Ranges {
        let bad = self.fail.union(&self.odd);
        if self.items.is_empty() {
            return bad;
        }
        let here = self.items.iter();
        let here = here.filter(|i| i.programs.meets(programs) && i.possible(args));
        let all = here.fold(Ranges::empty(), |all, i| all.union(&i.vals));
        bad.intersect(&all)
    }
}

impl Domain {
    pub fn add(&mut self, new: Item) {
        if new.programs.is_empty() {
            return;
        }
        let same = |i: &&mut Item| (i.at, &i.via, i.error) == (new.at, &new.via, new.error);
        for old in self.items.iter_mut().filter(same) {
            let covers = old.confidence >= new.confidence
                && old.steps <= new.steps
                && new.programs.is_subset(&old.programs);
            if covers && new.vals.is_subset(&old.vals) {
                old.also_given(&new.given);
                return;
            }
            // Equally good apart from the length of the way.
            if (old.confidence, &old.programs) == (new.confidence, &new.programs) {
                old.also_given(&new.given);
                old.vals = old.vals.union(&new.vals);
                old.steps = old.steps.min(new.steps);
                return;
            }
        }
        self.items.push(new);
    }

    /// Adds values of unknown origin. Only their sign can be known.
    pub fn add_unknown(
        &mut self,
        vals: Ranges,
        at: Point,
        error: bool,
        programs: &ProgramSet,
        unknown_at: &mut Option<Point>,
    ) {
        if overlap(&vals, &negatives()) && overlap(&vals, &non_negatives()) {
            self.unsure = true;
            *unknown_at = Some(at);
        } else {
            self.add(Item {
                vals,
                at,
                ret: at,
                via: None,
                error,
                confidence: 1.0,
                steps: 0,
                programs: programs.clone(),
                given: Given::new(),
            });
        }
    }
}

/// Text for a set of integers: `-3 or -1`, `a negative value`.
pub fn describe(r: &Ranges) -> String {
    let mut parts = vec![];
    let slice = r.as_slice();
    if *r == negatives() {
        return "a negative value".into();
    }
    if let [(i64::MIN, a), rest @ ..] = slice {
        // The holes in "negative": `r < 0` without what was handled.
        if rest.iter().all(|(_, hi)| *hi < 0) {
            let holes = negatives().minus(r);
            return match *a < -1 && !holes.is_empty() {
                true => format!("a negative value other than {}", describe(&holes)),
                false => format!("{a} or less"),
            };
        }
    }
    for &(lo, hi) in slice {
        match (lo, hi) {
            (i64::MIN, i64::MAX) => parts.push("any value".into()),
            (i64::MIN, hi) => parts.push(format!("{hi} or less")),
            (lo, i64::MAX) => parts.push(format!("{lo} or more")),
            _ if hi.abs_diff(lo) < 3 => parts.extend((lo..=hi).map(|v| v.to_string())),
            _ => parts.push(format!("{lo} to {hi}")),
        }
    }
    if slice.iter().all(|(_, hi)| *hi < 0) {
        parts.reverse();
    }
    match parts.len() {
        0 => "nothing".into(),
        1 => parts.remove(0),
        7.. => format!("{} or other values", parts[..6].join(", ")),
        n => format!("{} or {}", parts[..n - 1].join(", "), parts[n - 1]),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sets_read_as_text() {
        assert_eq!(describe(&negatives()), "a negative value");
        assert_eq!(describe(&Ranges::new([(-3, -2), (-9, -9)])), "-2, -3 or -9");
        let other = negatives().minus(&Ranges::single(-1));
        assert_eq!(describe(&other), "a negative value other than -1");
        assert_eq!(describe(&Ranges::new([(1, 1), (5, 5)])), "1 or 5");
    }
}
