//! Which units form which program.
//!
//! A project often builds several programs, and each may define the same
//! function its own way. A [`Recipe`] says what a program is linked from.
//! Archives are treated as a linker does: only members that define something
//! still missing are taken. Without recipes, every unit that defines `main`
//! starts a program and takes what it needs from the other units.

use crate::ir::Unit;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Arc;

/// What one program is linked from. Units are named by source file.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Recipe {
    pub name: String,
    /// Always part of the program.
    pub objects: Vec<String>,
    /// Archives, in link order.
    pub pools: Vec<Vec<String>>,
    /// Something it was linked from is unknown.
    pub open: bool,
}

/// A set of programs. Units that belong to no known program are compatible
/// with all of them.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
pub struct ProgramSet(Arc<[u64]>);

impl ProgramSet {
    fn of(words: usize, bits: impl IntoIterator<Item = usize>) -> ProgramSet {
        let mut set = vec![0; words];
        for b in bits {
            set[b / 64] |= 1 << (b % 64);
        }
        ProgramSet(set.into())
    }

    fn zip(&self, other: &ProgramSet, f: impl Fn(u64, u64) -> u64) -> ProgramSet {
        if self == other {
            return self.clone();
        }
        ProgramSet(
            self.0
                .iter()
                .zip(&*other.0)
                .map(|(a, b)| f(*a, *b))
                .collect(),
        )
    }

    pub fn intersect(&self, other: &ProgramSet) -> ProgramSet {
        self.zip(other, |a, b| a & b)
    }

    pub fn union(&self, other: &ProgramSet) -> ProgramSet {
        self.zip(other, |a, b| a | b)
    }

    /// Whether some program has both.
    pub fn meets(&self, other: &ProgramSet) -> bool {
        self.0.iter().zip(&*other.0).any(|(a, b)| a & b != 0)
    }

    pub fn is_subset(&self, other: &ProgramSet) -> bool {
        self.0.iter().zip(&*other.0).all(|(a, b)| a & !b == 0)
    }

    pub fn is_empty(&self) -> bool {
        self.0.iter().all(|w| *w == 0)
    }

    /// False if this includes a unit that no known program uses.
    pub fn is_known(&self) -> bool {
        self.0.first().is_some_and(|w| w & 1 == 0)
    }
}

/// The names a unit shares with others.
#[derive(Debug, Default)]
pub(super) struct Symbols {
    file: String,
    defines: Vec<String>,
    needs: Vec<String>,
}

impl Symbols {
    pub(super) fn of(u: &Unit) -> Symbols {
        let functions = u.functions.iter().filter(|f| !f.internal);
        let shared = u.globals.iter().filter(|g| !g.id.contains("::"));
        let (declared, defined): (Vec<_>, Vec<_>) = shared.partition(|g| g.is_extern);
        Symbols {
            file: u.file.clone(),
            defines: functions
                .map(|f| f.id.clone())
                .chain(defined.into_iter().map(|g| g.id.clone()))
                .collect(),
            needs: (u.decls.iter().map(|d| d.name.clone()))
                .chain(declared.into_iter().map(|g| g.id.clone()))
                .collect(),
        }
    }
}

/// One program being linked.
struct Linking<'a> {
    units: &'a [Symbols],
    taken: BTreeSet<usize>,
    defined: HashSet<&'a str>,
    missing: BTreeSet<&'a str>,
}

impl<'a> Linking<'a> {
    fn take(&mut self, u: usize) {
        if !self.taken.insert(u) {
            return;
        }
        for d in &self.units[u].defines {
            self.missing.remove(d.as_str());
            self.defined.insert(d);
        }
        for n in &self.units[u].needs {
            if !self.defined.contains(n.as_str()) {
                self.missing.insert(n);
            }
        }
    }

    /// Takes the first definition of everything missing, as a linker does
    /// with archives.
    fn add_from_archives(&mut self, pools: &[Definers<'a>]) {
        loop {
            let first = |n: &&str| pools.iter().find_map(|p| p.get(n)?.first().copied());
            let Some(u) = self.missing.iter().find_map(first) else {
                return;
            };
            self.take(u);
        }
    }

    /// Takes what is missing from units in no particular order. If several
    /// could be meant, all are taken, but only once the certain ones are in.
    fn add_from_anywhere(&mut self, pool: &Definers<'a>) {
        loop {
            let mut found = self.missing.iter().filter_map(|n| pool.get(n));
            let first = found.next();
            let certain = first.into_iter().chain(found).find(|d| d.len() == 1);
            let Some(units) = certain.or(first) else {
                return;
            };
            units.iter().for_each(|u| self.take(*u));
        }
    }
}

/// Units defining a name, in order.
type Definers<'a> = HashMap<&'a str, Vec<usize>>;

fn definers<'a>(units: &'a [Symbols], of: impl IntoIterator<Item = usize>) -> Definers<'a> {
    let mut out = Definers::new();
    for u in of {
        for d in &units[u].defines {
            out.entry(d).or_default().push(u);
        }
    }
    out
}

/// The programs each unit belongs to.
pub(super) fn assign(units: &[Symbols], recipes: &[Recipe]) -> Vec<ProgramSet> {
    let mut by_file: HashMap<&str, Vec<usize>> = HashMap::new();
    for (i, u) in units.iter().enumerate() {
        by_file.entry(&u.file).or_default().push(i);
    }
    let find = |files: &[String]| {
        let found = files.iter().filter_map(|f| by_file.get(f.as_str()));
        found.flatten().copied().collect::<Vec<usize>>()
    };
    let (mains, others): (Vec<usize>, Vec<usize>) =
        (0..units.len()).partition(|u| units[*u].defines.iter().any(|d| d == "main"));
    let rest = definers(units, others);
    let empty = || Linking {
        units,
        taken: BTreeSet::new(),
        defined: HashSet::new(),
        missing: BTreeSet::new(),
    };

    let mut programs = vec![];
    for r in recipes {
        let mut l = empty();
        find(&r.objects).into_iter().for_each(|u| l.take(u));
        if l.taken.is_empty() {
            // Only archives: `main` comes from one of them.
            l.missing.insert("main");
        }
        let pools: Vec<_> = r.pools.iter().map(|p| definers(units, find(p))).collect();
        l.add_from_archives(&pools);
        if r.open {
            l.add_from_anywhere(&rest);
        }
        programs.push(l.taken);
    }
    if recipes.is_empty() {
        for m in mains {
            let mut l = empty();
            l.take(m);
            l.add_from_anywhere(&rest);
            programs.push(l.taken);
        }
    }

    // Bit 0 is for units in no program, which also have all other bits.
    let bits = programs.len() + 1;
    let words = bits.div_ceil(64);
    let mut of: Vec<Vec<usize>> = vec![vec![]; units.len()];
    for (p, taken) in programs.iter().enumerate() {
        taken.iter().for_each(|u| of[*u].push(p + 1));
    }
    let everywhere = ProgramSet::of(words, 0..bits);
    of.into_iter()
        .map(|p| match p.is_empty() {
            true => everywhere.clone(),
            false => ProgramSet::of(words, p),
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unit(file: &str, defines: &str, needs: &str) -> Symbols {
        let names = |s: &str| s.split_whitespace().map(String::from).collect();
        Symbols {
            file: file.into(),
            defines: names(defines),
            needs: names(needs),
        }
    }

    /// Two programs, `a` and `b`, that share `lib` and each have a `die`.
    fn project() -> Vec<Symbols> {
        vec![
            unit("a", "main", "work die_a"),
            unit("b", "main die", "work"),
            unit("lib", "work", "die"),
            unit("die_a", "die die_a", ""),
            unit("spare", "spare", "die"),
        ]
    }

    fn together(sets: &[ProgramSet], a: usize, b: usize) -> bool {
        sets[a].meets(&sets[b])
    }

    #[test]
    fn programs_are_inferred_from_main() {
        let sets = assign(&project(), &[]);
        assert!(!together(&sets, 0, 1));
        assert!(together(&sets, 0, 2) && together(&sets, 1, 2));
        assert!(together(&sets, 0, 3) && !together(&sets, 1, 3));
        // In no program, so it could be used by any.
        assert!((0..4).all(|u| together(&sets, 4, u)));
    }

    #[test]
    fn names_defined_twice_wait_for_the_certain_ones() {
        let mut units = project();
        units[0].needs = vec!["die".into(), "work".into(), "die_a".into()];
        units.push(unit("die_c", "die", ""));
        let sets = assign(&units, &[]);
        assert!(!sets[5].is_known(), "die_a was needed anyway");
        units[0].needs.pop();
        let sets = assign(&units, &[]);
        assert!(sets[5].is_known() && together(&sets, 0, 3) && together(&sets, 0, 5));
    }

    #[test]
    fn recipes_take_needed_archive_members_only() {
        let names = |s: &str| s.split_whitespace().map(String::from).collect::<Vec<_>>();
        let recipe = |object: &str, open| Recipe {
            name: object.into(),
            objects: names(object),
            pools: vec![names("lib spare"), names("die_a")],
            open,
        };
        let units = project();
        let sets = assign(&units, &[recipe("a", false), recipe("b", false)]);
        assert!(!together(&sets, 1, 3), "b has its own");
        assert!(together(&sets, 0, 3) && together(&sets, 0, 2));
        // A missing archive is made up for by the other units.
        let mut open = recipe("a", true);
        open.pools.clear();
        let sets = assign(&units, &[open, recipe("b", false)]);
        assert!(together(&sets, 0, 2) && !together(&sets, 0, 1));
    }

    #[test]
    fn libraries_without_programs_are_one_world() {
        let sets = assign(&project()[2..], &[]);
        assert!(!sets[0].is_empty() && together(&sets, 0, 1));
    }
}
