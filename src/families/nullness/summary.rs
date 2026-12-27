//! What callers need to know about a function: how it returns NULL, and which
//! parameters it dereferences unchecked. Of many ways only the best are kept.

use crate::families::NEEDS_FAILURE;
use crate::program::models::NullKind;
use crate::program::*;
use std::rc::Rc;

/// What callers need to know about a function.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Summary {
    /// The ways it returns NULL that matter: none is worse in every respect
    /// than another.
    pub null: Vec<Rc<Why>>,
    /// Running out of memory is one of them, whether kept or not.
    pub allocates: bool,
    /// Some returned value could not be judged.
    pub unsure: bool,
    /// By parameter index: unchecked dereferences of that parameter, chosen
    /// like `null`.
    pub needs: Vec<Vec<Rc<Need>>>,
}

/// How many ways are kept. More only helps projects with many programs.
const MAX_WAYS: usize = 4;
/// Longer chains of calls are not followed.
pub const MAX_STEPS: u32 = 32;
/// Each step beyond the first few makes a finding less certain.
pub const STEP: f64 = 0.95;

impl Summary {
    /// Ways to return NULL in one of these programs, best first.
    pub fn null_in<'s>(&'s self, programs: &'s ProgramSet) -> impl Iterator<Item = &'s Rc<Why>> {
        self.null.iter().filter(|w| w.programs.meets(programs))
    }

    /// Dereferences of parameter `i` in one of these programs, best first.
    pub fn needs_in<'s>(
        &'s self,
        i: u32,
        programs: &'s ProgramSet,
    ) -> impl Iterator<Item = &'s Rc<Need>> {
        let needs = self.needs.get(i as usize).into_iter().flatten();
        needs.filter(|n| n.programs.meets(programs))
    }
}

/// A way for the function containing `at` to return NULL.
#[derive(Debug, Clone, PartialEq)]
pub struct Why {
    pub kind: NullKind,
    pub at: Point,
    /// The callee whose result is returned, if NULL comes from there.
    pub via: Option<FnRef>,
    /// How that callee does it, if it is part of the project.
    pub next: Option<Rc<Why>>,
    /// Of the whole chain, as are the next two.
    pub confidence: f64,
    pub steps: u32,
    pub programs: ProgramSet,
}

/// An unchecked dereference of parameter `param` of the function containing
/// `at`.
#[derive(Debug, Clone, PartialEq)]
pub struct Need {
    pub param: u32,
    pub at: Point,
    /// It is passed on to a callee, which dereferences it.
    pub next: Option<Rc<Need>>,
    pub conditional: bool,
    pub confidence: f64,
    pub steps: u32,
    pub programs: ProgramSet,
}

impl Need {
    /// Where the dereference really happens.
    pub fn origin(&self) -> &Need {
        self.next.as_ref().map_or(self, |n| n.origin())
    }
}

/// Something of which only the best examples are kept.
pub trait Way {
    fn score(&self) -> f64;
    fn programs(&self) -> &ProgramSet;
    /// Not to be given up for a better score.
    fn rank(&self) -> NullKind;
}

impl Way for Why {
    fn score(&self) -> f64 {
        kind_factor(self.kind) * self.confidence * STEP.powi(self.steps as i32)
    }
    fn programs(&self) -> &ProgramSet {
        &self.programs
    }
    fn rank(&self) -> NullKind {
        self.kind
    }
}

impl Way for Need {
    fn score(&self) -> f64 {
        let certain = if self.conditional { CONDITIONAL } else { 1.0 };
        certain * self.confidence * STEP.powi(self.steps as i32)
    }
    fn programs(&self) -> &ProgramSet {
        &self.programs
    }
    fn rank(&self) -> NullKind {
        NullKind::Never
    }
}

/// Adds a way unless a better one exists for all its programs. The first of
/// equals stays, so that results do not change by chance.
pub fn keep<W: Way>(ways: &mut Vec<Rc<W>>, new: W) {
    let beats = |a: &W, b: &W| {
        a.score() >= b.score() && a.rank() >= b.rank() && b.programs().is_subset(a.programs())
    };
    if new.programs().is_empty() || ways.iter().any(|w| beats(w, &new)) {
        return;
    }
    ways.retain(|w| !beats(&new, w));
    let at = ways.partition_point(|w| w.score() >= new.score());
    ways.insert(at, Rc::new(new));
    ways.truncate(MAX_WAYS);
}

/// Factor for a dereference that some runs of the function avoid.
pub const CONDITIONAL: f64 = 0.75;

pub fn kind_factor(kind: NullKind) -> f64 {
    match kind {
        NullKind::Never => 0.0,
        NullKind::Allocation => 0.45,
        NullKind::Extreme => 0.6,
        NullKind::Failure => 0.9 * NEEDS_FAILURE,
        NullKind::Ordinary => 0.9,
    }
}
