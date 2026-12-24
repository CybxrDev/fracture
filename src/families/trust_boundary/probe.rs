//! Questions about values at certain places, answered while
//! [`super::taint`] passes by.

use super::taint::Taint;
use super::value::{Abs, State};
use crate::ir::Expr;
use crate::program::Point;
use std::collections::{BTreeMap, HashMap};

#[derive(Default)]
pub struct Probe {
    wanted: HashMap<Point, Vec<Expr>>,
    found: BTreeMap<(Point, usize), Abs>,
}

impl Probe {
    pub fn want(&mut self, at: Point, e: Option<&Expr>) {
        let Some(e) = e else { return };
        let all = self.wanted.entry(at).or_default();
        if !all.contains(e) {
            all.push(e.clone());
        }
    }

    /// Called with the state before every statement, again whenever a
    /// function is analysed again: the last answer counts.
    pub fn pass(&mut self, t: &Taint, at: Point, st: &State) {
        for (i, e) in self.wanted.get(&at).into_iter().flatten().enumerate() {
            self.found.insert((at, i), t.eval(at, e, st));
        }
    }

    /// `None` if the place is never reached.
    pub fn get(&self, at: Point, e: &Expr) -> Option<&Abs> {
        let i = self.wanted.get(&at)?.iter().position(|x| x == e)?;
        self.found.get(&(at, i))
    }

    pub fn answers(&self) -> impl Iterator<Item = (Point, &Abs)> {
        self.found.iter().map(|((at, _), a)| (*at, a))
    }
}
