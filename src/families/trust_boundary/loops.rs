//! The shape of a function's loops, and what its statements do to the
//! variables that move along with them. Nothing here knows about input.

use crate::ir::*;
use crate::program::expr::{const_int, strip_casts};
use crate::program::flow::{self, EdgeKind};
use crate::program::*;
use std::collections::BTreeSet;

/// A natural loop.
pub struct Loop {
    pub head: u32,
    pub blocks: BTreeSet<u32>,
}

/// A statement that moves `place` on or back.
pub struct Move<'a> {
    pub at: Point,
    pub place: &'a Expr,
    pub up: bool,
}

/// What a block's branch or switch looks at.
#[derive(Clone, Copy)]
pub struct Look<'a> {
    pub at: Point,
    pub lhs: &'a Expr,
    /// `None` for a switch.
    pub rhs: Option<&'a Expr>,
}

pub struct Shape<'a> {
    pub program: &'a Program,
    pub f: FnIdx,
    /// The smallest first.
    pub loops: Vec<Loop>,
    pub moves: Vec<Move<'a>>,
    pub looks: Vec<Look<'a>>,
    next: Vec<Vec<u32>>,
}

/// `x + k` as `(x, true, k)`, `x - k` as `(x, false, k)`.
fn moved(e: &Expr) -> Option<(&Expr, bool, &Expr)> {
    match strip_casts(e) {
        Expr::Bin { op, l, r } if op == "+" || op == "-" => Some((strip_casts(l), op == "+", r)),
        _ => None,
    }
}

impl<'a> Shape<'a> {
    /// `None` if nothing in the function is repeated.
    pub fn of(program: &'a Program, f: FnIdx) -> Option<Shape<'a>> {
        let func = program.func(f);
        let next: Vec<Vec<u32>> = func
            .blocks
            .iter()
            .map(|b| flow::successors(&b.term.kind))
            .collect();
        let loops = loops(func.entry, &next);
        if loops.is_empty() {
            return None;
        }
        let mut out = Shape {
            program,
            f,
            loops,
            moves: vec![],
            looks: vec![],
            next,
        };
        for (at, s) in out.stmts() {
            let StmtKind::Assign { dst, src } = &s.kind else {
                continue;
            };
            if let Some((_, up, by)) = moved(src).filter(|m| m.0 == dst) {
                // `x = x + -1` goes down.
                let down = const_int(by).is_some_and(|k| k < 0);
                let up = up != down;
                out.moves.push(Move { at, place: dst, up });
            }
        }
        for b in &func.blocks {
            let edges = flow::edges(program, f, b.id);
            let Some(e) = edges.into_iter().next() else {
                continue;
            };
            let (lhs, rhs) = match e.kind {
                EdgeKind::Cond(t) => (t.lhs, Some(t.rhs)),
                EdgeKind::Case { value, .. } => (value, None),
                EdgeKind::Always => continue,
            };
            out.looks.push(Look {
                at: e.from,
                lhs,
                rhs,
            });
        }
        Some(out)
    }

    pub fn stmts(&self) -> impl Iterator<Item = (Point, &'a Stmt)> {
        stmts(self.program, self.f)
    }

    /// The loops around a block, from the inside out.
    pub fn around(&self, block: u32) -> impl Iterator<Item = &Loop> {
        self.loops.iter().filter(move |l| l.blocks.contains(&block))
    }

    /// Whether control can get from the end of one block to the other.
    pub fn leads(&self, from: u32, to: u32) -> bool {
        let mut todo = self.next[from as usize].clone();
        let mut seen = BTreeSet::new();
        while let Some(b) = todo.pop() {
            if b == to {
                return true;
            }
            if seen.insert(b) {
                todo.extend(&self.next[b as usize]);
            }
        }
        false
    }

    /// Whether the branch at the end of the block can end the loop.
    pub fn ends(&self, l: &Loop, block: u32) -> bool {
        l.blocks.contains(&block)
            && self.next[block as usize]
                .iter()
                .any(|b| !l.blocks.contains(b))
    }

    /// Whether the loop gives `x` a value that does not depend on the one it
    /// had: every round then starts afresh.
    pub fn resets(&self, l: &Loop, x: &Expr) -> bool {
        self.stmts().any(|(at, s)| {
            let set = match &s.kind {
                StmtKind::Assign { dst, src } => dst == x && !moved(src).is_some_and(|m| m.0 == x),
                StmtKind::Call { dst: Some(d), .. } => d == x,
                _ => false,
            };
            set && l.blocks.contains(&at.block)
        })
    }

    /// How a loop moves `x`, if all it does is count: the direction.
    pub fn counts(&self, l: &Loop, x: &Expr) -> Option<bool> {
        let mut here = self.moves.iter().filter(|m| l.blocks.contains(&m.at.block));
        let first = here.find(|m| m.place == x)?;
        (!self.resets(l, x)).then_some(first.up)
    }

    /// Whether the address of a variable is taken: others may then change it.
    pub fn is_exposed(&self, x: &Expr) -> bool {
        let mut out = false;
        for b in &self.program.func(self.f).blocks {
            let stmts = b.stmts.iter().flat_map(expr::stmt_exprs);
            for e in stmts.chain(expr::term_expr(&b.term)) {
                expr::walk(e, &mut |y| {
                    out |= matches!(y, Expr::Addr { e } if **e == *x);
                });
            }
        }
        out
    }

    /// What a temporary was set to earlier in the same block, else `e`.
    pub fn behind<'e>(&self, at: Point, e: &'e Expr) -> &'e Expr
    where
        'a: 'e,
    {
        let e = strip_casts(e);
        let Expr::Var {
            scope: Scope::Temp, ..
        } = e
        else {
            return e;
        };
        let program: &'a Program = self.program;
        let before = program.block(at).stmts.iter().take(at.stmt as usize);
        let set = before.rev().find_map(|s| match &s.kind {
            StmtKind::Assign { dst, src } if dst == e => Some(strip_casts(src)),
            _ => None,
        });
        set.unwrap_or(e)
    }
}

pub fn stmts(program: &Program, f: FnIdx) -> impl Iterator<Item = (Point, &Stmt)> {
    program.func(f).blocks.iter().flat_map(move |b| {
        let point = move |stmt| Point {
            func: f,
            block: b.id,
            stmt,
        };
        (0u32..).map(point).zip(&b.stmts)
    })
}

/// Whether a value is computed from one of the variables. What lies in memory
/// that they lead to is something else.
pub fn is_about(e: &Expr, vars: &[&Expr]) -> bool {
    if vars.contains(&e) {
        return true;
    }
    match e {
        Expr::Bin { l, r, .. } => is_about(l, vars) || is_about(r, vars),
        Expr::Un { e, .. } | Expr::Cast { e, .. } => is_about(e, vars),
        Expr::Addr { e } => match &**e {
            Expr::Index { base, idx } => is_about(base, vars) || is_about(idx, vars),
            _ => false,
        },
        _ => false,
    }
}

/// The natural loops of a graph, the smallest first. Two that share a head
/// are one.
fn loops(entry: u32, next: &[Vec<u32>]) -> Vec<Loop> {
    // Blocks in reverse postorder.
    let mut order: Vec<u32> = vec![];
    let mut seen = vec![false; next.len()];
    let mut stack = vec![(entry, 0)];
    seen[entry as usize] = true;
    while let Some((b, i)) = stack.pop() {
        match next[b as usize].get(i) {
            Some(&s) => {
                stack.push((b, i + 1));
                if !std::mem::replace(&mut seen[s as usize], true) {
                    stack.push((s, 0));
                }
            }
            None => order.push(b),
        }
    }
    order.reverse();
    let mut place = vec![usize::MAX; next.len()];
    for (i, b) in order.iter().enumerate() {
        place[*b as usize] = i;
    }
    let mut before: Vec<Vec<usize>> = vec![vec![]; order.len()];
    for (i, b) in order.iter().enumerate() {
        for s in &next[*b as usize] {
            before[place[*s as usize]].push(i);
        }
    }
    // Immediate dominators, by position in that order.
    let mut dom = vec![usize::MAX; order.len()];
    dom[0] = 0;
    let mut changed = true;
    while changed {
        changed = false;
        for i in 1..order.len() {
            let known = before[i].iter().copied().filter(|p| dom[*p] != usize::MAX);
            let new = known.reduce(|mut a, mut b| {
                while a != b {
                    while a > b {
                        a = dom[a];
                    }
                    while b > a {
                        b = dom[b];
                    }
                }
                a
            });
            if let Some(new) = new.filter(|n| dom[i] != *n) {
                dom[i] = new;
                changed = true;
            }
        }
    }
    let dominates = |a: usize, mut b: usize| {
        while b > a {
            b = dom[b];
        }
        a == b
    };
    let mut out = vec![];
    for (head, into) in before.iter().enumerate() {
        let mut todo: Vec<usize> = into
            .iter()
            .copied()
            .filter(|b| dominates(head, *b))
            .collect();
        if todo.is_empty() {
            continue;
        }
        let mut blocks = BTreeSet::from([order[head]]);
        while let Some(b) = todo.pop() {
            if blocks.insert(order[b]) {
                todo.extend(&before[b]);
            }
        }
        out.push(Loop {
            head: order[head],
            blocks,
        });
    }
    out.sort_by_key(|l| (l.blocks.len(), l.head));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nested_loops_come_from_the_inside_out() {
        // 0 -> 1 -> 2 <-> 3, 2 -> 1, 1 -> 4
        let next = [vec![1], vec![2, 4], vec![3, 1], vec![2], vec![]];
        let found = loops(0, &next);
        let all: Vec<_> = found.iter().map(|l| (l.head, l.blocks.len())).collect();
        assert_eq!(all, [(2, 2), (1, 3)]);
        assert!(loops(0, &[vec![1, 2], vec![2], vec![]]).is_empty());
    }
}
