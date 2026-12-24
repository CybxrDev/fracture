//! A handler that raises a flag, so that what it calls leaves out or puts off
//! what is not safe:
//!
//! ```c
//! void on_signal(int sig) { in_handler = 1; report("signal"); in_handler = 0; }
//! void report(const char *s) { if (in_handler) { queue(s); return; } puts(s); }
//! ```

use crate::ir::*;
use crate::program::expr::{const_int, strip_casts};
use crate::program::flow::{edges, successors};
use crate::program::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

type Flags<'a> = BTreeSet<&'a str>;

/// The flag one handler raises.
pub(super) struct Guard<'a> {
    program: &'a Program,
    /// Raised at each of `calls`: one, or none.
    flags: Flags<'a>,
    /// Calls the handler itself makes while they are raised.
    calls: BTreeSet<Point>,
}

fn global(e: &Expr) -> Option<&str> {
    match strip_casts(e) {
        Expr::Var {
            scope: Scope::Global,
            name,
        } => Some(name),
        _ => None,
    }
}

/// The global a statement writes, and whether that raises it.
fn written(s: &Stmt) -> Option<(&str, bool)> {
    match &s.kind {
        StmtKind::Assign { dst, src } => {
            Some((global(dst)?, const_int(src).is_some_and(|v| v != 0)))
        }
        StmtKind::Call { dst, .. } => Some((global(dst.as_ref()?)?, false)),
        _ => None,
    }
}

impl<'a> Guard<'a> {
    pub fn new(program: &'a Program, handler: FnIdx) -> Guard<'a> {
        let func = program.func(handler);
        let stmts = |f: FnIdx| program.func(f).blocks.iter().flat_map(|b| &b.stmts);
        let raised = stmts(handler).filter_map(written).filter(|w| w.1);
        let all: Flags = raised.map(|w| w.0).collect();
        let mut out = Guard {
            program,
            flags: Flags::new(),
            calls: BTreeSet::new(),
        };
        if all.is_empty() || func.blocks.is_empty() {
            return out;
        }
        // What a call may write itself.
        let lost = |at: Point| {
            let mut lost = Flags::new();
            let targets = program
                .calls()
                .site(at)
                .into_iter()
                .flat_map(|s| &s.targets);
            for g in targets.filter_map(|t| t.func.def()) {
                let reach = program.calls().reach(g, |_, _| true);
                for f in reach.functions().filter_map(FnRef::def).chain([g]) {
                    lost.extend(stmts(f).filter_map(written).map(|w| w.0));
                }
            }
            lost
        };
        let mut lost_at: HashMap<Point, Flags> = HashMap::new();
        let mut at_call: BTreeMap<Point, Flags> = BTreeMap::new();
        let mut start = BTreeMap::from([(func.entry, Flags::new())]);
        let mut todo = vec![func.entry];
        while let Some(block) = todo.pop() {
            let mut now = start[&block].clone();
            let b = &func.blocks[block as usize];
            for (s, stmt) in b.stmts.iter().zip(0..) {
                let at = Point {
                    func: handler,
                    block,
                    stmt,
                };
                if program.call(at).is_some() {
                    let lost = lost_at.entry(at).or_insert_with(|| lost(at));
                    now.retain(|f| !lost.contains(f));
                    at_call.insert(at, now.clone());
                }
                match written(s) {
                    Some((f, true)) => now.insert(f),
                    Some((f, false)) => now.remove(f),
                    None => false,
                };
            }
            for next in successors(&b.term.kind) {
                let new = match start.get(&next) {
                    None => now.clone(),
                    Some(old) => old.intersection(&now).copied().collect(),
                };
                if start.get(&next) != Some(&new) {
                    start.insert(next, new);
                    todo.push(next);
                }
            }
        }
        // Handlers also set globals to tell others what happened. The flag is
        // one that is lowered again, or else the one raised for most calls.
        let lowered = |f: &str| stmts(handler).filter_map(written).any(|w| w == (f, false));
        let during = |f: &str| at_call.values().filter(|a| a.contains(f)).count();
        if let Some(flag) = all.into_iter().max_by_key(|f| (lowered(f), during(f))) {
            at_call.retain(|_, a| a.contains(flag));
            out.calls = at_call.into_keys().collect();
            out.flags.insert(flag);
        }
        out
    }

    /// Whether the handler makes this call with the flags raised.
    pub fn covers(&self, at: Point) -> bool {
        self.calls.contains(&at)
    }

    /// Blocks that can run after `from` with the flags raised, without
    /// entering `without`.
    fn blocks(&self, f: FnIdx, from: u32, without: Option<u32>) -> HashSet<u32> {
        let mut seen = HashSet::new();
        let mut todo = vec![from];
        while let Some(b) = todo.pop() {
            if Some(b) == without || !seen.insert(b) {
                continue;
            }
            for e in edges(self.program, f, b) {
                if self.raised(&e) != Some(false) {
                    todo.push(e.to);
                }
            }
        }
        seen
    }

    /// Whether an edge is only taken with a flag raised, or only without.
    fn raised(&self, e: &flow::Edge) -> Option<bool> {
        let (value, allowed) = e.values()?;
        let flag = global(value)?;
        if !self.flags.contains(flag) {
            return None;
        }
        match (allowed.contains(0), allowed.as_slice()) {
            (false, _) => Some(true),
            (true, [(0, 0)]) => Some(false),
            _ => None,
        }
    }

    /// The blocks of `f` that can run while the flags are raised.
    pub fn open(&self, f: FnIdx) -> HashSet<u32> {
        self.blocks(f, self.program.func(f).entry, None)
    }

    /// Whether a raised flag lets `at.func` return without the call at `at`,
    /// which it makes in any case if the flag is not raised.
    pub fn puts_off(&self, at: Point) -> bool {
        let func = self.program.func(at.func);
        let returns = |from: u32| {
            let run = self.blocks(at.func, from, Some(at.block));
            run.iter().any(|b| {
                let term = &func.blocks[*b as usize].term.kind;
                matches!(term, TermKind::Return { .. })
            })
        };
        (0..func.blocks.len() as u32).any(|b| {
            let both = edges(self.program, at.func, b);
            let way = |raised| both.iter().find(|e| self.raised(e) == Some(raised));
            match (way(true), way(false)) {
                (Some(yes), Some(no)) => returns(yes.to) && !returns(no.to),
                _ => false,
            }
        })
    }
}
