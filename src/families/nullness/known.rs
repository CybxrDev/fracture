//! Whether a caller had reason to know that a result is not NULL.
//!
//! `strchr(s, ':')` is NULL only if `s` has no colon. After
//! `strncmp(s, "unix:", 5) == 0` the caller knows it has. We cannot prove
//! that, but it is common, and code that has just looked at the very data the
//! result points into is rarely surprised by it. A lookup in some table is
//! different: looking at the key says nothing about the table.

use crate::ir::*;
use crate::program::expr::{const_int, strip_casts, term_expr, walk};
use crate::program::flow::successors;
use crate::program::*;
use std::collections::BTreeSet;

/// Whether `target`, called at `call`, returns a pointer into an argument,
/// and all arguments that matter had their content tested on the way there.
pub fn content_was_tested(program: &Program, call: Point, target: &FnRef) -> bool {
    let Some(c) = program.call(call) else {
        return false;
    };
    let Some(into) = points_into(program, target) else {
        return false;
    };
    let mut places = vec![];
    for (i, a) in c.args.iter().enumerate() {
        match Place::of(strip_casts(a)) {
            Some(p) => places.push(p),
            None if i as u32 == into || const_int(a).is_none() => return false,
            None => {}
        }
    }
    let func = program.func(call.func);
    places.iter().all(|p| {
        (0..func.blocks.len() as u32).any(|b| {
            b != call.block && tests_content(&func.blocks[b as usize], p) && unavoidable(func, b, call.block)
        })
    })
}

/// The argument the result of `f` points into.
fn points_into(program: &Program, f: &FnRef) -> Option<u32> {
    let Some(g) = f.def() else {
        let m = program.model(f)?;
        return m.flows.iter().find(|d| d.to.is_none()).map(|d| d.from);
    };
    let func = program.func(g);
    let mut into = BTreeSet::new();
    for b in &func.blocks {
        let TermKind::Return { value: Some(v) } = &b.term.kind else {
            continue;
        };
        if const_int(v) == Some(0) {
            continue;
        }
        // Any other value, such as a local found in a loop, may be anything.
        let mut root = None;
        walk(v, &mut |e| {
            if let (None, Expr::Var { scope, name }) = (&root, e) {
                root = Some((*scope, name));
            }
        });
        let (Scope::Param, name) = root? else {
            return None;
        };
        into.insert(program.param_index(g, name)?);
    }
    (into.len() == 1).then(|| into.into_iter().next())?
}

/// Whether the block branches on something read through `p`, or on what a
/// function says about it. Testing the pointer itself does not count.
fn tests_content(b: &Block, p: &Place) -> bool {
    let is_test = matches!(b.term.kind, TermKind::Branch { .. } | TermKind::Switch { .. });
    let Some(cond) = term_expr(&b.term).filter(|_| is_test) else {
        return false;
    };
    let mut derived: BTreeSet<Place> = BTreeSet::new();
    let tells = |e: &Expr, derived: &BTreeSet<Place>| {
        let mut found = false;
        walk(e, &mut |e| {
            found |= Place::of(e).is_some_and(|q| {
                derived.contains(&q) || q.strip_prefix(p).is_some_and(|rest| !rest.is_empty())
            });
        });
        found
    };
    for s in &b.stmts {
        let (dst, telling) = match &s.kind {
            StmtKind::Assign { dst, src } => (Some(dst), tells(src, &derived)),
            StmtKind::Call { dst, args, .. } => {
                let about = |a: &Expr| Place::of(strip_casts(a)).as_ref() == Some(p);
                (dst.as_ref(), args.iter().any(about))
            }
            _ => continue,
        };
        if let Some(d) = dst.and_then(Place::of) {
            if telling {
                derived.insert(d);
            } else {
                derived.remove(&d);
            }
        }
    }
    tells(cond, &derived)
}

/// Whether every way to block `to` goes through block `by`.
fn unavoidable(f: &Function, by: u32, to: u32) -> bool {
    let mut seen = BTreeSet::from([by]);
    let mut todo = vec![f.entry];
    while let Some(b) = todo.pop() {
        if b == to {
            return false;
        }
        if seen.insert(b) {
            todo.extend(successors(&f.blocks[b as usize].term.kind));
        }
    }
    true
}
