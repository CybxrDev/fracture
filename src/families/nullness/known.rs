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
    let tested = |p: &Place| {
        (0..func.blocks.len() as u32).any(|b| {
            b != call.block
                && tests_content(&func.blocks[b as usize], p)
                && unavoidable(func, b, call.block)
        })
    };
    places
        .iter()
        .all(|p| tested(p) || copied_from(program, call, p).is_some_and(|q| tested(&q)))
}

/// The string that the variable `p` holds a copy of at `at`, if that is all
/// it is ever set to.
fn copied_from(program: &Program, at: Point, p: &Place) -> Option<Place> {
    let func = program.func(at.func);
    let mut found = None;
    for (b, block) in (0u32..).zip(&func.blocks) {
        for (stmt, s) in (0u32..).zip(&block.stmts) {
            let dst = match &s.kind {
                StmtKind::Assign { dst, .. } => Some(dst),
                StmtKind::Call { dst, .. } => dst.as_ref(),
                _ => None,
            };
            if dst.and_then(Place::of).as_ref() != Some(p) {
                continue;
            }
            let here = Point {
                func: at.func,
                block: b,
                stmt,
            };
            let before = match b == at.block {
                true => stmt < at.stmt,
                false => unavoidable(func, b, at.block),
            };
            if found.is_some() || !before {
                return None;
            }
            let c = program.call(here)?;
            let mut callees = program.calls().site(here)?.callees();
            let i = copies(program, &callees.next()?.func)?;
            if callees.next().is_some() {
                return None;
            }
            found = Some(Place::of(strip_casts(c.args.get(i as usize)?))?);
        }
    }
    found
}

/// The parameter whose content `f` returns a copy of, as `strdup` does.
fn copies(program: &Program, f: &FnRef) -> Option<u32> {
    let Some(g) = f.def() else {
        let m = program.model(f).filter(|m| !m.allocates.is_empty())?;
        return m.flows.iter().find(|d| d.to.is_none()).map(|d| d.from);
    };
    let func = program.func(g);
    let returned: Vec<Place> = func
        .blocks
        .iter()
        .filter_map(|b| match &b.term.kind {
            TermKind::Return { value: Some(v) } => Place::of(strip_casts(v)),
            _ => None,
        })
        .collect();
    for (b, block) in (0u32..).zip(&func.blocks) {
        for (stmt, s) in (0u32..).zip(&block.stmts) {
            let StmtKind::Call { dst, args, .. } = &s.kind else {
                continue;
            };
            let at = Point {
                func: g,
                block: b,
                stmt,
            };
            let callee = program.calls().site(at).and_then(|x| x.callees().next());
            let Some(m) = callee.and_then(|t| program.model(&t.func)) else {
                continue;
            };
            let place = |i: u32| Place::of(strip_casts(args.get(i as usize)?));
            for flow in &m.flows {
                let Some(to) = flow.to.and_then(place) else {
                    continue;
                };
                let result = dst.as_ref().and_then(Place::of);
                let out =
                    |r: &Place| *r == to || m.returns_arg == flow.to && result.as_ref() == Some(r);
                let Some(Place {
                    root: Root::Param(n),
                    path,
                }) = place(flow.from)
                else {
                    continue;
                };
                if path.is_empty() && !returned.is_empty() && returned.iter().all(out) {
                    return program.param_index(g, &n);
                }
            }
        }
    }
    None
}

/// Comparisons `a == b` that must have held on every way to `at`.
pub fn equal_before(func: &Function, at: Point) -> Vec<(&Expr, &Expr, u32)> {
    let mut out = vec![];
    for (b, block) in (0u32..).zip(&func.blocks) {
        let TermKind::Branch { cond, then, els } = &block.term.kind else {
            continue;
        };
        let Expr::Bin { op, l, r } = strip_casts(cond) else {
            continue;
        };
        let (held, other) = match op.as_str() {
            "==" => (*then, *els),
            "!=" => (*els, *then),
            _ => continue,
        };
        // The other way must come back to the comparison first.
        if held != other
            && unavoidable(func, b, at.block)
            && b != at.block
            && between(func, other, b, at.block)
        {
            out.push((&**l, &**r, b));
        }
    }
    out
}

/// Whether what the pointers in `e` lead to was looked at on the way to block
/// `to`: for `c->buf->pos`, something else in `c->buf`.
pub fn object_was_tested(func: &Function, e: &Expr, to: u32) -> bool {
    let mut objects = vec![];
    if let Expr::Field { base, .. } = strip_casts(e) {
        if let Expr::Deref { e } = &**base {
            objects.extend(Place::of(e));
        }
    }
    objects.iter().any(|p| {
        (0..func.blocks.len() as u32).any(|b| {
            b != to && tests_content(&func.blocks[b as usize], p) && unavoidable(func, b, to)
        })
    })
}

/// The same for an object by its name: something in it was looked at.
pub fn content_of_was_tested(func: &Function, object: &Place, to: u32) -> bool {
    (0..func.blocks.len() as u32).any(|b| {
        b != to && tests_content(&func.blocks[b as usize], object) && unavoidable(func, b, to)
    })
}

/// Whether an integer passed to `target`, such as an index, was tested on the
/// way to `call`. The function then has no reason to refuse it.
pub fn index_was_tested(program: &Program, call: Point, target: &FnRef) -> bool {
    let Some(c) = program.call(call).filter(|_| target.def().is_some()) else {
        return false;
    };
    let func = program.func(call.func);
    let tested = |p: &Place| {
        (0..func.blocks.len() as u32).any(|b| {
            let term = &func.blocks[b as usize].term;
            let is_test = matches!(term.kind, TermKind::Branch { .. } | TermKind::Switch { .. });
            let mut named = false;
            if let Some(cond) = term_expr(term).filter(|_| is_test && b != call.block) {
                walk(cond, &mut |e| named |= Place::of(e).as_ref() == Some(p));
            }
            named && unavoidable(func, b, call.block)
        })
    };
    c.args.iter().any(|a| {
        let is_int = program
            .type_of(call.func, a)
            .is_some_and(|t| t.kind == TyKind::Int);
        is_int && Place::of(strip_casts(a)).is_some_and(|p| tested(&p))
    })
}

/// Whether the same function is called again with the same arguments, one of
/// them an object, and that result is checked before `used`. Objects that hand
/// things out often keep failing once they have failed, so that checking the
/// last result is enough.
pub fn repeated_and_checked(
    program: &Program,
    call: Point,
    used: Point,
    target: &FnRef,
    checked: &BTreeSet<Point>,
) -> bool {
    let Some(c) = program.call(call).filter(|_| target.def().is_some()) else {
        return false;
    };
    let pointer = |e: &Expr| {
        let ty = program.type_of(call.func, e);
        Place::of(strip_casts(e)).is_some() && ty.is_some_and(|t| t.kind == TyKind::Ptr)
    };
    if !c.args.iter().any(pointer) {
        return false;
    }
    let func = program.func(call.func);
    program.calls().callers(target).iter().any(|again| {
        if again.func != call.func || *again == call || !checked.contains(again) {
            return false;
        }
        if program.call(*again).is_none_or(|a| a.args != c.args) {
            return false;
        }
        if again.block == call.block {
            // The test comes at the end of the block.
            return again.stmt > call.stmt && used.block != call.block;
        }
        successors(&func.blocks[call.block as usize].term.kind)
            .into_iter()
            .all(|from| from == again.block || between(func, from, again.block, used.block))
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
    let is_test = matches!(
        b.term.kind,
        TermKind::Branch { .. } | TermKind::Switch { .. }
    );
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
    between(f, f.entry, by, to)
}

/// Whether every way from block `from` to block `to` goes through `by`.
fn between(f: &Function, from: u32, by: u32, to: u32) -> bool {
    let mut seen = BTreeSet::from([by]);
    let mut todo = vec![from];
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
