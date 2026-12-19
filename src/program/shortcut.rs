//! Shortcuts around tests whose outcome the path already decides.
//!
//! `LOCK(l)` is often `check((lock(l) == 0 ? OK : FAILED) == OK)`. FIR sets a
//! variable on two paths, joins them, and tests the variable. At the join
//! every analysis forgets which path it was on. When a block does nothing but
//! test a variable, and a block that leads there has just set it to a
//! constant, that block can go straight to the right side. This is exact: the
//! program does the same, only the join is gone.

use super::expr::const_int;
use crate::ir::*;

/// Chains of such tests are short. The limit only guards against cycles.
const MAX_STEPS: usize = 8;

pub fn apply(f: &mut Function) {
    for b in 0..f.blocks.len() {
        let TermKind::Goto { mut to } = f.blocks[b].term.kind else {
            continue;
        };
        for _ in 0..MAX_STEPS {
            match next(f, b, to) {
                Some(n) if n != to => to = n,
                _ => break,
            }
        }
        f.blocks[b].term.kind = TermKind::Goto { to };
    }
}

/// Where control goes from the test in block `at`, coming from block `from`.
fn next(f: &Function, from: usize, at: u32) -> Option<u32> {
    let test = f.blocks.get(at as usize)?;
    if !test.stmts.is_empty() {
        return None;
    }
    match &test.term.kind {
        TermKind::Branch { cond, then, els } => {
            let known = value(cond, &f.blocks[from].stmts)?;
            Some(if known != 0 { *then } else { *els })
        }
        TermKind::Switch {
            value: v,
            cases,
            default,
        } => {
            let known = value(v, &f.blocks[from].stmts)?;
            let case = cases.iter().find(|c| c.lo <= known && known <= c.hi);
            Some(case.map_or(*default, |c| c.to))
        }
        _ => None,
    }
}

/// The value of `e` after `stmts`, if they decide it.
fn value(e: &Expr, stmts: &[Stmt]) -> Option<i64> {
    match e {
        Expr::Var { scope, name } if *scope != Scope::Global => assigned(name, *scope, stmts),
        Expr::Cast { ty, e } => fits(value(e, stmts)?, ty),
        Expr::Un { op, e } if op == "!" => Some((value(e, stmts)? == 0) as i64),
        Expr::Bin { op, l, r } => {
            let (l, r) = (value(l, stmts)?, value(r, stmts)?);
            // Sign does not matter for equality, nor for small numbers.
            let ordered = l >= 0 && r >= 0;
            Some(match op.as_str() {
                "==" => l == r,
                "!=" => l != r,
                "<" if ordered => l < r,
                "<=" if ordered => l <= r,
                ">" if ordered => l > r,
                ">=" if ordered => l >= r,
                _ => return None,
            } as i64)
        }
        _ => const_int(e),
    }
}

/// The constant last given to a variable. Anything in between that could
/// write to it some other way ends the search.
fn assigned(name: &str, scope: Scope, stmts: &[Stmt]) -> Option<i64> {
    for s in stmts.iter().rev() {
        let StmtKind::Assign { dst, src } = &s.kind else {
            return None;
        };
        match dst {
            Expr::Var { scope: s, name: n } if n == name && *s == scope => return value(src, &[]),
            Expr::Var { .. } => {}
            // A store through a pointer may reach a local, never a temporary.
            _ if scope == Scope::Temp => {}
            _ => return None,
        }
    }
    None
}

/// `v` if converting it to `ty` keeps it.
fn fits(v: i64, ty: &Ty) -> Option<i64> {
    let bits = ty.bits.filter(|_| ty.kind == TyKind::Int)?;
    let ok = match ty.signed? {
        _ if bits >= 64 => v >= 0 || ty.signed == Some(true),
        true => (-(1i64 << (bits - 1))..(1i64 << (bits - 1))).contains(&v),
        false => (0..(1i64 << bits)).contains(&v),
    };
    ok.then_some(v)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testkit::*;

    /// Functions called on some path from the entry.
    fn reached(f: &Function) -> Vec<String> {
        let (mut seen, mut todo, mut out) = (vec![], vec![f.entry], vec![]);
        while let Some(b) = todo.pop() {
            if seen.contains(&b) {
                continue;
            }
            seen.push(b);
            let b = &f.blocks[b as usize];
            for s in &b.stmts {
                if let StmtKind::Call {
                    callee: Callee::Direct { func },
                    ..
                } = &s.kind
                {
                    out.push(func.clone());
                }
            }
            match &b.term.kind {
                TermKind::Goto { to } => todo.push(*to),
                TermKind::Branch { then, els, .. } => todo.extend([*then, *els]),
                TermKind::Switch { cases, default, .. } => {
                    todo.extend(cases.iter().map(|c| c.to));
                    todo.push(*default);
                }
                _ => {}
            }
        }
        out.sort();
        out
    }

    fn shortened(first: Vec<S>, cond: Expr) -> Vec<String> {
        let c = |n| vec![call(None, n, vec![])];
        let mut body = vec![if_(param("p"), first.clone(), first)];
        body.push(if_(cond, c("yes"), c("no")));
        let u = unit("/p/a.c").with(func("f", void()).param("p", int_ty()).body(body));
        let mut f = u.functions[0].clone();
        apply(&mut f);
        reached(&f)
    }

    #[test]
    fn a_decided_test_is_skipped() {
        let is_zero = || bin("==", temp("%2"), int(0));
        assert_eq!(shortened(vec![set(temp("%2"), int(0))], is_zero()), ["yes"]);
        assert_eq!(shortened(vec![set(temp("%2"), int(34))], is_zero()), ["no"]);
        assert_eq!(
            shortened(vec![set(local("r"), int(3))], not(local("r"))),
            ["no"]
        );
    }

    #[test]
    fn an_undecided_test_stays() {
        let both = ["no", "yes"];
        assert_eq!(
            shortened(vec![set(temp("%2"), param("p"))], temp("%2")),
            both
        );
        assert_eq!(shortened(vec![set(local("a"), int(1))], local("b")), both);
        // A call may change a local through a pointer to it.
        let call_after = vec![set(local("r"), int(0)), call(None, "yes", vec![])];
        assert_eq!(
            shortened(call_after, local("r")),
            ["no", "yes", "yes", "yes"]
        );
        let store_after = vec![set(local("r"), int(0)), set(deref(param("p")), int(1))];
        assert_eq!(shortened(store_after, local("r")), both);
        // Signs make order comparisons of negative numbers uncertain.
        assert_eq!(
            shortened(vec![set(temp("%2"), int(-1))], bin("<", temp("%2"), int(0))),
            both
        );
    }
}
