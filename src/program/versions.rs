//! Versions of a function: one place in one file, compiled to different code
//! because the macros or flags differ.

use crate::ir::*;

/// Whether two functions of one place are the same code. Where statements
/// are, how types are written (`bool`, `_Bool`) and by which path `__FILE__`
/// names a file makes no difference.
pub fn same_code(a: &Function, b: &Function) -> bool {
    all(&a.blocks, &b.blocks, |a, b| {
        same_term(&a.term.kind, &b.term.kind) && all(&a.stmts, &b.stmts, same_stmt)
    }) && same_type(&a.ret, &b.ret)
        && all(&a.params, &b.params, same_var)
        && all(&a.locals, &b.locals, same_var)
}

fn all<T>(a: &[T], b: &[T], same: impl Fn(&T, &T) -> bool) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same(a, b))
}

fn both<T>(a: &Option<T>, b: &Option<T>, same: impl Fn(&T, &T) -> bool) -> bool {
    match (a, b) {
        (Some(a), Some(b)) => same(a, b),
        (a, b) => a.is_none() && b.is_none(),
    }
}

fn same_var(a: &Var, b: &Var) -> bool {
    a.name == b.name && a.is_static == b.is_static && same_type(&a.ty, &b.ty)
}

fn same_type(a: &Ty, b: &Ty) -> bool {
    let rest = |t: &Ty| (t.kind, t.bits, t.signed, t.len, t.volatile, t.atomic);
    rest(a) == rest(b) && a.record == b.record && both(&a.elem, &b.elem, |a, b| same_type(a, b))
}

fn same_stmt(a: &Stmt, b: &Stmt) -> bool {
    use StmtKind::*;
    match (&a.kind, &b.kind) {
        (Assign { dst, src }, Assign { dst: d, src: s }) => same(dst, d) && same(src, s),
        (
            Call { dst, callee, args },
            Call {
                dst: d,
                callee: c,
                args: a,
            },
        ) => {
            let callee = match (callee, c) {
                (Callee::Direct { func }, Callee::Direct { func: f }) => func == f,
                (Callee::Indirect { expr }, Callee::Indirect { expr: e }) => same(expr, e),
                _ => false,
            };
            callee && both(dst, d, same) && all(args, a, same)
        }
        (Uninit { var }, Uninit { var: v }) => var == v,
        (Opaque { text }, Opaque { text: t }) => text == t,
        _ => false,
    }
}

fn same_term(a: &TermKind, b: &TermKind) -> bool {
    use TermKind::*;
    match (a, b) {
        (Goto { to }, Goto { to: t }) => to == t,
        (
            Branch { cond, then, els },
            Branch {
                cond: c,
                then: t,
                els: e,
            },
        ) => (then, els) == (t, e) && same(cond, c),
        (
            Switch {
                value,
                cases,
                default,
            },
            Switch {
                value: v,
                cases: c,
                default: d,
            },
        ) => {
            let case = |a: &Case, b: &Case| (a.lo, a.hi, a.to) == (b.lo, b.hi, b.to);
            default == d && same(value, v) && all(cases, c, case)
        }
        (Return { value }, Return { value: v }) => both(value, v, same),
        (Unreachable, Unreachable) => true,
        _ => false,
    }
}

fn same(a: &Expr, b: &Expr) -> bool {
    use Expr::*;
    match (a, b) {
        (Str { v }, Str { v: w }) => v == w || file(v).is_some() && file(v) == file(w),
        (Cast { ty, e }, Cast { ty: t, e: f }) => same_type(ty, t) && same(e, f),
        (Deref { e }, Deref { e: f }) | (Addr { e }, Addr { e: f }) => same(e, f),
        (Un { op, e }, Un { op: o, e: f }) => op == o && same(e, f),
        (
            Field { base, record, name },
            Field {
                base: b,
                record: r,
                name: n,
            },
        ) => (record, name) == (r, n) && same(base, b),
        (Index { base, idx }, Index { base: b, idx: i }) => same(base, b) && same(idx, i),
        (Bin { op, l, r }, Bin { op: o, l: m, r: s }) => op == o && same(l, m) && same(r, s),
        // Without parts.
        _ => a == b,
    }
}

/// The name of the C file or header a path in a string ends in.
fn file(text: &str) -> Option<&str> {
    let name = text.rsplit('/').next()?;
    let is_path = !text.contains(char::is_whitespace);
    (is_path && (name.ends_with(".h") || name.ends_with(".c"))).then_some(name)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testkit::*;

    #[test]
    fn only_what_matters_makes_a_version() {
        let f = |v: Expr, ty: Ty| {
            func("f", int_ty()).local("x", ty).body(vec![
                call(Some(local("x")), "g", vec![v.clone()]),
                if_(local("x"), vec![ret(v)], vec![]),
            ])
        };
        let text = |v: &str| Expr::Str { v: v.into() };
        let base = f(text("../a/x.h"), int_ty());
        let mut elsewhere = f(text("x.h"), ty(TyKind::Int, "number"));
        elsewhere.blocks[0].stmts[0].loc.line = 70;
        assert!(same_code(&base, &elsewhere));
        for other in [
            f(text("../a/y.h"), int_ty()),
            f(text("%s x.h"), int_ty()),
            f(int(1), int_ty()),
            f(text("../a/x.h"), ptr()),
            func("f", int_ty()).body(vec![ret(int(0))]),
        ] {
            assert!(!same_code(&base, &other));
        }
    }
}
