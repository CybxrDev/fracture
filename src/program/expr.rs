//! Helpers over FIR expressions: walking, stripping casts, finding the
//! pointers an expression dereferences, and printing C-like text.

use crate::ir::{Callee, Expr, Stmt, StmtKind, Term, TermKind};

/// Calls `f` on `e` and every sub-expression, outermost first.
pub fn walk<'a>(e: &'a Expr, f: &mut dyn FnMut(&'a Expr)) {
    f(e);
    match e {
        Expr::Deref { e }
        | Expr::Field { base: e, .. }
        | Expr::Addr { e }
        | Expr::Un { e, .. }
        | Expr::Cast { e, .. } => walk(e, f),
        Expr::Index { base: l, idx: r } | Expr::Bin { l, r, .. } => {
            walk(l, f);
            walk(r, f);
        }
        _ => {}
    }
}

/// Like [`walk`], but may change the expressions.
pub fn walk_mut(e: &mut Expr, f: &mut dyn FnMut(&mut Expr)) {
    f(e);
    match e {
        Expr::Deref { e }
        | Expr::Field { base: e, .. }
        | Expr::Addr { e }
        | Expr::Un { e, .. }
        | Expr::Cast { e, .. } => walk_mut(e, f),
        Expr::Index { base: l, idx: r } | Expr::Bin { l, r, .. } => {
            walk_mut(l, f);
            walk_mut(r, f);
        }
        _ => {}
    }
}

/// The top-level expressions of a statement: destination, source, callee
/// expression and arguments.
pub fn stmt_exprs(s: &Stmt) -> Vec<&Expr> {
    match &s.kind {
        StmtKind::Assign { dst, src } => vec![src, dst],
        StmtKind::Call { dst, callee, args } => {
            let mut out: Vec<&Expr> = args.iter().collect();
            if let Callee::Indirect { expr } = callee {
                out.push(expr);
            }
            out.extend(dst);
            out
        }
        _ => vec![],
    }
}

/// The expression a terminator evaluates, if any.
pub fn term_expr(t: &Term) -> Option<&Expr> {
    match &t.kind {
        TermKind::Branch { cond, .. } => Some(cond),
        TermKind::Switch { value, .. } => Some(value),
        TermKind::Return { value } => value.as_ref(),
        _ => None,
    }
}

/// Removes any number of outer casts.
pub fn strip_casts(mut e: &Expr) -> &Expr {
    while let Expr::Cast { e: inner, .. } = e {
        e = inner;
    }
    e
}

/// The integer value of a constant expression; a null pointer is 0.
pub fn const_int(e: &Expr) -> Option<i64> {
    match strip_casts(e) {
        Expr::Int { v } => Some(*v),
        Expr::Null => Some(0),
        Expr::Sizeof { v, .. } => i64::try_from(*v).ok(),
        _ => None,
    }
}

/// Calls `f` with every pointer whose pointee is really read or written when
/// `e` is evaluated (or stored to). `p->f` yields `p`; `&p->f` yields nothing
/// because it only computes an address; `&p->a->b` yields `p->a`'s base `p`.
/// `Index` bases are included even when they are arrays: check the type with
/// `Program::type_of` if that matters.
pub fn dereferenced<'a>(e: &'a Expr, f: &mut dyn FnMut(&'a Expr)) {
    match e {
        Expr::Deref { e } => {
            f(e);
            dereferenced(e, f);
        }
        Expr::Index { base, idx } => {
            f(base);
            dereferenced(base, f);
            dereferenced(idx, f);
        }
        Expr::Addr { e } => address_of(e, f),
        Expr::Field { base: e, .. } | Expr::Un { e, .. } | Expr::Cast { e, .. } => {
            dereferenced(e, f)
        }
        Expr::Bin { l, r, .. } => {
            dereferenced(l, f);
            dereferenced(r, f);
        }
        _ => {}
    }
}

fn address_of<'a>(lvalue: &'a Expr, f: &mut dyn FnMut(&'a Expr)) {
    match lvalue {
        Expr::Field { base, .. } => address_of(base, f),
        Expr::Deref { e } => dereferenced(e, f),
        Expr::Index { base, idx } => {
            dereferenced(base, f);
            dereferenced(idx, f);
        }
        _ => {}
    }
}

/// C-like text of an expression, for statements and notes.
pub fn show(e: &Expr) -> String {
    match e {
        Expr::Int { v } => v.to_string(),
        Expr::Float { v } => v.to_string(),
        Expr::Str { v } => format!("{v:?}"),
        Expr::Null => "NULL".into(),
        Expr::Var { name, .. } => short(name).into(),
        Expr::Func { id } => short(id).into(),
        Expr::Deref { e } => format!("*{}", show_operand(e)),
        Expr::Field { base, name, .. } => match &**base {
            Expr::Deref { e } => format!("{}->{name}", show_operand(e)),
            b => format!("{}.{name}", show_operand(b)),
        },
        Expr::Index { base, idx } => format!("{}[{}]", show_operand(base), show(idx)),
        Expr::Addr { e } => format!("&{}", show_operand(e)),
        Expr::Un { op, e } => format!("{op}{}", show_operand(e)),
        Expr::Bin { op, l, r } => format!("{} {op} {}", show_operand(l), show_operand(r)),
        Expr::Cast { ty, e } => format!("({}){}", ty.s, show_operand(e)),
        Expr::Sizeof { text, .. } if !text.is_empty() => text.clone(),
        Expr::Sizeof { v, .. } => v.to_string(),
        Expr::Opaque { text } => text.clone(),
    }
}

fn show_operand(e: &Expr) -> String {
    match e {
        Expr::Bin { .. } | Expr::Cast { .. } => format!("({})", show(e)),
        _ => show(e),
    }
}

/// The C name inside an id: `src/a.c::helper` becomes `helper`.
pub fn short(id: &str) -> &str {
    id.rsplit("::").next().unwrap_or(id)
}
