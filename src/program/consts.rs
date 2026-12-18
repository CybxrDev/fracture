//! Integers known on a path: small sets of constants per place. Used to leave
//! out branches that cannot be taken, and to tell what a call passes.

use super::expr::strip_casts;
use super::flow::{Edge, EdgeKind};
use super::place::{Aliases, Place, PlaceMap};
use super::{FnIdx, Program, Ranges, Rel};
use crate::ir::*;

/// Larger sets are given up.
pub(super) const MAX_VALUES: usize = 4;

/// Sorted and without duplicates.
pub type Values = Vec<i64>;

/// What is known about integers. Absent means nothing.
pub type Ints = PlaceMap<Values>;

fn set(vals: impl IntoIterator<Item = i64>) -> Option<Values> {
    let mut out: Values = vec![];
    for v in vals {
        if let Err(i) = out.binary_search(&v) {
            out.insert(i, v);
            if out.len() > MAX_VALUES {
                return None;
            }
        }
    }
    Some(out)
}

/// Joins what two paths know.
pub fn join(a: &mut Ints, b: &Ints) -> bool {
    a.join_with(b, |a, b| set(a?.iter().chain(b?).copied()))
}

/// The value after conversion to an integer type.
fn convert(v: i64, ty: &Ty) -> Option<i64> {
    let bits = match (ty.kind, ty.bits?) {
        (TyKind::Int, bits @ 1..=62) => bits,
        (TyKind::Int, 64) => return Some(v),
        _ => return None,
    };
    let low = v & ((1 << bits) - 1);
    let negative = ty.signed? && low >> (bits - 1) == 1;
    Some(if negative { low - (1 << bits) } else { low })
}

/// The values an integer expression can have, if they are few.
pub fn eval(p: &Program, f: FnIdx, e: &Expr, ints: &Ints, aliases: &Aliases) -> Option<Values> {
    if ints.is_empty() && !matches!(strip_casts(e), Expr::Int { .. } | Expr::Sizeof { .. }) {
        return None;
    }
    let inner = |e| eval(p, f, e, ints, aliases);
    match e {
        Expr::Int { v } => Some(vec![*v]),
        Expr::Sizeof { v, .. } => Some(vec![i64::try_from(*v).ok()?]),
        Expr::Cast { ty, e } => {
            let vals: Option<Vec<i64>> = inner(e)?.iter().map(|v| convert(*v, ty)).collect();
            set(vals?)
        }
        Expr::Un { op, e } => {
            let vals = inner(e)?;
            match op.as_str() {
                "!" => set(vals.iter().map(|v| i64::from(*v == 0))),
                "~" => set(vals.iter().map(|v| !v)),
                _ => None,
            }
        }
        Expr::Bin { op, l, r } => {
            let (a, b) = (inner(l)?, inner(r)?);
            let mut out = vec![];
            let unsigned = is_unsigned(p, f, l) || is_unsigned(p, f, r);
            for x in &a {
                for y in &b {
                    out.push(binary(op, *x, *y, unsigned)?);
                }
            }
            set(out)
        }
        Expr::Var { .. } | Expr::Field { .. } | Expr::Deref { .. } | Expr::Index { .. } => {
            let place = Place::of(e)?;
            let found = ints.get(&place).or_else(|| {
                let names = aliases.names(&place);
                names.iter().find_map(|n| ints.get(n))
            });
            found.cloned()
        }
        _ => None,
    }
}

fn is_unsigned(p: &Program, f: FnIdx, e: &Expr) -> bool {
    p.type_of(f, e).is_some_and(|t| t.signed == Some(false))
}

fn binary(op: &str, x: i64, y: i64, unsigned: bool) -> Option<i64> {
    if let Some(rel) = Rel::parse(op) {
        return Some(holds(rel, x, y, unsigned).into());
    }
    // The width of the result is not known, so only small ones are certain.
    let small = |v: Option<i64>| v.filter(|v| (0..=i64::from(i32::MAX)).contains(v));
    match op {
        "&" => Some(x & y),
        "|" => Some(x | y),
        "^" => Some(x ^ y),
        "+" => small(x.checked_add(y)),
        "-" => small(x.checked_sub(y)),
        "*" => small(x.checked_mul(y)),
        "<<" => small(x.checked_mul(1i64.checked_shl(u32::try_from(y).ok()?)?)),
        _ => None,
    }
}

fn holds(rel: Rel, x: i64, y: i64, unsigned: bool) -> bool {
    match unsigned {
        true => rel.unsigned_values(y).contains(x),
        false => rel.values(y).contains(x),
    }
}

/// Applies a branch: false if it cannot be taken, else keeps what it proves.
pub fn edge(p: &Program, edge: &Edge, ints: &mut Ints, aliases: &Aliases) -> bool {
    let f = edge.from.func;
    let Some((e, allowed)) = edge.values() else {
        let EdgeKind::Cond(t) = &edge.kind else {
            return true;
        };
        let known = |e| eval(p, f, e, ints, aliases);
        return match (known(t.lhs), known(t.rhs)) {
            (Some(a), Some(b)) => a
                .iter()
                .any(|x| b.iter().any(|y| holds(t.rel, *x, *y, t.unsigned))),
            _ => true,
        };
    };
    let now = match eval(p, f, e, ints, aliases) {
        Some(before) => {
            let now: Values = before
                .iter()
                .copied()
                .filter(|v| allowed.contains(*v))
                .collect();
            if now.is_empty() {
                return false;
            }
            if now == before {
                return true;
            }
            now
        }
        None => match single(&allowed) {
            Some(v) if p.type_of(f, e).is_some_and(|t| t.kind == TyKind::Int) => vec![v],
            _ => return true,
        },
    };
    // A cast that remains may change the value.
    if !matches!(e, Expr::Cast { .. }) {
        if let Some(place) = Place::of(e) {
            learn(ints, aliases, &place, now);
        }
    }
    true
}

fn single(r: &Ranges) -> Option<i64> {
    match r.as_slice() {
        [(a, b)] if a == b => Some(*a),
        _ => None,
    }
}

/// Sets the value of a place under all its names.
pub fn learn(ints: &mut Ints, aliases: &Aliases, place: &Place, vals: Values) {
    for n in aliases.names(place) {
        if n.is_precise() {
            ints.set(n, vals.clone());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int(bits: u32, signed: bool) -> Ty {
        Ty {
            bits: Some(bits),
            signed: Some(signed),
            ..crate::testkit::int_ty()
        }
    }

    #[test]
    fn conversions_wrap() {
        assert_eq!(convert(-1, &int(32, false)), Some(0xffff_ffff));
        assert_eq!(convert(0xffff_ffff, &int(32, true)), Some(-1));
        assert_eq!(convert(200, &int(8, true)), Some(-56));
        assert_eq!(convert(-1, &int(64, false)), Some(-1));
    }

    #[test]
    fn arithmetic_gives_up_where_the_width_matters() {
        assert_eq!(binary("&", 6, !2, true), Some(4));
        assert_eq!(binary("<<", 1, 4, false), Some(16));
        assert_eq!(binary("<<", 1, 64, false), None);
        assert_eq!(binary("-", 0, 1, true), None);
        assert_eq!(binary("<", -1, 1, true), Some(0));
        assert_eq!(binary("<", -1, 1, false), Some(1));
        assert_eq!(set([3, 1, 3]), Some(vec![1, 3]));
        assert_eq!(set(0..5), None);
    }
}
