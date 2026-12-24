//! Limits that do not limit what they seem to.
//!
//! * [`Below`]: a loop runs while `i < n - 1`, for an unsigned `n`. It assumes
//!   that `n` is not 0; if it is, the limit is the largest number there is.
//! * [`Late`]: `x = a * b; if (x > MAX / b)`. The comparison assumes that `x`
//!   is the product, but by then it has wrapped. In a loop that multiplies by
//!   the same `b` again, this is the check for the next round, and in time.
//! * [`Entries`]: `if (i < sizeof a) a[i]`, for elements larger than a byte.
//!   It assumes that `sizeof` counts elements.
//!
//! Here they are found by their shape. Where the numbers come from is decided
//! by the caller.

use super::loops::{is_about, Shape};
use super::probe::Probe;
use crate::ir::*;
use crate::program::expr::{const_int, show, strip_casts, walk};
use crate::program::flow::{self, EdgeKind};
use crate::program::*;

pub struct Below {
    /// The test that ends the loop.
    pub at: Point,
    pub n: Expr,
    pub k: i64,
    pub counter: String,
    /// The access that goes too far.
    pub access: Point,
    /// Something else ends the loop by the same counter.
    pub other: bool,
}

pub struct Late {
    pub at: Point,
    pub product: String,
    pub by: String,
    pub limit: String,
    pub multiplied: Point,
    /// Both factors.
    pub factors: [Expr; 2],
}

pub struct Entries {
    /// The comparison, or the call that hands out the size.
    pub at: Point,
    pub access: Point,
    pub array: String,
    pub index: Expr,
    pub len: u64,
    pub size: u64,
}

/// Bits of an unsigned type; `None` for anything else.
fn unsigned(program: &Program, f: FnIdx, e: &Expr) -> Option<u32> {
    match e {
        Expr::Sizeof { .. } => Some(64),
        Expr::Bin { op, l, r } if Rel::parse(op).is_none() => {
            // Constants take the type of the other side.
            let (l, r) = (unsigned(program, f, l), unsigned(program, f, r));
            l.max(r)
        }
        _ => {
            let t = program.type_of(f, e)?;
            t.bits
                .filter(|_| t.kind == TyKind::Int && t.signed == Some(false))
        }
    }
}

pub fn below(shape: &Shape, probe: &mut Probe) -> Vec<Below> {
    let (program, f) = (shape.program, shape.f);
    let mut out: Vec<Below> = vec![];
    for t in &shape.looks {
        let Some(rhs) = t.rhs else { continue };
        for (small, large) in [(t.lhs, rhs), (rhs, t.lhs)] {
            let Expr::Bin { op, l, r } = strip_casts(large) else {
                continue;
            };
            let k = const_int(r).filter(|k| *k > 0 && op == "-");
            let (Some(k), n) = (k, &**l) else { continue };
            // Narrower numbers are computed with as `int`.
            let wide = unsigned(program, f, strip_casts(large)).is_some_and(|b| b >= 32);
            if !wide || const_int(n).is_some() {
                continue;
            }
            let i = strip_casts(shape.behind(t.at, small));
            let ended = |l: &&super::loops::Loop| {
                shape.ends(l, t.at.block) && shape.counts(l, i) == Some(true)
            };
            let Some(round) = shape.around(t.at.block).find(ended) else {
                continue;
            };
            let inside = |at: Point| round.blocks.contains(&at.block);
            let access = shape.stmts().filter(|(at, _)| inside(*at));
            let mut access =
                access.filter(|(at, s)| expr::stmt_exprs(s).iter().any(|e| uses(shape, *at, e, i)));
            let Some((access, _)) = access.next() else {
                continue;
            };
            let others = shape.looks.iter().filter(|o| o.at != t.at && inside(o.at));
            let other = others.filter(|o| shape.ends(round, o.at.block)).any(|o| {
                let sides = [Some(o.lhs), o.rhs].into_iter().flatten();
                sides.into_iter().any(|e| is_about(strip_casts(e), &[i]))
            });
            probe.want(t.at, Some(n));
            out.push(Below {
                at: t.at,
                n: n.clone(),
                k,
                counter: show(i),
                access,
                other,
            });
        }
    }
    out
}

/// Whether memory is accessed at a position computed from `i`.
fn uses(shape: &Shape, at: Point, e: &Expr, i: &Expr) -> bool {
    let mut out = false;
    walk(e, &mut |x| {
        let place = match x {
            Expr::Index { idx, .. } => idx,
            Expr::Deref { e } => e,
            _ => return,
        };
        let behind = strip_casts(shape.behind(at, place));
        out |= is_about(strip_casts(place), &[i]) || is_about(behind, &[i]);
    });
    out
}

/// `K / d`, for a large constant: `d` and the text.
fn quotient(e: &Expr) -> Option<&Expr> {
    match strip_casts(e) {
        // `SIZE_MAX` is -1.
        Expr::Bin { op, l, r } if op == "/" => {
            let k = const_int(l)?;
            let d = strip_casts(r);
            (!(0..0x7fff).contains(&k) && const_int(d).is_none()).then_some(d)
        }
        _ => None,
    }
}

/// Whether some loop around the block multiplies by the same `d` in every
/// round. The comparison is then early enough for the next round.
fn is_same_again(shape: &Shape, block: u32, d: &Expr) -> bool {
    let mut parts = vec![];
    walk(d, &mut |x| {
        if matches!(x, Expr::Var { .. } | Expr::Field { .. }) {
            parts.push(x);
        }
    });
    let sets = |l: &super::loops::Loop| {
        shape.stmts().any(|(at, s)| match &s.kind {
            StmtKind::Assign { dst, .. } | StmtKind::Call { dst: Some(dst), .. } => {
                l.blocks.contains(&at.block) && parts.contains(&dst)
            }
            _ => false,
        })
    };
    let mut around = shape.around(block);
    around.any(|l| !sets(l))
}

pub fn late(program: &Program, f: FnIdx, shape: Option<&Shape>, probe: &mut Probe) -> Vec<Late> {
    let mut out = vec![];
    let func = program.func(f);
    for b in &func.blocks {
        let TermKind::Branch { cond, .. } = &b.term.kind else {
            continue;
        };
        let Expr::Bin { op, l, r } = strip_casts(cond) else {
            continue;
        };
        if Rel::parse(op).is_none_or(|r| matches!(r, Rel::Eq | Rel::Ne)) {
            continue;
        }
        for (x, limit) in [(l, r), (r, l)] {
            let Some(d) = quotient(limit) else { continue };
            let x = strip_casts(x);
            let Some((i, factors)) = product(&b.stmts, x, d) else {
                continue;
            };
            if shape.is_some_and(|s| is_same_again(s, b.id, d)) {
                continue;
            }
            // Two halves cannot overflow the whole.
            let half = |e: &Expr| {
                let own = program.type_of(f, strip_casts(e)).and_then(|t| t.bits);
                own.is_some_and(|b| b <= 32)
            };
            let wide = program.type_of(f, x).and_then(|t| t.bits) == Some(64);
            if wide && factors.iter().all(|e| half(e)) {
                continue;
            }
            let point = |stmt| Point {
                func: f,
                block: b.id,
                stmt,
            };
            let multiplied = point(i as u32);
            for e in factors {
                probe.want(multiplied, Some(e));
            }
            out.push(Late {
                at: point(b.stmts.len() as u32),
                product: show(x),
                by: show(d),
                limit: show(strip_casts(limit)),
                multiplied,
                factors: factors.map(Expr::clone),
            });
        }
    }
    out
}

/// The last statement that sets `x`, if it multiplies something by `d` and
/// `d` is still the same at the end.
fn product<'e>(stmts: &'e [Stmt], x: &Expr, d: &Expr) -> Option<(usize, [&'e Expr; 2])> {
    for (i, s) in stmts.iter().enumerate().rev() {
        let (dst, src) = match &s.kind {
            StmtKind::Assign { dst, src } => (dst, Some(src)),
            StmtKind::Call { dst: Some(d), .. } => (d, None),
            _ => continue,
        };
        if dst == d {
            return None;
        }
        if dst != x {
            continue;
        }
        let Expr::Bin { op, l, r } = strip_casts(src?) else {
            return None;
        };
        let by = [l, r].into_iter().any(|e| strip_casts(e) == d);
        return (op == "*" && by).then_some((i, [&**l, &**r]));
    }
    None
}

/// Length and size in bytes of an array whose elements are larger than one.
fn array(program: &Program, f: FnIdx, e: &Expr) -> Option<(u64, u64)> {
    let t = program.type_of(f, e)?;
    let len = t.len.filter(|n| t.kind == TyKind::Array && *n > 1)?;
    let element = t.elem.as_deref()?;
    let bytes = match element.kind {
        TyKind::Int | TyKind::Float => u64::from(element.bits?.div_ceil(8)),
        TyKind::Ptr => 8,
        _ => return None,
    };
    (bytes > 1).then_some((len, len * bytes))
}

pub fn entries(program: &Program, f: FnIdx, probe: &mut Probe) -> Vec<Entries> {
    let mut out: Vec<Entries> = vec![];
    let func = program.func(f);
    for b in &func.blocks {
        for edge in flow::edges(program, f, b.id) {
            let EdgeKind::Cond(t) = edge.kind else {
                continue;
            };
            let (small, large) = match t.rel {
                Rel::Lt | Rel::Le => (t.lhs, t.rhs),
                Rel::Gt | Rel::Ge => (t.rhs, t.lhs),
                _ => continue,
            };
            let Expr::Sizeof { v, .. } = strip_casts(large) else {
                continue;
            };
            let x = strip_casts(small);
            let Some((access, base, idx, len)) = indexed(program, f, edge.to, x, *v) else {
                continue;
            };
            probe.want(access, Some(idx));
            out.push(Entries {
                at: edge.from,
                access,
                array: show(base),
                index: idx.clone(),
                len,
                size: *v,
            });
        }
    }
    for site in program.calls().sites_in(f) {
        let Some(call) = program.call(site.at) else {
            continue;
        };
        for (i, a) in call.args.iter().enumerate() {
            let Expr::Sizeof { v, .. } = strip_casts(a) else {
                continue;
            };
            let given = call.args.iter().enumerate();
            let given = given.filter(|(_, x)| array(program, f, x).is_some_and(|a| a.1 == *v));
            for (j, x) in given {
                for g in site.callees().filter_map(|t| t.func.def()) {
                    let Some((access, idx)) = counted(program, g, j, i) else {
                        continue;
                    };
                    let (len, size) = array(program, f, x).expect("just found");
                    probe.want(access, Some(idx));
                    out.push(Entries {
                        at: site.at,
                        access,
                        array: show(x),
                        index: idx.clone(),
                        len,
                        size,
                    });
                }
            }
        }
    }
    out
}

type Indexed<'a> = (Point, &'a Expr, &'a Expr, u64);

/// Where an array of `size` bytes is indexed with `x`, straight on from
/// `block` and before `x` changes.
fn indexed<'a>(p: &'a Program, f: FnIdx, block: u32, x: &Expr, size: u64) -> Option<Indexed<'a>> {
    let func = p.func(f);
    let mut todo = vec![block];
    let mut seen = std::collections::BTreeSet::from([block]);
    while let Some(b) = todo.pop() {
        let block = &func.blocks[b as usize];
        let mut changed = false;
        let term = expr::term_expr(&block.term);
        let term = (
            block.stmts.len(),
            term.into_iter().collect::<Vec<_>>(),
            None,
        );
        let stmts = block.stmts.iter().enumerate().map(|(i, s)| {
            let dst = match &s.kind {
                StmtKind::Assign { dst, .. } => Some(dst),
                StmtKind::Call { dst, .. } => dst.as_ref(),
                _ => None,
            };
            (i, expr::stmt_exprs(s), dst)
        });
        for (i, exprs, dst) in stmts.chain([term]) {
            let mut found = None;
            for e in exprs {
                walk(e, &mut |y| {
                    if let Expr::Index { base, idx } = y {
                        let fits = array(p, f, base).filter(|a| a.1 == size);
                        if let (Some((len, _)), true) = (fits, strip_casts(idx) == x) {
                            let at = Point {
                                func: f,
                                block: b,
                                stmt: i as u32,
                            };
                            found = Some((at, &**base, &**idx, len));
                        }
                    }
                });
            }
            if found.is_some() {
                return found;
            }
            if dst == Some(x) {
                changed = true;
                break;
            }
        }
        if !changed {
            for s in flow::successors(&block.term.kind) {
                if seen.insert(s) {
                    todo.push(s);
                }
            }
        }
    }
    None
}

/// Where a function indexes parameter `array` with something it has compared
/// with parameter `count`.
fn counted(p: &Program, g: FnIdx, array: usize, count: usize) -> Option<(Point, &Expr)> {
    let func = p.func(g);
    let (array, count) = (func.params.get(array)?, func.params.get(count)?);
    let element = array.ty.elem.as_deref()?;
    let is =
        |e: &Expr, v: &Var| matches!(e, Expr::Var { scope: Scope::Param, name } if *name == v.name);
    if element.kind == TyKind::Void || element.bits.is_some_and(|b| b <= 8) {
        return None;
    }
    let mut below: Vec<&Expr> = vec![];
    for b in &func.blocks {
        for edge in flow::edges(p, g, b.id) {
            if let EdgeKind::Cond(t) = edge.kind {
                match t.rel {
                    Rel::Lt if is(strip_casts(t.rhs), count) => below.push(strip_casts(t.lhs)),
                    Rel::Gt if is(strip_casts(t.lhs), count) => below.push(strip_casts(t.rhs)),
                    _ => {}
                }
            }
        }
    }
    let mut out = None;
    for (at, s) in super::loops::stmts(p, g) {
        for e in expr::stmt_exprs(s) {
            walk(e, &mut |y| {
                if let Expr::Index { base, idx } = y {
                    if is(strip_casts(base), array) && below.contains(&strip_casts(idx)) {
                        out.get_or_insert((at, &**idx));
                    }
                }
            });
        }
    }
    out
}
