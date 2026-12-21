//! Facts about a function that need no path-sensitivity: what it does with
//! the objects its parameters point to. Cheap, because every function needs
//! them, while few touch a lock.

use super::track::Summary;
use crate::ir::*;
use crate::program::expr::{stmt_exprs, strip_casts, term_expr};
use crate::program::flow::{edges, successors};
use crate::program::models::ContextKind;
use crate::program::*;
use std::collections::{BTreeMap, BTreeSet, HashSet};

/// How a function uses what a parameter points to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default)]
pub enum Touch {
    #[default]
    Never,
    Reads,
    Writes,
    Atomic,
}

/// Where a pointer variable may have got its value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Origin {
    Param(u32),
    Allocated,
    Null,
    Other,
}

type Origins = BTreeMap<Root, BTreeSet<Origin>>;

pub fn basics(program: &Program, f: FnIdx, done: &Summaries<Summary>) -> Summary {
    let func = program.func(f);
    let origins = origins(program, f, done);
    let mut out = Summary::default();
    let mut touches = vec![Touch::Never; func.params.len()];
    let of = |root: &Root| origins.get(root).cloned().unwrap_or_default();
    let mut stored_away = false;
    // Parameters `p` with `*p = object`, and whether each such object is new.
    let mut handed: BTreeMap<u32, bool> = BTreeMap::new();
    let mut frees: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
    let mut touch = |i: u32, t: Touch| {
        if let Some(old) = touches.get_mut(i as usize) {
            *old = t.max(*old);
        }
    };
    for b in &func.blocks {
        let mut exprs: Vec<(&Expr, bool)> =
            term_expr(&b.term).map(|e| (e, false)).into_iter().collect();
        for (s, stmt) in b.stmts.iter().zip(0..) {
            match &s.kind {
                StmtKind::Assign { dst, src } => {
                    exprs.extend([(src, false), (dst, true)]);
                    let held = carried(&origins, src);
                    if let Some(i) = through_param(program, f, dst) {
                        let null = strip_casts(src) == &Expr::Null;
                        let new = !held.is_empty()
                            && held
                                .iter()
                                .all(|o| matches!(o, Origin::Allocated | Origin::Null));
                        if !null {
                            *handed.entry(i).or_insert(true) &= new;
                        }
                        if new {
                            continue;
                        }
                    }
                    if held.is_empty() {
                        continue;
                    }
                    let Some(to) = Place::of(dst) else { continue };
                    let into = destination(&to, &of(&to.root));
                    for o in held {
                        match (o, into) {
                            (_, None) => {}
                            (Origin::Param(i), Some(Into::Param(j))) if i == j => {}
                            (Origin::Param(i), Some(to)) => {
                                out.publishes.insert((i, to.param()));
                            }
                            (Origin::Allocated, Some(_)) => stored_away = true,
                            _ => {}
                        }
                    }
                }
                StmtKind::Call { dst, args, .. } => {
                    exprs.extend(stmt_exprs(s).into_iter().map(|e| (e, false)));
                    if let Some(d) = dst {
                        exprs.push((d, true));
                    }
                    let at = Point {
                        func: f,
                        block: b.id,
                        stmt,
                    };
                    let Some(site) = program.calls().site(at) else {
                        continue;
                    };
                    for t in site.callees().filter(|t| t.via != Via::Signature) {
                        let passed = |i: u32| {
                            let a = args.get(i as usize);
                            a.map(|a| carried(&origins, a)).unwrap_or_default()
                        };
                        let mut publish = |i: u32, into: Option<u32>| {
                            for o in passed(i) {
                                match o {
                                    Origin::Param(p) => {
                                        out.publishes.insert((p, into));
                                    }
                                    Origin::Allocated => stored_away = true,
                                    _ => {}
                                }
                            }
                        };
                        if let FnRef::Def(g) = &t.func {
                            for i in &done.get(*g).gives_new {
                                let a = args.get(*i as usize).filter(|a| is_variable(Some(a)));
                                for o in a.map(|a| carried(&origins, a)).unwrap_or_default() {
                                    if let Origin::Param(p) = o {
                                        handed.entry(p).or_insert(true);
                                    }
                                }
                            }
                        }
                        match &t.func {
                            FnRef::Lib(n) => {
                                let Some(m) = program.models.get(n) else {
                                    continue;
                                };
                                for r in &m.registers {
                                    if r.context == ContextKind::Thread {
                                        out.starts_threads = true;
                                        r.data.into_iter().for_each(|d| publish(d, None));
                                    }
                                }
                                out.joins_threads |= m.joins_thread;
                                for i in &m.frees {
                                    if i.contents || i.on_success_only {
                                        continue;
                                    }
                                    if let [Origin::Param(p)] = passed(i.arg)[..] {
                                        if is_variable(args.get(i.arg as usize)) {
                                            frees.entry(p).or_default().insert(b.id);
                                        }
                                    }
                                }
                                for (i, how) in library_touches(m) {
                                    for o in passed(i) {
                                        if let Origin::Param(p) = o {
                                            touch(p, how);
                                        }
                                    }
                                }
                            }
                            FnRef::Def(g) => {
                                let s = done.get(*g);
                                out.starts_threads |= s.starts_threads;
                                out.joins_threads |= s.joins_threads;
                                for &(i, into) in &s.publishes {
                                    match into.map(passed) {
                                        None => publish(i, None),
                                        Some(to) => {
                                            for o in to {
                                                match o {
                                                    Origin::Param(j) => publish(i, Some(j)),
                                                    Origin::Other => publish(i, None),
                                                    _ => {}
                                                }
                                            }
                                        }
                                    }
                                }
                                for &i in &s.frees {
                                    if let [Origin::Param(p)] = passed(i)[..] {
                                        if is_variable(args.get(i as usize)) {
                                            frees.entry(p).or_default().insert(b.id);
                                        }
                                    }
                                }
                                if s.locks_nothing() {
                                    for (t, i) in s.touches.iter().zip(0..) {
                                        for o in passed(i) {
                                            if let Origin::Param(p) = o {
                                                touch(p, *t);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        for (e, written) in exprs {
            direct_touches(e, written, &mut |root, w| {
                for o in of(&root) {
                    if let Origin::Param(i) = o {
                        touch(i, if w { Touch::Writes } else { Touch::Reads });
                    }
                }
            });
        }
    }
    out.touches = touches;
    for (i, blocks) in frees {
        let name = &func.params[i as usize].name;
        let var = Place::var(Root::Param(name.as_str().into()));
        if blocks.contains(&func.entry) || certain(program, f, func.entry, &blocks, Some(&var)) {
            out.frees.insert(i);
        }
    }
    if !stored_away {
        let new = handed.iter().filter(|(_, new)| **new);
        out.gives_new = new.map(|(i, _)| *i).collect();
    }
    if func.ret.kind == TyKind::Ptr && !stored_away && handed.is_empty() {
        let mut returned = BTreeSet::new();
        for b in &func.blocks {
            if let TermKind::Return { value: Some(e) } = &b.term.kind {
                returned.extend(match strip_casts(e) {
                    Expr::Null => vec![Origin::Null],
                    e if is_variable(Some(e)) => carried(&origins, e),
                    _ => vec![Origin::Other],
                });
            }
        }
        out.returns_new = returned.contains(&Origin::Allocated)
            && returned
                .iter()
                .all(|o| matches!(o, Origin::Allocated | Origin::Null));
    }
    out
}

/// True if every run from the end of `from` to a return passes one of
/// `blocks`, and some run reaches one. Runs where `var` is NULL do not count:
/// there is no object then.
pub fn certain(
    program: &Program,
    f: FnIdx,
    from: u32,
    blocks: &BTreeSet<u32>,
    var: Option<&Place>,
) -> bool {
    let func = program.func(f);
    let mut seen = HashSet::new();
    let mut todo = vec![from];
    let mut reached = false;
    while let Some(b) = todo.pop() {
        if matches!(func.blocks[b as usize].term.kind, TermKind::Return { .. }) {
            return false;
        }
        for e in edges(program, f, b) {
            let is_null = e.values().is_some_and(|(e, allowed)| {
                allowed == Ranges::single(0) && var.is_some() && Place::of(e).as_ref() == var
            });
            if is_null {
                continue;
            }
            if blocks.contains(&e.to) {
                reached = true;
            } else if seen.insert(e.to) {
                todo.push(e.to);
            }
        }
    }
    reached
}

/// Whether control can get from one point to another in the same function.
pub fn leads_to(program: &Program, from: Point, to: Point) -> bool {
    if from.block == to.block && from.stmt < to.stmt {
        return true;
    }
    let func = program.func(from.func);
    let mut seen = HashSet::new();
    let mut todo = successors(&func.blocks[from.block as usize].term.kind);
    while let Some(b) = todo.pop() {
        if b == to.block {
            return true;
        }
        if seen.insert(b) {
            todo.extend(successors(&func.blocks[b as usize].term.kind));
        }
    }
    false
}

/// Which arguments a library function reads or writes through.
pub fn library_touches(m: &models::FnModel) -> Vec<(u32, Touch)> {
    let mut out = vec![];
    out.extend(m.atomic.map(|i| (i, Touch::Atomic)));
    for flow in &m.flows {
        out.extend(flow.to.map(|i| (i, Touch::Writes)));
        out.push((flow.from, Touch::Reads));
    }
    out
}

/// The parameter `p` if `e` is `*p`.
fn through_param(program: &Program, f: FnIdx, e: &Expr) -> Option<u32> {
    let p = Place::of(e)?;
    match (&p.root, &p.path[..]) {
        (Root::Param(n), [Proj::Deref]) => program.param_index(f, n),
        _ => None,
    }
}

/// Own variables that a call sets to an object nobody else knows yet.
pub fn given_new(program: &Program, at: Point, done: &Summaries<Summary>) -> Vec<Place> {
    let (Some(site), Some(call)) = (program.calls().site(at), program.call(at)) else {
        return vec![];
    };
    let mut callees = site.callees();
    let (
        Some(Target {
            func: FnRef::Def(g),
            ..
        }),
        None,
    ) = (callees.next(), callees.next())
    else {
        return vec![];
    };
    let given = done.get(*g).gives_new.iter();
    let args = given.filter_map(|i| call.args.get(*i as usize));
    args.filter_map(|a| match strip_casts(a) {
        Expr::Addr { e } => Place::of(e).filter(|p| !p.is_global() && p.path.is_empty()),
        _ => None,
    })
    .collect()
}

fn is_variable(e: Option<&Expr>) -> bool {
    e.is_some_and(|e| matches!(strip_casts(e), Expr::Var { .. }))
}

/// Origins of the object an expression points to or into.
fn carried(origins: &Origins, e: &Expr) -> Vec<Origin> {
    let root = match strip_casts(e) {
        Expr::Var { .. } => Place::of(e).map(|p| p.root),
        Expr::Addr { e } => Place::of(e)
            .filter(|p| p.path.iter().filter(|x| **x == Proj::Deref).count() == 1)
            .map(|p| p.root),
        _ => None,
    };
    let found = root.and_then(|r| origins.get(&r));
    found.map_or(vec![], |o| o.iter().copied().collect())
}

#[derive(Clone, Copy)]
enum Into {
    Param(u32),
    Elsewhere,
}

impl Into {
    fn param(self) -> Option<u32> {
        match self {
            Into::Param(i) => Some(i),
            Into::Elsewhere => None,
        }
    }
}

/// Whose memory a pointer stored in `to` ends up in; `None` if it stays
/// private to the function.
fn destination(to: &Place, root: &BTreeSet<Origin>) -> Option<Into> {
    if !to.is_global() && !to.is_indirect() {
        return None;
    }
    if to.is_global() {
        return Some(Into::Elsewhere);
    }
    match root.iter().next_back() {
        Some(Origin::Param(i)) if root.len() == 1 => Some(Into::Param(*i)),
        Some(Origin::Allocated | Origin::Null) => None,
        _ => Some(Into::Elsewhere),
    }
}

fn origins(program: &Program, f: FnIdx, done: &Summaries<Summary>) -> Origins {
    let func = program.func(f);
    let mut out: Origins = func
        .params
        .iter()
        .zip(0..)
        .filter(|(p, _)| p.ty.kind == TyKind::Ptr)
        .map(|(p, i)| {
            (
                Root::Param(p.name.as_str().into()),
                [Origin::Param(i)].into(),
            )
        })
        .collect();
    let mut copies: Vec<(Root, &Expr)> = vec![];
    for b in &func.blocks {
        for (s, stmt) in b.stmts.iter().zip(0..) {
            if let StmtKind::Call { .. } = &s.kind {
                let at = Point {
                    func: f,
                    block: b.id,
                    stmt,
                };
                for x in given_new(program, at, done) {
                    out.entry(x.root).or_default().insert(Origin::Allocated);
                }
            }
            let (dst, src) = match &s.kind {
                StmtKind::Assign { dst, src } => (dst, Some(src)),
                StmtKind::Call { dst: Some(dst), .. } => (dst, None),
                _ => continue,
            };
            if !is_variable(Some(dst)) {
                continue;
            }
            let Some(to) = Place::of(dst).filter(|p| !p.is_global()) else {
                continue;
            };
            let origin = match src.map(strip_casts) {
                Some(Expr::Null) => Origin::Null,
                Some(e @ (Expr::Var { .. } | Expr::Addr { .. })) => {
                    copies.push((to.root, e));
                    continue;
                }
                Some(_) => Origin::Other,
                None => {
                    let at = Point {
                        func: f,
                        block: b.id,
                        stmt,
                    };
                    match returns_new(program, at, done) {
                        true => Origin::Allocated,
                        false => Origin::Other,
                    }
                }
            };
            out.entry(to.root).or_default().insert(origin);
        }
    }
    // Copies of copies; longer chains are rare.
    for _ in 0..4 {
        let mut changed = false;
        for (to, e) in &copies {
            let mut from = carried(&out, e);
            if from.is_empty()
                && !copies
                    .iter()
                    .any(|(r, _)| Place::of(e).is_some_and(|p| p.root == *r))
            {
                from.push(Origin::Other);
            }
            let slot = out.entry(to.clone()).or_default();
            for o in from {
                changed |= slot.insert(o);
            }
        }
        if !changed {
            break;
        }
    }
    out
}

/// Whether a call returns memory nobody else knows yet.
pub fn returns_new(program: &Program, at: Point, done: &Summaries<Summary>) -> bool {
    let Some(site) = program.calls().site(at) else {
        return false;
    };
    if asks_for_its_size(program, at) {
        return true;
    }
    let mut callees = site.callees().peekable();
    callees.peek().is_some()
        && callees.all(|t| match &t.func {
            FnRef::Def(g) => done.get(*g).returns_new,
            FnRef::Lib(n) => program.models.get(n).is_some_and(|m| {
                m.frees.is_empty()
                    && m.allocates
                        .iter()
                        .any(|a| a.kind == "heap" && a.out.is_none())
            }),
        })
}

/// `T *p = get(pool, sizeof(*p))`, where `get` returns some other pointer: an
/// allocator, whatever it does inside. Its free lists and tables of functions
/// often hide that the memory is new.
fn asks_for_its_size(program: &Program, at: Point) -> bool {
    let Some(Stmt {
        kind:
            StmtKind::Call {
                dst: Some(dst),
                args,
                ..
            },
        ..
    }) = program.stmt(at)
    else {
        return false;
    };
    let ty = program.type_of(at.func, dst);
    let object = ty.filter(|t| t.kind == TyKind::Ptr);
    let object = object.and_then(|t| t.elem.as_ref());
    let (Expr::Var { name, .. }, Some(object)) = (dst, object) else {
        return false;
    };
    if object.record.is_none() {
        return false;
    }
    let sized = args.iter().any(|a| match strip_casts(a) {
        Expr::Sizeof { text, .. } => {
            let of = text.trim_start_matches("sizeof").trim();
            let inner = of.strip_prefix('(').and_then(|t| t.strip_suffix(')'));
            let of = inner.unwrap_or(of).trim();
            of == object.s || of.strip_prefix('*').is_some_and(|v| v.trim() == name)
        }
        // A constructor for objects of any size was told the size.
        e @ Expr::Var {
            scope: Scope::Param,
            ..
        } => program.type_of(at.func, e).is_some_and(|t| t.s == "size_t"),
        _ => false,
    });
    // A search or a copy takes the size of its elements too, and the elements.
    let given = || {
        args.iter()
            .filter_map(|a| program.type_of(at.func, strip_casts(a)))
            .filter_map(|t| t.elem.as_ref())
            .any(|t| t.record == object.record)
    };
    let Some(site) = program.calls().site(at) else {
        return false;
    };
    let other = |t: &Target| {
        let ret = program.return_type(&t.func);
        let modelled = program.model(&t.func).is_some();
        !modelled
            && ret.is_some_and(|r| {
                r.kind == TyKind::Ptr && r.elem.as_ref().is_some_and(|e| e.record != object.record)
            })
    };
    sized && site.callees().next().is_some() && site.callees().all(other) && !given()
}

/// The branch at the end of a block only decides whether to give up, as
/// `assert(a || b)` does.
pub fn asserts(program: &Program, f: FnIdx, block: u32) -> bool {
    let func = program.func(f);
    let next = |b: u32| match &func.blocks[b as usize].term.kind {
        t @ TermKind::Branch { .. } => successors(t),
        _ => vec![],
    };
    let gives_up = |b: u32| {
        let mut seen = HashSet::from([b]);
        let mut todo = vec![b];
        while let Some(b) = todo.pop() {
            if matches!(func.blocks[b as usize].term.kind, TermKind::Return { .. }) {
                return false;
            }
            let on = successors(&func.blocks[b as usize].term.kind);
            todo.extend(on.into_iter().filter(|s| seen.insert(*s)));
            // Long code is not a call to abort.
            if seen.len() > 8 {
                return false;
            }
        }
        true
    };
    let mut b = block;
    for _ in 0..8 {
        let [x, y] = next(b)[..] else { return false };
        if gives_up(x) != gives_up(y) {
            return true;
        }
        // `a || b`: if `a` fails, `b` decides between the same outcomes.
        let bare = |b: u32| func.blocks[b as usize].stmts.is_empty();
        b = match (
            bare(x) && next(x).contains(&y),
            bare(y) && next(y).contains(&x),
        ) {
            (true, false) => x,
            (false, true) => y,
            _ => return false,
        };
    }
    false
}

/// Reports variables whose pointee `e` reads or writes, without following a
/// second pointer.
fn direct_touches(e: &Expr, written: bool, f: &mut dyn FnMut(Root, bool)) {
    match e {
        Expr::Deref { .. } | Expr::Field { .. } | Expr::Index { .. } => {
            let mut inner = e;
            loop {
                match inner {
                    Expr::Field { base, .. } => inner = base,
                    Expr::Index { base, idx } => {
                        direct_touches(idx, false, f);
                        inner = base;
                        if matches!(
                            strip_casts(inner),
                            Expr::Var {
                                scope: Scope::Param,
                                ..
                            }
                        ) {
                            break;
                        }
                    }
                    Expr::Deref { e } => {
                        inner = e;
                        break;
                    }
                    _ => return,
                }
            }
            match strip_casts(inner) {
                v @ Expr::Var { .. } => {
                    if let Some(p) = Place::of(v) {
                        f(p.root, written);
                    }
                }
                other => direct_touches(other, false, f),
            }
        }
        Expr::Addr { e } => {
            // Only computes an address, but may load pointers on the way.
            let mut inner = &**e;
            while let Expr::Field { base, .. } | Expr::Index { base, .. } = inner {
                inner = base;
            }
            if let Expr::Deref { e } = inner {
                direct_touches(strip_casts(e), false, f);
            }
        }
        Expr::Un { e, .. } | Expr::Cast { e, .. } => direct_touches(e, false, f),
        Expr::Bin { l, r, .. } => {
            direct_touches(l, false, f);
            direct_touches(r, false, f);
        }
        _ => {}
    }
}
