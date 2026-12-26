//! The limits that a number in a structure keeps because of how it is written.
//!
//! A check is only looked for on the way from a source to a use. But a field
//! may be limited where it is filled: every store in the program is a
//! constant, a masked or compared value, or a step under a comparison. The
//! join of all stores is then the field's range, whoever reads it.
//!
//! This holds for a field as long as all stores to it are seen. It is given up
//! * if its own address is used for more than reading,
//! * if the whole object may be written as bytes: it is handed to a function
//!   that fills memory, or a pointer to it comes from or becomes one to
//!   something else,
//! * if the object goes to unknown code, is part of a union, or belongs to a
//!   table with an initialiser, which FIR does not show,
//! * if there is no store at all: its value has to come from somewhere.
//!
//! 0 is always in the range, because objects are cleared in many ways. What
//! uninitialised memory holds is not considered: nobody outside chose it.

use super::reads::exposed;
use super::value::{compute, int_type, number_type, range_of, IntTy, Num};
use crate::ir::*;
use crate::program::expr::{stmt_exprs, strip_casts, term_expr, walk};
use crate::program::flow::EdgeKind;
use crate::program::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

type Range = (Num, Num);
type Id = u32;

/// A side of a range that grew this often, and in this round, is given up for
/// now.
const MAX_GROWTH: u32 = 3;
/// Rounds that look for the limits again that giving up has lost.
const NARROW: usize = 2;

/// Ranges of fields, for those that are narrower than their type.
#[derive(Default)]
pub struct Fields(HashMap<(Name, Name), Range, Fast>);

impl Fields {
    /// The range of what `e` reads, if it is a field or an element of one.
    pub fn of(&self, e: &Expr) -> Option<Range> {
        self.0.get(&field(e)?).copied()
    }

    pub fn new(program: &Program, built: &HashSet<String>) -> Fields {
        let mut all = Stores::new(program, built);
        all.collect();
        let known = all.solve();
        let mut out = Fields::default();
        for (id, range) in known {
            let (record, name, ty) = all.names[id as usize];
            let whole = range_of(ty);
            if range.0 > whole.0 || range.1 < whole.1 {
                out.0.insert((record, name), range);
            }
        }
        out
    }
}

/// The field that `e` is, or is an element of.
fn field(e: &Expr) -> Option<(Name, Name)> {
    match e {
        Expr::Field { record, name, .. } => Some((*record, *name)),
        Expr::Index { base, .. } => field(base),
        _ => None,
    }
}

/// What a pointer points to.
#[derive(Debug, Clone, Copy, PartialEq)]
enum View<'a> {
    Record(&'a str),
    /// `void`.
    Any,
    /// Numbers, bytes, pointers. `true`: only to be read.
    Other(bool),
}

fn is_const(t: &Ty) -> bool {
    t.s.starts_with("const ") || t.s.ends_with(" const")
}

/// The integer in a field, looking through arrays.
fn number(t: &Ty) -> Option<IntTy> {
    match t.kind {
        TyKind::Array => number(t.elem.as_deref()?),
        _ => int_type(t),
    }
}

/// The structure in a field or variable, looking through arrays.
fn structure(t: &Ty) -> Option<&str> {
    match t.kind {
        TyKind::Array => structure(t.elem.as_deref()?),
        TyKind::Record => t.record.as_deref(),
        _ => None,
    }
}

fn is_union(t: &Ty) -> bool {
    let s = t.s.trim_start_matches("const ");
    s.trim_start_matches("volatile ").starts_with("union ")
}

struct Stores<'a> {
    program: &'a Program,
    ids: HashMap<(Name, Name), Id, Fast>,
    names: Vec<(Name, Name, IntTy)>,
    /// Fields whose stores are not all seen.
    lost: Vec<bool>,
    /// Structures that are also written as a whole, or in other ways.
    raw: HashSet<&'a str>,
    /// The constants stored in each field, and 0.
    constants: Vec<Range>,
    /// The functions with stores to each field.
    writers: Vec<BTreeSet<FnIdx>>,
    /// Structures that hold pointers: no image of bytes from outside.
    built: &'a HashSet<String>,
    /// Functions that return memory nobody has used yet.
    fresh: HashSet<FnIdx>,
    /// `void *` parameters whose memory is written as bytes.
    fills: HashSet<(FnIdx, usize)>,
}

impl<'a> Stores<'a> {
    fn new(program: &'a Program, built: &'a HashSet<String>) -> Self {
        let mut out = Stores {
            program,
            ids: HashMap::default(),
            names: vec![],
            lost: vec![],
            raw: HashSet::new(),
            constants: vec![],
            writers: vec![],
            built,
            fresh: HashSet::new(),
            fills: HashSet::new(),
        };
        for r in program.records() {
            let record = Name::from(r.name.as_str());
            for f in &r.fields {
                let Some(ty) = number(&f.ty) else { continue };
                out.ids.insert((record, f.name), out.names.len() as Id);
                out.names.push((record, f.name, ty));
                out.lost.push(f.ty.volatile || f.ty.atomic);
                out.constants.push((0, 0));
                out.writers.push(BTreeSet::new());
            }
            if program.is_ambiguous(&r.name) {
                out.raw.insert(&r.name);
            }
            let unions = r.fields.iter().filter(|f| is_union(&f.ty));
            out.raw.extend(unions.filter_map(|f| structure(&f.ty)));
        }
        out
    }

    fn id(&self, e: &Expr) -> Option<Id> {
        self.ids.get(&field(e)?).copied()
    }

    fn view(&self, f: FnIdx, e: &'a Expr) -> Option<View<'a>> {
        let program = self.program;
        let of = |t: &'a Ty| match (t.kind, &t.record) {
            (TyKind::Record, Some(r)) => View::Record(r),
            (TyKind::Void, _) => View::Any,
            _ => View::Other(is_const(t)),
        };
        match e {
            Expr::Cast { ty, .. } if ty.kind != TyKind::Ptr => None,
            Expr::Cast { e, .. } => {
                // Pointers stay as they are; a number may become any.
                let t = program.type_of(f, e);
                match t.is_some_and(|t| matches!(t.kind, TyKind::Ptr | TyKind::Array)) {
                    true => self.view(f, e),
                    false => Some(View::Other(false)),
                }
            }
            Expr::Addr { e } => program.type_of(f, e).map(of),
            Expr::Null | Expr::Int { .. } => None,
            _ => {
                let t = program.type_of(f, e)?;
                match t.kind {
                    TyKind::Ptr | TyKind::Array => t.elem.as_deref().map(of),
                    _ => None,
                }
            }
        }
    }

    fn view_of(&self, t: &'a Ty) -> Option<View<'a>> {
        let to = t.elem.as_deref().filter(|_| t.kind == TyKind::Ptr)?;
        Some(match (to.kind, &to.record) {
            (TyKind::Record, Some(r)) => View::Record(r),
            (TyKind::Void, _) => View::Any,
            _ => View::Other(is_const(to)),
        })
    }

    /// Whether an object of type `a` has one of type `b` inside.
    fn holds(&self, a: &str, b: &str, depth: u32) -> bool {
        let r = self.program.record(a);
        r.is_some_and(|r| {
            let mut inner = r.fields.iter().filter_map(|f| structure(&f.ty));
            inner.any(|x| x == b || depth < 4 && self.holds(x, b, depth + 1))
        })
    }

    /// A pointer that was seen as `from` is now used as `to`.
    fn convert(&mut self, from: Option<View<'a>>, to: Option<View<'a>>, fresh: bool) {
        match (from, to) {
            (Some(View::Record(a)), Some(View::Record(b))) => {
                if a != b && !self.holds(a, b, 0) && !self.holds(b, a, 0) {
                    self.raw.extend([a, b]);
                }
            }
            (Some(View::Record(a)), Some(View::Other(false))) => {
                self.raw.insert(a);
            }
            (Some(View::Any), Some(View::Record(b))) if !fresh && !self.built.contains(b) => {
                self.raw.insert(b);
            }
            (Some(View::Other(_)), Some(View::Record(b))) if !fresh => {
                self.raw.insert(b);
            }
            _ => {}
        }
    }

    /// The memory `e` points to is written in a way that is not followed.
    fn written(&mut self, f: FnIdx, e: &'a Expr) {
        if let Some(View::Record(r)) = self.view(f, e) {
            self.raw.insert(r);
        }
        self.leak(f, e);
    }

    /// Gives up a field whose own address `e` is.
    fn leak(&mut self, f: FnIdx, e: &'a Expr) {
        let e = strip_casts(e);
        let target = match e {
            Expr::Addr { e } => e,
            e => e,
        };
        let is_array = |e| {
            let t = self.program.type_of(f, e);
            t.is_some_and(|t| t.kind == TyKind::Array)
        };
        if matches!(e, Expr::Addr { .. }) || is_array(e) {
            if let Some(id) = self.id(target) {
                self.lost[id as usize] = true;
            }
        }
    }

    /// Looks for addresses of fields. `inside`: only an element of `e` is
    /// used.
    fn addresses(&mut self, f: FnIdx, e: &'a Expr, inside: bool) {
        match e {
            Expr::Index { base, idx } => {
                self.addresses(f, base, true);
                self.addresses(f, idx, false);
            }
            Expr::Addr { e: x } => {
                self.leak(f, e);
                self.addresses(f, x, true);
            }
            Expr::Field { base, .. } => {
                if !inside {
                    self.leak(f, e);
                }
                self.addresses(f, base, true);
            }
            Expr::Deref { e } => self.addresses(f, e, false),
            Expr::Un { e, .. } | Expr::Cast { e, .. } => self.addresses(f, e, inside),
            Expr::Bin { l, r, .. } => {
                self.addresses(f, l, false);
                self.addresses(f, r, false);
            }
            _ => {}
        }
    }

    /// Whether a library call may write to the memory behind argument `i`.
    /// `Some(j)`: it copies what argument `j` points to.
    fn library_writes(&self, name: &FnRef, i: u32, args: &[Expr]) -> Option<Option<u32>> {
        let decl = match name {
            FnRef::Lib(n) => self.program.decl(n),
            FnRef::Def(_) => None,
        };
        let param = decl.and_then(|d| d.params.get(i as usize));
        if param.is_some_and(|t| t.elem.as_deref().is_some_and(is_const)) {
            return None;
        }
        let Some(m) = self.program.model(name) else {
            return Some(None);
        };
        if let Some(w) = m.wipes.filter(|w| w.arg == i) {
            let zero = w.value.is_none_or(|v| {
                let v = args.get(v as usize).and_then(expr::const_int);
                v == Some(0)
            });
            return (!zero).then_some(None);
        }
        if let Some(x) = m.flows.iter().find(|x| x.to == Some(i)) {
            return Some(Some(x.from));
        }
        let fills = |x: &models::Source| x.out.is_some_and(|o| o == i || x.rest && i > o);
        let known = m.frees.iter().any(|x| x.arg == i)
            || m.sinks.iter().any(|s| s.reads == Some(i) || s.arg == i)
            || m.sources.iter().any(|x| x.out.is_some());
        (m.sources.iter().any(fills) || !known).then_some(None)
    }

    fn is_fresh(&self, at: Point) -> bool {
        let Some(site) = self.program.calls().site(at) else {
            return false;
        };
        let mut all = site.callees().peekable();
        all.peek().is_some()
            && all.all(|t| match &t.func {
                FnRef::Def(g) => self.fresh.contains(g),
                lib => {
                    let m = self.program.model(lib);
                    m.is_some_and(|m| m.allocates.iter().any(|a| a.out.is_none()))
                }
            })
    }

    /// Finds the functions that only return new memory, callees first.
    fn find_fresh(&mut self) {
        let program = self.program;
        for f in program.calls().bottom_up().iter().flatten() {
            let func = program.func(*f);
            if func.ret.kind != TyKind::Ptr {
                continue;
            }
            let mut from: Vec<&Expr> = vec![];
            for b in &func.blocks {
                if let TermKind::Return { value: Some(e) } = &b.term.kind {
                    if expr::const_int(e) != Some(0) {
                        from.push(strip_casts(e));
                    }
                }
            }
            let mut good = !from.is_empty();
            let mut seen: Vec<&Expr> = vec![];
            while let Some(v) = from.pop().filter(|_| good) {
                if seen.contains(&v) {
                    continue;
                }
                seen.push(v);
                let own = matches!(v, Expr::Var { scope, .. } if matches!(scope, Scope::Local | Scope::Temp));
                let mut set = false;
                good = own;
                for (at, s) in super::loops::stmts(program, *f) {
                    match &s.kind {
                        StmtKind::Assign { dst, src } if dst == v => {
                            set = true;
                            if expr::const_int(src) != Some(0) {
                                from.push(strip_casts(src));
                            }
                        }
                        StmtKind::Call { dst: Some(d), .. } if d == v => {
                            set = true;
                            good &= self.is_fresh(at);
                        }
                        _ => {}
                    }
                }
                good &= set;
            }
            if good {
                self.fresh.insert(*f);
            }
        }
    }

    /// Finds the `void *` parameters through which bytes are written.
    fn find_fills(&mut self) {
        let program = self.program;
        for f in program.calls().bottom_up().iter().flatten() {
            let func = program.func(*f);
            for (i, p) in func.params.iter().enumerate() {
                if self.view_of(&p.ty) != Some(View::Any)
                    || p.ty.elem.as_deref().is_some_and(is_const)
                {
                    continue;
                }
                let is = |e: &Expr| matches!(strip_casts(e), Expr::Var { scope: Scope::Param, name } if *name == p.name);
                let mut fills = false;
                for (at, s) in super::loops::stmts(program, *f) {
                    match &s.kind {
                        StmtKind::Assign { dst, src } => {
                            let keeps =
                                !matches!(dst, Expr::Var { scope, .. } if *scope != Scope::Global);
                            let to = self.view(*f, dst);
                            fills |= mentions(src, &is)
                                && !matches!(to, Some(View::Record(_) | View::Other(true)))
                                && !(to == Some(View::Any) && keeps);
                        }
                        StmtKind::Call { args, .. } => {
                            let site = program.calls().site(at);
                            for (j, a) in args.iter().enumerate() {
                                if !mentions(a, &is) {
                                    continue;
                                }
                                let mut any = false;
                                for t in site.iter().flat_map(|s| s.callees()) {
                                    any = true;
                                    fills |= match &t.func {
                                        FnRef::Def(g) => {
                                            let p = program.func(*g).params.get(j);
                                            match p.and_then(|p| self.view_of(&p.ty)) {
                                                Some(View::Any) => self.fills.contains(&(*g, j)),
                                                Some(View::Other(c)) => !c,
                                                _ => false,
                                            }
                                        }
                                        lib => self.library_writes(lib, j as u32, args).is_some(),
                                    };
                                }
                                fills |= !any;
                            }
                        }
                        _ => {}
                    }
                }
                if fills {
                    self.fills.insert((*f, i));
                }
            }
        }
    }

    fn call(&mut self, at: Point, dst: Option<&'a Expr>, args: &'a [Expr]) {
        let program = self.program;
        let f = at.func;
        let site = program.calls().site(at);
        let targets: Vec<&Target> = site.iter().flat_map(|s| s.callees()).collect();
        if let Some(to) = dst.and_then(|d| self.view(f, d)) {
            let fresh = self.is_fresh(at);
            for t in &targets {
                // A function that returns its argument is looked at there.
                let from = program.return_type(&t.func).and_then(|t| self.view_of(t));
                let own = program.model(&t.func).and_then(|m| m.returns_arg);
                let own = own.and_then(|i| self.view(f, args.get(i as usize)?));
                self.convert(own.or(from), Some(to), fresh);
            }
            if targets.is_empty() {
                self.convert(Some(View::Any), Some(to), false);
            }
        }
        for t in &targets {
            // The library fills what it hands out.
            let FnRef::Lib(name) = &t.func else { continue };
            let Some(d) = program.decl(name) else {
                continue;
            };
            let handed = |t: &'a Ty| t.elem.as_deref().filter(|_| t.kind == TyKind::Ptr);
            let through = d.params.iter().filter_map(handed);
            let all = [&d.ret].into_iter().chain(through).filter_map(|t| {
                let r = handed(t).unwrap_or(t);
                r.record.as_deref().filter(|_| t.kind == TyKind::Ptr)
            });
            self.raw.extend(all);
        }
        for (i, a) in args.iter().enumerate() {
            let from = self.view(f, a);
            if from.is_none() {
                self.addresses(f, a, false);
                continue;
            }
            // What is needed to compute the address.
            match strip_casts(a) {
                Expr::Addr { e } => self.addresses(f, e, true),
                a => self.addresses(f, a, true),
            }
            if targets.is_empty() {
                self.written(f, a);
            }
            for t in &targets {
                match &t.func {
                    FnRef::Def(g) => {
                        let Some(p) = program.func(*g).params.get(i) else {
                            self.written(f, a);
                            continue;
                        };
                        let to = self.view_of(&p.ty);
                        self.convert(from, to, false);
                        if !p.ty.elem.as_deref().is_some_and(is_const) {
                            self.leak(f, a);
                        }
                        if self.fills.contains(&(*g, i)) {
                            self.written(f, a);
                        }
                    }
                    lib => match self.library_writes(lib, i as u32, args) {
                        None => {}
                        Some(None) => self.written(f, a),
                        Some(Some(j)) => {
                            let source = args.get(j as usize).and_then(|x| self.view(f, x));
                            if !matches!(from, Some(View::Record(_))) || source != from {
                                self.written(f, a);
                            }
                        }
                    },
                }
            }
        }
    }

    fn collect(&mut self) {
        let program = self.program;
        self.find_fresh();
        self.find_fills();
        for g in program.globals() {
            if let Some(r) = structure(&g.ty) {
                if is_const(&g.ty) || g.ty.kind == TyKind::Array || is_union(&g.ty) {
                    self.raw.insert(r);
                }
            }
        }
        for (f, func) in program.functions() {
            for v in func.locals.iter().chain(&func.params) {
                if let Some(r) = structure(&v.ty) {
                    let table = v.is_static && v.ty.kind == TyKind::Array;
                    if table || is_union(&v.ty) {
                        self.raw.insert(r);
                    }
                }
                let to = v.ty.elem.as_deref().filter(|t| is_union(t));
                self.raw.extend(to.and_then(structure));
            }
            for (at, s) in super::loops::stmts(program, f) {
                match &s.kind {
                    StmtKind::Assign { dst, src } => {
                        self.store(f, dst);
                        self.addresses(f, src, false);
                        if let Some(id) = self.id(dst).filter(|_| self.unlimited(f, dst, src)) {
                            self.lost[id as usize] = true;
                        }
                        if let (Some(id), Some(k)) = (self.id(dst), expr::const_int(src)) {
                            let id = id as usize;
                            let k = fit((k.into(), k.into()), self.names[id].2);
                            self.constants[id] = join(self.constants[id], k);
                        }
                        let from = self.view(f, src);
                        if let (Some(_), Some(to)) = (from, self.view(f, dst)) {
                            let kept =
                                !matches!(dst, Expr::Var { scope, .. } if *scope != Scope::Global);
                            match (from, to) {
                                // Only a variable for anything is written to.
                                (Some(View::Record(r)), View::Any) if !kept => {
                                    self.raw.insert(r);
                                }
                                _ => self.convert(from, Some(to), false),
                            }
                        }
                    }
                    StmtKind::Call { dst, args, callee } => {
                        if let Some(d) = dst {
                            self.store(f, d);
                        }
                        if let Callee::Indirect { expr } = callee {
                            self.addresses(f, expr, false);
                        }
                        self.call(at, dst.as_ref(), args);
                    }
                    _ => {}
                }
            }
            for b in &func.blocks {
                if let Some(e) = term_expr(&b.term) {
                    self.addresses(f, e, false);
                }
                if let TermKind::Return { value: Some(e) } = &b.term.kind {
                    let (from, to) = (self.view(f, e), self.view_of(&func.ret));
                    self.convert(from, to, self.fresh.contains(&f));
                }
            }
        }
        // What is written as bytes includes the structures inside.
        let mut todo: Vec<&str> = self.raw.iter().copied().collect();
        while let Some(r) = todo.pop() {
            for x in self.program.record(r).iter().flat_map(|r| &r.fields) {
                let inner = structure(&x.ty).filter(|_| x.ty.kind != TyKind::Ptr);
                if let Some(x) = inner.filter(|x| self.raw.insert(x)) {
                    todo.push(x);
                }
            }
        }
        for (i, (record, ..)) in self.names.iter().enumerate() {
            self.lost[i] |= self.raw.contains(record.as_str()) || self.writers[i].is_empty();
        }
    }

    fn store(&mut self, f: FnIdx, dst: &'a Expr) {
        if let Some(id) = self.id(dst) {
            self.writers[id as usize].insert(f);
        }
        self.addresses(f, dst, true);
    }

    /// Whether `src` can be anything that fits in `dst`, as can be seen
    /// without following the function.
    fn unlimited(&self, f: FnIdx, dst: &Expr, src: &Expr) -> bool {
        let ty = |e| number_type(self.program, f, e).map(range_of);
        let (Some(from), Some(to)) = (ty(src), ty(dst)) else {
            return false;
        };
        let e = strip_casts(src);
        let inner = ty(e).unwrap_or(from);
        let all = |r: Range| r.0 <= to.0.max(from.0) && r.1 >= to.1;
        if !(all(from) && all(inner)) {
            return false;
        }
        match e {
            Expr::Deref { .. } => true,
            Expr::Index { .. } => field(e).is_none(),
            Expr::Var {
                scope: Scope::Param,
                ..
            } => {
                let func = self.program.func(f);
                let mentioned = |x: &Expr| mentions(x, &|x| x == e);
                let compared = |b: &Block| match &b.term.kind {
                    TermKind::Return { .. } => false,
                    _ => term_expr(&b.term).is_some_and(mentioned),
                };
                let written = |s: &Stmt| match &s.kind {
                    StmtKind::Assign { dst, .. } => dst == e,
                    StmtKind::Call { dst, .. } => dst.as_ref() == Some(e),
                    _ => false,
                };
                !func
                    .blocks
                    .iter()
                    .any(|b| compared(b) || b.stmts.iter().any(written))
            }
            _ => false,
        }
    }

    /// The smallest ranges that all stores agree with.
    fn solve(&self) -> BTreeMap<Id, Range> {
        let kept = |id: &Id| !self.lost[*id as usize];
        let ids: Vec<Id> = (0..self.names.len() as Id).filter(kept).collect();
        let mut funcs: BTreeSet<FnIdx> = BTreeSet::new();
        for id in &ids {
            funcs.extend(&self.writers[*id as usize]);
        }
        let mut readers: HashMap<Id, BTreeSet<FnIdx>> = HashMap::new();
        let mut hidden = HashMap::new();
        for f in &funcs {
            let func = self.program.func(*f);
            for b in &func.blocks {
                let stmts = b.stmts.iter().flat_map(stmt_exprs);
                for e in stmts.chain(term_expr(&b.term)) {
                    walk(e, &mut |x| {
                        if let Some(id) = self.id(x).filter(|i| kept(i)) {
                            readers.entry(id).or_default().insert(*f);
                        }
                    });
                }
            }
            hidden.insert(*f, exposed(self.program, *f));
        }
        let mut known: BTreeMap<Id, Range> = ids
            .iter()
            .map(|id| (*id, self.constants[*id as usize]))
            .collect();
        let whole = |id: Id| range_of(self.names[id as usize].2);
        // Fields that can be anything, whatever is found out about others.
        let mut free: BTreeSet<Id> = BTreeSet::new();
        let mut writes: BTreeMap<FnIdx, Vec<Id>> = BTreeMap::new();
        for id in &ids {
            for f in &self.writers[*id as usize] {
                writes.entry(*f).or_default().push(*id);
            }
        }
        // What each function adds to a field.
        let mut parts: BTreeMap<(Id, FnIdx), Range> = BTreeMap::new();
        let mut growth: HashMap<Id, u32> = HashMap::new();
        let mut wide: BTreeSet<Id> = BTreeSet::new();
        let mut late: BTreeSet<FnIdx> = BTreeSet::new();
        let mut round = 1;
        let mut todo = funcs;
        while !todo.is_empty() {
            let mut next = BTreeSet::new();
            for f in todo {
                if writes[&f].iter().all(|id| known[id] == whole(*id)) {
                    late.insert(f);
                    continue;
                }
                for (id, v) in self.stores_in(f, &known, &hidden[&f]) {
                    parts.insert((id, f), v);
                    let old = known[&id];
                    let mut new = join(old, v);
                    if new == old {
                        continue;
                    }
                    let n = growth.entry(id).or_default();
                    *n += 1;
                    if round >= MAX_GROWTH && *n >= MAX_GROWTH {
                        if new.0 < old.0 {
                            new.0 = whole(id).0;
                        }
                        if new.1 > old.1 {
                            new.1 = whole(id).1;
                        }
                        wide.insert(id);
                    } else if wide.is_empty() && new == whole(id) {
                        free.insert(id);
                    }
                    known.insert(id, new);
                    next.extend(readers.get(&id).into_iter().flatten());
                }
            }
            todo = next;
            round += 1;
        }
        if wide.is_empty() {
            return known;
        }
        // Too much was given up. What a function adds was found with ranges
        // at least as large as they are now, so it is never too little.
        let writers = |id: &Id| self.writers[*id as usize].iter().copied();
        let mut todo: BTreeSet<FnIdx> = wide.iter().flat_map(writers).chain(late).collect();
        for _ in 0..NARROW {
            todo.retain(|f| !writes[f].iter().all(|id| free.contains(id)));
            let mut changed: BTreeSet<Id> = BTreeSet::new();
            for f in std::mem::take(&mut todo) {
                for (id, v) in self.stores_in(f, &known, &hidden[&f]) {
                    parts.insert((id, f), v);
                    changed.insert(id);
                }
            }
            for id in changed.difference(&free) {
                let all = parts.range((*id, FnIdx(0))..=(*id, FnIdx(u32::MAX)));
                let new = all.fold(self.constants[*id as usize], |r, (_, v)| join(r, *v));
                if known.insert(*id, new) != Some(new) {
                    todo.extend(readers.get(id).into_iter().flatten());
                }
            }
        }
        known
    }

    /// What one function stores in fields, given what is known of others.
    fn stores_in(
        &self,
        f: FnIdx,
        known: &BTreeMap<Id, Range>,
        hidden: &HashSet<Root>,
    ) -> BTreeMap<Id, Range> {
        let limits = Limits {
            stores: self,
            known,
            hidden,
        };
        let flow = Flow::run(self.program, f, &limits);
        let mut out = vec![];
        let sure = flow.converged;
        flow.replay(self.program, f, &limits, |at, step, st| {
            let Step::Stmt(s) = step else { return };
            let (dst, src) = match &s.kind {
                StmtKind::Assign { dst, src } => (dst, Some(src)),
                StmtKind::Call { dst: Some(dst), .. } => (dst, None),
                _ => return,
            };
            let Some(id) = self.id(dst).filter(|id| known.contains_key(id)) else {
                return;
            };
            let ty = self.names[id as usize].2;
            let v = match src {
                Some(e) if sure => limits.eval(f, e, st),
                None if sure => limits.result(at),
                _ => range_of(ty),
            };
            out.push((id, fit(v, ty)));
        });
        // One range for each field.
        let mut all: BTreeMap<Id, Range> = BTreeMap::new();
        for (id, v) in out {
            let r = all.entry(id).or_insert(v);
            *r = join(*r, v);
        }
        all
    }
}

fn join(a: Range, b: Range) -> Range {
    (a.0.min(b.0), a.1.max(b.1))
}

fn mentions(e: &Expr, is: &dyn Fn(&Expr) -> bool) -> bool {
    let mut out = false;
    let e = strip_casts(e);
    // `*p` and `p->x` as values are not the pointer.
    match e {
        Expr::Bin { l, r, .. } => {
            out |= mentions(l, is) || mentions(r, is);
        }
        Expr::Addr { e } => walk(e, &mut |x| out |= is(x)),
        e => out |= is(e),
    }
    out
}

/// `r` after conversion to `ty`: all of the type if some values do not fit.
fn fit(r: Range, ty: IntTy) -> Range {
    let whole = range_of(ty);
    match r.0 >= whole.0 && r.1 <= whole.1 {
        true => r,
        false => whole,
    }
}

/// Intervals of the numbers in one function.
struct Limits<'a> {
    stores: &'a Stores<'a>,
    known: &'a BTreeMap<Id, Range>,
    hidden: &'a HashSet<Root>,
}

#[derive(Clone, Default)]
struct State(PlaceMap<Range>);

impl Domain for State {
    fn join(&mut self, o: &Self) -> bool {
        self.0.join_with(&o.0, |a, b| {
            let (a, b) = (a?, b?);
            Some(join(*a, *b))
        })
    }

    fn widen(&mut self, o: &Self) -> bool {
        self.0.join_with(&o.0, |a, b| {
            let (a, b) = (a?, b?);
            let both = join(*a, *b);
            // Few values settle by themselves.
            (both == *a || both.1 - both.0 <= FEW).then_some(both)
        })
    }

    fn forget(&mut self, var: &Place) {
        self.0.kill(var);
    }
}

/// Intervals up to this size are not widened.
const FEW: Num = 16;

const ALL: Range = (Num::MIN / 4, Num::MAX / 4);

impl Limits<'_> {
    fn program(&self) -> &Program {
        self.stores.program
    }

    fn type_range(&self, f: FnIdx, e: &Expr) -> Option<IntTy> {
        number_type(self.program(), f, e)
    }

    /// The place `e` names, if what is learnt about it holds until it is seen
    /// to be written.
    fn place(&self, e: &Expr) -> Option<Place> {
        let p = Place::of(e).filter(|p| !matches!(e, Expr::Cast { .. }) && p.is_precise())?;
        let known = match e {
            Expr::Var { scope, .. } => *scope != Scope::Global && !self.hidden.contains(&p.root),
            e => self
                .stores
                .id(e)
                .is_some_and(|i| self.known.contains_key(&i)),
        };
        known.then_some(p)
    }

    fn eval(&self, f: FnIdx, e: &Expr, st: &State) -> Range {
        let whole = |e| self.type_range(f, e).map_or(ALL, range_of);
        match e {
            Expr::Int { v } => ((*v).into(), (*v).into()),
            Expr::Sizeof { v, .. } => ((*v).into(), (*v).into()),
            Expr::Cast { ty, e } => match int_type(ty) {
                Some(ty) => fit(self.eval(f, e, st), ty),
                None => ALL,
            },
            Expr::Bin { op, .. } if Rel::parse(op).is_some() => (0, 1),
            Expr::Un { op, .. } if op == "!" => (0, 1),
            Expr::Bin { op, l, r } => {
                let Some(ty) = self.type_range(f, e) else {
                    return ALL;
                };
                let side = |e: &Expr| fit(self.eval(f, e, st), ty);
                fit(compute(op, side(l), side(r)), ty)
            }
            Expr::Var { .. } | Expr::Field { .. } | Expr::Index { .. } | Expr::Deref { .. } => {
                let ty = whole(e);
                if let Some(v) = self.place(e).and_then(|p| st.0.get(&p)) {
                    return *v;
                }
                let own = self.stores.id(e).and_then(|i| self.known.get(&i));
                own.copied().unwrap_or(ty)
            }
            _ => whole(e),
        }
    }

    /// The range of what a call returns.
    fn result(&self, at: Point) -> Range {
        let program = self.program();
        if let Some(all) = program.call_results(at) {
            if let (Some(a), Some(b)) = (all.first(), all.last()) {
                return ((*a).into(), (*b).into());
            }
        }
        let mut out: Option<Range> = None;
        for t in program
            .calls()
            .site(at)
            .into_iter()
            .flat_map(|s| s.callees())
        {
            let ty = program.return_type(&t.func).and_then(int_type);
            let r = ty.map_or(ALL, range_of);
            out = Some(out.map_or(r, |o| join(o, r)));
        }
        out.unwrap_or(ALL)
    }

    /// Learns that `e` lies in `r`. False if it cannot.
    fn learn(&self, f: FnIdx, e: &Expr, r: Range, st: &mut State) -> bool {
        if expr::const_int(e).is_some() {
            return true;
        }
        let now = self.eval(f, e, st);
        let new = (now.0.max(r.0), now.1.min(r.1));
        if new.0 > new.1 {
            return false;
        }
        match e {
            Expr::Cast { ty, e: x } => {
                let (Some(to), inner) = (int_type(ty), self.eval(f, x, st)) else {
                    return true;
                };
                let whole = range_of(to);
                let from = self.type_range(f, x).map_or(ALL, range_of);
                if inner.0 >= whole.0 && inner.1 <= whole.1 {
                    return self.learn(f, x, new, st);
                }
                // A negative number would have become larger than this.
                if !to.1 && from.1 <= whole.1 && new.1 <= from.1 {
                    return self.learn(f, x, (new.0.max(0), new.1), st);
                }
                true
            }
            Expr::Bin { op, l, r: k } => {
                let Some(k) = expr::const_int(k).map(Num::from) else {
                    return true;
                };
                let ty = self.type_range(f, e).map_or(ALL, range_of);
                let own = self.eval(f, l, st);
                let fits = |r: Range| r.0 >= ty.0 && r.1 <= ty.1;
                match op.as_str() {
                    "+" if fits((own.0 + k, own.1 + k)) => {
                        self.learn(f, l, (new.0 - k, new.1 - k), st)
                    }
                    "-" if fits((own.0 - k, own.1 - k)) => {
                        self.learn(f, l, (new.0 + k, new.1 + k), st)
                    }
                    "/" if k > 0 && own.0 >= 0 => {
                        self.learn(f, l, (new.0 * k, new.1.min(1 << 65) * k + k - 1), st)
                    }
                    _ => true,
                }
            }
            e => {
                if let Some(p) = self.place(e) {
                    st.0.set(p, new);
                }
                true
            }
        }
    }

    /// The field that ends a path changes, in whatever object.
    fn forget_field(&self, dst: &Expr, st: &mut State) {
        let Some((record, name)) = field(dst) else {
            return;
        };
        let is = |x: &Proj| matches!(x, Proj::Field { record: r, name: n } if (*r, *n) == (record, name));
        st.0.retain(|p, _| !p.path.iter().any(is));
    }

    fn assign(&self, dst: &Expr, v: Option<Range>, st: &mut State) {
        self.forget_field(dst, st);
        if let Some(p) = Place::of(dst) {
            st.0.kill(&p);
        }
        if let (Some(p), Some(v)) = (self.place(dst), v) {
            st.0.set(p, v);
        }
    }
}

impl Analysis for Limits<'_> {
    type State = State;

    fn entry(&self, _: FnIdx) -> State {
        State::default()
    }

    fn stmt(&self, at: Point, s: &Stmt, st: &mut State) {
        let f = at.func;
        match &s.kind {
            StmtKind::Assign { dst, src } => {
                let t = self.program().type_of(f, dst);
                if t.is_some_and(|t| t.kind == TyKind::Record) {
                    st.0.retain(|p, _| p.path.is_empty());
                }
                let ty = t.and_then(int_type);
                let v = ty.map(|ty| fit(self.eval(f, src, st), ty));
                self.assign(dst, v, st);
            }
            StmtKind::Call { dst, args, .. } => {
                let site = self.program().calls().site(at);
                let library = site.is_some_and(|s| {
                    let mut all = s.targets.iter().peekable();
                    all.peek().is_some() && all.all(|t| t.func.def().is_none())
                });
                let objects = args
                    .iter()
                    .any(|a| matches!(self.stores.view(f, a), Some(View::Record(_) | View::Any)));
                if !library || objects {
                    st.0.retain(|p, _| p.path.is_empty());
                }
                if let Some(d) = dst {
                    let ty = self.program().type_of(f, d).and_then(int_type);
                    self.assign(d, ty.map(|ty| fit(self.result(at), ty)), st);
                }
            }
            StmtKind::Uninit { var } => st.0.kill(&Place::var(Root::Local(var.as_str().into()))),
            StmtKind::Opaque { .. } => {}
        }
    }

    fn edge(&self, edge: &Edge, st: &mut State) -> bool {
        let f = edge.from.func;
        match &edge.kind {
            EdgeKind::Always => true,
            EdgeKind::Case { value, values } => {
                let all = values.as_slice();
                let (Some(a), Some(b)) = (all.first(), all.last()) else {
                    return true;
                };
                match a.0 > i64::MIN && b.1 < i64::MAX {
                    true => self.learn(f, value, (a.0.into(), b.1.into()), st),
                    false => true,
                }
            }
            EdgeKind::Cond(t) => {
                let side = |e: &Expr, st: &State| -> Option<Range> {
                    let r = self.eval(f, e, st);
                    match (t.unsigned && r.0 < 0, expr::const_int(e)) {
                        (false, _) => Some(r),
                        (true, Some(k)) => Some(((k as u64).into(), (k as u64).into())),
                        (true, None) => None,
                    }
                };
                let (Some(a), Some(b)) = (side(t.lhs, st), side(t.rhs, st)) else {
                    return true;
                };
                let (x, y) = match t.rel {
                    Rel::Lt => ((ALL.0, b.1 - 1), (a.0 + 1, ALL.1)),
                    Rel::Le => ((ALL.0, b.1), (a.0, ALL.1)),
                    Rel::Gt => ((b.0 + 1, ALL.1), (ALL.0, a.1 - 1)),
                    Rel::Ge => ((b.0, ALL.1), (ALL.0, a.1)),
                    Rel::Eq => (b, a),
                    Rel::Ne => {
                        // Only at the ends of an interval does it say something.
                        let without = |a: Range, b: Range| match b.0 == b.1 {
                            true if a.0 == b.0 => (a.0 + 1, a.1),
                            true if a.1 == b.0 => (a.0, a.1 - 1),
                            _ => a,
                        };
                        (without(a, b), without(b, a))
                    }
                };
                self.learn(f, t.lhs, x, st) && self.learn(f, t.rhs, y, st)
            }
        }
    }
}
