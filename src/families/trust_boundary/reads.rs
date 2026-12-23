//! Calls that read the same thing twice: `if (len(p) > 16) return; n = len(p);`.
//!
//! The second call gives what the first did, so what was learnt about the
//! first result holds for it, if
//! * one known function is called, and it only reads: see [`Reads::of`];
//! * the arguments are the same expressions, and no variable in them was
//!   written since;
//! * nothing the function or the arguments read may have been written since.
//!
//! Any write to memory and any call to something that does more than read ends
//! this. The one exception rests on what the family assumes elsewhere, too: a
//! structure that holds pointers is not an image of bytes from outside. A
//! number or pointer stored in a field of one does not change bytes that are
//! reached from another variable.
//!
//! The common value is kept in the state under a name of its own, which the
//! variables holding it are aliases of.

use super::taint::{Summary, Taint};
use super::value::{int_type, State};
use crate::ir::*;
use crate::program::expr::walk;
use crate::program::summary::Summaries;
use crate::program::*;
use std::collections::HashSet;
use std::sync::Arc;

/// More earlier calls than this are not remembered.
const MAX_KEPT: usize = 16;

/// What a function that does nothing but read looks at, besides its arguments.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Reads {
    /// At most single bytes behind pointers.
    Bytes,
    /// Any memory.
    Memory,
}

/// The result of a call, as long as calling again would give the same.
#[derive(Debug, PartialEq)]
pub struct Read {
    callee: FnIdx,
    args: Vec<Expr>,
    /// The name of the value.
    pub value: Place,
    /// If only bytes are read: the variables they are reached from.
    from: Option<Vec<Root>>,
}

/// Calls `f` on every lvalue whose content is needed for the value of `e`, and
/// on arrays, of which only the address is: see [`is_array`].
fn loads<'e>(e: &'e Expr, f: &mut dyn FnMut(&'e Expr)) {
    match e {
        Expr::Var { .. } => f(e),
        Expr::Deref { .. } | Expr::Field { .. } | Expr::Index { .. } => {
            f(e);
            address(e, f);
        }
        Expr::Addr { e } => address(e, f),
        Expr::Un { e, .. } | Expr::Cast { e, .. } => loads(e, f),
        Expr::Bin { l, r, .. } => {
            loads(l, f);
            loads(r, f);
        }
        _ => {}
    }
}

/// The same for the address of `e`.
fn address<'e>(e: &'e Expr, f: &mut dyn FnMut(&'e Expr)) {
    match e {
        Expr::Deref { e } => loads(e, f),
        Expr::Field { base, .. } => address(base, f),
        Expr::Index { base, idx } => {
            loads(base, f);
            loads(idx, f);
        }
        Expr::Cast { e, .. } => address(e, f),
        _ => {}
    }
}

/// Whether an lvalue is a part of a parameter, temporary or automatic
/// variable, and not something one of them points to.
fn is_variable(program: &Program, f: FnIdx, e: &Expr) -> bool {
    match e {
        Expr::Var { scope, name } => match scope {
            Scope::Global => false,
            Scope::Local => {
                let mut locals = program.func(f).locals.iter();
                locals.any(|v| v.name == *name && !v.is_static)
            }
            Scope::Param | Scope::Temp => true,
        },
        Expr::Field { base, .. } => is_variable(program, f, base),
        Expr::Index { base, .. } => is_array(program, f, base) && is_variable(program, f, base),
        _ => false,
    }
}

/// The value of an array is its address, which never changes.
fn is_array(program: &Program, f: FnIdx, e: &Expr) -> bool {
    let ty = program.type_of(f, e);
    ty.is_some_and(|t| t.kind == TyKind::Array)
}

/// Memory that may change by itself.
fn is_fickle(program: &Program, f: FnIdx, e: &Expr) -> bool {
    let ty = program.type_of(f, e);
    ty.is_some_and(|t| t.volatile || t.atomic)
}

/// Variables that can be written without being named: their address is taken,
/// or they are arrays or structures, which may contain some.
pub fn exposed(program: &Program, f: FnIdx) -> HashSet<Root> {
    let func = program.func(f);
    let mut out = HashSet::new();
    let whole = |v: &&Var| v.is_static || matches!(v.ty.kind, TyKind::Array | TyKind::Record);
    for v in func.locals.iter().filter(whole) {
        out.insert(Root::Local(v.name.as_str().into()));
    }
    for v in func.params.iter().filter(whole) {
        out.insert(Root::Param(v.name.as_str().into()));
    }
    for b in &func.blocks {
        let stmts = b.stmts.iter().flat_map(expr::stmt_exprs);
        for e in stmts.chain(expr::term_expr(&b.term)) {
            walk(e, &mut |x| {
                if let Expr::Addr { e } = x {
                    // Not `&p[1]` for a pointer `p`.
                    let p = Place::of(e).filter(|_| is_variable(program, f, e));
                    out.extend(p.map(|p| p.root));
                }
            });
        }
    }
    out
}

impl Reads {
    /// What `f` reads. `None` if it may do anything else, such as writing to
    /// memory, calling a library function, or reading something volatile.
    pub fn of(program: &Program, f: FnIdx, done: &Summaries<Summary>) -> Option<Reads> {
        let mut out = Some(Reads::Bytes);
        let mut look = |e: &Expr| {
            loads(e, &mut |x| {
                if is_fickle(program, f, x) {
                    out = None;
                } else if !is_variable(program, f, x) && !is_array(program, f, x) {
                    let ty = program.type_of(f, x).and_then(int_type);
                    if !matches!(ty, Some((8, _))) || Place::of(x).is_some_and(|p| p.is_global()) {
                        out = out.map(|_| Reads::Memory);
                    }
                }
            })
        };
        let func = program.func(f);
        let mut called = Reads::Bytes;
        for (b, n) in func.blocks.iter().zip(0..) {
            for (s, i) in b.stmts.iter().zip(0..) {
                let dst = match &s.kind {
                    StmtKind::Assign { dst, src } => {
                        look(src);
                        Some(dst)
                    }
                    StmtKind::Call { dst, args, .. } => {
                        args.iter().for_each(&mut look);
                        let at = Point {
                            func: f,
                            block: n,
                            stmt: i,
                        };
                        let g = only_target(program, at)?;
                        called = called.max(done.get(g).reads?);
                        dst.as_ref()
                    }
                    StmtKind::Uninit { .. } => None,
                    StmtKind::Opaque { .. } => return None,
                };
                if let Some(dst) = dst {
                    if !is_variable(program, f, dst) || is_fickle(program, f, dst) {
                        return None;
                    }
                    address(dst, &mut |x| look(x));
                }
            }
            expr::term_expr(&b.term).into_iter().for_each(&mut look);
        }
        out.map(|r| r.max(called))
    }
}

/// The function a call runs, if it is named there and part of the program.
fn only_target(program: &Program, at: Point) -> Option<FnIdx> {
    let StmtKind::Call { callee, .. } = &program.stmt(at)?.kind else {
        return None;
    };
    match (callee, &program.calls().site(at)?.targets[..]) {
        (Callee::Direct { .. }, [t]) => t.func.def(),
        _ => None,
    }
}

impl State {
    /// Forgets the earlier calls that `such` holds for.
    fn drop_reads(&mut self, such: impl Fn(&Read) -> bool) {
        let mut gone = vec![];
        self.reads.retain(|r| {
            let drop = such(r);
            if drop {
                gone.push(r.value.clone());
            }
            !drop
        });
        for p in gone {
            self.vals.remove(&p);
            // Variables that hold the value are still equal to each other.
            self.aliases.kill(&p);
        }
    }

    /// Keeps the earlier calls that were made on both paths. To be done after
    /// joining the aliases and before joining the values.
    pub fn join_reads(&mut self, other: &State) -> bool {
        let before = self.reads.len();
        self.drop_reads(|r| !other.reads.iter().any(|o| **o == *r));
        self.reads.len() != before
    }

    /// A variable is not read any more before it is written.
    pub fn forget_reads(&mut self, var: &Place) {
        self.drop_reads(|r| r.mentions(&var.root));
    }
}

impl Read {
    fn mentions(&self, root: &Root) -> bool {
        let mut found = false;
        for a in &self.args {
            walk(a, &mut |x| {
                if let Expr::Var { .. } = x {
                    found |= Place::of(x).is_some_and(|p| p.root == *root);
                }
            });
        }
        found
    }
}

impl Taint<'_> {
    /// Forgets earlier calls that a statement may change the result of. For
    /// calls, only what the called function does; see
    /// [`written`](Self::written) for storing the result.
    pub fn outdate(&self, at: Point, stmt: &Stmt, st: &mut State) {
        match &stmt.kind {
            StmtKind::Assign { dst, .. } => self.written(at, dst, st),
            StmtKind::Call { .. } => {
                let target = only_target(self.program, at);
                if target.is_none_or(|g| self.summaries.get(g).reads.is_none()) {
                    st.drop_reads(|_| true);
                }
            }
            StmtKind::Uninit { var } => {
                let root = Root::Local(var.as_str().into());
                match st.exposed.contains(&root) {
                    true => st.drop_reads(|_| true),
                    false => st.drop_reads(|r| r.mentions(&root)),
                }
            }
            StmtKind::Opaque { .. } => st.drop_reads(|_| true),
        }
    }

    /// The same for storing something in `dst`.
    pub fn written(&self, at: Point, dst: &Expr, st: &mut State) {
        if st.reads.is_empty() {
            return;
        }
        let Some(p) = Place::of(dst) else {
            return st.drop_reads(|_| true);
        };
        if is_variable(self.program, at.func, dst) && !st.exposed.contains(&p.root) {
            let from = |r: &Read| r.from.iter().flatten().any(|x| *x == p.root);
            return st.drop_reads(|r| r.mentions(&p.root) || from(r));
        }
        if !self.is_apart(at.func, dst, &p) {
            return st.drop_reads(|_| true);
        }
        let mut roots: Vec<Root> = st
            .aliases
            .locations(&p)
            .into_iter()
            .map(|l| l.root)
            .collect();
        roots.push(st.aliases.canonical(&p).root);
        st.drop_reads(|r| match &r.from {
            Some(from) => from.iter().any(|x| roots.contains(x)),
            None => true,
        });
    }

    /// Whether this is a number or pointer in a structure that holds pointers.
    fn is_apart(&self, f: FnIdx, e: &Expr, p: &Place) -> bool {
        let fields = p.path.iter().rev();
        let mut fields = fields.map_while(|x| match x {
            Proj::Field { record, .. } => Some(record),
            _ => None,
        });
        let wide = self.program.type_of(f, e).is_some_and(|t| match t.kind {
            TyKind::Ptr => true,
            TyKind::Int => t.bits.is_some_and(|b| b > 8),
            _ => false,
        });
        wide && fields.any(|r| self.built.contains(&**r))
    }

    /// An earlier call that gave what the one at `at` gives.
    pub fn read_before(&self, at: Point, args: &[Expr], st: &State) -> Option<Arc<Read>> {
        if st.reads.is_empty() {
            return None;
        }
        let g = only_target(self.program, at)?;
        let mut all = st.reads.iter();
        all.find(|r| r.callee == g && r.args == args).cloned()
    }

    /// Remembers a call that is about to store its result, if it can be told
    /// when a second one would give the same.
    pub fn new_read(&self, at: Point, args: &[Expr], st: &State) -> Option<Arc<Read>> {
        let (program, f) = (self.program, at.func);
        let callee = only_target(program, at)?;
        let reads = self.summaries.get(callee).reads?;
        int_type(&program.func(callee).ret)?;
        if st.reads.len() >= MAX_KEPT {
            return None;
        }
        let (mut fickle, mut from_memory) = (false, false);
        for a in args {
            loads(a, &mut |x| {
                fickle |= is_fickle(program, f, x);
                if is_array(program, f, x) {
                    return;
                }
                let root = Place::of(x).map(|p| p.root);
                from_memory |=
                    !is_variable(program, f, x) || root.is_none_or(|r| st.exposed.contains(&r));
            });
        }
        if fickle {
            return None;
        }
        let from = || {
            let pointers = args
                .iter()
                .filter(|a| self.is_pointer(f, a) || is_address(a));
            pointers
                .map(|a| Some(self.eval(at, a, st).origin?.root))
                .collect::<Option<Vec<Root>>>()
        };
        Some(Arc::new(Read {
            callee,
            args: args.to_vec(),
            value: Place::var(Root::Temp(
                format!("result of {}:{}", at.block, at.stmt).into(),
            )),
            from: (reads == Reads::Bytes && !from_memory).then(from).flatten(),
        }))
    }

    /// `dst` now holds the result of `read`, stored there by the statement at
    /// `at`. A new one is kept from here on.
    pub fn holds_read(&self, at: Point, dst: &Expr, read: &Arc<Read>, st: &mut State) {
        let ty = |t: Option<&Ty>| t.and_then(int_type);
        let returned = ty(Some(&self.program.func(read.callee).ret));
        let Some(p) = Place::of(dst).filter(Place::is_precise) else {
            return;
        };
        if ty(self.program.type_of(at.func, dst)) != returned {
            return;
        }
        if !st.reads.contains(read) {
            // `n = f(n)`: calling again is something else.
            let own = read.mentions(&p.root) || read.from.iter().flatten().any(|x| *x == p.root);
            let private = is_variable(self.program, at.func, dst) && !st.exposed.contains(&p.root);
            if own || !private {
                return;
            }
            // From an earlier round of a loop.
            st.drop_reads(|r| r.value == read.value);
            st.aliases.kill(&read.value);
            let value = st.load(&p).abs;
            st.vals.set(read.value.clone(), Arc::new(value));
            st.reads.push(read.clone());
        }
        let Root::Temp(name) = &read.value.root else {
            return;
        };
        let value = Expr::Var {
            scope: Scope::Temp,
            name: name.to_string(),
        };
        st.aliases.assign(&p, &value);
    }
}

fn is_address(e: &Expr) -> bool {
    matches!(expr::strip_casts(e), Expr::Addr { .. })
}
