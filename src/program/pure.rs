//! Functions that only read, and calls of them that give the same twice:
//! `if (!find(k)) return; find(k)->n++;`.
//!
//! A second call gives what the first did if the arguments are the same
//! expressions, and nothing that they or the function read was written since.
//! A write to a field changes nothing for a function that never reads a field
//! of that name; any other write to memory may change everything.

use super::expr::{stmt_exprs, strip_casts, term_expr, walk};
use super::{summarize, FnIdx, Place, Point, Program, Root, Summaries, Target, Via};
use crate::ir::*;
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

/// More earlier calls than this are not remembered.
const MAX_KEPT: usize = 8;

/// A field, by record and name, or a whole global.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Cell {
    Field(String, String),
    Global(String),
}

/// What a function that does nothing but read looks at.
#[derive(Debug, Clone, Default, PartialEq)]
struct Reads {
    cells: BTreeSet<Cell>,
    /// Memory that has no such name, such as the characters of a string.
    other: bool,
}

/// The functions of a program that only read.
pub struct Pure<'a> {
    program: &'a Program,
    /// The inner `None`: it may do anything else.
    reads: Summaries<Option<Option<Rc<Reads>>>>,
    /// By function: see [`exposed`].
    exposed: RefCell<HashMap<FnIdx, Rc<HashSet<Root>>>>,
}

/// The result of a call, as long as calling again would give the same.
#[derive(Debug, Clone, PartialEq)]
struct Kept {
    callee: FnIdx,
    args: Vec<Expr>,
    /// The last call that gave it.
    call: (u32, u32),
    /// It is not zero.
    found: bool,
}

/// Earlier calls on one path.
#[derive(Debug, Clone, Default)]
pub struct Earlier {
    calls: Vec<Kept>,
}

impl Earlier {
    /// Keeps what holds on both paths.
    pub fn join(&mut self, other: &Earlier) -> bool {
        let mut changed = false;
        self.calls.retain_mut(|k| {
            let same = |o: &&Kept| o.callee == k.callee && o.args == k.args;
            let found = match other.calls.iter().find(same) {
                Some(o) if o.call == k.call => k.found && o.found,
                Some(o) if k.found && o.found => true,
                _ => {
                    changed = true;
                    return false;
                }
            };
            changed |= found != k.found;
            k.found = found;
            true
        });
        changed
    }

    /// The variable is not read any more before it is written.
    pub fn forget(&mut self, var: &Place) {
        self.calls.retain(|k| !k.mentions(&var.root));
    }

    /// The result of the call at this block and statement is not zero.
    pub fn found(&mut self, call: (u32, u32)) {
        for k in self.calls.iter_mut().filter(|k| k.call == call) {
            k.found = true;
        }
    }
}

impl Kept {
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

impl<'a> Pure<'a> {
    pub fn new(program: &'a Program) -> Pure<'a> {
        let reads = summarize(program, |f, done| Some(reads_of(program, f, done)));
        Pure {
            program,
            reads,
            exposed: RefCell::default(),
        }
    }

    fn is_exposed(&self, f: FnIdx, root: &Root) -> bool {
        let mut known = self.exposed.borrow_mut();
        let known = known.entry(f);
        let known = known.or_insert_with(|| Rc::new(exposed(self.program, f)));
        known.contains(root)
    }

    fn of(&self, f: FnIdx) -> Option<&Rc<Reads>> {
        self.reads.get(f).as_ref()?.as_ref()
    }

    pub fn only_reads(&self, f: FnIdx) -> bool {
        self.of(f).is_some()
    }

    /// The project function a call runs, if it only reads.
    fn target(&self, at: Point) -> Option<FnIdx> {
        only_target(self.program, at)?.func.def()
    }

    /// Forgets the calls that a statement may change the result of. Of a call
    /// this is only what the called function does; [`call`](Self::call) sees to
    /// the rest.
    pub fn outdate(&self, at: Point, stmt: &Stmt, st: &mut Earlier) {
        match &stmt.kind {
            StmtKind::Assign { dst, .. } => self.written(at, dst, st),
            StmtKind::Call { .. } => {
                let quiet = only_target(self.program, at).is_some_and(|t| match t.func.def() {
                    Some(g) => self.of(g).is_some(),
                    None => only_looks(self.program, t),
                });
                if !quiet {
                    st.calls.clear();
                }
            }
            StmtKind::Uninit { var } => {
                let root = Root::Local(var.as_str().into());
                st.calls.retain(|k| !k.mentions(&root));
            }
            StmtKind::Opaque { .. } => st.calls.clear(),
        }
    }

    /// Forgets the calls that storing something in `dst` may change.
    fn written(&self, at: Point, dst: &Expr, st: &mut Earlier) {
        if st.calls.is_empty() {
            return;
        }
        let Some(p) = Place::of(dst) else {
            return st.calls.clear();
        };
        st.calls.retain(|k| !k.mentions(&p.root) || p.is_indirect());
        if is_variable(self.program, at.func, dst) && !self.is_exposed(at.func, &p.root) {
            return;
        }
        // Storing a structure changes all fields in it.
        let ty = self.program.type_of(at.func, dst);
        let whole = ty.is_none_or(|t| matches!(t.kind, TyKind::Record | TyKind::Array));
        let Some(cell) = cell_of(dst).filter(|_| !whole) else {
            return st.calls.clear();
        };
        st.calls.retain(|k| {
            let mut read = Reads::default();
            for a in &k.args {
                look(self.program, at.func, a, &mut read);
            }
            let theirs = self.of(k.callee);
            !read.cells.contains(&cell) && theirs.is_some_and(|r| !r.cells.contains(&cell))
        });
    }

    /// Notes a call, which stores its result. Whether an earlier one shows that
    /// the result is not zero.
    pub fn call(&self, at: Point, args: &[Expr], st: &mut Earlier) -> bool {
        let known = self.note(at, args, st);
        if let Some(dst) = self.program.call(at).and_then(|c| c.dst) {
            self.written(at, dst, st);
        }
        known
    }

    fn note(&self, at: Point, args: &[Expr], st: &mut Earlier) -> bool {
        let call = (at.block, at.stmt);
        // In a loop, the result of the last round has gone.
        st.calls.retain(|k| k.call != call || k.found);
        let Some(callee) = self.target(at).filter(|g| self.of(*g).is_some()) else {
            return false;
        };
        let mut known = st.calls.iter_mut();
        if let Some(k) = known.find(|k| k.callee == callee && k.args == args) {
            k.call = call;
            return k.found;
        }
        if st.calls.len() == MAX_KEPT {
            st.calls.remove(0);
        }
        st.calls.push(Kept {
            callee,
            args: args.to_vec(),
            call,
            found: false,
        });
        false
    }
}

/// What `f` reads. `None` if it may do anything else, such as writing to
/// memory, or reading something that changes by itself.
fn reads_of(
    program: &Program,
    f: FnIdx,
    done: &Summaries<Option<Option<Rc<Reads>>>>,
) -> Option<Rc<Reads>> {
    let mut out = Reads::default();
    let func = program.func(f);
    for (b, block) in func.blocks.iter().zip(0..) {
        for (s, stmt) in b.stmts.iter().zip(0..) {
            let dst = match &s.kind {
                StmtKind::Assign { dst, .. } => Some(dst),
                StmtKind::Call { dst, .. } => {
                    let func = f;
                    let t = only_target(program, Point { func, block, stmt })?;
                    match t.func.def() {
                        // Of a recursive call nothing is known at first.
                        Some(g) => {
                            if let Some(theirs) = done.get(g) {
                                let theirs = theirs.as_ref()?;
                                out.cells.extend(theirs.cells.iter().cloned());
                                out.other |= theirs.other;
                            }
                        }
                        None if only_looks(program, t) => out.other = true,
                        None => return None,
                    }
                    dst.as_ref()
                }
                StmtKind::Uninit { .. } => None,
                StmtKind::Opaque { .. } => return None,
            };
            if dst.is_some_and(|d| !is_variable(program, f, d)) {
                return None;
            }
            for e in stmt_exprs(s) {
                if !look(program, f, e, &mut out) {
                    return None;
                }
            }
        }
        if let Some(e) = term_expr(&b.term) {
            if !look(program, f, e, &mut out) {
                return None;
            }
        }
    }
    Some(Rc::new(out))
}

/// Adds the memory `e` may read. False if it may change by itself.
fn look(program: &Program, f: FnIdx, e: &Expr, out: &mut Reads) -> bool {
    let mut steady = true;
    walk(e, &mut |x| {
        if !matches!(
            x,
            Expr::Var { .. } | Expr::Field { .. } | Expr::Index { .. } | Expr::Deref { .. }
        ) {
            return;
        }
        let ty = program.type_of(f, x);
        steady &= !ty.is_some_and(|t| t.volatile || t.atomic);
        if is_variable(program, f, x) {
            return;
        }
        match cell_of(x) {
            Some(c) => {
                out.cells.insert(c);
            }
            None => out.other = true,
        }
    });
    steady
}

/// The name of the memory an lvalue stands for.
fn cell_of(e: &Expr) -> Option<Cell> {
    match e {
        Expr::Field { record, name, .. } => Some(Cell::Field(record.clone(), name.clone())),
        Expr::Var {
            scope: Scope::Global,
            name,
        } => Some(Cell::Global(name.clone())),
        _ => None,
    }
}

/// The function a call runs, if it is named there.
fn only_target(program: &Program, at: Point) -> Option<&Target> {
    let StmtKind::Call { callee, .. } = &program.stmt(at)?.kind else {
        return None;
    };
    match (callee, &program.calls().site(at)?.targets[..]) {
        (Callee::Direct { .. }, [t]) if t.via == Via::Direct => Some(t),
        _ => None,
    }
}

/// A library function that compares or measures what its arguments point to:
/// it can change nothing through them, and hands out only a number.
fn only_looks(program: &Program, t: &Target) -> bool {
    let super::FnRef::Lib(name) = &t.func else {
        return false;
    };
    let Some(d) = program.decl(name) else {
        return false;
    };
    let mut pointers = d.params.iter().filter(|p| p.kind == TyKind::Ptr).peekable();
    let model = program.models.get(name);
    let opens = model.is_some_and(|m| !m.allocates.is_empty() || !m.sources.is_empty());
    !d.variadic
        && !opens
        && d.ret.kind == TyKind::Int
        && pointers.peek().is_some()
        && pointers.all(|p| p.elem.as_ref().is_some_and(|e| e.s.starts_with("const ")))
}

/// Whether an lvalue is a part of a parameter, temporary or automatic
/// variable, and not something one of them points to.
fn is_variable(program: &Program, f: FnIdx, e: &Expr) -> bool {
    match strip_casts(e) {
        Expr::Var { scope, name } => match scope {
            Scope::Global => false,
            Scope::Local => {
                let mut locals = program.func(f).locals.iter();
                locals.any(|v| v.name == *name && !v.is_static)
            }
            Scope::Param | Scope::Temp => true,
        },
        Expr::Field { base, .. } => is_variable(program, f, base),
        Expr::Index { base, .. } => {
            let ty = program.type_of(f, base);
            ty.is_some_and(|t| t.kind == TyKind::Array) && is_variable(program, f, base)
        }
        _ => false,
    }
}

/// Variables that can be written without being named: their address is taken,
/// or they are arrays or structures, which may contain something that is.
fn exposed(program: &Program, f: FnIdx) -> HashSet<Root> {
    let func = program.func(f);
    let whole = |v: &&Var| matches!(v.ty.kind, TyKind::Array | TyKind::Record);
    let locals = func.locals.iter().filter(whole);
    let params = func.params.iter().filter(whole);
    let mut out: HashSet<Root> = locals
        .map(|v| Root::Local(v.name.as_str().into()))
        .chain(params.map(|v| Root::Param(v.name.as_str().into())))
        .collect();
    for b in &func.blocks {
        let stmts = b.stmts.iter().flat_map(stmt_exprs);
        for e in stmts.chain(term_expr(&b.term)) {
            walk(e, &mut |x| {
                if let Expr::Addr { e } = x {
                    let p = Place::of(e).filter(|_| is_variable(program, f, e));
                    out.extend(p.map(|p| p.root));
                }
            });
        }
    }
    out
}
