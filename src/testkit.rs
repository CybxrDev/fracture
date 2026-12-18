//! A tiny builder for FIR, for tests that should not need the C frontend.
//! Control flow is structured: [`if_`] and [`while_`] expand to blocks.

use crate::ir::*;

pub fn ty(kind: TyKind, s: &str) -> Ty {
    Ty {
        s: s.into(),
        kind,
        bits: None,
        signed: None,
        elem: None,
        len: None,
        record: None,
        volatile: false,
        atomic: false,
    }
}
pub fn int_ty() -> Ty {
    ty(TyKind::Int, "int")
}
pub fn void() -> Ty {
    ty(TyKind::Void, "void")
}
pub fn ptr() -> Ty {
    ty(TyKind::Ptr, "char *")
}

fn var(scope: Scope, name: &str) -> Expr {
    Expr::Var {
        scope,
        name: name.into(),
    }
}
pub fn local(name: &str) -> Expr {
    var(Scope::Local, name)
}
pub fn param(name: &str) -> Expr {
    var(Scope::Param, name)
}
pub fn temp(name: &str) -> Expr {
    var(Scope::Temp, name)
}
pub fn global(name: &str) -> Expr {
    var(Scope::Global, name)
}
pub fn int(v: i64) -> Expr {
    Expr::Int { v }
}
pub fn fun(id: &str) -> Expr {
    Expr::Func { id: id.into() }
}
pub fn deref(e: Expr) -> Expr {
    Expr::Deref { e: e.into() }
}
pub fn addr(e: Expr) -> Expr {
    Expr::Addr { e: e.into() }
}
pub fn field(base: Expr, record: &str, name: &str) -> Expr {
    Expr::Field {
        base: base.into(),
        record: record.into(),
        name: name.into(),
    }
}
/// `base->name`
pub fn arrow(base: Expr, record: &str, name: &str) -> Expr {
    field(deref(base), record, name)
}
pub fn index(base: Expr, idx: Expr) -> Expr {
    Expr::Index {
        base: base.into(),
        idx: idx.into(),
    }
}
pub fn not(e: Expr) -> Expr {
    Expr::Un {
        op: "!".into(),
        e: e.into(),
    }
}
pub fn bin(op: &str, l: Expr, r: Expr) -> Expr {
    Expr::Bin {
        op: op.into(),
        l: l.into(),
        r: r.into(),
    }
}

/// A statement of the builder's structured mini-language.
#[derive(Clone)]
pub enum S {
    Plain(StmtKind),
    If(Expr, Vec<S>, Vec<S>),
    While(Expr, Vec<S>),
    /// Value, `(lo, hi, body)` cases, default. Bodies do not fall through.
    Switch(Expr, Vec<(i64, i64, Vec<S>)>, Vec<S>),
    Return(Option<Expr>),
}
pub fn set(dst: Expr, src: Expr) -> S {
    S::Plain(StmtKind::Assign { dst, src })
}
pub fn call(dst: Option<Expr>, func: &str, args: Vec<Expr>) -> S {
    S::Plain(StmtKind::Call {
        dst,
        callee: Callee::Direct { func: func.into() },
        args,
    })
}
pub fn icall(dst: Option<Expr>, expr: Expr, args: Vec<Expr>) -> S {
    S::Plain(StmtKind::Call {
        dst,
        callee: Callee::Indirect { expr },
        args,
    })
}
pub fn if_(cond: Expr, then: Vec<S>, els: Vec<S>) -> S {
    S::If(cond, then, els)
}
pub fn while_(cond: Expr, body: Vec<S>) -> S {
    S::While(cond, body)
}
pub fn ret(e: Expr) -> S {
    S::Return(Some(e))
}
pub fn ret_void() -> S {
    S::Return(None)
}

/// Starts a function. Its statements get increasing line numbers, from 1.
pub fn func(id: &str, ret: Ty) -> Function {
    Function {
        id: id.into(),
        name: id.rsplit("::").next().unwrap().into(),
        internal: id.contains("::"),
        loc: loc("", 0),
        end_line: 0,
        params: vec![],
        ret,
        variadic: false,
        attrs: vec![],
        locals: vec![],
        entry: 0,
        blocks: vec![],
    }
}

fn loc(file: &str, line: u32) -> Loc {
    Loc {
        file: file.into(),
        line,
        col: 1,
        macro_name: None,
    }
}

impl Function {
    pub fn param(mut self, name: &str, ty: Ty) -> Self {
        self.params.push(Var {
            name: name.into(),
            ty,
            is_static: false,
        });
        self
    }
    pub fn local(mut self, name: &str, ty: Ty) -> Self {
        self.locals.push(Var {
            name: name.into(),
            ty,
            is_static: false,
        });
        self
    }
    pub fn at(mut self, file: &str, line: u32) -> Self {
        self.loc = loc(file, line);
        self
    }
    pub fn body(mut self, stmts: Vec<S>) -> Self {
        let mut b = Builder {
            blocks: vec![],
            line: self.loc.line,
            file: self.loc.file.clone(),
        };
        let entry = b.new_block();
        let last = b.lower(entry, stmts);
        if let Some(last) = last {
            b.end(last, TermKind::Return { value: None });
        }
        self.end_line = b.line;
        self.blocks = b.blocks;
        self
    }
}

struct Builder {
    blocks: Vec<Block>,
    line: u32,
    file: String,
}

impl Builder {
    fn new_block(&mut self) -> u32 {
        let id = self.blocks.len() as u32;
        let term = Term {
            loc: loc(&self.file, self.line),
            kind: TermKind::Unreachable,
        };
        self.blocks.push(Block {
            id,
            stmts: vec![],
            term,
        });
        id
    }

    fn end(&mut self, b: u32, kind: TermKind) {
        self.blocks[b as usize].term = Term {
            loc: loc(&self.file, self.line),
            kind,
        };
    }

    /// Lowers into `b`; returns the open block at the end, if any.
    fn lower(&mut self, mut b: u32, stmts: Vec<S>) -> Option<u32> {
        for s in stmts {
            self.line += 1;
            match s {
                S::Plain(kind) => {
                    let loc = loc(&self.file, self.line);
                    self.blocks[b as usize].stmts.push(Stmt { loc, kind });
                }
                S::If(cond, then, els) => {
                    let (t, e) = (self.new_block(), self.new_block());
                    self.end(
                        b,
                        TermKind::Branch {
                            cond,
                            then: t,
                            els: e,
                        },
                    );
                    b = self.join(vec![(t, then), (e, els)])?;
                }
                S::While(cond, body) => {
                    let (head, inner, after) =
                        (self.new_block(), self.new_block(), self.new_block());
                    self.end(b, TermKind::Goto { to: head });
                    self.end(
                        head,
                        TermKind::Branch {
                            cond,
                            then: inner,
                            els: after,
                        },
                    );
                    if let Some(end) = self.lower(inner, body) {
                        self.end(end, TermKind::Goto { to: head });
                    }
                    b = after;
                }
                S::Switch(value, cases, default) => {
                    let mut arms = vec![];
                    let mut table = vec![];
                    for (lo, hi, body) in cases {
                        let to = self.new_block();
                        table.push(Case { lo, hi, to });
                        arms.push((to, body));
                    }
                    let d = self.new_block();
                    arms.push((d, default));
                    self.end(
                        b,
                        TermKind::Switch {
                            value,
                            cases: table,
                            default: d,
                        },
                    );
                    b = self.join(arms)?;
                }
                S::Return(value) => {
                    self.end(b, TermKind::Return { value });
                    return None;
                }
            }
        }
        Some(b)
    }

    fn join(&mut self, arms: Vec<(u32, Vec<S>)>) -> Option<u32> {
        let open: Vec<u32> = arms
            .into_iter()
            .filter_map(|(b, body)| self.lower(b, body))
            .collect();
        if open.is_empty() {
            return None;
        }
        let after = self.new_block();
        for b in open {
            self.end(b, TermKind::Goto { to: after });
        }
        Some(after)
    }
}

pub fn unit(file: &str) -> Unit {
    Unit {
        fir_version: FIR_VERSION,
        language: "c".into(),
        file: file.into(),
        functions: vec![],
        decls: vec![],
        globals: vec![],
        records: vec![],
        diagnostics: vec![],
    }
}

impl Unit {
    /// Adds a function; locations without a file get the unit's.
    pub fn with(mut self, mut f: Function) -> Self {
        let own = |l: &mut Loc| {
            if l.file.is_empty() {
                l.file = self.file.clone();
            }
        };
        own(&mut f.loc);
        for b in &mut f.blocks {
            b.stmts.iter_mut().for_each(|s| own(&mut s.loc));
            own(&mut b.term.loc);
        }
        self.functions.push(f);
        self
    }

    pub fn with_global(mut self, id: &str, ty: Ty, init_funcs: Vec<InitFunc>) -> Self {
        let loc = loc(&self.file, 1);
        self.globals.push(Global {
            is_extern: false,
            id: id.into(),
            name: id.into(),
            ty,
            loc,
            init_funcs,
        });
        self
    }
}
