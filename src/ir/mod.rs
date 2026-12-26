//! FIR: the language-neutral representation every frontend produces.
//!
//! These types are the contract between frontends and the engine. The prose
//! version, with lowering rules, is `docs/fir.md`.

mod name;

pub use name::Name;

use serde::{Deserialize, Serialize};

pub const FIR_VERSION: u32 = 1;

/// One compiled source file under its real compiler flags.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Unit {
    pub fir_version: u32,
    pub language: String,
    /// Absolute path of the main source file.
    pub file: String,
    #[serde(default)]
    pub functions: Vec<Function>,
    /// Functions declared (not defined) and referenced in this unit.
    #[serde(default)]
    pub decls: Vec<FnDecl>,
    #[serde(default)]
    pub globals: Vec<Global>,
    #[serde(default)]
    pub records: Vec<Record>,
    /// Compiler errors. A unit with errors is still usable but partial.
    #[serde(default)]
    pub diagnostics: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Loc {
    pub file: String,
    pub line: u32,
    pub col: u32,
    /// Outermost macro this code was expanded from. `line` is the expansion site.
    #[serde(default, rename = "macro", skip_serializing_if = "Option::is_none")]
    pub macro_name: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FnDecl {
    pub name: String,
    pub ret: Ty,
    pub params: Vec<Ty>,
    #[serde(default)]
    pub variadic: bool,
    /// Source attributes such as `noreturn`, `nonnull`, `malloc`.
    #[serde(default)]
    pub attrs: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Function {
    /// Unique in the program: `name`, or `file::name` for internal linkage.
    pub id: String,
    pub name: String,
    #[serde(default)]
    pub internal: bool,
    pub loc: Loc,
    pub end_line: u32,
    pub params: Vec<Var>,
    pub ret: Ty,
    #[serde(default)]
    pub variadic: bool,
    #[serde(default)]
    pub attrs: Vec<String>,
    #[serde(default)]
    pub locals: Vec<Var>,
    pub entry: u32,
    /// Indexed by `Block::id`.
    pub blocks: Vec<Block>,
}

/// A parameter or local. Names are unique within a function; a shadowing
/// declaration is renamed `x#2`, `x#3`, and so on.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Var {
    pub name: Name,
    pub ty: Ty,
    /// Function-scope `static`: shared state despite local scope.
    #[serde(default, rename = "static")]
    pub is_static: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Global {
    /// Unique in the program: `name`, or `file::name` for internal linkage.
    pub id: String,
    pub name: String,
    pub ty: Ty,
    pub loc: Loc,
    /// Only declared in this unit: another one defines it.
    #[serde(default, rename = "extern", skip_serializing_if = "std::ops::Not::not")]
    pub is_extern: bool,
    /// Functions stored by the initialiser, for resolving indirect calls.
    #[serde(default)]
    pub init_funcs: Vec<InitFunc>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct InitFunc {
    /// Record and field that hold it, when the initialiser is for a record.
    #[serde(default)]
    pub record: Option<String>,
    #[serde(default)]
    pub field: Option<String>,
    pub func: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Record {
    pub name: String,
    pub fields: Vec<Field>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Field {
    pub name: Name,
    pub ty: Ty,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Ty {
    /// As written in the source, for display.
    pub s: String,
    pub kind: TyKind,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bits: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub signed: Option<bool>,
    /// Pointee of a pointer or element of an array.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub elem: Option<Box<Ty>>,
    /// Constant array length.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub len: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub record: Option<String>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub volatile: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub atomic: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TyKind {
    Void,
    Int,
    Float,
    Ptr,
    Array,
    Record,
    Func,
    Other,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Block {
    pub id: u32,
    pub stmts: Vec<Stmt>,
    pub term: Term,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Stmt {
    pub loc: Loc,
    #[serde(flatten)]
    pub kind: StmtKind,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case")]
pub enum StmtKind {
    /// `dst` is always an lvalue expression.
    Assign { dst: Expr, src: Expr },
    /// Every call is its own statement. Its value lands in `dst`, normally a
    /// temporary, which later expressions refer to.
    Call {
        #[serde(default)]
        dst: Option<Expr>,
        callee: Callee,
        args: Vec<Expr>,
    },
    /// A local declared without an initialiser.
    Uninit { var: String },
    /// Something the frontend could not express, e.g. inline assembly.
    Opaque { text: String },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "k", rename_all = "snake_case")]
pub enum Callee {
    /// `func` is a `Function::id` when defined in the unit, else the plain name.
    Direct {
        func: String,
    },
    Indirect {
        expr: Expr,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Term {
    pub loc: Loc,
    #[serde(flatten)]
    pub kind: TermKind,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case")]
pub enum TermKind {
    Goto {
        to: u32,
    },
    /// Short-circuit operators are separate branches, so `cond` never contains
    /// `&&` or `||`.
    Branch {
        cond: Expr,
        then: u32,
        els: u32,
    },
    Switch {
        value: Expr,
        cases: Vec<Case>,
        default: u32,
    },
    Return {
        #[serde(default)]
        value: Option<Expr>,
    },
    /// Control never leaves this block, e.g. after a `noreturn` call.
    Unreachable,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Case {
    pub lo: i64,
    pub hi: i64,
    pub to: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Scope {
    Local,
    Param,
    Global,
    /// Introduced by the frontend, assigned exactly once unless it merges `?:`,
    /// `&&` or `||` values.
    Temp,
}

/// Expressions are free of calls and side effects.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "k", rename_all = "snake_case")]
pub enum Expr {
    Int {
        v: i64,
    },
    Float {
        v: f64,
    },
    Str {
        v: String,
    },
    /// A null pointer constant.
    Null,
    /// For `Scope::Global`, `name` is `Global::id`.
    Var {
        scope: Scope,
        name: Name,
    },
    /// A function used as a value.
    Func {
        id: String,
    },
    Deref {
        e: Box<Expr>,
    },
    /// `p->f` is `Field { base: Deref(p) }`; `s.f` is `Field { base: s }`.
    Field {
        base: Box<Expr>,
        record: Name,
        name: Name,
    },
    Index {
        base: Box<Expr>,
        idx: Box<Expr>,
    },
    Addr {
        e: Box<Expr>,
    },
    /// `op` is one of `-`, `~`, `!`.
    Un {
        op: String,
        e: Box<Expr>,
    },
    /// `op` is the C spelling, never an assignment, `&&`, `||` or `,`.
    Bin {
        op: String,
        l: Box<Expr>,
        r: Box<Expr>,
    },
    /// Only casts that change width, signedness or kind.
    Cast {
        ty: Ty,
        e: Box<Expr>,
    },
    Sizeof {
        v: u64,
        text: String,
    },
    Opaque {
        text: String,
    },
}
