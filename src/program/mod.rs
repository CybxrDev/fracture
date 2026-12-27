//! The linked program and the machinery families share.
//!
//! * [`Program`]: all functions, globals and types of every unit, with calls
//!   resolved. Built by a [`Linker`].
//! * [`programs`]: which units form which program.
//! * [`callgraph`]: call sites, indirect call targets, registrations
//!   (signal handlers, threads), bottom-up order, reachability.
//! * [`place`]: access paths, facts keyed by them, must-aliases.
//! * [`flow`]: forward dataflow with facts on branch edges.
//! * [`consts`]: integers known on a path.
//! * [`summary`]: bottom-up per-function summaries.
//! * [`pure`]: functions that only read, called twice.
//! * [`models`]: library knowledge.
//! * [`temps`]: temporaries in text for people.
//! * [`expr`], [`ranges`], [`Fast`]: small helpers.

pub mod callgraph;
pub mod consts;
pub mod effects;
pub mod expr;
mod fatal;
pub mod flow;
mod hash;
pub mod models;
pub mod place;
pub mod programs;
pub mod pure;
pub mod ranges;
mod shortcut;
pub mod summary;
pub mod temps;
mod versions;

pub use callgraph::{CallGraph, CallSite, FnRef, Reach, Registration, Target, Via};
pub use flow::{Analysis, Domain, Edge, Flow, Rel, Step, Test};
pub use hash::Fast;
pub use models::Models;
pub use place::{Aliases, Place, PlaceMap, Proj, Root};
pub use programs::{ProgramSet, Recipe};
pub use ranges::Ranges;
pub use summary::{summarize, Summaries};

use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::Path;
use std::sync::OnceLock;

/// Index of a function defined in the program.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FnIdx(pub u32);

/// A position in a function: a statement of a block, or its terminator when
/// `stmt` equals the number of statements.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Point {
    pub func: FnIdx,
    pub block: u32,
    pub stmt: u32,
}

/// A call statement taken apart.
#[derive(Debug, Clone, Copy)]
pub struct Call<'a> {
    pub loc: &'a Loc,
    pub dst: Option<&'a Expr>,
    pub callee: &'a Callee,
    pub args: &'a [Expr],
}

#[derive(Debug, Clone)]
pub struct UnitInfo {
    pub file: String,
    pub diagnostics: Vec<String>,
}

/// Every unit of a project, linked.
///
/// Ids: file paths inside ids (`file::name`) are shortened relative to
/// [`root`](Self::root), so they do not depend on where the project lives.
/// When two source files define the same external function (several programs
/// in one project), each gets the id `file::name`, and calls resolve to the
/// one in the same unit, or else to those in programs the caller is part of.
/// A file can also be compiled to different code, such as a header under other
/// macros. Then each version is a function of its own, `file#1::name`,
/// `file#2::name`, and a caller has those of its units.
pub struct Program {
    /// Common directory of all source files, with a trailing slash.
    pub root: String,
    pub units: Vec<UnitInfo>,
    pub models: Models,
    functions: Vec<Function>,
    /// Per function: the units that contain it; several if it is in a header.
    units_of: Vec<Vec<u32>>,
    /// Per function: the programs that contain it.
    programs: Vec<ProgramSet>,
    by_id: HashMap<String, Vec<FnIdx>>,
    decls: BTreeMap<String, FnDecl>,
    globals: BTreeMap<String, Global>,
    records: HashMap<String, Record>,
    /// Records that have other fields in some other file.
    ambiguous: HashSet<String>,
    /// Per function: where each temporary is first assigned.
    temps: Vec<HashMap<Name, (u32, u32), Fast>>,
    returns: Vec<bool>,
    /// Per function: everything it can return, if that is a few constants.
    results: Vec<Option<consts::Values>>,
    /// Calls that end the process by raising a signal.
    fatal: HashSet<Point>,
    calls: CallGraph,
    /// Worked out when first asked for.
    effects: OnceLock<effects::AllEffects>,
}

impl Program {
    /// What each function leaves behind.
    pub fn effects(&self) -> &effects::AllEffects {
        self.effects.get_or_init(|| effects::AllEffects::new(self))
    }

    /// Links complete units. For large projects feed a [`Linker`] one unit at
    /// a time instead, so duplicates are dropped early.
    pub fn new(units: impl IntoIterator<Item = Unit>, models: Models) -> Program {
        let mut linker = Linker::default();
        for u in units {
            linker.add(u);
        }
        linker.finish(models)
    }

    /// All defined functions, in a deterministic order.
    pub fn functions(&self) -> impl Iterator<Item = (FnIdx, &Function)> {
        self.functions
            .iter()
            .enumerate()
            .map(|(i, f)| (FnIdx(i as u32), f))
    }

    /// Ids of all functions, by the first unit that has them.
    pub fn functions_by_unit(&self) -> Vec<Vec<String>> {
        let mut out = vec![vec![]; self.units.len()];
        for (f, units) in self.functions.iter().zip(&self.units_of) {
            out[units[0] as usize].push(f.id.clone());
        }
        out
    }

    pub fn len(&self) -> usize {
        self.functions.len()
    }

    pub fn is_empty(&self) -> bool {
        self.functions.is_empty()
    }

    pub fn func(&self, f: FnIdx) -> &Function {
        &self.functions[f.0 as usize]
    }

    /// The function with this program-wide id, if exactly one has it.
    pub fn find(&self, id: &str) -> Option<FnIdx> {
        match self.by_id.get(id)?[..] {
            [f] => Some(f),
            _ => None,
        }
    }

    /// What a function id mentioned in `from`'s body refers to: usually one
    /// definition, several if programs in the project define it differently,
    /// or a library function.
    pub fn resolve(&self, from: FnIdx, id: &str) -> Vec<FnRef> {
        let Some(defs) = self.by_id.get(id) else {
            return vec![FnRef::Lib(id.into())];
        };
        let as_refs = |defs: &[FnIdx]| defs.iter().map(|f| FnRef::Def(*f)).collect();
        if defs.len() == 1 {
            return as_refs(defs);
        }
        let units = |f: FnIdx| &self.units_of[f.0 as usize];
        let own = |unit: &u32| {
            let mut defs = defs.iter();
            defs.position(|d| units(*d).binary_search(unit).is_ok())
        };
        // A caller in several units may have another version in each.
        let own: Option<BTreeSet<usize>> = units(from).iter().map(own).collect();
        if let Some(own) = own {
            return own.into_iter().map(|i| FnRef::Def(defs[i])).collect();
        }
        let programs = self.programs(from);
        let mut near: Vec<FnIdx> = defs.clone();
        near.retain(|d| self.programs(*d).meets(programs));
        // Definitions in no known program only matter if there are no others.
        let known = |d: &FnIdx| self.programs(*d).is_known();
        if programs.is_known() && near.iter().any(known) {
            near.retain(known);
        }
        as_refs(if near.is_empty() { defs } else { &near })
    }

    /// What a function id outside any function refers to.
    fn resolve_anywhere(&self, id: &str) -> Vec<FnRef> {
        match self.by_id.get(id) {
            None => vec![FnRef::Lib(id.into())],
            Some(defs) => defs.iter().map(|f| FnRef::Def(*f)).collect(),
        }
    }

    /// The programs a function is part of.
    pub fn programs(&self, f: FnIdx) -> &ProgramSet {
        &self.programs[f.0 as usize]
    }

    /// The programs in which `from` can reach `to`. Library functions are in
    /// all of them.
    pub fn shared_programs(&self, from: FnIdx, to: &FnRef) -> ProgramSet {
        match to {
            FnRef::Def(g) => self.programs(from).intersect(self.programs(*g)),
            FnRef::Lib(_) => self.programs(from).clone(),
        }
    }

    /// Id of a defined function, or the name of a library function.
    pub fn name<'a>(&'a self, f: &'a FnRef) -> &'a str {
        match f {
            FnRef::Def(f) => &self.func(*f).id,
            FnRef::Lib(n) => n,
        }
    }

    /// Declaration of a function that has no body in the program.
    pub fn decl(&self, name: &str) -> Option<&FnDecl> {
        self.decls.get(name)
    }

    pub fn global(&self, id: &str) -> Option<&Global> {
        self.globals.get(id)
    }

    pub fn globals(&self) -> impl Iterator<Item = &Global> {
        self.globals.values()
    }

    /// Whether a call can write this global directly: project code
    /// (`project`) any, library code those that the library defines, such as
    /// `optind`.
    pub fn may_write(&self, project: bool, place: &Place) -> bool {
        match &place.root {
            Root::Global(g) => project || self.globals.get(&**g).is_some_and(|g| g.is_extern),
            _ => false,
        }
    }

    pub fn records(&self) -> impl Iterator<Item = &Record> {
        self.records.values()
    }

    /// Whether files disagree on what is in the record: two that are private
    /// to their files can have the same name. [`Program::record`] gives one.
    pub fn is_ambiguous(&self, record: &str) -> bool {
        self.ambiguous.contains(record)
    }

    pub fn record(&self, name: &str) -> Option<&Record> {
        self.records.get(name)
    }

    /// The model of a target, if it is a library function with one.
    pub fn model(&self, f: &FnRef) -> Option<&models::FnModel> {
        match f {
            FnRef::Def(_) => None,
            FnRef::Lib(n) => self.models.get(n),
        }
    }

    pub fn calls(&self) -> &CallGraph {
        &self.calls
    }

    /// Whether control can come back from `f`: false for `noreturn` functions
    /// and for wrappers that always end in one.
    pub fn may_return(&self, f: &FnRef) -> bool {
        match f {
            FnRef::Def(f) => self.returns[f.0 as usize],
            FnRef::Lib(n) => {
                !(self.models.get(n).is_some_and(|m| m.noreturn)
                    || self.decls.get(&**n).is_some_and(|d| is_noreturn(&d.attrs)))
            }
        }
    }

    /// Whether the call at `at` can come back: false if all its targets are
    /// known and none returns.
    pub fn call_returns(&self, at: Point) -> bool {
        match self.calls.site(at) {
            Some(s) => !self.fatal.contains(&at) && s.may_return(|f| self.may_return(f)),
            None => true,
        }
    }

    /// Everything a call can return, if that is a few constants.
    pub fn call_results(&self, at: Point) -> Option<consts::Values> {
        let mut out: consts::Values = vec![];
        for t in self.calls.site(at)?.callees() {
            out.extend(self.results[t.func.def()?.0 as usize].as_ref()?);
        }
        out.sort_unstable();
        out.dedup();
        (!out.is_empty()).then_some(out)
    }

    pub fn block(&self, at: Point) -> &Block {
        &self.func(at.func).blocks[at.block as usize]
    }

    /// The statement at a point; `None` for a terminator.
    pub fn stmt(&self, at: Point) -> Option<&Stmt> {
        self.block(at).stmts.get(at.stmt as usize)
    }

    pub fn loc(&self, at: Point) -> &Loc {
        let b = self.block(at);
        b.stmts
            .get(at.stmt as usize)
            .map_or(&b.term.loc, |s| &s.loc)
    }

    /// The call at a point, if that statement is one.
    pub fn call(&self, at: Point) -> Option<Call<'_>> {
        as_call(self.stmt(at)?)
    }

    /// Index of a parameter by name.
    pub fn param_index(&self, f: FnIdx, name: &str) -> Option<u32> {
        let i = self.func(f).params.iter().position(|p| p.name == name)?;
        Some(i as u32)
    }

    /// The function a call runs, if it is named there and only one can be
    /// meant.
    pub fn only_target(&self, at: Point) -> Option<&Target> {
        let StmtKind::Call { callee, .. } = &self.stmt(at)?.kind else {
            return None;
        };
        match (callee, &self.calls().site(at)?.targets[..]) {
            (Callee::Direct { .. }, [t]) => Some(t),
            _ => None,
        }
    }

    /// Whether an lvalue is a part of a parameter, temporary or automatic
    /// variable, and not something one of them points to. A cast makes a new
    /// value, so what is inside one is not.
    pub fn is_variable(&self, f: FnIdx, e: &Expr) -> bool {
        match e {
            Expr::Var { scope, name } => match scope {
                Scope::Global => false,
                Scope::Local => {
                    let mut locals = self.func(f).locals.iter();
                    locals.any(|v| v.name == *name && !v.is_static)
                }
                Scope::Param | Scope::Temp => true,
            },
            Expr::Field { base, .. } => self.is_variable(f, base),
            Expr::Index { base, .. } => {
                let ty = self.type_of(f, base);
                ty.is_some_and(|t| t.kind == TyKind::Array) && self.is_variable(f, base)
            }
            _ => false,
        }
    }

    /// Static type of an expression inside `f`, where declarations tell it.
    /// A temporary has the type of what is first assigned to it: a call's
    /// result or an expression. Integer arithmetic has no known type.
    pub fn type_of<'a>(&'a self, f: FnIdx, e: &'a Expr) -> Option<&'a Ty> {
        let func = self.func(f);
        let named =
            |vars: &'a [Var], name: &str| vars.iter().find(|v| v.name == *name).map(|v| &v.ty);
        match e {
            Expr::Var { scope, name } => match scope {
                Scope::Global => Some(&self.globals.get(&**name)?.ty),
                Scope::Param => named(&func.params, name),
                Scope::Local => named(&func.locals, name),
                Scope::Temp => self.temp_type(f, *name),
            },
            Expr::Deref { e } => self.type_of(f, e)?.elem.as_deref(),
            Expr::Index { base, .. } => self.type_of(f, base)?.elem.as_deref(),
            Expr::Field { record, name, .. } => {
                let r = self.records.get(&**record)?;
                Some(&r.fields.iter().find(|x| x.name == *name)?.ty)
            }
            Expr::Cast { ty, .. } => Some(ty),
            // Pointer arithmetic keeps the pointer's type.
            Expr::Bin { op, l, .. } if matches!(op.as_str(), "+" | "-") => self
                .type_of(f, l)
                .filter(|t| matches!(t.kind, TyKind::Ptr | TyKind::Array)),
            _ => None,
        }
    }

    /// Static type of a temporary, by name.
    pub fn temp_type(&self, f: FnIdx, name: Name) -> Option<&Ty> {
        let &(block, stmt) = self.temps[f.0 as usize].get(&name)?;
        let at = Point {
            func: f,
            block,
            stmt,
        };
        match &self.stmt(at)?.kind {
            // Guard against a temporary computed from itself.
            StmtKind::Assign { src, .. } if !mentions_temp(src, name) => self.type_of(f, src),
            StmtKind::Call { .. } => {
                let target = self.calls.site(at)?.callees().next()?;
                self.return_type(&target.func)
            }
            _ => None,
        }
    }

    /// Return type of a target, defined or declared.
    pub fn return_type(&self, f: &FnRef) -> Option<&Ty> {
        match f {
            FnRef::Def(f) => Some(&self.func(*f).ret),
            FnRef::Lib(n) => self.decls.get(&**n).map(|d| &d.ret),
        }
    }

    /// True if some run of `f` from entry to a return does not pass through
    /// `block`: what happens there is conditional.
    pub fn avoidable(&self, f: FnIdx, block: u32) -> bool {
        let func = self.func(f);
        if func.entry == block {
            return false;
        }
        let mut seen = HashSet::from([func.entry]);
        let mut todo = vec![func.entry];
        while let Some(b) = todo.pop() {
            let term = &func.blocks[b as usize].term.kind;
            if matches!(term, TermKind::Return { .. }) {
                return true;
            }
            for s in flow::successors(term) {
                if s != block && seen.insert(s) {
                    todo.push(s);
                }
            }
        }
        false
    }
}

/// Takes a call statement apart.
pub fn as_call(s: &Stmt) -> Option<Call<'_>> {
    match &s.kind {
        StmtKind::Call { dst, callee, args } => Some(Call {
            loc: &s.loc,
            dst: dst.as_ref(),
            callee,
            args,
        }),
        _ => None,
    }
}

fn is_noreturn(attrs: &[String]) -> bool {
    attrs.iter().any(|a| {
        matches!(
            a.trim_matches('_'),
            "noreturn" | "Noreturn" | "analyzer_noreturn"
        )
    })
}

fn temp_origins(f: &Function) -> HashMap<Name, (u32, u32), Fast> {
    let mut out = HashMap::default();
    for b in &f.blocks {
        for (s, i) in b.stmts.iter().zip(0..) {
            if let StmtKind::Assign { dst, .. } | StmtKind::Call { dst: Some(dst), .. } = &s.kind {
                if let Expr::Var {
                    scope: Scope::Temp,
                    name,
                } = dst
                {
                    out.entry(*name).or_insert((b.id, i));
                }
            }
        }
    }
    out
}

/// Merged temporaries can be defined in terms of each other only through
/// their own name, so looking for that is enough to stop recursion.
fn mentions_temp(e: &Expr, name: Name) -> bool {
    let mut found = false;
    expr::walk(
        e,
        &mut |e| found |= matches!(e, Expr::Var { scope: Scope::Temp, name: n } if *n == name),
    );
    found
}

/// Collects units and links them into a [`Program`].
#[derive(Default)]
pub struct Linker {
    units: Vec<UnitInfo>,
    functions: Vec<Function>,
    symbols: Vec<programs::Symbols>,
    recipes: Vec<Recipe>,
    units_of: Vec<Vec<u32>>,
    /// Functions already present, by id and defining file: one for each
    /// version of the code.
    seen: HashMap<(String, String), Vec<usize>>,
    decls: BTreeMap<String, FnDecl>,
    globals: BTreeMap<String, Global>,
    records: HashMap<String, Record>,
    ambiguous: HashSet<String>,
}

impl Linker {
    /// Says how programs are linked. Without this it is inferred.
    pub fn link(&mut self, recipes: Vec<Recipe>) {
        self.recipes.extend(recipes);
    }

    /// Adds one unit, dropping what earlier units already defined (functions
    /// in headers, records, repeated declarations).
    pub fn add(&mut self, unit: Unit) {
        let idx = self.units.len() as u32;
        self.symbols.push(programs::Symbols::of(&unit));
        self.units.push(UnitInfo {
            file: unit.file,
            diagnostics: unit.diagnostics,
        });
        for mut f in unit.functions {
            shortcut::apply(&mut f);
            let key = (f.id.clone(), f.loc.file.clone());
            let versions = self.seen.entry(key).or_default();
            match versions
                .iter()
                .find(|i| versions::same_code(&self.functions[**i], &f))
            {
                Some(i) => self.units_of[*i].push(idx),
                None => {
                    versions.push(self.functions.len());
                    self.functions.push(f);
                    self.units_of.push(vec![idx]);
                }
            }
        }
        for d in unit.decls {
            self.decls.entry(d.name.clone()).or_insert(d);
        }
        for g in unit.globals {
            match self.globals.get_mut(&g.id) {
                // An `extern` declaration may come first; the definition is
                // the one with an initialiser, and arrays may gain a length.
                Some(old) => {
                    if old.is_extern && !g.is_extern
                        || old.init_funcs.is_empty() && !g.init_funcs.is_empty()
                        || old.ty.len.is_none() && g.ty.len.is_some()
                    {
                        *old = g;
                    }
                }
                None => {
                    self.globals.insert(g.id.clone(), g);
                }
            }
        }
        for r in unit.records {
            let old = self
                .records
                .entry(r.name.clone())
                .or_insert_with(|| Record {
                    name: r.name.clone(),
                    fields: vec![],
                });
            if old.fields.is_empty() {
                *old = r;
            } else if !r.fields.is_empty() {
                let names = |r: &Record| r.fields.iter().map(|f| f.name).collect::<Vec<_>>();
                if names(old) != names(&r) {
                    self.ambiguous.insert(r.name);
                }
            }
        }
    }

    /// Shortens ids, separates clashing definitions, and resolves all calls.
    pub fn finish(mut self, models: Models) -> Program {
        let root = common_dir(self.units.iter().map(|u| u.file.as_str()));
        self.shorten_ids(&root);

        let mut by_id: HashMap<String, Vec<FnIdx>> = HashMap::new();
        for (i, f) in self.functions.iter().enumerate() {
            by_id.entry(f.id.clone()).or_default().push(FnIdx(i as u32));
        }
        let mut renamed = vec![];
        for (id, defs) in &by_id {
            if defs.len() > 1 {
                let file = |d: &FnIdx| {
                    let file = &self.functions[d.0 as usize].loc.file;
                    file.strip_prefix(&root).unwrap_or(file)
                };
                let version = |i: usize| {
                    let same = |d: &&FnIdx| file(d) == file(&defs[i]);
                    match defs.iter().filter(same).count() {
                        1 => String::new(),
                        _ => format!("#{}", defs[..=i].iter().filter(same).count()),
                    }
                };
                for (i, d) in defs.iter().enumerate() {
                    let id = format!("{}{}::{}", file(d), version(i), expr::short(id));
                    renamed.push((id, *d));
                }
            }
        }
        for (id, d) in renamed {
            self.functions[d.0 as usize].id = id.clone();
            by_id.entry(id).or_insert_with(|| vec![d]);
        }

        let of_unit = programs::assign(&self.symbols, &self.recipes);
        let of_function = |units: &Vec<u32>| {
            let mut sets = units.iter().map(|u| &of_unit[*u as usize]);
            let first = sets.next().expect("functions come from units").clone();
            sets.fold(first, |all, s| all.union(s))
        };
        let mut program = Program {
            root,
            units: self.units,
            models,
            returns: vec![true; self.functions.len()],
            results: vec![],
            fatal: HashSet::new(),
            functions: self.functions,
            programs: self.units_of.iter().map(of_function).collect(),
            units_of: self.units_of,
            by_id,
            decls: self.decls,
            globals: self.globals,
            records: self.records,
            ambiguous: self.ambiguous,
            temps: vec![],
            calls: CallGraph::default(),
            effects: OnceLock::new(),
        };
        program.temps = program.functions.iter().map(temp_origins).collect();
        program.calls = callgraph::build(&program);
        program.fatal = fatal::find(&program);
        program.returns = find_returning(&program);
        program.results = find_results(&program);
        program
    }

    fn shorten_ids(&mut self, root: &str) {
        if root.is_empty() {
            return;
        }
        let short = |id: &str| {
            let rest = id.strip_prefix(root).filter(|_| id.contains("::"));
            rest.map(str::to_string)
        };
        let shorten = |id: &mut String| {
            if let Some(s) = short(id) {
                *id = s;
            }
        };
        let mut fix = |e: &mut Expr| match e {
            Expr::Func { id } => shorten(id),
            Expr::Var {
                scope: Scope::Global,
                name,
            } => {
                if let Some(s) = short(name) {
                    *name = s.into();
                }
            }
            _ => {}
        };
        for f in &mut self.functions {
            shorten(&mut f.id);
            for b in &mut f.blocks {
                for s in &mut b.stmts {
                    match &mut s.kind {
                        StmtKind::Assign { dst, src } => {
                            expr::walk_mut(dst, &mut fix);
                            expr::walk_mut(src, &mut fix);
                        }
                        StmtKind::Call { dst, callee, args } => {
                            dst.iter_mut()
                                .chain(args)
                                .for_each(|e| expr::walk_mut(e, &mut fix));
                            match callee {
                                Callee::Direct { func } => shorten(func),
                                Callee::Indirect { expr } => expr::walk_mut(expr, &mut fix),
                            }
                        }
                        StmtKind::Uninit { .. } | StmtKind::Opaque { .. } => {}
                    }
                }
                match &mut b.term.kind {
                    TermKind::Branch { cond: e, .. }
                    | TermKind::Switch { value: e, .. }
                    | TermKind::Return { value: Some(e) } => expr::walk_mut(e, &mut fix),
                    _ => {}
                }
            }
        }
        self.globals = std::mem::take(&mut self.globals)
            .into_values()
            .map(|mut g| {
                shorten(&mut g.id);
                g.init_funcs.iter_mut().for_each(|i| shorten(&mut i.func));
                (g.id.clone(), g)
            })
            .collect();
    }
}

fn common_dir<'a>(files: impl Iterator<Item = &'a str>) -> String {
    let mut common: Option<Vec<&str>> = None;
    for f in files {
        let dir = Path::new(f).parent().and_then(Path::to_str).unwrap_or("");
        let parts: Vec<&str> = dir.split('/').collect();
        common = Some(match common {
            None => parts,
            Some(c) => c
                .into_iter()
                .zip(parts)
                .take_while(|(a, b)| a == b)
                .map(|(a, _)| a)
                .collect(),
        });
    }
    match common {
        Some(c) if c.iter().any(|p| !p.is_empty()) => c.join("/") + "/",
        _ => String::new(),
    }
}

/// Least fixpoint of "some path reaches a return without a call that cannot".
fn find_returning(p: &Program) -> Vec<bool> {
    let mut returns: Vec<bool> = vec![false; p.len()];
    let returning = |returns: &[bool], f: FnIdx| {
        let func = p.func(f);
        if is_noreturn(&func.attrs) || func.blocks.is_empty() {
            return !is_noreturn(&func.attrs);
        }
        let stuck: HashSet<u32> = p
            .calls
            .sites_in(f)
            .iter()
            .filter(|s| {
                p.fatal.contains(&s.at)
                    || !s.may_return(|t| match t {
                        FnRef::Def(g) => returns[g.0 as usize],
                        lib => p.may_return(lib),
                    })
            })
            .map(|s| s.at.block)
            .collect();
        let mut seen = HashSet::from([func.entry]);
        let mut todo = vec![func.entry];
        while let Some(b) = todo.pop() {
            if stuck.contains(&b) {
                continue;
            }
            let term = &func.blocks[b as usize].term.kind;
            if matches!(term, TermKind::Return { .. }) {
                return true;
            }
            todo.extend(
                flow::successors(term)
                    .into_iter()
                    .filter(|s| seen.insert(*s)),
            );
        }
        false
    };
    for scc in p.calls.bottom_up() {
        loop {
            let mut changed = false;
            for &f in scc {
                if !returns[f.0 as usize] && returning(&returns, f) {
                    returns[f.0 as usize] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }
    returns
}

/// What functions return, for those that only return a few constants.
fn find_results(p: &Program) -> Vec<Option<consts::Values>> {
    let of = |f: FnIdx| {
        let func = p.func(f);
        if func.ret.kind != TyKind::Int || func.blocks.is_empty() {
            return None;
        }
        let mut out: consts::Values = vec![];
        let mut seen = HashSet::from([func.entry]);
        let mut todo = vec![func.entry];
        while let Some(b) = todo.pop() {
            let mut calls = p.calls.sites_in(f).iter().filter(|s| s.at.block == b);
            if calls.any(|s| !p.call_returns(s.at)) {
                continue;
            }
            let term = &func.blocks[b as usize].term.kind;
            if let TermKind::Return { value } = term {
                match value {
                    Some(Expr::Int { v }) => out.push(*v),
                    _ => return None,
                }
            }
            let next = flow::successors(term).into_iter();
            todo.extend(next.filter(|s| seen.insert(*s)));
        }
        out.sort_unstable();
        out.dedup();
        (out.len() <= consts::MAX_VALUES).then_some(out)
    };
    p.functions().map(|(f, _)| of(f)).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testkit::*;

    #[test]
    fn links_units_and_shortens_ids() {
        let a = unit("/p/src/a.c")
            .with(func("main", int_ty()).body(vec![call(None, "helper", vec![]), ret(int(0))]))
            .with(func("/p/src/a.c::local", int_ty()).body(vec![ret(int(0))]))
            .with(
                func("/p/inc/h.h::inl", int_ty())
                    .at("/p/inc/h.h", 3)
                    .body(vec![ret(int(0))]),
            );
        let b = unit("/p/inc/b.c")
            .with(func("helper", int_ty()).body(vec![ret(int(0))]))
            .with(
                func("/p/inc/h.h::inl", int_ty())
                    .at("/p/inc/h.h", 3)
                    .body(vec![ret(int(0))]),
            );
        let p = Program::new([a, b], Models::default());
        assert_eq!(p.root, "/p/");
        let ids: Vec<_> = p.functions().map(|(_, f)| f.id.as_str()).collect();
        assert_eq!(ids, ["main", "src/a.c::local", "inc/h.h::inl", "helper"]);
        let site = &p.calls().sites_in(p.find("main").unwrap())[0];
        assert_eq!(site.targets[0].func, FnRef::Def(p.find("helper").unwrap()));
    }

    #[test]
    fn clashing_definitions_prefer_their_own_unit() {
        let prog = |file: &str| {
            unit(file)
                .with(func("main", int_ty()).body(vec![call(None, "cleanup", vec![]), ret(int(0))]))
                .with(func("cleanup", void()).body(vec![ret_void()]))
        };
        let lib = unit("/p/lib.c")
            .with(func("fail", void()).body(vec![call(None, "cleanup", vec![]), ret_void()]));
        let p = Program::new([prog("/p/a.c"), prog("/p/b.c"), lib], Models::default());
        let targets = |f: &str| {
            let site = &p.calls().sites_in(p.find(f).unwrap())[0];
            site.targets
                .iter()
                .map(|t| p.name(&t.func))
                .collect::<Vec<_>>()
        };
        assert_eq!(targets("a.c::main"), ["a.c::cleanup"]);
        assert_eq!(targets("b.c::main"), ["b.c::cleanup"]);
        assert_eq!(targets("fail"), ["a.c::cleanup", "b.c::cleanup"]);
    }

    #[test]
    fn versions_of_one_function_stay_apart() {
        let user = |file: &str, result: i64| {
            let caller = file.replace("/p/", "").replace(".c", "_calls");
            let get = func("/p/h.h::get", int_ty()).at("/p/h.h", 3);
            let same = func("/p/h.h::same", int_ty()).at("/p/h.h", 9);
            unit(file)
                .with(get.body(vec![ret(int(result))]))
                .with(same.body(vec![call(None, "/p/h.h::get", vec![]), ret(int(0))]))
                .with(func(&caller, int_ty()).body(vec![
                    call(Some(local("r")), "/p/h.h::get", vec![]),
                    ret(local("r")),
                ]))
        };
        let units = [user("/p/a.c", 1), user("/p/b.c", 2), user("/p/c.c", 1)];
        let p = Program::new(units, Models::default());
        let ids: Vec<_> = p.functions().map(|(_, f)| f.id.as_str()).collect();
        let want = [
            "h.h#1::get",
            "h.h::same",
            "a_calls",
            "h.h#2::get",
            "b_calls",
            "c_calls",
        ];
        assert_eq!(ids, want);
        let targets = |f: &str| {
            let site = &p.calls().sites_in(p.find(f).unwrap())[0];
            let names = site.targets.iter().map(|t| p.name(&t.func));
            names.collect::<Vec<_>>().join(" ")
        };
        assert_eq!(targets("a_calls"), "h.h#1::get");
        assert_eq!(targets("b_calls"), "h.h#2::get");
        assert_eq!(targets("c_calls"), "h.h#1::get");
        // It stands for all three files.
        assert_eq!(targets("h.h::same"), "h.h#1::get h.h#2::get");
        let site = &p.calls().sites_in(p.find("h.h::same").unwrap())[0];
        assert!(site.targets.iter().all(|t| t.confidence == 1.0));
    }

    #[test]
    fn noreturn_is_inferred_through_wrappers() {
        let u = unit("/p/a.c")
            .with(func("die", void()).body(vec![call(None, "exit", vec![int(1)]), ret_void()]))
            .with(func("maybe", void()).param("x", int_ty()).body(vec![
                if_(param("x"), vec![call(None, "die", vec![])], vec![]),
                ret_void(),
            ]));
        let p = Program::new([u], Models::shipped());
        let f = |n| FnRef::Def(p.find(n).unwrap());
        assert!(!p.may_return(&f("die")));
        assert!(p.may_return(&f("maybe")));
    }
}
