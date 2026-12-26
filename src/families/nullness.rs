//! Nullness: a pointer that its provider may return (or pass) as NULL is
//! dereferenced without a check.
//!
//! * Guarantees: for each function returning a pointer, whether it can return
//!   NULL, inferred bottom-up from its returns or taken from a model.
//! * Assumptions: a function dereferences a call result unchecked, or
//!   dereferences its own parameter unchecked and so relies on its callers.
//! * Mismatch: a value that may be NULL reaches such a dereference, directly
//!   or through calls that pass it on.
//!
//! * Within one function: a local that starts as NULL is followed where it may
//!   not have been set yet. This is weak, unless the only thing that guards it
//!   can be true before anything was set.
//! * Between functions: a field that is NULL in a new object, which others test
//!   (`fields`). Mostly weak, since how far the object got is not followed.
//!
//! NULLs that only appear when memory runs out are kept apart from ordinary
//! ones ("not found"), because they matter much less. So are those for extreme
//! input.

mod fields;
mod known;

use super::{one_cause, FamilyAnalysis, Store, NEEDS_FAILURE};
use crate::contract::*;
use crate::ir::*;
use crate::program::expr::{
    const_int, dereferenced, short, show, stmt_exprs, strip_casts, term_expr,
};
use crate::program::models::NullKind;
use crate::program::place::clobber;
use crate::program::pure::{Earlier, Pure};
use crate::program::*;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

pub struct Nullness;

/// Where a pointer's value may have come from.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Src {
    NonNull,
    Unknown,
    /// The caller's argument, untested.
    Param(u32),
    /// The result of the call at (block, stmt), untested.
    Call(u32, u32),
    /// The NULL constant.
    Null(Option<Cause>),
    /// Tested and found to be NULL here.
    NullParam(u32),
    NullCall(u32, u32),
    NullOther,
}

impl Src {
    fn is_null(self) -> bool {
        matches!(
            self,
            Src::Null(_) | Src::NullParam(_) | Src::NullCall(..) | Src::NullOther
        )
    }
}

/// Why the current path is a failure path. A NULL produced on it is blamed on
/// this rather than counted as an ordinary result.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Cause {
    OutOfMemory,
    /// The same of a callee that returns NULL for other reasons as well.
    NoObject,
    /// This parameter was NULL: the caller's own doing.
    NullParam(u32),
    /// An integer parameter was zero or negative, as in an allocator that
    /// refuses to allocate nothing.
    NoSize,
}

#[derive(Clone)]
struct State {
    aliases: Aliases,
    /// Absent means nothing is known.
    vals: PlaceMap<Vec<Src>>,
    /// Integers that decide which branches can be taken.
    ints: consts::Ints,
    cause: Option<Cause>,
    /// Calls made before that would give the same again.
    earlier: Earlier,
}

impl Domain for State {
    fn join(&mut self, other: &Self) -> bool {
        let mut changed = self.aliases.join(&other.aliases);
        changed |= self.vals.join_with(&other.vals, |a, b| {
            let unknown = vec![Src::Unknown];
            let mut all = a.unwrap_or(&unknown).clone();
            all.extend(b.unwrap_or(&unknown));
            all.sort_unstable();
            all.dedup();
            let telling = all
                .iter()
                .any(|s| !matches!(s, Src::NonNull | Src::Unknown));
            (telling || !all.contains(&Src::Unknown)).then_some(all)
        });
        changed |= consts::join(&mut self.ints, &other.ints);
        changed |= self.earlier.join(&other.earlier);
        if self.cause.is_some() && self.cause != other.cause {
            self.cause = None;
            changed = true;
        }
        changed
    }

    fn forget(&mut self, var: &Place) {
        self.vals.kill(var);
        self.ints.kill(var);
        self.aliases.kill(var);
        self.earlier.forget(var);
    }
}

impl State {
    /// From here on the path is a failure path, for this reason.
    fn blame(&mut self, cause: Cause) {
        self.cause = Some(cause);
        // `ret = NULL` before the failure is returned because of it.
        for v in self.vals.values_mut() {
            for s in v.iter_mut().filter(|s| **s == Src::Null(None)) {
                *s = Src::Null(Some(cause));
            }
        }
    }
}

/// What callers need to know about a function.
#[derive(Debug, Clone, Default, PartialEq)]
struct Summary {
    /// The ways it returns NULL that matter: none is worse in every respect
    /// than another.
    null: Vec<Rc<Why>>,
    /// Running out of memory is one of them, whether kept or not.
    allocates: bool,
    /// Some returned value could not be judged.
    unsure: bool,
    /// By parameter index: unchecked dereferences of that parameter, chosen
    /// like `null`.
    needs: Vec<Vec<Rc<Need>>>,
}

/// How many ways are kept. More only helps projects with many programs.
const MAX_WAYS: usize = 4;
/// Longer chains of calls are not followed.
const MAX_STEPS: u32 = 32;
/// Each step beyond the first few makes a finding less certain.
const STEP: f64 = 0.95;

impl Summary {
    /// Ways to return NULL in one of these programs, best first.
    fn null_in<'s>(&'s self, programs: &'s ProgramSet) -> impl Iterator<Item = &'s Rc<Why>> {
        self.null.iter().filter(|w| w.programs.meets(programs))
    }

    /// Dereferences of parameter `i` in one of these programs, best first.
    fn needs_in<'s>(
        &'s self,
        i: u32,
        programs: &'s ProgramSet,
    ) -> impl Iterator<Item = &'s Rc<Need>> {
        let needs = self.needs.get(i as usize).into_iter().flatten();
        needs.filter(|n| n.programs.meets(programs))
    }
}

/// A way for the function containing `at` to return NULL.
#[derive(Debug, Clone, PartialEq)]
struct Why {
    kind: NullKind,
    at: Point,
    /// The callee whose result is returned, if NULL comes from there.
    via: Option<FnRef>,
    /// How that callee does it, if it is part of the project.
    next: Option<Rc<Why>>,
    /// Of the whole chain, as are the next two.
    confidence: f64,
    steps: u32,
    programs: ProgramSet,
}

/// An unchecked dereference of parameter `param` of the function containing
/// `at`.
#[derive(Debug, Clone, PartialEq)]
struct Need {
    param: u32,
    at: Point,
    /// It is passed on to a callee, which dereferences it.
    next: Option<Rc<Need>>,
    conditional: bool,
    confidence: f64,
    steps: u32,
    programs: ProgramSet,
}

impl Need {
    /// Where the dereference really happens.
    fn origin(&self) -> &Need {
        self.next.as_ref().map_or(self, |n| n.origin())
    }
}

/// Something of which only the best examples are kept.
trait Way {
    fn score(&self) -> f64;
    fn programs(&self) -> &ProgramSet;
    /// Not to be given up for a better score.
    fn rank(&self) -> NullKind;
}

impl Way for Why {
    fn score(&self) -> f64 {
        kind_factor(self.kind) * self.confidence * STEP.powi(self.steps as i32)
    }
    fn programs(&self) -> &ProgramSet {
        &self.programs
    }
    fn rank(&self) -> NullKind {
        self.kind
    }
}

impl Way for Need {
    fn score(&self) -> f64 {
        let certain = if self.conditional { CONDITIONAL } else { 1.0 };
        certain * self.confidence * STEP.powi(self.steps as i32)
    }
    fn programs(&self) -> &ProgramSet {
        &self.programs
    }
    fn rank(&self) -> NullKind {
        NullKind::Never
    }
}

/// Adds a way unless a better one exists for all its programs. The first of
/// equals stays, so that results do not change by chance.
fn keep<W: Way>(ways: &mut Vec<Rc<W>>, new: W) {
    let beats = |a: &W, b: &W| {
        a.score() >= b.score() && a.rank() >= b.rank() && b.programs().is_subset(a.programs())
    };
    if new.programs().is_empty() || ways.iter().any(|w| beats(w, &new)) {
        return;
    }
    ways.retain(|w| !beats(&new, w));
    let at = ways.partition_point(|w| w.score() >= new.score());
    ways.insert(at, Rc::new(new));
    ways.truncate(MAX_WAYS);
}

/// Factor for a dereference that some runs of the function avoid.
const CONDITIONAL: f64 = 0.75;

fn kind_factor(kind: NullKind) -> f64 {
    match kind {
        NullKind::Never => 0.0,
        NullKind::Allocation => 0.45,
        NullKind::Extreme => 0.6,
        NullKind::Failure => 0.9 * NEEDS_FAILURE,
        NullKind::Ordinary => 0.9,
    }
}

/// A place in the code that requires a pointer to be non-null.
struct Use<'a> {
    ptr: &'a Expr,
    /// The target and parameter it is passed to; `None` if it is dereferenced
    /// on the spot.
    callee: Option<(&'a Target, u32)>,
}

impl<'a> Use<'a> {
    /// The project function and parameter the pointer is passed to. Library
    /// functions do not count: the caller itself must satisfy them.
    fn to_param(&self) -> Option<(&'a Target, FnIdx, u32)> {
        let (t, i) = self.callee?;
        Some((t, t.func.def()?, i))
    }
}

/// What a call passes: for each parameter the few integers it can be.
type Args = Vec<Option<consts::Values>>;

/// A function and what it is called with.
type Context = (FnIdx, Args);

/// Summaries for calls with known integer arguments. A flag often decides
/// whether a function can return NULL, or a length whether it uses a pointer.
struct Contexts<'a> {
    pure: Pure<'a>,
    /// Component of the call graph each function is in.
    component: Vec<usize>,
    /// The function being summarised at the top. Summaries of its component
    /// are not final yet.
    current: Cell<Option<FnIdx>>,
    depth: Cell<u32>,
    /// `None` while one is being made.
    made: RefCell<HashMap<Context, Option<Rc<Summary>>>>,
    count: RefCell<HashMap<FnIdx, u32>>,
}

/// Contexts per function, and of contexts within contexts.
const MAX_CONTEXTS: u32 = 32;
const MAX_DEPTH: u32 = 5;

impl<'a> Contexts<'a> {
    fn new(program: &'a Program) -> Contexts<'a> {
        let mut component = vec![0; program.len()];
        for (i, scc) in program.calls().bottom_up().iter().enumerate() {
            scc.iter().for_each(|f| component[f.0 as usize] = i);
        }
        Contexts {
            pure: Pure::new(program),
            component,
            current: Cell::new(None),
            depth: Cell::new(0),
            made: RefCell::default(),
            count: RefCell::default(),
        }
    }

    fn is_final(&self, f: FnIdx) -> bool {
        let component = |f: FnIdx| self.component[f.0 as usize];
        self.current
            .get()
            .is_none_or(|c| component(c) != component(f))
    }
}

struct Nulls<'a> {
    program: &'a Program,
    summaries: &'a Summaries<Rc<Summary>>,
    contexts: &'a Contexts<'a>,
    /// What the function being analysed is called with.
    given: Args,
    /// What the calls seen so far pass.
    passed: RefCell<HashMap<Point, Args>>,
    /// Calls whose result is compared with NULL.
    tested: RefCell<BTreeSet<Point>>,
}

impl<'a> Nulls<'a> {
    fn new(
        program: &'a Program,
        summaries: &'a Summaries<Rc<Summary>>,
        contexts: &'a Contexts<'a>,
    ) -> Self {
        Nulls {
            program,
            summaries,
            contexts,
            given: vec![],
            passed: RefCell::default(),
            tested: RefCell::default(),
        }
    }

    /// The summary of `g` for the call at `at`.
    fn summary(&self, at: Point, g: FnIdx) -> Rc<Summary> {
        let passed = self.passed.borrow().get(&at).cloned();
        self.summary_for(g, passed.unwrap_or_default())
    }

    fn summary_for(&self, g: FnIdx, mut args: Args) -> Rc<Summary> {
        let general = self.summaries.get(g);
        args.truncate(self.program.func(g).params.len());
        while args.last().is_some_and(Option::is_none) {
            args.pop();
        }
        let harmless = general.null.is_empty() && general.needs.iter().all(Vec::is_empty);
        let c = self.contexts;
        if args.is_empty() || harmless || !c.is_final(g) {
            return general.clone();
        }
        let key = (g, args);
        if let Some(made) = c.made.borrow().get(&key) {
            return made.as_ref().unwrap_or(general).clone();
        }
        if c.depth.get() >= MAX_DEPTH {
            return general.clone();
        }
        {
            let mut count = c.count.borrow_mut();
            let count = count.entry(g).or_default();
            if *count >= MAX_CONTEXTS {
                return general.clone();
            }
            *count += 1;
        }
        c.made.borrow_mut().insert(key.clone(), None);
        c.depth.set(c.depth.get() + 1);
        let inner = Nulls {
            given: key.1.clone(),
            ..Nulls::new(self.program, self.summaries, c)
        };
        let made = Rc::new(inner.summarize(g));
        c.depth.set(c.depth.get() - 1);
        c.made.borrow_mut().insert(key, Some(made.clone()));
        made
    }

    /// Notes which integers a call passes, for [`summary`](Self::summary).
    fn note_args(&self, at: Point, args: &[Expr], st: &State) {
        let known = |a| consts::eval(self.program, at.func, a, &st.ints, &st.aliases);
        let known: Args = args.iter().map(known).collect();
        let mut passed = self.passed.borrow_mut();
        match known.iter().any(Option::is_some) {
            true => passed.insert(at, known),
            false => passed.remove(&at),
        };
    }

    /// Whether the call at `at` can return NULL when it goes to `t`; `None`
    /// if nothing is known.
    fn nullable(&self, at: Point, t: &Target) -> Option<NullKind> {
        match &t.func {
            FnRef::Def(g) => {
                let s = self.summary(at, *g);
                let kinds = s.null_in(&t.programs).map(|w| w.kind);
                match kinds.max() {
                    None => (!s.unsure).then_some(NullKind::Never),
                    some => some,
                }
            }
            FnRef::Lib(n) => {
                let model = self.program.models.get(n);
                if model.and_then(|m| m.always_found).is_some_and(|a| {
                    let args = self.program.call(at).map_or(&[][..], |c| c.args);
                    args.get(a.arg as usize).and_then(const_int) == Some(a.value)
                }) {
                    return Some(NullKind::Never);
                }
                let model = model.and_then(|m| m.returns_null);
                let attr = self
                    .program
                    .decl(n)
                    .is_some_and(|d| d.attrs.iter().any(|a| a.contains("returns_nonnull")));
                model.or(attr.then_some(NullKind::Never))
            }
        }
    }

    /// The ways a project function returns NULL to the call at `at`.
    fn ways(&self, at: Point, t: &Target) -> Vec<Rc<Why>> {
        let summary = t.func.def().map(|g| self.summary(at, g));
        summary.map_or(vec![], |s| s.null_in(&t.programs).cloned().collect())
    }

    /// The most ordinary kind of NULL any target of a call may return.
    fn nullable_call(&self, at: Point) -> Option<NullKind> {
        let site = self.program.calls().site(at)?;
        site.callees().filter_map(|t| self.nullable(at, t)).max()
    }

    /// Running out of memory is among the reasons a target returns NULL.
    fn allocates(&self, at: Point) -> bool {
        let site = self.program.calls().site(at);
        let mut targets = site.into_iter().flat_map(|s| s.callees());
        targets.any(|t| match &t.func {
            FnRef::Def(g) => self.summary(at, *g).allocates,
            FnRef::Lib(_) => self.nullable(at, t) == Some(NullKind::Allocation),
        })
    }

    fn eval(&self, f: FnIdx, e: &Expr, st: &State) -> Vec<Src> {
        match e {
            Expr::Null => vec![Src::Null(st.cause)],
            Expr::Str { .. } | Expr::Func { .. } | Expr::Addr { .. } => vec![Src::NonNull],
            Expr::Cast { e, .. } => self.eval(f, e, st),
            // Pointer arithmetic: as null as its base.
            Expr::Bin { op, l, r } if op == "+" || op == "-" => {
                let base = self.eval(f, l, st);
                if op == "+" && base == [Src::Unknown] {
                    return self.eval(f, r, st);
                }
                base
            }
            _ => {
                let Some(p) = Place::of(e) else {
                    return vec![Src::Unknown];
                };
                if let Some(v) = st.vals.get(&p) {
                    return v.clone();
                }
                let names = st.aliases.names(&p);
                if let Some(v) = names.iter().find_map(|n| st.vals.get(n)) {
                    return v.clone();
                }
                match self.program.type_of(f, e) {
                    Some(t) if t.kind == TyKind::Array => vec![Src::NonNull],
                    _ => vec![Src::Unknown],
                }
            }
        }
    }

    /// Everything a statement or terminator requires to be non-null.
    fn uses<'b>(&'b self, at: Point, step: Step<'b>) -> Vec<Use<'b>> {
        let mut pointers: Vec<&'b Expr> = vec![];
        let mut note = |p: &'b Expr| pointers.push(p);
        match step {
            Step::Stmt(s) => {
                for e in stmt_exprs(s) {
                    dereferenced(e, &mut note);
                }
                if let StmtKind::Call {
                    callee: Callee::Indirect { expr },
                    ..
                } = &s.kind
                {
                    note(expr);
                }
            }
            Step::Term(t) => {
                if let Some(e) = term_expr(t) {
                    dereferenced(e, &mut note);
                }
            }
        }
        let mut out: Vec<Use> = pointers
            .into_iter()
            .map(|ptr| Use { ptr, callee: None })
            .collect();
        if let (Some(call), Some(site)) = (self.program.call(at), self.program.calls().site(at)) {
            for t in site.callees() {
                let params: Vec<u32> = match &t.func {
                    FnRef::Lib(_) => self
                        .program
                        .model(&t.func)
                        .map_or(vec![], |m| m.nonnull.clone()),
                    FnRef::Def(g) => {
                        let s = self.summary(at, *g);
                        let needed = |i: &u32| s.needs_in(*i, &t.programs).next().is_some();
                        (0..s.needs.len() as u32).filter(needed).collect()
                    }
                };
                for i in params {
                    if let Some(ptr) = call.args.get(i as usize) {
                        out.push(Use {
                            ptr,
                            callee: Some((t, i)),
                        });
                    }
                }
            }
        }
        out
    }

    /// Sets the value of a place under all its names.
    fn learn(&self, st: &mut State, p: &Place, v: &[Src]) {
        for n in st.aliases.names(p) {
            if n.is_precise() {
                st.vals.set(n, v.to_vec());
            }
        }
    }

    /// A pointer with these sources is not NULL.
    fn found(&self, st: &mut State, srcs: &[Src]) {
        if let [Src::Call(block, stmt)] = *srcs {
            st.earlier.found((block, stmt));
        }
    }

    /// Whether `e` is an integer parameter.
    fn is_size(&self, f: FnIdx, e: &Expr) -> bool {
        let Expr::Var {
            scope: Scope::Param,
            name,
        } = strip_casts(e)
        else {
            return false;
        };
        let params = &self.program.func(f).params;
        params
            .iter()
            .any(|p| p.name == *name && p.ty.kind == TyKind::Int)
    }

    fn summarize(&self, f: FnIdx) -> Summary {
        let func = self.program.func(f);
        let mut out = Summary {
            needs: vec![vec![]; func.params.len()],
            ..Summary::default()
        };
        let flow = Flow::run(self.program, f, self);
        let mut avoidable: HashMap<u32, bool> = HashMap::new();
        flow.replay(self.program, f, self, |at, step, st| {
            for u in self.uses(at, step) {
                let srcs = self.eval(f, u.ptr, st);
                for s in &srcs {
                    let Src::Param(i) = *s else { continue };
                    let skippable = *avoidable
                        .entry(at.block)
                        .or_insert_with(|| self.program.avoidable(f, at.block));
                    let direct = Need {
                        param: i,
                        at,
                        next: None,
                        conditional: srcs.len() > 1 || skippable,
                        confidence: 1.0,
                        steps: 0,
                        programs: self.program.programs(f).clone(),
                    };
                    let slot = &mut out.needs[i as usize];
                    let Some((t, g, j)) = u.to_param() else {
                        keep(slot, direct);
                        continue;
                    };
                    for inner in self.summary(at, g).needs_in(j, &t.programs) {
                        if inner.steps < MAX_STEPS {
                            let need = Need {
                                next: Some(inner.clone()),
                                conditional: direct.conditional || inner.conditional,
                                confidence: t.confidence * inner.confidence,
                                steps: inner.steps + 1,
                                programs: t.programs.intersect(&inner.programs),
                                ..direct.clone()
                            };
                            keep(slot, need);
                        }
                    }
                }
            }
            if let Step::Term(Term {
                kind: TermKind::Return { value: Some(e) },
                ..
            }) = step
            {
                if func.ret.kind == TyKind::Ptr {
                    for s in self.eval(f, e, st) {
                        self.note_return(at, s, st, &mut out);
                    }
                }
            }
        });
        out
    }

    fn note_return(&self, at: Point, s: Src, st: &State, out: &mut Summary) {
        let null = |out: &mut Summary, kind, via, confidence| {
            let why = Why {
                kind,
                at,
                via,
                next: None,
                confidence,
                steps: 0,
                programs: self.program.programs(at.func).clone(),
            };
            out.allocates |= kind == NullKind::Allocation;
            keep(&mut out.null, why);
        };
        match s {
            Src::NonNull => {}
            Src::Null(Some(Cause::OutOfMemory)) => null(out, NullKind::Allocation, None, 1.0),
            Src::Null(Some(Cause::NoObject)) => null(out, NullKind::Failure, None, 1.0),
            Src::Null(Some(Cause::NoSize)) => null(out, NullKind::Extreme, None, 1.0),
            Src::Null(None) => null(out, NullKind::Ordinary, None, 1.0),
            Src::NullOther => null(out, NullKind::Ordinary, None, 0.9),
            // Depends on what the caller passed.
            Src::Unknown
            | Src::Param(_)
            | Src::NullParam(_)
            | Src::Null(Some(Cause::NullParam(_))) => out.unsure = true,
            Src::Call(block, stmt) | Src::NullCall(block, stmt) => {
                let call = Point {
                    func: at.func,
                    block,
                    stmt,
                };
                let site = self.program.calls().site(call);
                let targets: Vec<&Target> = site.map_or(vec![], |s| s.callees().collect());
                let mut known = false;
                out.allocates |= self.allocates(call);
                for t in &targets {
                    let Some(kind) = self.nullable(call, t) else {
                        continue;
                    };
                    known = true;
                    for inner in self.ways(call, t) {
                        if inner.steps < MAX_STEPS {
                            let why = Why {
                                kind: inner.kind,
                                at,
                                via: Some(t.func.clone()),
                                next: Some(inner.clone()),
                                confidence: t.confidence * inner.confidence,
                                steps: inner.steps + 1,
                                programs: t.programs.intersect(&inner.programs),
                            };
                            keep(&mut out.null, why);
                        }
                    }
                    if t.func.def().is_none() && kind != NullKind::Never {
                        null(out, kind, Some(t.func.clone()), t.confidence);
                    }
                }
                if !known {
                    // The function itself expects NULL from an unknown callee.
                    if matches!(s, Src::NullCall(..)) && st.cause.is_none() {
                        let via = targets.first().map(|t| t.func.clone());
                        null(out, NullKind::Ordinary, via, 0.8);
                    } else {
                        out.unsure = true;
                    }
                }
            }
        }
    }
}

impl Analysis for Nulls<'_> {
    type State = State;

    fn entry(&self, f: FnIdx) -> State {
        let mut vals = PlaceMap::default();
        let mut ints = consts::Ints::default();
        for (p, given) in self.program.func(f).params.iter().zip(&self.given) {
            if let (TyKind::Int, Some(given)) = (p.ty.kind, given) {
                let place = Place::var(Root::Param(p.name));
                ints.set(place, given.clone());
            }
        }
        for (p, i) in self.program.func(f).params.iter().zip(0..) {
            if p.ty.kind == TyKind::Ptr {
                let place = Place::var(Root::Param(p.name));
                vals.set(place, vec![Src::Param(i)]);
            }
        }
        State {
            aliases: Aliases::default(),
            vals,
            ints,
            cause: None,
            earlier: Earlier::default(),
        }
    }

    fn stmt(&self, at: Point, stmt: &Stmt, st: &mut State) {
        if let StmtKind::Call { args, .. } = &stmt.kind {
            self.note_args(at, args, st);
        }
        // Execution only continues if these were not NULL.
        for u in self.uses(at, Step::Stmt(stmt)) {
            if let Some(p) = Place::of(u.ptr).filter(Place::is_precise) {
                // Only where something was at stake, to keep states small.
                let srcs = self.eval(at.func, u.ptr, st);
                if srcs != [Src::Unknown] {
                    self.found(st, &srcs);
                    self.learn(st, &p, &[Src::NonNull]);
                }
            }
        }
        let pure = &self.contexts.pure;
        pure.outdate(at, stmt, &mut st.earlier);
        let (dst, value, ints) = match &stmt.kind {
            StmtKind::Assign { dst, src } => {
                let ints = consts::eval(self.program, at.func, src, &st.ints, &st.aliases);
                (dst, self.eval(at.func, src, st), ints)
            }
            StmtKind::Call { dst, args, .. } => {
                let targets = self
                    .program
                    .calls()
                    .site(at)
                    .map_or(&[][..], |s| &s.targets);
                let project = targets.iter().any(|t| t.func.def().is_some());
                for p in clobber(stmt, project) {
                    for l in st.aliases.locations(&p) {
                        st.vals.kill(&l);
                        st.ints.kill(&l);
                    }
                }
                st.aliases.call(stmt, project);
                let written = |p: &Place| self.program.may_write(project, p);
                st.vals.retain(|p, _| !written(p));
                st.ints.retain(|p, _| !written(p));
                st.aliases.forget_all(written);
                let again = pure.call(at, args, &mut st.earlier);
                let Some(dst) = dst else { return };
                let same_as = match targets {
                    [t] => self.program.model(&t.func).and_then(|m| m.returns_arg),
                    _ => None,
                };
                let is_pointer = targets.iter().any(|t| {
                    let ty = self.program.return_type(&t.func);
                    ty.is_none_or(|t| t.kind == TyKind::Ptr)
                });
                let value = match same_as.and_then(|i| args.get(i as usize)) {
                    Some(a) => self.eval(at.func, a, st),
                    None if is_pointer && again => vec![Src::NonNull],
                    None if is_pointer => vec![Src::Call(at.block, at.stmt)],
                    None => vec![Src::Unknown],
                };
                (dst, value, self.program.call_results(at))
            }
            _ => return,
        };
        let Some(place) = Place::of(dst) else { return };
        let locations = st.aliases.locations(&place);
        for l in &locations {
            st.vals.kill(l);
            st.ints.kill(l);
        }
        match &stmt.kind {
            StmtKind::Assign { src, .. } => st.aliases.assign(&place, src),
            _ => st.aliases.kill(&place),
        }
        if let Some(ints) = ints {
            for l in locations.iter().filter(|l| l.is_precise()) {
                st.ints.set(l.clone(), ints.clone());
            }
        }
        if value != [Src::Unknown] {
            for l in locations.into_iter().filter(Place::is_precise) {
                st.vals.set(l, value.clone());
            }
        }
    }

    fn edge(&self, edge: &Edge, st: &mut State) -> bool {
        if !consts::edge(self.program, edge, &mut st.ints, &st.aliases) {
            return false;
        }
        let Some((e, allowed)) = edge.values() else {
            return true;
        };
        let f = edge.from.func;
        if self.is_size(f, e)
            && !allowed.is_empty()
            && allowed.is_subset(&Ranges::new([(i64::MIN, 0)]))
        {
            st.blame(Cause::NoSize);
            return true;
        }
        let (may_be_null, only_null) = (allowed.contains(0), allowed == Ranges::single(0));
        if may_be_null && !only_null {
            return true;
        }
        let Some(p) = Place::of(strip_casts(e)) else {
            return true;
        };
        let before = self.eval(f, strip_casts(e), st);
        for s in &before {
            if let Src::Call(block, stmt) = *s {
                self.tested.borrow_mut().insert(Point {
                    func: f,
                    block,
                    stmt,
                });
            }
        }
        if !may_be_null {
            if before.iter().all(|s| s.is_null()) {
                return false;
            }
            self.found(st, &before);
            self.learn(st, &p, &[Src::NonNull]);
            return true;
        }
        let mut now: Vec<Src> = before
            .iter()
            .filter(|s| **s != Src::NonNull)
            .map(|s| match *s {
                Src::Param(i) => Src::NullParam(i),
                Src::Call(b, s) => Src::NullCall(b, s),
                Src::Unknown => Src::NullOther,
                null => null,
            })
            .collect();
        now.sort_unstable();
        now.dedup();
        if now.is_empty() {
            return false;
        }
        self.learn(st, &p, &now);
        let cause = match now[..] {
            [Src::NullParam(i)] => Some(Cause::NullParam(i)),
            [Src::NullCall(block, stmt)] => {
                let call = Point {
                    func: f,
                    block,
                    stmt,
                };
                match self.nullable_call(call) {
                    Some(NullKind::Allocation) => Some(Cause::OutOfMemory),
                    Some(NullKind::Failure) => Some(Cause::NoObject),
                    Some(NullKind::Extreme) if self.allocates(call) => Some(Cause::NoObject),
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some(cause) = cause {
            st.blame(cause);
        }
        true
    }
}

impl FamilyAnalysis for Nullness {
    fn family(&self) -> Family {
        Family::Nullness
    }

    fn run(&self, program: &Program, store: &mut Store) {
        let contexts = Contexts::new(program);
        let summaries = summarize(program, |f, done| {
            contexts.current.set(Some(f));
            Rc::new(Nulls::new(program, done, &contexts).summarize(f))
        });
        contexts.current.set(None);
        let nulls = Nulls::new(program, &summaries, &contexts);
        let mut m = Matcher {
            nulls: &nulls,
            store,
            params: HashMap::new(),
            arguments: HashMap::new(),
            seen: BTreeSet::new(),
            followed: BTreeSet::new(),
            found: vec![],
            fields: fields::Fields::default(),
        };
        m.assume_params();
        for (f, _) in program.functions() {
            let flow = Flow::run(program, f, &nulls);
            flow.replay(program, f, &nulls, |at, step, st| m.visit(at, step, st));
        }
        m.settle_params();
        m.report();
    }
}

/// A mismatch whose score still needs facts about the whole program.
struct Candidate {
    finding: Finding,
    /// The call that returned the value, and the target blamed.
    provider: Option<(Point, Point, FnRef)>,
}

/// A parameter of a function, by index.
type Param = (FnIdx, u32);

/// Compares assumptions with guarantees.
struct Matcher<'a, 'b> {
    nulls: &'a Nulls<'a>,
    store: &'b mut Store,
    /// Ids of the assumptions functions make about their own parameters.
    params: HashMap<Param, String>,
    /// For those parameters: what known calls pass, as (caller, non-null).
    arguments: HashMap<Param, Vec<(FnIdx, bool)>>,
    /// Handled already: (source call, target, parameter it reached).
    seen: BTreeSet<(Point, FnRef, Option<Param>)>,
    /// Locals reported as possibly still NULL, and whether by a guard.
    followed: BTreeSet<(FnIdx, Place, bool)>,
    found: Vec<Candidate>,
    fields: fields::Fields,
}

impl<'a> Matcher<'a, '_> {
    fn program(&self) -> &'a Program {
        self.nulls.program
    }

    fn id(&self, f: FnIdx) -> &'a str {
        &self.program().func(f).id
    }

    fn param_subject(&self, f: FnIdx, i: u32) -> Subject {
        let func = self.program().func(f);
        Subject::Param {
            func: func.id.clone(),
            index: i,
            name: func.params[i as usize].name.to_string(),
        }
    }

    /// Records what every function assumes about its own parameters.
    fn assume_params(&mut self) {
        let nulls = self.nulls;
        for (f, _) in nulls.program.functions() {
            for needs in &nulls.summaries.get(f).needs {
                if let Some(need) = needs.iter().find(|n| n.next.is_none()) {
                    self.param_assumption(need);
                }
            }
        }
    }

    /// The assumption behind a dereference of a parameter.
    fn param_assumption(&mut self, need: &Need) -> String {
        let (f, i) = (need.at.func, need.param);
        if let Some(id) = self.params.get(&(f, i)) {
            return id.clone();
        }
        let program = self.program();
        let func = program.func(f);
        let loc = program.loc(need.at);
        let name = &func.params[i as usize].name;
        let mut a = Assumption::new(
            Family::Nullness,
            &func.id,
            self.param_subject(f, i),
            Predicate::NonNull,
            format!("`{}` assumes its parameter `{name}` is not NULL", func.name),
            loc,
        );
        let note = format!("needs `{name}` to be valid and does not check it");
        a.evidence.push(Evidence::new(loc, &func.id, note));
        a.confidence = if need.conditional { 0.8 } else { 0.95 };
        let id = self.store.assume(a);
        self.params.insert((f, i), id.clone());
        id
    }

    fn visit(&mut self, at: Point, step: Step, st: &State) {
        let nulls = self.nulls;
        let uses = nulls.uses(at, step);
        self.fields.visit(nulls, at, step, st, &uses);
        for u in uses {
            let srcs = nulls.eval(at.func, u.ptr, st);
            let mixed = srcs.len() > 1;
            let call = |block, stmt| Point {
                func: at.func,
                block,
                stmt,
            };
            if let Some((_, g, i)) = u.to_param() {
                if self.params.contains_key(&(g, i)) {
                    let safe = srcs.iter().all(|s| match *s {
                        Src::NonNull => true,
                        Src::Call(b, s) => nulls.nullable_call(call(b, s)) == Some(NullKind::Never),
                        _ => false,
                    });
                    let args = self.arguments.entry((g, i)).or_default();
                    args.push((at.func, safe));
                }
            }
            for s in &srcs {
                match (*s, u.to_param()) {
                    (Src::Call(b, s), _) => self.result_used(call(b, s), at, &u, mixed),
                    (Src::Null(None), Some(to)) => self.null_passed(at, to, mixed),
                    (Src::Null(None), None) if u.callee.is_none() => {
                        self.null_followed(at, u.ptr, st, mixed)
                    }
                    _ => {}
                }
            }
        }
    }

    /// The result of `call` must not be NULL at `at`.
    fn result_used(&mut self, call: Point, at: Point, u: &Use, mixed: bool) {
        let nulls = self.nulls;
        let program = nulls.program;
        let holder = self.id(at.func);
        let to_param = u.to_param();
        let Some(site) = program.calls().site(call) else {
            return;
        };
        for t in site.callees() {
            let kind = nulls.nullable(call, t);
            // How the callee returns NULL, and how the receiver uses it.
            // Both must be possible in one program.
            let ways: Vec<Option<Rc<Why>>> = match t.func.def() {
                Some(_) => nulls.ways(call, t).into_iter().map(Some).collect(),
                None => vec![None],
            };
            let receiver = to_param.map(|(_, g, _)| nulls.summary(at, g));
            let chain = match to_param {
                None => Some((ways.first().and_then(Option::as_ref), None)),
                Some((to, _, i)) => ways
                    .iter()
                    .flat_map(|w| {
                        let mut programs = t.programs.intersect(&to.programs);
                        if let Some(w) = w {
                            programs = programs.intersect(&w.programs);
                        }
                        let receiver = receiver.iter();
                        receiver
                            .flat_map(move |s| s.needs_in(i, &to.programs))
                            .filter(move |n| n.programs.meets(&programs))
                            .map(move |n| (w.as_ref(), Some(n)))
                    })
                    .max_by(|a, b| {
                        let score = |(w, n): &(Option<&Rc<Why>>, Option<&Rc<Need>>)| {
                            w.map_or(1.0, |w| w.score()) * n.map_or(1.0, |n| n.score())
                        };
                        // `max_by` returns the last of equals.
                        score(a)
                            .total_cmp(&score(b))
                            .then(std::cmp::Ordering::Greater)
                    }),
            };
            let Some((way, need)) = chain else {
                continue;
            };
            let kind = way.map_or(kind, |w| Some(w.kind));
            let key = (call, t.func.clone(), to_param.map(|(_, g, i)| (g, i)));
            if !self.seen.insert(key) {
                continue;
            }
            let provider = program.name(&t.func);
            let (holder_name, provider_name) = (short(holder), short(provider));
            let mut path = way.map_or(vec![], |w| self.null_chain(w));
            path.push(Evidence::new(
                program.loc(call),
                holder,
                format!("`{holder_name}` gets the result of `{provider_name}`"),
            ));

            let assumption = if let Some(need) = need {
                if matches!(kind, None | Some(NullKind::Never)) {
                    continue;
                }
                path.extend(self.need_chain(at, need));
                self.param_assumption(need.origin())
            } else {
                let loc = program.loc(at);
                let mut a = Assumption::new(
                    Family::Nullness,
                    holder,
                    Subject::Return {
                        func: provider.into(),
                    },
                    Predicate::NonNull,
                    format!("`{holder_name}` assumes `{provider_name}` does not return NULL"),
                    loc,
                );
                let ptr = show(u.ptr);
                let note = match u.callee {
                    Some((lib, _)) => format!(
                        "passes `{ptr}` to `{}`, which requires a valid pointer",
                        program.name(&lib.func)
                    ),
                    None => format!("dereferences `{ptr}` without a check"),
                };
                a.evidence.push(Evidence::new(loc, holder, note));
                a.confidence = t.confidence * if mixed { 0.8 } else { 0.95 };
                path.extend(a.evidence.clone());
                self.store.assume(a)
            };
            let Some(kind) = kind else { continue };
            let guarantee = self.return_guarantee(&t.func, kind, way);
            if kind == NullKind::Never {
                self.store
                    .settle(&assumption, &[guarantee], Status::Satisfied);
                continue;
            }

            let when = match kind {
                NullKind::Allocation => " when memory runs out",
                NullKind::Extreme => " for extreme or empty input",
                NullKind::Failure => " when an allocation fails",
                _ => "",
            };
            let (title, why) = match to_param {
                None => (
                    format!(
                        "`{holder_name}` uses the result of `{provider_name}`, which may be NULL"
                    ),
                    format!(
                        "`{provider_name}` can return NULL{when}, and `{holder_name}` uses the \
                         result without testing it. The process crashes, or reads and writes \
                         elsewhere if an offset is added first."
                    ),
                ),
                Some((_, g, _)) => {
                    let callee = short(self.id(g));
                    (
                        format!(
                            "`{holder_name}` passes the result of `{provider_name}`, which may \
                             be NULL, to `{callee}`, which needs a valid pointer"
                        ),
                        format!(
                            "`{provider_name}` can return NULL{when}. `{holder_name}` passes it \
                             on untested, but `{callee}` relies on its callers to have checked."
                        ),
                    )
                }
            };
            let hops = path.len();
            let mut finding = Finding::new(
                Family::Nullness,
                &assumption,
                vec![guarantee],
                holder,
                title,
                why,
            );
            finding.cwe = Some(690);
            finding.path = path;
            let name = match kind {
                NullKind::Allocation => "NULL only when memory runs out",
                NullKind::Extreme => "NULL only for extreme or empty input",
                NullKind::Failure => "NULL only after an allocation failed",
                _ => "NULL on ordinary paths",
            };
            finding.factor(name, kind_factor(kind));
            if known::content_was_tested(program, call, &t.func) {
                finding.factor("the data it points into was tested before", 0.7);
            }
            if known::index_was_tested(program, call, &t.func) {
                finding.factor("the number passed was tested before", 0.7);
            }
            let certainty = t.confidence * way.map_or(1.0, |w| w.confidence);
            let need = need.zip(to_param).map(|(n, (t, ..))| (&**n, t));
            self.common_factors(&mut finding, certainty, need, mixed, hops);
            self.found.push(Candidate {
                finding,
                provider: Some((call, at, t.func.clone())),
            });
        }
    }

    /// `at` follows a local pointer that may still be the NULL it was set to.
    ///
    /// Mostly the program knows by other means that it was set. It does not if
    /// all it asks is whether some other variable that started as NULL, too,
    /// equals a pointer from elsewhere: `if (last == b->pos) v->len += n;`. If
    /// that pointer is NULL, neither variable was set.
    fn null_followed(&mut self, at: Point, ptr: &Expr, st: &State, mixed: bool) {
        let nulls = self.nulls;
        let program = nulls.program;
        let func = program.func(at.func);
        let local = |p: &Place| p.path.is_empty() && matches!(p.root, Root::Local(_));
        let Some(p) = Place::of(strip_casts(ptr)).filter(local) else {
            return;
        };
        let is_null = |e: &Expr| matches!(strip_casts(e), Expr::Null) || const_int(e) == Some(0);
        // The first place that sets a variable to NULL.
        let set_null = |p: &Place| {
            func.blocks.iter().zip(0u32..).find_map(|(b, block)| {
                let stmt = b.stmts.iter().position(|s| match &s.kind {
                    StmtKind::Assign { dst, src } => {
                        Place::of(dst).as_ref() == Some(p) && is_null(src)
                    }
                    _ => false,
                })?;
                Some(Point {
                    func: at.func,
                    block,
                    stmt: stmt as u32,
                })
            })
        };
        let Some(set) = set_null(&p) else { return };
        // Both are set to NULL in one go.
        let starts_null = |e: &Expr| {
            let place = Place::of(strip_casts(e)).filter(|q| *q != p && local(q));
            place.is_some_and(|q| set_null(&q).is_some_and(|x| x.block == set.block))
        };
        let foreign = |e: &Expr| {
            let from = nulls.eval(at.func, e, st);
            matches!(strip_casts(e), Expr::Field { .. } | Expr::Deref { .. })
                && from.contains(&Src::Unknown)
        };
        let guards = known::equal_before(func, at);
        let guard = guards.into_iter().find_map(|(l, r, b)| {
            if starts_null(l) && foreign(r) {
                Some((l, r, b))
            } else if starts_null(r) && foreign(l) {
                Some((r, l, b))
            } else {
                None
            }
        });

        if !self.followed.insert((at.func, p, guard.is_some())) {
            return;
        }
        let holder = self.id(at.func);
        let (holder_name, name) = (short(holder), show(ptr));
        let here = |at: Point, note: String| Evidence::new(program.loc(at), holder, note);
        let subject = Subject::Object {
            func: holder.into(),
            path: name.clone(),
        };
        let mut assumption = Assumption::new(
            Family::Nullness,
            holder,
            subject.clone(),
            Predicate::NonNull,
            format!("`{holder_name}` assumes that `{name}` was set before it is used"),
            program.loc(at),
        );
        let used = here(at, format!("dereferences `{name}` without a check"));
        assumption.evidence.push(used.clone());
        let assumption = self.store.assume(assumption);
        let start = here(set, format!("sets `{name}` to NULL"));
        let mut guarantee = Guarantee::new(
            Family::Nullness,
            holder,
            subject,
            Predicate::MayBeNull,
            format!("`{name}` starts as NULL"),
        );
        guarantee.evidence.push(start.clone());
        let guarantee = self.store.guarantee(guarantee);
        let mut path = vec![start];
        let mut why = format!(
            "`{name}` starts as NULL, and `{holder_name}` dereferences it where it may not have \
             been set yet."
        );
        let mut factors = vec![("NULL constant", 0.9)];
        match guard {
            Some((other, value, b)) => {
                let (other, value) = (show(other), show(value));
                why += &format!(
                    " It only compares `{other}`, which starts as NULL as well, with `{value}`. \
                     If that is NULL, they are equal although nothing was set."
                );
                path.push(Evidence::new(
                    &func.blocks[b as usize].term.loc,
                    holder,
                    format!("holds before anything was set if `{value}` is NULL"),
                ));
                factors.push(("guarded only by another variable that starts as NULL", 0.9));
            }
            None if mixed => factors.push(("it is set on other ways here", 0.5)),
            None => {}
        }
        path.push(used);
        let mut finding = Finding::new(
            Family::Nullness,
            &assumption,
            vec![guarantee],
            holder,
            format!("`{holder_name}` uses `{name}`, which may still be NULL"),
            why,
        );
        finding.cwe = Some(476);
        finding.path = path;
        for (name, value) in factors {
            finding.factor(name, value);
        }
        if guard.is_some_and(|(_, value, b)| known::object_was_tested(func, value, b)) {
            finding.factor("the object the value comes from was tested before", 0.6);
        }
        self.found.push(Candidate {
            finding,
            provider: None,
        });
    }

    /// `at` passes a NULL constant to parameter `i` of `g`.
    fn null_passed(&mut self, at: Point, to: (&Target, FnIdx, u32), mixed: bool) {
        let (t, g, i) = to;
        let nulls = self.nulls;
        let receiver = nulls.summary(at, g);
        let Some(need) = receiver.needs_in(i, &t.programs).next() else {
            return;
        };
        if !self.seen.insert((at, t.func.clone(), Some((g, i)))) {
            return;
        }
        let holder = self.id(at.func);
        let (holder_name, callee) = (short(holder), short(self.id(g)));
        let path = self.need_chain(at, need);
        let origin = need.origin();
        let assumption = self.param_assumption(origin);
        let mut guarantee = Guarantee::new(
            Family::Nullness,
            holder,
            self.param_subject(origin.at.func, origin.param),
            Predicate::MayBeNull,
            format!("`{holder_name}` may pass NULL to `{callee}`"),
        );
        guarantee.evidence.push(path[0].clone());
        let guarantee = self.store.guarantee(guarantee);
        let mut finding = Finding::new(
            Family::Nullness,
            &assumption,
            vec![guarantee],
            holder,
            format!("`{holder_name}` passes NULL to `{callee}`, which needs a valid pointer"),
            format!(
                "`{callee}` relies on its callers for a valid pointer, but `{holder_name}` \
                 can pass NULL."
            ),
        );
        finding.cwe = Some(476);
        finding.factor("NULL constant", 0.9);
        if self.others_accept_null(at, g, i) {
            finding.factor("other functions this pointer may call accept NULL", 0.5);
        }
        if self.needs_a_length(at, (g, i), &t.programs) {
            finding.factor("harmless if a length passed with it is 0", 0.6);
        }
        let hops = path.len() + 1;
        finding.path = path;
        self.common_factors(&mut finding, 1.0, Some((need, t)), mixed, hops);
        self.found.push(Candidate {
            finding,
            provider: None,
        });
    }

    /// Whether the call goes through a pointer that may also lead to a function
    /// that does not need parameter `i`. NULL is then allowed by some of those
    /// behind the pointer, and the caller may know which one it has.
    fn others_accept_null(&self, at: Point, g: FnIdx, i: u32) -> bool {
        let Some(site) = self.program().calls().site(at) else {
            return false;
        };
        site.targets.iter().any(|t| {
            t.func.def().is_some_and(|other| {
                other != g
                    && (i as usize) < self.program().func(other).params.len()
                    && self
                        .nulls
                        .summary(at, other)
                        .needs_in(i, &t.programs)
                        .next()
                        .is_none()
            })
        })
    }

    /// Whether `g` leaves parameter `i` alone when some other argument, which
    /// this call does not show to be anything else, is 0.
    fn needs_a_length(&self, at: Point, (g, i): Param, programs: &ProgramSet) -> bool {
        let passed = self.nulls.passed.borrow().get(&at).cloned();
        let params = &self.program().func(g).params;
        let mut args = passed.unwrap_or_default();
        args.resize(params.len(), None);
        (0..params.len()).any(|j| {
            if params[j].ty.kind != TyKind::Int || args[j].is_some() {
                return false;
            }
            let mut empty = args.clone();
            empty[j] = Some(vec![0]);
            let s = self.nulls.summary_for(g, empty);
            let needed = s.needs_in(i, programs).next().is_some();
            !needed
        })
    }

    fn common_factors(
        &self,
        finding: &mut Finding,
        mut certainty: f64,
        need: Option<(&Need, &Target)>,
        mixed: bool,
        hops: usize,
    ) {
        if let Some((need, t)) = need {
            certainty *= t.confidence * need.confidence;
            if need.conditional {
                finding.factor("needed only on some paths", CONDITIONAL);
            }
        }
        if certainty < 1.0 {
            finding.factor("certainty of the call targets", certainty);
        }
        if mixed {
            finding.factor("the pointer has other possible sources", 0.7);
        }
        if hops > 3 {
            finding.factor("length of the path", STEP.powi(hops as i32 - 3));
        }
    }

    fn return_guarantee(&mut self, f: &FnRef, kind: NullKind, why: Option<&Rc<Why>>) -> String {
        let name = self.program().name(f).to_string();
        let (predicate, what) = match kind {
            NullKind::Never => (Predicate::NonNull, "never returns NULL"),
            NullKind::Allocation => (Predicate::MayBeNull, "returns NULL when memory runs out"),
            NullKind::Extreme => (Predicate::MayBeNull, "returns NULL for extreme input"),
            NullKind::Failure => (
                Predicate::MayBeNull,
                "returns NULL when an allocation fails",
            ),
            NullKind::Ordinary => (Predicate::MayBeNull, "may return NULL"),
        };
        let statement = format!("`{}` {what}", short(&name));
        let subject = Subject::Return { func: name.clone() };
        let mut g = Guarantee::new(Family::Nullness, &name, subject, predicate, statement);
        if let FnRef::Def(d) = f {
            g.evidence = match kind {
                NullKind::Never => {
                    let note = "every returned value is non-null";
                    vec![Evidence::new(&self.program().func(*d).loc, &name, note)]
                }
                _ => why.map_or(vec![], |w| self.null_chain(w)),
            };
            g.confidence = 0.95 * why.map_or(1.0, |w| w.confidence);
        }
        self.store.guarantee(g)
    }

    /// The returns that hand NULL up to the caller, origin first.
    fn null_chain(&self, why: &Rc<Why>) -> Vec<Evidence> {
        let mut out = vec![];
        for w in std::iter::successors(Some(why), |w| w.next.as_ref()) {
            let note = match &w.via {
                Some(v) => format!(
                    "returns the result of `{}`, which may be NULL",
                    short(self.program().name(v))
                ),
                None => "returns NULL".to_string(),
            };
            let func = self.id(w.at.func);
            out.push(Evidence::new(self.program().loc(w.at), func, note));
        }
        out.reverse();
        out
    }

    /// From the call at `at` down to the dereference.
    fn need_chain(&self, at: Point, need: &Rc<Need>) -> Vec<Evidence> {
        let program = self.program();
        let passes = |to: &Need| {
            let f = program.func(to.at.func);
            let param = &f.params[to.param as usize].name;
            format!("passes it to `{}` as `{param}`", f.name)
        };
        let mut out = vec![Evidence::new(
            program.loc(at),
            self.id(at.func),
            passes(need),
        )];
        for n in std::iter::successors(Some(need), |n| n.next.as_ref()) {
            let note = match &n.next {
                Some(to) => passes(to),
                None => {
                    let name = &program.func(n.at.func).params[n.param as usize].name;
                    format!("needs `{name}` to be valid and does not check it")
                }
            };
            out.push(Evidence::new(program.loc(n.at), self.id(n.at.func), note));
        }
        out
    }

    /// Decides the parameter assumptions no finding contradicts.
    fn settle_params(&mut self) {
        let mut keys: Vec<_> = self.arguments.keys().copied().collect();
        keys.sort();
        for key in keys {
            let calls = &self.arguments[&key];
            if !calls.iter().all(|(_, safe)| *safe) {
                continue;
            }
            // A few callers are enough to show the rule.
            let callers: BTreeSet<FnIdx> = calls.iter().map(|(f, _)| *f).collect();
            let callee = short(self.id(key.0));
            let mut ids = vec![];
            for c in callers.into_iter().take(5) {
                let caller = self.program().func(c);
                let mut g = Guarantee::new(
                    Family::Nullness,
                    &caller.id,
                    self.param_subject(key.0, key.1),
                    Predicate::NonNull,
                    format!("`{}` always passes `{callee}` a valid pointer", caller.name),
                );
                g.evidence
                    .push(Evidence::new(&caller.loc, &caller.id, "calls it"));
                ids.push(self.store.guarantee(g));
            }
            self.store
                .settle(&self.params[&key], &ids, Status::Satisfied);
        }
    }

    /// Scores the candidates by how other callers treat the same provider,
    /// and reports them.
    fn report(self) {
        let calls = self.nulls.program.calls();
        let tested = self.nulls.tested.borrow();
        let mut holders: HashMap<FnRef, BTreeSet<FnIdx>> = HashMap::new();
        for (call, _, f) in self.found.iter().filter_map(|c| c.provider.as_ref()) {
            holders.entry(f.clone()).or_default().insert(call.func);
        }
        for Candidate {
            mut finding,
            provider,
        } in self.found
        {
            if let Some((call, at, f)) = provider {
                let (mut total, mut checked) = (0, 0);
                for c in calls.callers(&f).iter().filter(|c| **c != call) {
                    total += 1;
                    checked += u32::from(tested.contains(c));
                }
                // Rare checks suggest that callers know it cannot happen.
                let value = match total {
                    0 | 1 => 0.95,
                    _ => 0.6 + 0.4 * f64::min(1.0, 2.0 * f64::from(checked) / f64::from(total)),
                };
                let name = format!("{checked} of {total} other callers check for NULL");
                finding.factor(name, value);
                // Whether a lookup finds something its callers often know. That
                // making something works, nobody knows.
                let pure = &self.nulls.contexts.pure;
                let lookup = f.def().is_some_and(|g| pure.only_reads(g));
                let ours = holders.get(&f).filter(|_| lookup);
                if let Some((name, value)) = ours.and_then(|h| one_cause(h.len(), checked, total)) {
                    finding.factor(name, value);
                }
                if known::repeated_and_checked(self.nulls.program, call, at, &f, &tested) {
                    finding.factor("a later call for the same object is checked", 0.6);
                }
            }
            self.store.report(finding);
        }
        drop(tested);
        self.fields.report(self.nulls, self.store);
    }
}

#[cfg(test)]
mod tests {
    use crate::contract::*;
    use crate::families::{all, Store};
    use crate::ir::{Expr, Function};
    use crate::program::{Models, Program};
    use crate::testkit::*;

    struct Got {
        assumptions: Vec<Assumption>,
        guarantees: Vec<Guarantee>,
        findings: Vec<Finding>,
    }

    fn run(functions: Vec<Function>) -> Got {
        let u = functions.into_iter().fold(unit("/p/a.c"), |u, f| u.with(f));
        let p = Program::new([u], Models::shipped());
        let mut store = Store::default();
        let family = all()
            .into_iter()
            .find(|f| f.family() == Family::Nullness)
            .unwrap();
        family.run(&p, &mut store);
        let (assumptions, guarantees, findings) = store.finish();
        Got {
            assumptions,
            guarantees,
            findings,
        }
    }

    /// `find` returns NULL on an ordinary path; `wrap` and `outer` pass it on.
    fn providers() -> Vec<Function> {
        vec![
            func("find", ptr()).param("k", int_ty()).body(vec![
                if_(param("k"), vec![ret(Expr::Null)], vec![]),
                ret(addr(global("table"))),
            ]),
            func("wrap", ptr()).body(vec![
                call(Some(local("r")), "find", vec![int(1)]),
                ret(local("r")),
            ]),
            func("outer", ptr()).body(vec![
                call(Some(temp("%1")), "wrap", vec![]),
                ret(temp("%1")),
            ]),
        ]
    }

    fn with_user(body: Vec<S>) -> Got {
        let mut fs = providers();
        fs.push(func("user", int_ty()).body(body));
        run(fs)
    }

    #[test]
    fn null_through_wrappers_is_found() {
        let got = with_user(vec![
            call(Some(local("p")), "outer", vec![]),
            ret(arrow(local("p"), "s", "f")),
        ]);
        let [f] = &got.findings[..] else {
            panic!("{:#?}", got.findings)
        };
        assert_eq!(f.violator, "user");
        assert_eq!(f.classification, Classification::StrongCandidate);
        let steps: Vec<&str> = f.path.iter().map(|e| e.func.as_str()).collect();
        assert_eq!(steps, ["find", "wrap", "outer", "user", "user"]);
        let a = got
            .assumptions
            .iter()
            .find(|a| a.id == f.assumption)
            .unwrap();
        assert_eq!(a.status, Status::Mismatched);
        assert_eq!(
            a.subject,
            Subject::Return {
                func: "outer".into()
            }
        );
        assert_eq!(a.guarantees, f.guarantees);
    }

    #[test]
    fn checked_and_reassigned_results_are_not() {
        let use_p = || ret(arrow(local("p"), "s", "f"));
        let get = || call(Some(local("p")), "outer", vec![]);
        let default = || set(local("p"), addr(global("d")));
        for body in [
            vec![
                get(),
                if_(not(local("p")), vec![ret(int(0))], vec![]),
                use_p(),
            ],
            vec![
                get(),
                if_(bin("==", local("p"), Expr::Null), vec![default()], vec![]),
                use_p(),
            ],
            vec![
                get(),
                set(local("q"), local("p")),
                if_(not(local("q")), vec![ret(int(0))], vec![]),
                use_p(),
            ],
            vec![
                get(),
                if_(not(local("p")), vec![call(None, "abort", vec![])], vec![]),
                use_p(),
            ],
            vec![get(), default(), use_p()],
            vec![get(), if_(local("p"), vec![use_p()], vec![]), ret(int(0))],
        ] {
            let got = with_user(body);
            assert!(got.findings.is_empty(), "{:#?}", got.findings);
        }
    }

    #[test]
    fn never_null_results_are_satisfied_assumptions() {
        let got = run(vec![
            func("get", ptr()).body(vec![ret(addr(global("table")))]),
            func("user", int_ty()).body(vec![
                call(Some(local("p")), "get", vec![]),
                ret(deref(local("p"))),
            ]),
        ]);
        assert!(got.findings.is_empty());
        let [a] = &got.assumptions[..] else {
            panic!("{:#?}", got.assumptions)
        };
        assert_eq!(a.status, Status::Satisfied);
        assert_eq!(got.guarantees[0].id, a.guarantees[0]);
        assert_eq!(got.guarantees[0].predicate, Predicate::NonNull);
    }

    #[test]
    fn a_callee_dereferencing_its_parameter_moves_the_assumption() {
        let run_with = |guarded: bool, arg: Expr| {
            let deref_it = set(arrow(param("o"), "s", "n"), int(1));
            let body = if guarded {
                vec![if_(param("o"), vec![deref_it], vec![])]
            } else {
                vec![deref_it]
            };
            let mut fs = providers();
            fs.push(func("leaf", void()).param("o", ptr()).body(body));
            fs.push(func("mid", void()).param("x", ptr()).body(vec![call(
                None,
                "leaf",
                vec![param("x")],
            )]));
            fs.push(func("user", void()).body(vec![
                call(Some(temp("%1")), "outer", vec![]),
                call(None, "mid", vec![arg]),
            ]));
            run(fs)
        };
        for (arg, cwe) in [(temp("%1"), 690), (Expr::Null, 476)] {
            let got = run_with(false, arg.clone());
            let [f] = &got.findings[..] else {
                panic!("{:#?}", got.findings)
            };
            assert_eq!((f.violator.as_str(), f.cwe), ("user", Some(cwe)));
            let a = got
                .assumptions
                .iter()
                .find(|a| a.id == f.assumption)
                .unwrap();
            assert_eq!(a.holder, "leaf");
            assert_eq!(f.path.last().unwrap().func, "leaf");
            assert!(run_with(true, arg).findings.is_empty());
        }
        let got = run_with(false, addr(global("d")));
        assert!(got.findings.is_empty());
        let a = got.assumptions.iter().find(|a| a.holder == "leaf").unwrap();
        // `mid` forwards an unknown argument, so nothing proves the rule.
        assert_eq!(a.status, Status::Unknown);
    }

    #[test]
    fn null_that_may_come_with_length_zero_ranks_lower() {
        let copy = |id: &str, cond: Expr| {
            let body = vec![if_(cond, vec![set(deref(param("v")), int(1))], vec![])];
            func(id, void())
                .param("v", ptr())
                .param("n", int_ty())
                .body(body)
        };
        let score = |cond: Expr, n: Expr| {
            let got = run(vec![
                copy("copy", cond),
                func("user", void()).param("n", int_ty()).body(vec![call(
                    None,
                    "copy",
                    vec![Expr::Null, n],
                )]),
            ]);
            got.findings.first().map(|f| f.confidence)
        };
        assert_eq!(score(param("n"), int(0)), None);
        let unknown = score(param("n"), param("n")).unwrap();
        let certain = score(param("n"), int(3)).unwrap();
        let unrelated = score(global("on"), param("n")).unwrap();
        assert!(unknown < certain && certain == unrelated);
    }

    #[test]
    fn allocation_failure_ranks_below_ordinary_null() {
        let user = |provider: &str| {
            func("user", int_ty()).body(vec![
                call(Some(local("p")), provider, vec![int(8)]),
                ret(deref(local("p"))),
            ])
        };
        let new = func("new", ptr()).param("n", int_ty()).body(vec![
            set(local("r"), Expr::Null),
            call(Some(local("m")), "malloc", vec![param("n")]),
            if_(not(local("m")), vec![ret(local("r"))], vec![]),
            ret(local("m")),
        ]);
        let score = |fs: Vec<Function>| {
            let got = run(fs);
            assert_eq!(got.findings.len(), 1, "{:#?}", got.findings);
            (got.findings[0].confidence, got.findings[0].classification)
        };
        let (direct, class) = score(vec![user("malloc")]);
        assert_eq!(class, Classification::PotentialIssue);
        let (wrapped, _) = score(vec![new, user("new")]);
        let (ordinary, class) = score(vec![providers().remove(0), user("find")]);
        assert_eq!(class, Classification::StrongCandidate);
        assert!(ordinary > direct && ordinary > wrapped);
    }

    #[test]
    fn allocators_that_exit_never_return_null() {
        let got = run(vec![
            func("xmalloc", ptr()).body(vec![
                call(Some(local("p")), "malloc", vec![int(1)]),
                if_(
                    bin("==", local("p"), Expr::Null),
                    vec![call(None, "fatal", vec![])],
                    vec![],
                ),
                ret(local("p")),
            ]),
            func("fatal", void()).body(vec![call(None, "exit", vec![int(1)])]),
            func("user", int_ty()).body(vec![
                call(Some(local("p")), "xmalloc", vec![]),
                ret(deref(local("p"))),
            ]),
        ]);
        assert!(got.findings.is_empty(), "{:#?}", got.findings);
        assert_eq!(got.assumptions[0].status, Status::Satisfied);
    }

    #[test]
    fn a_null_argument_is_the_callers_doing() {
        // `if (!s) return NULL;` does not make the result nullable for a
        // caller that passes a valid pointer.
        let got = run(vec![
            func("skip", ptr()).param("s", ptr()).body(vec![
                if_(not(param("s")), vec![ret(Expr::Null)], vec![]),
                ret(bin("+", param("s"), int(1))),
            ]),
            func("user", int_ty()).body(vec![
                call(Some(local("p")), "skip", vec![addr(global("d"))]),
                ret(deref(local("p"))),
            ]),
        ]);
        assert!(got.findings.is_empty(), "{:#?}", got.findings);
        assert_eq!(got.assumptions[0].status, Status::Unknown);
    }

    #[test]
    fn library_requirements_and_peer_checks_count() {
        let getenv = || {
            let name = Expr::Str { v: "X".into() };
            call(Some(local("e")), "getenv", vec![name])
        };
        let peer = |id: &str| {
            func(id, int_ty()).body(vec![
                getenv(),
                if_(local("e"), vec![ret(int(1))], vec![]),
                ret(int(0)),
            ])
        };
        let user =
            func("user", void()).body(vec![getenv(), call(None, "strlen", vec![local("e")])]);
        let got = run(vec![peer("a"), peer("b"), peer("c"), user]);
        let [f] = &got.findings[..] else {
            panic!("{:#?}", got.findings)
        };
        assert!(f
            .factors
            .iter()
            .any(|x| x.name.starts_with("3 of 3") && x.value == 1.0));
    }

    #[test]
    fn ids_do_not_depend_on_lines() {
        let body = || {
            vec![
                call(Some(local("p")), "outer", vec![]),
                ret(deref(local("p"))),
            ]
        };
        let a = with_user(body());
        let mut moved = vec![set(local("i"), int(1)); 5];
        moved.extend(body());
        let b = with_user(moved);
        assert_eq!(a.findings[0].id, b.findings[0].id);
        assert_ne!(a.assumptions[0].loc, b.assumptions[0].loc);
    }
}
