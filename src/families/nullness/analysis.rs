//! Where the value of each pointer may have come from, at each point of a
//! function, and the [`Summary`] that follows for its callers.

use super::summary::{keep, Need, Summary, Why, MAX_STEPS};
use crate::ir::*;
use crate::program::expr::{const_int, dereferenced, stmt_exprs, strip_casts, term_expr};
use crate::program::models::NullKind;
use crate::program::place::clobber;
use crate::program::pure::{Earlier, Pure};
use crate::program::*;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

/// Where a pointer's value may have come from.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Src {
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
pub enum Cause {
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
pub struct State {
    pub aliases: Aliases,
    /// Absent means nothing is known.
    pub vals: PlaceMap<Vec<Src>>,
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

/// A place in the code that requires a pointer to be non-null.
pub struct Use<'a> {
    pub ptr: &'a Expr,
    /// The target and parameter it is passed to; `None` if it is dereferenced
    /// on the spot.
    pub callee: Option<(&'a Target, u32)>,
}

impl<'a> Use<'a> {
    /// The project function and parameter the pointer is passed to. Library
    /// functions do not count: the caller itself must satisfy them.
    pub fn to_param(&self) -> Option<(&'a Target, FnIdx, u32)> {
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
pub struct Contexts<'a> {
    pub pure: Pure<'a>,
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
    pub fn new(program: &'a Program) -> Contexts<'a> {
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

    /// The summary of every function, whatever it is called with.
    pub fn summaries(&self, program: &Program) -> Summaries<Rc<Summary>> {
        let all = summarize(program, |f, done| {
            self.current.set(Some(f));
            Rc::new(Nulls::new(program, done, self).summarize(f))
        });
        self.current.set(None);
        all
    }

    fn is_final(&self, f: FnIdx) -> bool {
        let component = |f: FnIdx| self.component[f.0 as usize];
        self.current
            .get()
            .is_none_or(|c| component(c) != component(f))
    }
}

pub struct Nulls<'a> {
    pub program: &'a Program,
    pub summaries: &'a Summaries<Rc<Summary>>,
    pub contexts: &'a Contexts<'a>,
    /// What the function being analysed is called with.
    given: Args,
    /// What the calls seen so far pass.
    pub passed: RefCell<HashMap<Point, Args>>,
    /// Calls whose result is compared with NULL.
    pub tested: RefCell<BTreeSet<Point>>,
}

impl<'a> Nulls<'a> {
    pub fn new(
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
    pub fn summary(&self, at: Point, g: FnIdx) -> Rc<Summary> {
        let passed = self.passed.borrow().get(&at).cloned();
        self.summary_for(g, passed.unwrap_or_default())
    }

    pub fn summary_for(&self, g: FnIdx, mut args: Args) -> Rc<Summary> {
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
    pub fn nullable(&self, at: Point, t: &Target) -> Option<NullKind> {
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
    pub fn ways(&self, at: Point, t: &Target) -> Vec<Rc<Why>> {
        let summary = t.func.def().map(|g| self.summary(at, g));
        summary.map_or(vec![], |s| s.null_in(&t.programs).cloned().collect())
    }

    /// The most ordinary kind of NULL any target of a call may return.
    pub fn nullable_call(&self, at: Point) -> Option<NullKind> {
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

    pub fn eval(&self, f: FnIdx, e: &Expr, st: &State) -> Vec<Src> {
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
    pub fn uses<'b>(&'b self, at: Point, step: Step<'b>) -> Vec<Use<'b>> {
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
                    st.vals.learn(&st.aliases, &p, &vec![Src::NonNull]);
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
            st.vals.learn(&st.aliases, &p, &vec![Src::NonNull]);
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
        st.vals.learn(&st.aliases, &p, &now);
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
