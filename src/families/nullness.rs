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
//! NULLs that only appear when memory runs out are kept apart from ordinary
//! ones ("not found"), because they matter much less.

use super::{FamilyAnalysis, Store};
use crate::contract::*;
use crate::ir::*;
use crate::program::expr::{dereferenced, short, show, stmt_exprs, strip_casts, term_expr};
use crate::program::models::NullKind;
use crate::program::place::clobber;
use crate::program::*;
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};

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
    /// This parameter was NULL: the caller's own doing.
    NullParam(u32),
}

#[derive(Clone)]
struct State {
    aliases: Aliases,
    /// Absent means nothing is known.
    vals: PlaceMap<Vec<Src>>,
    cause: Option<Cause>,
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
        if self.cause.is_some() && self.cause != other.cause {
            self.cause = None;
            changed = true;
        }
        changed
    }

    fn forget(&mut self, var: &Place) {
        self.vals.kill(var);
        self.aliases.kill(var);
    }
}

/// What callers need to know about a function.
#[derive(Debug, Clone, Default, PartialEq)]
struct Summary {
    /// The most ordinary way it returns NULL.
    null: Option<Why>,
    /// Some returned value could not be judged.
    unsure: bool,
    /// By parameter index: an unchecked dereference of that parameter.
    needs: Vec<Option<Need>>,
}

#[derive(Debug, Clone, PartialEq)]
struct Why {
    kind: NullKind,
    at: Point,
    /// The callee whose result is returned, if NULL comes from there.
    via: Option<FnRef>,
    confidence: f64,
}

#[derive(Debug, Clone, PartialEq)]
struct Need {
    at: Point,
    /// Passed on to this parameter of a callee, which dereferences it.
    via: Option<(FnIdx, u32)>,
    conditional: bool,
    confidence: f64,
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

struct Nulls<'a> {
    program: &'a Program,
    summaries: &'a Summaries<Summary>,
    /// Calls whose result is compared with NULL.
    tested: RefCell<BTreeSet<Point>>,
}

impl<'a> Nulls<'a> {
    fn new(program: &'a Program, summaries: &'a Summaries<Summary>) -> Self {
        Nulls {
            program,
            summaries,
            tested: RefCell::default(),
        }
    }

    /// Whether a function can return NULL; `None` if nothing is known.
    fn nullable(&self, f: &FnRef) -> Option<NullKind> {
        match f {
            FnRef::Def(g) => {
                let s = self.summaries.get(*g);
                match &s.null {
                    Some(why) => Some(why.kind),
                    None => (!s.unsure).then_some(NullKind::Never),
                }
            }
            FnRef::Lib(n) => {
                let model = self.program.models.get(n).and_then(|m| m.returns_null);
                let attr = self
                    .program
                    .decl(n)
                    .is_some_and(|d| d.attrs.iter().any(|a| a.contains("returns_nonnull")));
                model.or(attr.then_some(NullKind::Never))
            }
        }
    }

    /// The most ordinary kind of NULL any target of a call may return.
    fn nullable_call(&self, at: Point) -> Option<NullKind> {
        let site = self.program.calls().site(at)?;
        site.callees().filter_map(|t| self.nullable(&t.func)).max()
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
                        let needs = self.summaries.get(*g).needs.iter().zip(0..);
                        needs.filter(|(n, _)| n.is_some()).map(|(_, i)| i).collect()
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

    fn summarize(&self, f: FnIdx) -> Summary {
        let func = self.program.func(f);
        let mut out = Summary {
            needs: vec![None; func.params.len()],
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
                    let mut need = Need {
                        at,
                        via: None,
                        conditional: srcs.len() > 1 || skippable,
                        confidence: 1.0,
                    };
                    if let Some((t, g, j)) = u.to_param() {
                        let inner = self.summaries.get(g).needs[j as usize].as_ref();
                        let inner = inner.expect("listed by uses");
                        need.via = Some((g, j));
                        need.conditional |= inner.conditional;
                        need.confidence = t.confidence * inner.confidence;
                    }
                    let slot = &mut out.needs[i as usize];
                    if slot
                        .as_ref()
                        .is_none_or(|old| old.conditional && !need.conditional)
                    {
                        *slot = Some(need);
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
            if out.null.as_ref().is_none_or(|w| w.kind < kind) {
                out.null = Some(Why {
                    kind,
                    at,
                    via,
                    confidence,
                });
            }
        };
        match s {
            Src::NonNull => {}
            Src::Null(Some(Cause::OutOfMemory)) => null(out, NullKind::Allocation, None, 1.0),
            Src::Null(None) => null(out, NullKind::Ordinary, None, 1.0),
            Src::NullOther => null(out, NullKind::Ordinary, None, 0.9),
            // Depends on what the caller passed.
            Src::Unknown
            | Src::Param(_)
            | Src::NullParam(_)
            | Src::Null(Some(Cause::NullParam(_))) => out.unsure = true,
            Src::Call(block, stmt) | Src::NullCall(block, stmt) => {
                let site = self.program.calls().site(Point {
                    func: at.func,
                    block,
                    stmt,
                });
                let targets: Vec<&Target> = site.map_or(vec![], |s| s.callees().collect());
                let mut known = false;
                for t in &targets {
                    if let Some(kind) = self.nullable(&t.func) {
                        known = true;
                        if kind != NullKind::Never {
                            null(out, kind, Some(t.func.clone()), t.confidence);
                        }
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
        for (p, i) in self.program.func(f).params.iter().zip(0..) {
            if p.ty.kind == TyKind::Ptr {
                let place = Place::var(Root::Param(p.name.as_str().into()));
                vals.set(place, vec![Src::Param(i)]);
            }
        }
        State {
            aliases: Aliases::default(),
            vals,
            cause: None,
        }
    }

    fn stmt(&self, at: Point, stmt: &Stmt, st: &mut State) {
        // Execution only continues if these were not NULL.
        for u in self.uses(at, Step::Stmt(stmt)) {
            if let Some(p) = Place::of(u.ptr).filter(Place::is_precise) {
                // Only where something was at stake, to keep states small.
                if self.eval(at.func, u.ptr, st) != [Src::Unknown] {
                    self.learn(st, &p, &[Src::NonNull]);
                }
            }
        }
        let (dst, value) = match &stmt.kind {
            StmtKind::Assign { dst, src } => (dst, self.eval(at.func, src, st)),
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
                    }
                }
                if project {
                    st.vals.retain(|p, _| !p.is_global());
                }
                st.aliases.call(stmt, project);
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
                    None if is_pointer => vec![Src::Call(at.block, at.stmt)],
                    None => vec![Src::Unknown],
                };
                (dst, value)
            }
            _ => return,
        };
        let Some(place) = Place::of(dst) else { return };
        let locations = st.aliases.locations(&place);
        for l in &locations {
            st.vals.kill(l);
        }
        match &stmt.kind {
            StmtKind::Assign { src, .. } => st.aliases.assign(&place, src),
            _ => st.aliases.kill(&place),
        }
        if value != [Src::Unknown] {
            for l in locations.into_iter().filter(Place::is_precise) {
                st.vals.set(l, value.clone());
            }
        }
    }

    fn edge(&self, edge: &Edge, st: &mut State) -> bool {
        let Some((e, allowed)) = edge.values() else {
            return true;
        };
        let f = edge.from.func;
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
                (self.nullable_call(call) == Some(NullKind::Allocation))
                    .then_some(Cause::OutOfMemory)
            }
            _ => None,
        };
        if cause.is_some() {
            st.cause = cause;
            // `ret = NULL` before the failure is returned because of it.
            for v in st.vals.values_mut() {
                for s in v.iter_mut().filter(|s| **s == Src::Null(None)) {
                    *s = Src::Null(cause);
                }
            }
        }
        true
    }
}

impl FamilyAnalysis for Nullness {
    fn family(&self) -> Family {
        Family::Nullness
    }

    fn run(&self, program: &Program, store: &mut Store) {
        let summaries = summarize(program, |f, done| Nulls::new(program, done).summarize(f));
        let nulls = Nulls::new(program, &summaries);
        let mut m = Matcher {
            nulls: &nulls,
            store,
            params: HashMap::new(),
            arguments: HashMap::new(),
            seen: BTreeSet::new(),
            found: vec![],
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
    provider: Option<(Point, FnRef)>,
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
    found: Vec<Candidate>,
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
            name: func.params[i as usize].name.clone(),
        }
    }

    /// Records what every function assumes about its own parameters.
    fn assume_params(&mut self) {
        let nulls = self.nulls;
        for (f, func) in nulls.program.functions() {
            for (need, i) in nulls.summaries.get(f).needs.iter().zip(0..) {
                let Some(Need {
                    via: None,
                    at,
                    conditional,
                    ..
                }) = need
                else {
                    continue;
                };
                let loc = nulls.program.loc(*at);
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
                a.confidence = if *conditional { 0.8 } else { 0.95 };
                self.params.insert((f, i), self.store.assume(a));
            }
        }
    }

    fn visit(&mut self, at: Point, step: Step, st: &State) {
        let nulls = self.nulls;
        for u in nulls.uses(at, step) {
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
            let kind = nulls.nullable(&t.func);
            let key = (call, t.func.clone(), to_param.map(|(_, g, i)| (g, i)));
            if !self.seen.insert(key) {
                continue;
            }
            let provider = program.name(&t.func);
            let (holder_name, provider_name) = (short(holder), short(provider));
            let mut path = self.null_chain(&t.func);
            path.push(Evidence::new(
                program.loc(call),
                holder,
                format!("`{holder_name}` gets the result of `{provider_name}`"),
            ));

            let assumption = if let Some((_, g, i)) = to_param {
                if matches!(kind, None | Some(NullKind::Never)) {
                    continue;
                }
                path.extend(self.need_chain(at, g, i));
                self.params[&self.origin_of_need(g, i)].clone()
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
            let guarantee = self.return_guarantee(&t.func, kind);
            if kind == NullKind::Never {
                self.store
                    .settle(&assumption, &[guarantee], Status::Satisfied);
                continue;
            }

            let when = match kind {
                NullKind::Allocation => " when memory runs out",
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
            match kind {
                NullKind::Allocation => finding.factor("NULL only when memory runs out", 0.45),
                _ => finding.factor("NULL on ordinary paths", 0.9),
            }
            let certainty = t.confidence * self.chain_certainty(&t.func);
            self.common_factors(&mut finding, certainty, to_param, mixed, hops);
            self.found.push(Candidate {
                finding,
                provider: Some((call, t.func.clone())),
            });
        }
    }

    /// `at` passes a NULL constant to parameter `i` of `g`.
    fn null_passed(&mut self, at: Point, to: (&Target, FnIdx, u32), mixed: bool) {
        let (t, g, i) = to;
        if !self.seen.insert((at, t.func.clone(), Some((g, i)))) {
            return;
        }
        let holder = self.id(at.func);
        let (holder_name, callee) = (short(holder), short(self.id(g)));
        let path = self.need_chain(at, g, i);
        let origin = self.origin_of_need(g, i);
        let assumption = self.params[&origin].clone();
        let mut guarantee = Guarantee::new(
            Family::Nullness,
            holder,
            self.param_subject(origin.0, origin.1),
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
        let hops = path.len() + 1;
        finding.path = path;
        self.common_factors(&mut finding, 1.0, Some(to), mixed, hops);
        self.found.push(Candidate {
            finding,
            provider: None,
        });
    }

    fn common_factors(
        &self,
        finding: &mut Finding,
        mut certainty: f64,
        to_param: Option<(&Target, FnIdx, u32)>,
        mixed: bool,
        hops: usize,
    ) {
        if let Some((t, g, i)) = to_param {
            let need = self.nulls.summaries.get(g).needs[i as usize].as_ref();
            let need = need.expect("only needed parameters are reported");
            certainty *= t.confidence * need.confidence;
            if need.conditional {
                finding.factor("needed only on some paths", 0.75);
            }
        }
        if certainty < 1.0 {
            finding.factor("certainty of the call targets", certainty);
        }
        if mixed {
            finding.factor("the pointer has other possible sources", 0.7);
        }
        if hops > 3 {
            finding.factor("length of the path", 0.95f64.powi(hops as i32 - 3));
        }
    }

    fn return_guarantee(&mut self, f: &FnRef, kind: NullKind) -> String {
        let name = self.program().name(f).to_string();
        let (predicate, what) = match kind {
            NullKind::Never => (Predicate::NonNull, "never returns NULL"),
            NullKind::Allocation => (Predicate::MayBeNull, "returns NULL when memory runs out"),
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
                _ => self.null_chain(f),
            };
            g.confidence = 0.95 * self.chain_certainty(f);
        }
        self.store.guarantee(g)
    }

    /// The returns that hand NULL up to `f`'s caller, origin first.
    fn null_chain(&self, f: &FnRef) -> Vec<Evidence> {
        let mut out = vec![];
        for (g, why) in self.null_steps(f) {
            let note = match &why.via {
                Some(v) => format!(
                    "returns the result of `{}`, which may be NULL",
                    short(self.program().name(v))
                ),
                None => "returns NULL".to_string(),
            };
            out.push(Evidence::new(self.program().loc(why.at), self.id(g), note));
        }
        out.reverse();
        out
    }

    fn chain_certainty(&self, f: &FnRef) -> f64 {
        self.null_steps(f)
            .iter()
            .map(|(_, w)| w.confidence)
            .product()
    }

    fn null_steps(&self, f: &FnRef) -> Vec<(FnIdx, &'a Why)> {
        let mut out: Vec<(FnIdx, &Why)> = vec![];
        let mut cur = f.def();
        while let Some(g) = cur {
            if out.iter().any(|(seen, _)| *seen == g) {
                break;
            }
            let Some(why) = &self.nulls.summaries.get(g).null else {
                break;
            };
            out.push((g, why));
            cur = why.via.as_ref().and_then(FnRef::def);
        }
        out
    }

    /// Follows a parameter through the calls that pass it on.
    fn need_steps(&self, g: FnIdx, i: u32) -> Vec<(FnIdx, u32)> {
        let mut out = vec![];
        let mut cur = Some((g, i));
        while let Some(step) = cur {
            if out.contains(&step) {
                break;
            }
            out.push(step);
            let need = &self.nulls.summaries.get(step.0).needs[step.1 as usize];
            cur = need.as_ref().and_then(|n| n.via);
        }
        out
    }

    /// The function and parameter where the dereference really happens.
    fn origin_of_need(&self, g: FnIdx, i: u32) -> (FnIdx, u32) {
        let steps = self.need_steps(g, i);
        let direct = steps.iter().rev().find(|s| self.params.contains_key(s));
        *direct.expect("a chain of needs ends in a dereference")
    }

    /// From the call at `at` down to the dereference.
    fn need_chain(&self, at: Point, g: FnIdx, i: u32) -> Vec<Evidence> {
        let program = self.program();
        let passes = |to: (FnIdx, u32)| {
            let f = program.func(to.0);
            format!(
                "passes it to `{}` as `{}`",
                f.name, f.params[to.1 as usize].name
            )
        };
        let mut out = vec![Evidence::new(
            program.loc(at),
            self.id(at.func),
            passes((g, i)),
        )];
        for (f, j) in self.need_steps(g, i) {
            let Some(need) = &self.nulls.summaries.get(f).needs[j as usize] else {
                break;
            };
            let note = match need.via {
                Some(to) => passes(to),
                None => {
                    let name = &program.func(f).params[j as usize].name;
                    format!("needs `{name}` to be valid and does not check it")
                }
            };
            out.push(Evidence::new(program.loc(need.at), self.id(f), note));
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
        for Candidate {
            mut finding,
            provider,
        } in self.found
        {
            if let Some((call, f)) = provider {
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
            }
            self.store.report(finding);
        }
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
