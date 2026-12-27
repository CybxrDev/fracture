//! What functions assume about pointers, compared with what they get: every
//! dereference is traced to the provider of the value.

use super::analysis::{Nulls, Src, State, Use};
use super::fields::Fields;
use super::known;
use super::summary::{kind_factor, Need, Way, Why, CONDITIONAL, STEP};
use crate::contract::*;
use crate::families::{of_others, one_cause, Store};
use crate::ir::*;
use crate::program::expr::{const_int, short, show, strip_casts};
use crate::program::models::NullKind;
use crate::program::*;
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

/// Records every assumption and guarantee, and reports the mismatches.
pub fn run(nulls: &Nulls, store: &mut Store) {
    let program = nulls.program;
    let mut m = Matcher {
        nulls,
        store,
        params: HashMap::new(),
        arguments: HashMap::new(),
        seen: BTreeSet::new(),
        followed: BTreeSet::new(),
        found: vec![],
        fields: Fields::default(),
    };
    m.assume_params();
    for (f, _) in program.functions() {
        let flow = Flow::run(program, f, nulls);
        flow.replay(program, f, nulls, |at, step, st| m.visit(at, step, st));
    }
    m.settle_params();
    m.report();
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
    fields: Fields,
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
                let name = of_others(checked, total, "check for NULL");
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
