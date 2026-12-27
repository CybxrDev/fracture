//! Failures that nobody looks at, where the caller goes on with what the
//! function should have done.
//!
//! * Guarantee: what the function sets when it succeeds, and that it leaves
//!   it alone, or in the state of success, when it fails ([`effects`]).
//! * Assumption: a caller that does not look at the result, and then uses it.
//! * Mismatch: the use comes before anything that could tell.
//!
//! Three grades, best evidence first:
//!
//! 1. The caller uses something the function only sets when it succeeds.
//! 2. The caller asks for the state of the object instead of the result, but
//!    one of the failures leaves the state of success behind, though another
//!    puts it back.
//! 3. Nothing of the kind is seen, but nearly all others look at the result.
//!    That is weak: most such calls are ignored on purpose.

use super::domain::{describe, overlap, sample, Item};
use super::matching::Matcher;
use super::uses::Use;
use crate::contract::*;
use crate::families::of_others;
use crate::ir::*;
use crate::program::effects::{self, look, AllEffects, Out, Tracker, Vals};
use crate::program::expr::{const_int, dereferenced, short, stmt_exprs, strip_casts, term_expr};
use crate::program::flow::EdgeKind;
use crate::program::*;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// Longer access paths are not followed.
const MAX_PATH: usize = 5;

/// Something the caller relies on after a call whose result it ignores.
#[derive(Debug, Clone)]
struct Trust {
    /// In the caller, and as the callee names it.
    place: Place,
    theirs: Place,
    /// What the caller had there before the call.
    before: Vals,
    pointer: bool,
    /// The return that leaves it unset.
    fails: Point,
}

/// The caller tests a place for a value that failures leave there, too.
#[derive(Debug, Clone)]
struct Look {
    place: Place,
    theirs: Place,
    /// Left by success and by the failure at `fails`.
    value: i64,
    fails: Point,
    /// Another failure leaves this instead.
    reset: i64,
}

/// A call whose result is ignored.
struct Site<'a> {
    at: Point,
    target: &'a Target,
    trusts: Vec<Trust>,
    looks: Vec<Look>,
    /// Places that tell the caller how the call went.
    signs: Vec<Place>,
}

/// Reads of what parameters and globals lead to, before anything is written
/// or tested there. Per place: where.
type Reads = BTreeMap<Place, Point>;

#[derive(Clone)]
struct State {
    aliases: Aliases,
    /// Written or tested on every path.
    settled: PlaceMap<()>,
    /// Per ignored call: the places that may still be what it left.
    open: BTreeMap<Point, BTreeSet<Place>>,
}

impl Domain for State {
    fn join(&mut self, other: &Self) -> bool {
        let mut changed = self.aliases.join(&other.aliases);
        changed |= self.settled.join_with(&other.settled, |a, b| {
            a?;
            b.copied()
        });
        for (at, places) in &other.open {
            let mine = self.open.entry(*at).or_default();
            let n = mine.len();
            mine.extend(places.iter().cloned());
            changed |= mine.len() != n;
        }
        changed
    }

    fn forget(&mut self, var: &Place) {
        self.aliases.kill(var);
        self.settled.kill(var);
    }
}

impl State {
    /// `p` was written or tested: what was there before is no surprise.
    fn settle(&mut self, p: &Place) {
        for open in self.open.values_mut() {
            open.retain(|q| !q.is_within(p) && !p.is_within(q));
        }
        if p.is_precise() && p.path.len() <= MAX_PATH {
            self.settled.set(p.clone(), ());
        }
    }

    fn is_settled(&self, p: &Place) -> bool {
        let mut q = p.clone();
        loop {
            if self.settled.get(&q).is_some() {
                return true;
            }
            if q.path.pop().is_none() {
                return false;
            }
        }
    }
}

struct Reader<'a> {
    program: &'a Program,
    effects: &'a AllEffects,
    reads: &'a [Rc<Reads>],
    sites: &'a [Site<'a>],
}

impl Reader<'_> {
    /// Every place whose value this step really uses. Copying a value, testing
    /// it or freeing it does not count.
    fn used(&self, at: Point, step: Step, st: &State) -> Vec<Place> {
        let mut out = vec![];
        let mut value = |e: &Expr| out.extend(Place::of(e).map(|p| st.aliases.canonical(&p)));
        let mut follow = |e: &Expr| dereferenced(e, &mut |p| value(p));
        match step {
            Step::Term(t) => {
                if let Some(e) = term_expr(t) {
                    follow(e);
                }
            }
            Step::Stmt(s) => {
                for e in stmt_exprs(s) {
                    follow(e);
                }
                match &s.kind {
                    StmtKind::Assign { src, .. } => operands(src, &mut value),
                    StmtKind::Call { args, callee, .. } => {
                        if let Callee::Indirect { expr } = callee {
                            value(expr);
                        }
                        for a in args {
                            operands(a, &mut value);
                        }
                        out.extend(self.used_by_call(at, st));
                    }
                    _ => {}
                }
            }
        }
        out
    }

    /// What a call does with its arguments and what they lead to.
    fn used_by_call(&self, at: Point, st: &State) -> Vec<Place> {
        let program = self.program;
        let mut out = vec![];
        let (Some(call), Some(site)) = (program.call(at), program.calls().site(at)) else {
            return out;
        };
        for t in site.callees() {
            let FnRef::Def(g) = t.func else {
                let model = program.model(&t.func);
                for (a, i) in call.args.iter().zip(0u32..) {
                    let frees = |m: &models::FnModel| m.frees.iter().any(|f| f.arg == i);
                    if !model.is_some_and(frees) {
                        out.extend(Place::of(a).map(|p| st.aliases.canonical(&p)));
                    }
                }
                continue;
            };
            if t.via == Via::Signature {
                continue;
            }
            for p in self.reads[g.0 as usize].keys() {
                if let ([], Root::Param(n)) = (&p.path[..], &p.root) {
                    let i = program.param_index(g, n);
                    let a = i.and_then(|i| call.args.get(i as usize));
                    out.extend(a.and_then(Place::of).map(|p| st.aliases.canonical(&p)));
                } else if !p.is_global() {
                    out.extend(Tracker::translate(program, g, &call, &st.aliases, p));
                }
            }
        }
        out
    }

    fn summarize(&self, f: FnIdx) -> Reads {
        let mut out = Reads::new();
        let flow = Flow::run(self.program, f, self);
        flow.replay(self.program, f, self, |at, step, st| {
            for p in self.used(at, step, st) {
                let visible = matches!(p.root, Root::Param(_) | Root::Global(_));
                if visible && p.is_precise() && p.path.len() <= MAX_PATH && !st.is_settled(&p) {
                    out.entry(p).or_insert(at);
                }
            }
        });
        out
    }
}

/// The variables an expression computes with. A bare variable is only copied.
fn operands(e: &Expr, f: &mut dyn FnMut(&Expr)) {
    match strip_casts(e) {
        Expr::Bin { l, r, .. } => {
            for x in [l, r] {
                f(x);
                operands(x, f);
            }
        }
        Expr::Un { e, .. } => {
            f(e);
            operands(e, f);
        }
        _ => {}
    }
}

impl Analysis for Reader<'_> {
    type State = State;

    fn entry(&self, _: FnIdx) -> State {
        State {
            aliases: Aliases::default(),
            settled: PlaceMap::default(),
            open: BTreeMap::new(),
        }
    }

    fn stmt(&self, at: Point, stmt: &Stmt, st: &mut State) {
        match &stmt.kind {
            StmtKind::Assign { dst, src } => {
                let Some(d) = Place::of(dst) else { return };
                let to = st.aliases.storage(&d);
                st.settle(&to);
                st.aliases.assign(&d, src);
            }
            StmtKind::Call { dst, args, .. } => {
                let program = self.program;
                let site = program.calls().site(at);
                let call = program.call(at).expect("a call");
                let mut written = vec![];
                for t in site.into_iter().flat_map(|s| s.callees()) {
                    let FnRef::Def(g) = t.func else { continue };
                    for p in &self.effects.get(g).changes {
                        written.extend(Tracker::translate(program, g, &call, &st.aliases, p));
                    }
                }
                if site.is_none_or(|s| s.callees().any(|t| t.func.def().is_none())) {
                    for a in args {
                        if let Expr::Addr { e } = strip_casts(a) {
                            written.extend(Place::of(e).map(|p| st.aliases.storage(&p)));
                        }
                    }
                }
                for p in written {
                    st.settle(&p);
                }
                if let Some(d) = dst.as_ref().and_then(Place::of) {
                    let to = st.aliases.storage(&d);
                    st.settle(&to);
                    st.aliases.kill(&d);
                }
                if let Some(s) = self.sites.iter().find(|s| s.at == at) {
                    let places = s.trusts.iter().map(|t| t.place.clone());
                    let looked = s.looks.iter().map(|l| l.place.clone());
                    st.open.insert(at, places.chain(looked).collect());
                }
            }
            _ => {}
        }
    }

    fn edge(&self, edge: &Edge, st: &mut State) -> bool {
        let sides: Vec<&Expr> = match (&edge.kind, edge.values()) {
            (_, Some((e, _))) => vec![e],
            (EdgeKind::Cond(t), None) => vec![t.lhs, t.rhs],
            _ => vec![],
        };
        for e in sides {
            let mut tested = vec![];
            crate::program::expr::walk(e, &mut |e| tested.extend(Place::of(e)));
            for p in tested {
                let p = st.aliases.canonical(&p);
                for s in self.sites {
                    if s.signs.iter().any(|q| p.is_within(q)) {
                        st.open.remove(&s.at);
                    }
                }
                // Testing `c->fd` says nothing about `c`.
                for open in st.open.values_mut() {
                    open.retain(|q| *q != p);
                }
                if p.is_precise() && p.path.len() <= MAX_PATH {
                    st.settled.set(p, ());
                }
            }
        }
        true
    }
}

/// How a mismatch was found.
enum How<'s> {
    Uses(&'s Trust, Point),
    Asks(&'s Look, Point),
}

impl<'a> Matcher<'a, '_> {
    /// Reports ignored results of project functions.
    pub(super) fn ignored(&mut self) {
        let program = self.values.program;
        let mut calls: BTreeMap<FnIdx, Vec<(Point, &'a Target)>> = BTreeMap::new();
        for (f, _) in program.functions() {
            for site in program.calls().sites_in(f) {
                let Some(u) = self.uses.get(&site.at) else {
                    continue;
                };
                if !u.is_ignored() || u.failing {
                    continue;
                }
                let mut targets = site.callees().filter(|t| {
                    let ty = program.return_type(&t.func);
                    ty.is_some_and(|t| t.kind == TyKind::Int)
                        && !self.values.domain(&t.func).fail.is_empty()
                });
                if let Some(t) = targets.next().filter(|t| t.func.def().is_some()) {
                    calls.entry(f).or_default().push((site.at, t));
                }
            }
        }
        if calls.is_empty() {
            return;
        }
        let effects = program.effects();
        let mut reads: Vec<Rc<Reads>> = vec![Rc::default(); program.len()];
        for f in effects::once_or_twice(program) {
            let r = Reader {
                program,
                effects,
                reads: &reads,
                sites: &[],
            };
            reads[f.0 as usize] = Rc::new(r.summarize(f));
        }
        for (f, calls) in calls {
            let mut sites: Vec<Site> = vec![];
            let tracker = Tracker::new(program, effects, f);
            let flow = Flow::run(program, f, &tracker);
            flow.replay(program, f, &tracker, |at, _, st| {
                if let Some((_, t)) = calls.iter().find(|c| c.0 == at) {
                    sites.push(self.site(at, t, effects, st));
                }
            });
            let reader = Reader {
                program,
                effects,
                reads: &reads,
                sites: &sites,
            };
            let mut found: BTreeMap<Point, How> = BTreeMap::new();
            let busy = |s: &Site| !s.trusts.is_empty() || !s.looks.is_empty();
            if sites.iter().any(busy) {
                let flow = Flow::run(program, f, &reader);
                flow.replay(program, f, &reader, |at, step, st| {
                    let used = reader.used(at, step, st);
                    for s in &sites {
                        let Some(open) = st.open.get(&s.at) else {
                            continue;
                        };
                        let trust = s.trusts.iter().find(|t| {
                            open.contains(&t.place) && used.iter().any(|p| p.is_within(&t.place))
                        });
                        if let Some(t) = trust {
                            found.entry(s.at).or_insert(How::Uses(t, at));
                        }
                        if let Step::Term(_) = step {
                            for l in s.looks.iter().filter(|l| open.contains(&l.place)) {
                                if asks(program, at, &l.place, l.value, st) {
                                    found.entry(s.at).or_insert(How::Asks(l, at));
                                }
                            }
                        }
                    }
                });
            }
            for s in &sites {
                self.judge(s, found.get(&s.at));
            }
        }
    }

    /// What an ignored call may have left undone.
    fn site(
        &self,
        at: Point,
        target: &'a Target,
        effects: &AllEffects,
        st: &effects::State,
    ) -> Site<'a> {
        let program = self.values.program;
        let mut site = Site {
            at,
            target,
            trusts: vec![],
            looks: vec![],
            signs: vec![],
        };
        let Some(g) = target.func.def() else {
            return site;
        };
        let call = program.call(at).expect("a call");
        let u = &self.uses[&at];
        let d = self.values.domain(&target.func);
        let bad = d.failures_in(&target.programs, &u.args);
        let possible = |o: &&Out| {
            let null = |i: &u32| {
                let a = call.args.get(*i as usize);
                a.is_some_and(|a| const_int(a) != Some(0))
            };
            let from = |i: &&Item| i.ret == o.at && i.possible(&u.args);
            !o.nulls.iter().any(null) && d.items.iter().any(|i| from(&i))
        };
        let outs = &effects.get(g).outs;
        let fails: Vec<&Out> = outs
            .iter()
            .filter(possible)
            .filter(|o| o.result.is_subset(&bad))
            .collect();
        let works: Vec<&Out> = outs
            .iter()
            .filter(|o| !o.result.is_all() && !overlap(&o.result, &d.fail.union(&d.odd)))
            .collect();
        if fails.is_empty() || works.is_empty() {
            return site;
        }
        let places: BTreeSet<&Place> = works
            .iter()
            .chain(&fails)
            .flat_map(|o| o.left.iter().map(|(p, _)| p))
            .collect();
        for theirs in places {
            if matches!(theirs.root, Root::Temp(_)) {
                continue;
            }
            let place = Tracker::translate(program, g, &call, &st.aliases, theirs);
            let Some(place) = place.filter(Place::is_precise) else {
                continue;
            };
            let good: Vec<Vals> = works.iter().map(|o| look(&o.left, theirs)).collect();
            let sets = good.iter().all(|v| !v.old);
            let kept = |o: &&&Out| look(&o.left, theirs) == Vals::OLD;
            if let Some(o) = fails.iter().find(kept).filter(|_| sets) {
                site.trusts.push(Trust {
                    before: st.holds(&place),
                    pointer: self.points(g, theirs),
                    place: place.clone(),
                    theirs: theirs.clone(),
                    fails: o.at,
                });
            }
            let all = |v: Vec<Vals>| v.into_iter().reduce(Vals::or).unwrap_or(Vals::OLD);
            let good = all(good);
            if let Some(values) = good.own_ints() {
                let left: Vec<(Point, Vec<i64>)> = fails
                    .iter()
                    .filter_map(|o| Some((o.at, look(&o.left, theirs).own_ints()?)))
                    .collect();
                let mut all = left.iter().flat_map(|(_, v)| v);
                let reset = all.find(|v| !values.contains(v)).copied();
                let same = left
                    .iter()
                    .find_map(|(at, v)| Some((*at, *v.iter().find(|v| values.contains(v))?)));
                if let (Some(reset), Some((fails, value))) = (reset, same) {
                    site.looks.push(Look {
                        place: place.clone(),
                        theirs: theirs.clone(),
                        value,
                        fails,
                        reset,
                    });
                    continue;
                }
            }
            // Different after a failure: whoever looks there knows.
            let bad = all(fails.iter().map(|o| look(&o.left, theirs)).collect());
            let both = bad.maybe || good.maybe || bad.old && good.old || bad.set && good.set;
            if !both && !bad.ints().any(|v| good.ints().any(|w| v == w)) {
                site.signs.push(place);
            }
        }
        site
    }

    /// Whether a place, as `g` names it, holds a pointer.
    fn points(&self, g: FnIdx, p: &Place) -> bool {
        let program = self.values.program;
        let mut ty = match &p.root {
            Root::Global(n) => program.global(n).map(|g| &g.ty),
            Root::Param(n) => {
                let params = &program.func(g).params;
                params.iter().find(|p| p.name == *n).map(|p| &p.ty)
            }
            _ => None,
        };
        for step in &p.path {
            ty = match step {
                Proj::Deref | Proj::Index(_) => ty.and_then(|t| t.elem.as_deref()),
                Proj::Field { record, name } => program
                    .record(record)
                    .and_then(|r| r.fields.iter().find(|f| f.name == *name))
                    .map(|f| &f.ty),
            };
        }
        ty.is_some_and(|t| t.kind == TyKind::Ptr)
    }

    fn judge(&mut self, s: &Site, how: Option<&How>) {
        let program = self.values.program;
        let (at, t) = (s.at, s.target);
        let (mut total, mut checked) = (0u32, 0u32);
        for p in self
            .peers(at, &t.func)
            .filter(|p| !p.failing || Use::checks(p))
        {
            total += 1;
            checked += u32::from(p.checks());
        }
        if checked == 0 && how.is_none() {
            return;
        }
        let holder = program.func(at.func).id.as_str();
        let provider = program.name(&t.func).to_string();
        let (caller, callee) = (short(holder), short(&provider));
        let ratio = f64::from(checked) / f64::from(total.max(1));
        let loc = program.loc(at);
        let mut a = Assumption::new(
            Family::ReturnDomain,
            holder,
            Subject::Return {
                func: provider.clone(),
            },
            Predicate::Values { ranges: vec![] },
            format!("`{caller}` assumes `{callee}` does not fail"),
            loc,
        );
        a.evidence
            .push(Evidence::new(loc, holder, "ignores the result"));
        a.confidence = t.confidence
            * if how.is_some() {
                0.8
            } else {
                0.2 + 0.4 * ratio
            };
        let mut evidence = a.evidence.clone();
        let assumption = self.store.assume(a);
        let guarantee: Vec<String> = self.guarantee(&t.func).into_iter().collect();
        if how.is_none() && (checked < 3 || ratio < 0.8) {
            self.store.settle(&assumption, &guarantee, Status::Unknown);
            return;
        }
        let fail = self.values.domain(&t.func).fail.clone();
        let lost = describe(&fail);
        let mut path = vec![];
        let (title, why) = match how {
            None => {
                path = self.origin(t, sample(&fail), &[]);
                (
                    format!(
                        "`{caller}` ignores the result of `{callee}`, which other callers check"
                    ),
                    format!(
                        "`{callee}` returns {lost} on failure. `{caller}` does not look at the \
                         result, so it goes on as if the call had worked."
                    ),
                )
            }
            Some(How::Uses(x, used)) => {
                let (ours, theirs) = (&x.place, &x.theirs);
                let note = format!("fails here and leaves `{theirs}` as it was");
                path.push(Evidence::new(program.loc(x.fails), &provider, note));
                let note = format!("goes on with `{ours}`");
                evidence.push(Evidence::new(program.loc(*used), holder, note));
                (
                    format!("`{caller}` ignores whether `{callee}` worked, then uses `{ours}`"),
                    format!(
                        "`{callee}` sets `{theirs}` only if it succeeds, and returns {lost} on \
                         failure. `{caller}` does not look at the result and goes on with `{ours}`."
                    ),
                )
            }
            Some(How::Asks(x, asked)) => {
                let (ours, theirs) = (&x.place, &x.theirs);
                let note = format!("fails here and leaves {} in `{theirs}`", x.value);
                path.push(Evidence::new(program.loc(x.fails), &provider, note));
                let note = format!("takes {} in `{ours}` for success", x.value);
                evidence.push(Evidence::new(program.loc(*asked), holder, note));
                (
                    format!(
                        "`{caller}` ignores whether `{callee}` worked and trusts `{ours}` instead"
                    ),
                    format!(
                        "`{callee}` can fail and still leave {} in `{theirs}`, as if it had \
                         worked; other failures leave {}. `{caller}` does not look at the result \
                         and only asks for `{ours}`.",
                        x.value, x.reset
                    ),
                )
            }
        };
        path.extend(evidence);
        let mut finding = Finding::new(
            Family::ReturnDomain,
            &assumption,
            guarantee,
            holder,
            title,
            why,
        );
        finding.cwe = Some(252);
        finding.path = path;
        let peers = of_others(checked, total, "check it");
        match how {
            None => {
                finding.factor("ignored on purpose or by mistake", 0.5);
                finding.factor(peers, ratio);
            }
            Some(how) => {
                match how {
                    How::Uses(x, _) => {
                        let (name, value) = if x.before == Vals::RAW {
                            ("nothing else has set it", 0.95)
                        } else if x.pointer && x.before.only_ints() == Some(vec![0]) {
                            ("it is NULL before the call", 0.95)
                        } else if x.before.raw {
                            ("it is not set on every way to the call", 0.85)
                        } else if x.before.old {
                            ("it may have been set before", 0.6)
                        } else {
                            ("it was set before the call", 0.45)
                        };
                        finding.factor(name, value);
                    }
                    How::Asks(..) => {
                        finding.factor("a failure that looks like success", 0.85);
                    }
                }
                let value = match (total, checked) {
                    (0, _) => 0.9,
                    (_, 0) => 0.75,
                    _ => 0.8 + 0.2 * f64::min(1.0, 2.0 * ratio),
                };
                finding.factor(peers, value);
            }
        }
        if t.confidence < 1.0 {
            finding.factor("certainty of the call targets", t.confidence);
        }
        self.store.report(finding);
    }
}

/// Whether the branch at `at` tells `value` in `place` from other values.
fn asks(program: &Program, at: Point, place: &Place, value: i64, st: &State) -> bool {
    let edges = flow::edges(program, at.func, at.block);
    let mut tests = edges.iter().filter_map(|e| e.values());
    tests.any(|(e, set)| {
        let p = Place::of(e).map(|p| st.aliases.canonical(&p));
        p.as_ref() == Some(place) && set == Ranges::single(value)
    })
}
