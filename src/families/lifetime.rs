//! Lifetime: an object is used, or freed again, after a function freed it.
//!
//! * Guarantees: which memory of its caller each function frees, inferred
//!   bottom-up: parameters, what they point to, and globals; always or only
//!   for some results; and whether the pointer is left behind.
//! * Assumptions: code that follows or frees a pointer relies on the object
//!   still being alive.
//! * Mismatch: a freed pointer reaches such code, or stays in a global or in
//!   a field of an object that lives on. The second is weaker: nobody is
//!   shown to use it.
//!
//! [`memory`] is the state on one path, [`track`] follows a function and
//! summarises it.

mod memory;
mod spot;
mod track;
mod vals;

use super::{FamilyAnalysis, Store};
use crate::contract::*;
use crate::ir::*;
use crate::program::expr::{short, show};
use crate::program::*;
use memory::*;
use spot::{Kind, Spot};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use track::*;

pub struct Lifetime;

/// Times a recursive function is summarised. After that, large ones only
/// trade one approximation for another.
const MAX_ROUNDS: u32 = 3;

impl FamilyAnalysis for Lifetime {
    fn family(&self) -> Family {
        Family::Lifetime
    }

    fn run(&self, program: &Program, store: &mut Store) {
        let mut rounds = vec![0; program.len()];
        // What is not recursive is final after one round, so its flow can be
        // looked at again below.
        let mut flows: HashMap<FnIdx, Flow<State>> = HashMap::new();
        let summaries = summarize(program, |f, done: &Summaries<Summary>| {
            let round = &mut rounds[f.0 as usize];
            *round += 1;
            if *round > MAX_ROUNDS {
                return done.get(f).clone();
            }
            let (summary, flow) = Tracker::new(program, done).summarize(f);
            match *round == 1 && summary.sees_frees {
                true => flows.insert(f, flow),
                false => flows.remove(&f),
            };
            summary
        });
        let tracker = Tracker::new(program, &summaries);
        let mut m = Matcher {
            t: &tracker,
            store,
            followed: BTreeSet::new(),
            assumptions: HashMap::new(),
            uses: BTreeMap::new(),
            left: BTreeMap::new(),
            kept: BTreeSet::new(),
        };
        m.record_guarantees();
        for (f, _) in program.functions() {
            if !summaries.get(f).sees_frees {
                continue;
            }
            let flow = flows.remove(&f);
            let flow = flow.unwrap_or_else(|| Flow::run(program, f, &tracker));
            flow.replay(program, f, &tracker, |at, step, st| m.visit(at, step, st));
        }
        m.report();
    }
}

/// What one expression may hold on each path, with the number of the path.
type ByPath = Vec<(usize, Vec<Val>)>;

/// A use of freed memory.
struct UseCase<'a> {
    at: Point,
    what: What<'a>,
    dead: Dead,
    factors: Vec<(&'static str, f64)>,
}

impl UseCase<'_> {
    fn confidence(&self) -> f64 {
        self.factors.iter().map(|f| f.1).product()
    }
}

/// Storage left pointing to freed memory.
struct Leftover {
    /// The function that returns with it, and its name there.
    at: FnIdx,
    place: Spot,
    dead: Dead,
}

/// Compares assumptions with guarantees.
struct Matcher<'a, 'b> {
    t: &'a Tracker<'a>,
    store: &'b mut Store,
    /// Fields and globals whose content some function follows.
    followed: BTreeSet<String>,
    /// By the place in the code that makes them.
    assumptions: HashMap<(Point, String), String>,
    /// The first strong use of what each call freed.
    uses: BTreeMap<Point, UseCase<'a>>,
    /// By the point that freed it.
    left: BTreeMap<(Point, String), Leftover>,
    /// Satisfied assumptions recorded: (use, call that spared the object).
    kept: BTreeSet<(Point, Point)>,
}

/// How others would name the pointer: a global, or a field of a type.
fn shared_name(p: Spot) -> Option<String> {
    let p = p.place();
    match (p.path.last(), &p.root) {
        (Some(Proj::Field { record, name }), _) => Some(format!("{record}.{name}")),
        (None, Root::Global(g)) => Some(g.to_string()),
        _ => None,
    }
}

impl<'a> Matcher<'a, '_> {
    fn program(&self) -> &'a Program {
        self.t.program
    }

    fn id(&self, f: FnIdx) -> &'a str {
        &self.program().func(f).id
    }

    fn step(&self, at: Point, note: impl Into<String>) -> Evidence {
        Evidence::new(self.program().loc(at), self.id(at.func), note)
    }

    fn subject(&self, f: FnIdx, p: Spot) -> Subject {
        let p = p.place();
        match &p.root {
            Root::Param(n) if p.path.is_empty() => Subject::Param {
                func: self.id(f).into(),
                index: self.program().param_index(f, n).unwrap_or(0),
                name: n.to_string(),
            },
            Root::Global(_) => Subject::Shared {
                path: p.to_string(),
            },
            _ => Subject::Object {
                func: self.id(f).into(),
                path: p.to_string(),
            },
        }
    }

    /// The results with which `g` has freed `q`, and those with which it has
    /// not. The second is empty if it always does.
    fn results(&self, g: FnIdx, q: Spot) -> (Ranges, Ranges) {
        let (mut freed, mut kept) = (Ranges::empty(), Ranges::empty());
        for o in &self.t.summaries.get(g).outcomes {
            let ret = o.ret.iter().fold(Ranges::empty(), |a, (_, r)| a.union(r));
            // A function without a result tells nothing.
            let ret = if ret.is_empty() { Ranges::all() } else { ret };
            match o.frees.get(&q) {
                Some(f) => {
                    freed = freed.union(&ret);
                    if f.partial {
                        kept = kept.union(&ret);
                    }
                }
                None => kept = kept.union(&ret),
            }
        }
        (freed, kept)
    }

    /// "when it returns -1", or that this does not decide it.
    fn condition(&self, g: FnIdx, these: &Ranges, others: &Ranges) -> String {
        if others.is_empty() {
            return "always".into();
        }
        if !these.intersect(others).is_empty() {
            return "on some paths, and its result does not tell".into();
        }
        let ptr = self.program().func(g).ret.kind == TyKind::Ptr;
        match these.as_slice() {
            [(0, 0)] if ptr => "when it returns NULL".into(),
            [(a, b)] if a == b => format!("when it returns {a}"),
            r if !these.contains(0) && r.len() <= 2 && ptr => "when it returns a pointer".into(),
            [(i64::MIN, b)] => format!("when it returns {b} or less"),
            [(a, i64::MAX)] => format!("when it returns {a} or more"),
            _ if !these.contains(0) => "when it returns non-zero".into(),
            _ => "for some results".into(),
        }
    }

    /// Records what every function frees.
    fn record_guarantees(&mut self) {
        for (f, _) in self.t.program.functions() {
            let summary = self.t.summaries.get(f);
            self.followed
                .extend(summary.uses.keys().copied().filter_map(shared_name));
            let freed: BTreeSet<Spot> = summary
                .outcomes
                .iter()
                .flat_map(|o| o.frees.keys().copied())
                .collect();
            for q in freed {
                self.guarantee(f, q, true);
            }
        }
    }

    /// What `g` does to `q`: free it, or (sometimes) leave it alive.
    fn guarantee(&mut self, g: FnIdx, q: Spot, frees: bool) -> String {
        let (freed, kept) = self.results(g, q);
        let name = short(self.id(g));
        let evidence = self.free_chain(&Dead {
            at: Point {
                func: g,
                block: 0,
                stmt: 0,
            },
            via: Some((g, q)),
            counted: false,
        });
        let (predicate, statement) = if frees {
            let by = evidence.first().map_or(name, |e| short(&e.func)).into();
            let when = self.condition(g, &freed, &kept);
            (
                Predicate::Freed { by },
                format!("`{name}` frees `{q}` {when}"),
            )
        } else {
            let when = self.condition(g, &kept, &freed);
            (
                Predicate::Live,
                format!("`{name}` leaves `{q}` alive {when}"),
            )
        };
        let subject = self.subject(g, q);
        let mut out = Guarantee::new(Family::Lifetime, self.id(g), subject, predicate, statement);
        out.evidence = evidence;
        out.confidence = 0.95;
        self.store.guarantee(out)
    }

    /// The guarantee behind a freed pointer.
    fn provider(&mut self, dead: &Dead) -> (String, String) {
        if let Some((g, q)) = &dead.via {
            let name = short(self.id(*g)).to_string();
            return (self.guarantee(*g, *q, true), name);
        }
        let name = self.freeing_library(dead.at);
        let statement = format!("`{name}` ends the life of its argument");
        let subject = Subject::Param {
            func: name.clone(),
            index: 0,
            name: "argument".into(),
        };
        let predicate = Predicate::Freed { by: name.clone() };
        let g = Guarantee::new(Family::Lifetime, &name, subject, predicate, statement);
        (self.store.guarantee(g), name)
    }

    fn freeing_library(&self, at: Point) -> String {
        let site = self.program().calls().site(at);
        let mut targets = site.into_iter().flat_map(|s| s.callees());
        let frees = |t: &&Target| {
            let m = self.program().model(&t.func);
            m.is_some_and(|m| !m.frees.is_empty())
        };
        let found = targets.find(frees);
        found.map_or("free".into(), |t| self.program().name(&t.func).to_string())
    }

    /// The calls that lead to the free, the free itself first.
    fn free_steps(&self, dead: &Dead) -> Vec<Dead> {
        let mut out = vec![*dead];
        while let Some((g, q)) = &out[out.len() - 1].via {
            let Some(inner) = self.t.summaries.get(*g).dead(*q) else {
                break;
            };
            if out.contains(inner) {
                break;
            }
            out.push(*inner);
        }
        out.reverse();
        out
    }

    fn free_chain(&self, dead: &Dead) -> Vec<Evidence> {
        let steps = self.free_steps(dead).into_iter();
        // A summary asked about from outside starts at a made-up call.
        let real = |d: &Dead| {
            self.program().call(d.at).is_some() && {
                let own = |g: &(FnIdx, _)| g.0 == d.at.func;
                !d.via.as_ref().is_some_and(own) || self.calls(d.at, d.at.func)
            }
        };
        let steps = steps.filter(real);
        let steps = steps.map(|d| {
            let call = self.program().call(d.at).expect("only calls free");
            let note = match &d.via {
                None => {
                    let args: Vec<String> = call.args.iter().map(show).collect();
                    format!(
                        "`{}({})` frees it",
                        self.freeing_library(d.at),
                        args.join(", ")
                    )
                }
                Some((g, q)) => {
                    let (name, result) = (short(self.id(*g)), returned());
                    if *q == result {
                        format!("`{name}` returns a pointer to freed memory")
                    } else {
                        format!("calls `{name}`, which frees `{q}`")
                    }
                }
            };
            self.step(d.at, note)
        });
        steps.collect()
    }

    fn calls(&self, at: Point, g: FnIdx) -> bool {
        let site = self.program().calls().site(at);
        site.is_some_and(|s| s.callees().any(|t| t.func.def() == Some(g)))
    }

    fn visit(&mut self, at: Point, step: Step, st: &State) {
        let t = self.t;
        let step: Step<'a> = match step {
            Step::Stmt(_) => Step::Stmt(t.program.stmt(at).expect("a statement")),
            Step::Term(_) => Step::Term(&t.program.block(at).term),
        };
        // The same need on every path, in order.
        let mut needs: Vec<(What<'a>, ByPath)> = vec![];
        for (i, p) in st.paths.iter().enumerate() {
            for n in t.needs(at, step, p) {
                match needs.iter_mut().find(|(w, _)| same(w, &n.what)) {
                    Some((_, all)) => all.push((i, n.vals)),
                    None => needs.push((n.what, vec![(i, n.vals)])),
                }
            }
        }
        for (what, by_path) in needs {
            let mut deads: BTreeMap<Dead, bool> = BTreeMap::new();
            let mut alive = false;
            for (i, vals) in &by_path {
                let p = &st.paths[*i];
                let live = |v: &&Val| v.dead.is_none() && !p.is_null(v);
                // The same pointer, not freed on some of the paths merged here,
                // is not another source.
                let freed = |v: &Val| vals.iter().any(|d| d.dead.is_some() && d.sym == v.sym);
                let spared = vals.iter().filter(live).any(freed);
                let live = vals.iter().filter(live).any(|v| !freed(v));
                let mut any = false;
                for d in vals.iter().filter_map(|v| v.dead.as_ref()) {
                    any = true;
                    *deads.entry(*d).or_insert(true) &= live;
                }
                alive |= live && !any || spared;
            }
            if deads.is_empty() {
                self.still_alive(at, &what, &by_path, st);
            }
            for (dead, mixed) in deads {
                self.used(at, what.clone(), dead, mixed, alive);
            }
        }
        if let Step::Term(Term {
            kind: TermKind::Return { .. },
            ..
        }) = step
        {
            for p in &st.paths {
                self.returns(at, p);
            }
        }
    }

    /// A use of what a call could have freed, but did not on this path.
    fn still_alive(&mut self, at: Point, what: &What, vals: &ByPath, st: &State) {
        let What::Follows(e) = what else { return };
        let found = vals.iter().find_map(|(i, vals)| {
            let blocks = vals.iter().filter_map(|v| v.block());
            let mut spared = blocks.filter_map(|b| st.paths[*i].spared.get(&b));
            spared.next().cloned()
        });
        let Some((call, g, q)) = found else { return };
        if !self.kept.insert((at, call)) {
            return;
        }
        let note = format!("uses `{}` after `{}`", show(e), short(self.id(g)));
        let id = self.assume(at, &show(e), note);
        let guarantee = self.guarantee(g, q, false);
        self.store.settle(&id, &[guarantee], Status::Satisfied);
    }

    /// `at` relies on `name` being alive.
    fn assume(&mut self, at: Point, name: &str, note: String) -> String {
        let key = (at, name.to_string());
        if let Some(id) = self.assumptions.get(&key) {
            return id.clone();
        }
        let holder = self.id(at.func);
        let mut a = Assumption::new(
            Family::Lifetime,
            holder,
            Subject::Object {
                func: holder.into(),
                path: name.into(),
            },
            Predicate::Live,
            format!("`{}` assumes `{name}` was not freed", short(holder)),
            self.program().loc(at),
        );
        a.evidence.push(self.step(at, note));
        a.confidence = 0.95;
        let id = self.store.assume(a);
        self.assumptions.insert(key, id.clone());
        id
    }

    fn used(&mut self, at: Point, what: What<'a>, dead: Dead, mixed: bool, alive: bool) {
        let mut factors = vec![("used after it was freed", 0.95)];
        for d in self.free_steps(&dead) {
            let site = self.program().calls().site(d.at);
            let to = |t: &&Target| d.via.as_ref().is_none_or(|v| t.func.def() == Some(v.0));
            let target = site.and_then(|s| s.callees().find(to));
            if let Some(t) = target.filter(|t| t.confidence < 1.0) {
                factors.push(("certainty that this call frees it", t.confidence));
            }
        }
        if mixed {
            factors.push(("the pointer has other possible sources", 0.7));
        } else if alive {
            factors.push(("freed only on some paths leading here", 0.85));
        }
        if let What::Inside {
            target,
            def,
            place,
            frees,
            certain,
        } = &what
        {
            let mut c = target.confidence;
            if !frees {
                c *= self.t.summaries.get(*def).uses[place].confidence;
            }
            if c < 1.0 {
                factors.push(("certainty that this call uses it", c));
            }
            if !certain {
                factors.push(("used only on some paths", 0.85));
            }
        }
        let new = UseCase {
            at,
            what,
            dead,
            factors,
        };
        let line = |at| self.program().loc(at).line;
        let rank = |u: &UseCase| {
            let inner = match &u.what {
                What::Inside { place, frees, .. } => (*frees, place.len()),
                What::Freed(..) => (true, 0),
                _ => (false, 0),
            };
            (u.confidence() < 0.7, line(u.at), inner)
        };
        let better = self
            .uses
            .get(&new.dead.at)
            .is_none_or(|old| rank(&new) < rank(old));
        if better {
            self.uses.insert(new.dead.at, new);
        }
    }

    /// Looks at what stays reachable when a function returns.
    fn returns(&mut self, at: Point, p: &Path) {
        let f = at.func;
        let program = self.program();
        let func = program.func(f);
        for (place, vals) in &p.env {
            let Some(dead) = vals.iter().find_map(|v| v.dead.as_ref()) else {
                continue;
            };
            if dead.counted || p.in_freed_block(*place) {
                continue;
            }
            let is_param = place.kind() == Kind::Param;
            if outlives(*place) {
                // Callers may still repair it; each is looked at itself. The
                // end of `main` is the end of everything.
                let callers = program.calls().callers(&FnRef::Def(f));
                if func.name == "main" || callers.iter().any(|c| c.func != f) {
                    continue;
                }
                // Freeing the fields of an argument is normal before freeing
                // the argument. Doing it only on failure is not.
                if is_param && !self.only_for_some_results(f, *place) {
                    continue;
                }
            } else if !(place.derefs() > 0) || !self.found_elsewhere(f, *place) {
                continue;
            }
            let mut left = Leftover {
                at: f,
                place: *place,
                dead: *dead,
            };
            // Blame the innermost function that has the storage. Functions that call
            // each other can each name the other as the one that frees.
            let mut seen = BTreeSet::from([(f, *place)]);
            while let Some((g, q)) = left.dead.via.filter(|n| seen.insert(*n)) {
                let summary = self.t.summaries.get(g);
                let mut all = summary.outcomes.iter().filter_map(|o| o.stores.get(&q));
                let Some(d) = all.find_map(|v| v.iter().find_map(|v| v.dead)) else {
                    break;
                };
                left = Leftover {
                    at: g,
                    place: q,
                    dead: d,
                };
            }
            let key = (left.dead.at, left.place.to_string());
            self.left.entry(key).or_insert(left);
        }
    }

    /// Whether `f` leaves `place` dangling for some results, and valid for
    /// others.
    fn only_for_some_results(&self, f: FnIdx, place: Spot) -> bool {
        let (mut bad, mut good) = (Ranges::empty(), Ranges::empty());
        for o in &self.t.summaries.get(f).outcomes {
            let ret = o.ret.iter().fold(Ranges::empty(), |a, (_, r)| a.union(r));
            let vals = o.stores.get(&place);
            match vals.is_some_and(|v| v.iter().any(|v| v.dead.is_some())) {
                true => bad = bad.union(&ret),
                false => good = good.union(&ret),
            }
        }
        !bad.is_empty() && !good.is_empty() && bad.intersect(&good).is_empty()
    }

    /// Whether the object holding `place` was looked up rather than made
    /// here, so that others know it too.
    fn found_elsewhere(&self, f: FnIdx, place: Spot) -> bool {
        let Some((block, stmt)) = place.made_by() else {
            return false;
        };
        let at = Point {
            func: f,
            block,
            stmt,
        };
        if self.t.is_new(f, place) {
            return false;
        }
        match self.program().calls().site(at) {
            None => true,
            Some(s) => s.callees().next().is_some() && s.callees().all(|t| t.func.def().is_some()),
        }
    }

    fn report(mut self) {
        let mut explained: BTreeSet<Point> = BTreeSet::new();
        for (_, u) in std::mem::take(&mut self.uses) {
            explained.extend(self.free_steps(&u.dead).iter().map(|d| d.at));
            self.report_use(u);
        }
        for (_, l) in std::mem::take(&mut self.left) {
            if !explained.contains(&l.dead.at) {
                self.report_leftover(l);
            }
        }
    }

    fn report_use(&mut self, u: UseCase) {
        let holder = short(self.id(u.at.func)).to_string();
        let (guarantee, provider) = self.provider(&u.dead);
        let mut path = self.free_chain(&u.dead);
        // Down to the code that relies on the object.
        let (mut at, mut name, mut again) = (u.at, String::new(), false);
        let mut note = String::new();
        match &u.what {
            What::Follows(e) => {
                name = show(e);
                note = format!("uses `{name}`");
            }
            What::Given(e, lib) => {
                name = show(e);
                let lib = self.program().name(lib);
                note = format!("passes `{name}` to `{lib}`, which reads it");
            }
            What::Freed(e, lib) => {
                name = show(e);
                again = true;
                note = format!("passes `{name}` to `{}` again", self.program().name(lib));
            }
            What::Inside {
                def, place, frees, ..
            } => {
                again = *frees;
                let mut next = Some((*def, *place));
                let mut seen = BTreeSet::new();
                while let Some((g, q)) = next.take().filter(|n| seen.insert(*n)) {
                    let verb = if again { "frees" } else { "uses" };
                    let callee = short(self.id(g));
                    path.push(self.step(at, format!("calls `{callee}`, which {verb} `{q}`")));
                    let summary = self.t.summaries.get(g);
                    if again {
                        let Some(d) = summary.dead(q) else { break };
                        at = d.at;
                        next = d.via;
                    } else {
                        let Some(inner) = summary.uses.get(&q) else {
                            break;
                        };
                        at = inner.at;
                        next = inner.via;
                    }
                    name = q.to_string();
                    note = format!("{verb} `{name}`");
                }
            }
        }
        let assumption = self.assume(at, &name, note.clone());
        path.push(self.step(at, note));
        let how = if again { "frees" } else { "uses" };
        let suffix = if again { " again" } else { "" };
        let user = short(self.id(at.func));
        let title = if user == holder {
            format!("`{holder}` {how} `{name}`{suffix} after `{provider}` freed it")
        } else {
            format!(
                "`{holder}` calls `{user}`, which {how} `{name}`{suffix} after `{provider}` freed it"
            )
        };
        let harm = if again {
            "Freeing memory twice corrupts the allocator, which an attacker may turn into \
             control of the program."
        } else {
            "The memory may already hold something else, so this reads or changes unrelated data."
        };
        let promise = match &u.dead.via {
            Some((g, q)) if *q != returned() => {
                let (freed, kept) = self.results(*g, *q);
                let when = self.condition(*g, &freed, &kept);
                format!("`{provider}` frees `{q}` {when}")
            }
            _ => format!("`{provider}` ends the life of the object"),
        };
        let why = format!("{promise}, but `{user}` relies on it being alive. {harm}");
        let mut finding = Finding::new(
            Family::Lifetime,
            &assumption,
            vec![guarantee],
            self.id(u.at.func),
            title,
            why,
        );
        finding.cwe = Some(if again { 415 } else { 416 });
        for (name, value) in u.factors {
            finding.factor(name, value);
        }
        if path.len() > 4 {
            finding.factor("length of the path", 0.97f64.powi(path.len() as i32 - 4));
        }
        finding.path = path;
        self.store.report(finding);
    }

    fn report_leftover(&mut self, l: Leftover) {
        let holder = self.id(l.at);
        let (name, place) = (short(holder), l.place.to_string());
        let (guarantee, provider) = self.provider(&l.dead);
        let global = l.place.is_global();
        let mut a = Assumption::new(
            Family::Lifetime,
            holder,
            match shared_name(l.place) {
                Some(path) => Subject::Shared { path },
                None => self.subject(l.at, l.place),
            },
            Predicate::Live,
            format!("code that reads `{place}` assumes it points to a live object"),
            self.program().loc(l.dead.at),
        );
        let note = format!("`{place}` still holds the pointer when `{name}` returns");
        a.evidence.push(self.step(l.dead.at, note.clone()));
        a.confidence = 0.8;
        let assumption = self.store.assume(a);
        let mut finding = Finding::new(
            Family::Lifetime,
            &assumption,
            vec![guarantee],
            holder,
            format!("`{name}` leaves `{place}` pointing to memory freed by `{provider}`"),
            format!(
                "`{provider}` ends the life of the object, but `{place}` outlives the call and \
                 is neither cleared nor replaced. Later code cannot tell that the pointer is \
                 stale, and would use or free the memory again."
            ),
        );
        finding.cwe = Some(825);
        finding.path = self.free_chain(&l.dead);
        finding.path.push(self.step(l.dead.at, note));
        finding.factor("no later use is shown", 0.6);
        if !shared_name(l.place).is_some_and(|n| self.followed.contains(&n)) {
            finding.factor("no other code is seen following this pointer", 0.7);
        } else {
            finding.factor("other code follows this pointer", 1.0);
        }
        if !global {
            finding.factor("callers may know the object is unusable", 0.8);
        }
        self.store.report(finding);
    }
}

fn same(a: &What, b: &What) -> bool {
    match (a, b) {
        (What::Follows(a), What::Follows(b)) => std::ptr::eq(*a, *b),
        (What::Given(a, f), What::Given(b, g)) | (What::Freed(a, f), What::Freed(b, g)) => {
            std::ptr::eq(*a, *b) && f == g
        }
        (
            What::Inside {
                def: a,
                place: p,
                frees: x,
                ..
            },
            What::Inside {
                def: b,
                place: q,
                frees: y,
                ..
            },
        ) => a == b && p == q && x == y,
        _ => false,
    }
}
