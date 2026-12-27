//! Failure values that no test of the caller tells from success.

use super::domain::{describe, negatives, overlap, positives, sample, Domain};
use super::fates::Fates;
use super::uses::{Use, ANYTHING};
use super::values::Values;
use crate::contract::*;
use crate::families::{of_others, one_cause, Store, NEEDS_FAILURE};
use crate::ir::*;
use crate::program::expr::short;
use crate::program::*;
use crate::report::count;
use std::collections::{BTreeSet, HashMap};

/// A failure value that is lost.
struct Slip<'a> {
    target: &'a Target,
    /// Every failure value treated the same way.
    lost: Ranges,
    /// The test that misses it: where, and what it takes for failure.
    test: (Point, Ranges),
    kind: Kind,
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    /// The test looks for other failure values.
    Partial,
    /// The test tells zero from everything else, so a negative is "true".
    Truth,
    /// The test looks for negatives; the function returns 0 or 1.
    Boolean,
}

/// Compares assumptions with guarantees.
pub struct Matcher<'a, 'b> {
    pub values: &'a Values<'a>,
    pub uses: HashMap<Point, Use>,
    pub store: &'b mut Store,
}

impl<'a> Matcher<'a, '_> {
    pub fn program(&self) -> &'a Program {
        self.values.program
    }

    pub fn function(&mut self, f: FnIdx) {
        let sites = self.program().calls().sites_in(f);
        let mut slips: Vec<(Point, Vec<Slip<'a>>)> = vec![];
        for site in sites {
            // Unreachable calls have no uses.
            let Some(u) = self.uses.get(&site.at) else {
                continue;
            };
            let targets: Vec<&Target> = site
                .callees()
                .filter(|t| {
                    let ty = self.program().return_type(&t.func);
                    ty.is_none_or(|t| t.kind == TyKind::Int)
                })
                .collect();
            let found: Vec<Slip> = targets
                .iter()
                .flat_map(|t| self.slips(site.at, u, t))
                .collect();
            if !found.is_empty() {
                slips.push((site.at, found));
            }
            self.record(site.at, &targets);
        }
        if slips.is_empty() {
            return;
        }
        let watched = slips.iter().map(|(at, _)| (at.block, at.stmt)).collect();
        let fates = Fates::of(self.values, f, watched);
        for (at, found) in slips {
            let scored = found
                .into_iter()
                .filter_map(|s| Some((self.score(at, &s, &fates)?, s)))
                .collect::<Vec<_>>();
            let total = |s: &[Factor]| s.iter().map(|f| f.value).product::<f64>();
            let count = scored.len();
            // The first of the best, so that results do not change by chance.
            let best = scored
                .into_iter()
                .reduce(|a, b| if total(&b.0) > total(&a.0) { b } else { a });
            if let Some((factors, slip)) = best {
                self.report(at, &slip, factors, count - 1);
            }
        }
    }

    /// Failure values of `t` that no test on this result singles out.
    fn slips(&self, at: Point, u: &Use, t: &'a Target) -> Vec<Slip<'a>> {
        let d = self.values.domain(&t.func);
        let mut out = vec![];
        let handed_on = u.returned.union(&u.compared);
        let slip = |lost: Ranges, test: &(Point, Ranges), kind| Slip {
            target: t,
            lost,
            test: test.clone(),
            kind,
        };
        let rejects = self.program().model(&t.func).and_then(|m| m.rejects);
        let cannot = rejects.filter(|r| {
            let arg = u.args.get(r.arg as usize);
            arg.is_some_and(|a| !a.is_empty() && *a == Ranges::single(sample(a)))
        });
        let cannot = cannot.map_or_else(Ranges::empty, |r| Ranges::single(r.value));
        for part in u.parts(&d.failures_in(&t.programs, &u.args)) {
            let lost = part.minus(&handed_on).minus(&cannot);
            if lost.is_empty() || !u.cell(sample(&lost)).contains(ANYTHING) {
                continue;
            }
            let v = sample(&lost);
            let looks_for_failure = |t: &&(Point, Ranges)| {
                let (_, set) = t;
                !set.contains(v)
                    && !overlap(set, &d.ok)
                    && (set.is_subset(&negatives()) || overlap(set, &d.fail))
            };
            // `r == -2` says more about what is expected than `r < 0`.
            let by_overlap = |t: &&(Point, Ranges)| (!overlap(&t.1, &d.fail), t.0);
            if let Some(test) = u
                .tests
                .iter()
                .filter(looks_for_failure)
                .min_by_key(by_overlap)
            {
                out.push(slip(lost, test, Kind::Partial));
                continue;
            }
            let zero = |t: &&(Point, Ranges)| t.1 == Ranges::single(0);
            if let Some(test) = u.tests.iter().find(zero) {
                let cell = u.cell(v).intersect(&positives());
                if v < 0 && d.may_succeed_with(&cell) {
                    out.push(slip(lost, test, Kind::Truth));
                }
            }
        }
        // A yes-or-no function whose failure value is unclear: other callers
        // show that both answers matter.
        let bool_like = d.fail.is_empty() && !d.unsure && d.ok == Ranges::new([(0, 1)]);
        if bool_like && u.returned.is_empty() && u.compared.is_empty() {
            let dead = |t: &(Point, Ranges)| t.1.is_subset(&negatives());
            let apart = u.cell(0) != u.cell(1);
            if let (Some(test), false) = (u.tests.iter().find(|t| dead(t)), apart) {
                let (mut total, mut yes_no) = (0, 0);
                for p in self.peers(at, &t.func) {
                    total += 1;
                    yes_no += u32::from(p.cell(0) != p.cell(1));
                }
                if yes_no >= 2 && yes_no * 3 >= total * 2 {
                    out.push(slip(Ranges::single(0), test, Kind::Boolean));
                }
            }
        }
        out
    }

    /// How the other callers of `f` use its result.
    pub fn peers<'s>(&'s self, at: Point, f: &FnRef) -> impl Iterator<Item = &'s Use> {
        let callers = self.values.program.calls().callers(f).iter();
        callers
            .filter(move |c| **c != at)
            .filter_map(|c| self.uses.get(c))
    }

    /// Judges a slip by what the caller goes on to do. `None` if it does no
    /// harm or cannot be told from correct code.
    fn score(&self, at: Point, s: &Slip, fates: &Fates) -> Option<Vec<Factor>> {
        let call = (at.block, at.stmt);
        let d = self.values.domain(&s.target.func);
        let u = &self.uses[&at];
        let own = self.values.domains.get(at.func);
        let v = sample(&s.lost);
        let mut out: Vec<Factor> = vec![];
        let mut factor = |name: String, value| out.push(Factor { name, value });

        let fate = fates.fate(call, v);
        let certain = !fate.unknown && !fate.returns.is_empty();
        if certain && fate.returns.is_subset(&own.fail) {
            return None;
        }
        // The program ends there, so nothing goes on as if it had worked.
        let gives_up = || fates.ends_program(self.program(), at.func, call, v);
        if s.kind != Kind::Boolean && gives_up() {
            return None;
        }
        // What the caller returns for the failure it does recognise.
        let recognised = match s.kind {
            Kind::Truth => 0,
            _ => sample(&s.test.1),
        };
        let reference = fates.fate(call, recognised);
        let as_success = overlap(
            &fate.returns.minus(&own.fail),
            &reference.returns.complement(),
        );

        match s.kind {
            Kind::Partial => {
                let same = certain
                    && !reference.unknown
                    && !fates.constant()
                    && fate.returns.is_subset(&reference.returns)
                    && reference.returns == Ranges::single(sample(&reference.returns));
                if same {
                    return None;
                }
                let cell = u.cell(v);
                if !d.may_succeed_with(&cell) && !as_success {
                    return None;
                }
                if as_success {
                    factor("the caller returns success for it".into(), 1.0);
                } else {
                    factor("what the caller does with it is unclear".into(), 0.9);
                }
                // `if (r == -2) ... else if (r == 0) ... else ...`: the caller
                // knows this is not success, whatever it does next.
                let success = match d.zero_is_normal {
                    true => Ranges::single(0),
                    false => d.ok.clone(),
                };
                if !success.is_empty() && !overlap(&cell, &success) {
                    factor("a test already tells it from success".into(), 0.5);
                }
                if d.odd.contains(v) {
                    if !as_success {
                        return None;
                    }
                    let name = "a positive value beside negative failures may be deliberate";
                    factor(name.into(), 0.6);
                }
                if v == 0 && (d.unsure || !d.ok.is_subset(&Ranges::single(1))) {
                    factor("0 may be an ordinary count".into(), 0.5);
                }
            }
            Kind::Truth => {
                let zero_fails = !reference.unknown
                    && !reference.returns.is_empty()
                    && reference.returns.is_subset(&own.fail);
                // One yes-or-no answer made of another, errors besides.
                let answers = own.fail.is_empty() || own.is_verdict() && d.is_verdict();
                let to_bool = reference.returns == Ranges::single(0) && answers && as_success;
                let (value, name) = if zero_fails && as_success {
                    (1.0, "the caller fails on 0 but succeeds on it")
                } else if d.zero_is_normal && !(to_bool && d.is_verdict() && !own.zero_is_normal) {
                    // `if (f())` is then the test for any trouble. Unless the
                    // caller shows that 0 is a no, also where that comes last.
                    return None;
                } else if to_bool {
                    (0.9, "the caller turns it into true")
                } else if u.counted.contains(v) {
                    (0.85, "the caller uses it as a number")
                } else {
                    let (with, _) = fates.only(call, v, 0);
                    let (without, ends) = fates.only(call, 0, v);
                    if !ends || with <= without {
                        return None;
                    }
                    (0.75, "the caller gives up on 0 but goes on with it")
                };
                factor(name.into(), value);
            }
            Kind::Boolean => {
                factor("which answer means failure is unclear".into(), 0.6);
            }
        }

        let item = d.item(v, &s.target.programs, &u.args);
        if s.kind != Kind::Boolean {
            if item.is_none_or(|i| i.error) {
                factor("returned after a failure".into(), 0.95);
            } else {
                factor("a negative constant beside other results".into(), 0.85);
                // `again` beside `error`: a test for the value that follows
                // failures may leave out the other on purpose.
                let tested = d.item(recognised, &s.target.programs, &u.args);
                if s.kind == Kind::Partial && tested.is_some_and(|i| i.error) {
                    let name = "the caller tests the value returned after failures, \
                                and this one may only be a status";
                    factor(name.into(), 0.7);
                }
            }
        }
        if self.needs_failure(s.target, v, &u.args) {
            factor("only if a system call fails".into(), NEEDS_FAILURE);
        }
        if Domain::is_vague(&s.lost) {
            // If 1 means yes and 0 no, being negative says it all.
            let negative = s.lost.as_slice().iter().all(|(_, hi)| *hi < 0);
            match s.kind == Kind::Truth && negative && d.is_verdict() {
                true => factor("only known to be negative".into(), 0.95),
                false => factor("its exact value is unknown".into(), 0.6),
            }
        }
        let certainty = s.target.confidence * item.map_or(1.0, |i| i.confidence);
        if certainty < 1.0 {
            factor("certainty of the call targets".into(), certainty);
        }
        if u.shared.contains(v) {
            factor("others may see the result and judge it".into(), 0.75);
        }
        let (mut total, mut good) = (0u32, 0u32);
        for p in self.peers(at, &s.target.func).filter(|p| p.checks()) {
            total += 1;
            good += u32::from(p.handles(&d, v));
        }
        let value = match total {
            0 | 1 => 0.95,
            _ => 0.8 + 0.2 * f64::min(1.0, 2.0 * f64::from(good) / f64::from(total)),
        };
        factor(of_others(good, total, "deal with it"), value);
        if s.target.func.def().is_some() {
            // `!= 0` tells a failure from success, even where it is not known
            // what else the function returns.
            let told = |u: &Use| u.handles(&d, v) || v != 0 && !u.cell(v).contains(0);
            let callers = self.values.program.calls().callers(&s.target.func).iter();
            let others = callers.filter(|c| **c != at);
            let others = others.filter_map(|c| Some((c, self.uses.get(c)?)));
            let (tell, miss): (Vec<_>, Vec<_>) = others
                .filter(|(_, u)| u.checks())
                .partition(|(_, u)| told(u));
            let holders = miss.iter().map(|(c, _)| c.func).chain([at.func]);
            let holders: BTreeSet<FnIdx> = holders.collect();
            if let Some((name, value)) = one_cause(holders.len(), tell.len() as u32, total) {
                factor(name, value);
            }
        }
        Some(out)
    }

    fn report(&mut self, at: Point, s: &Slip, factors: Vec<Factor>, others: usize) {
        let program = self.program();
        let holder = program.func(at.func).id.as_str();
        let provider = program.name(&s.target.func).to_string();
        let (caller, callee) = (short(holder), short(&provider));
        let v = sample(&s.lost);
        let (test_at, expected) = (s.test.0, &s.test.1);
        let lost = describe(&s.lost);
        let looks_for = describe(expected);

        let loc = program.loc(test_at);
        let mut a = Assumption::new(
            Family::ReturnDomain,
            holder,
            Subject::Return {
                func: provider.clone(),
            },
            Predicate::Values {
                ranges: expected.as_slice().to_vec(),
            },
            format!("`{caller}` assumes `{callee}` reports failure only as {looks_for}"),
            loc,
        );
        let note = format!("tests the result only for {looks_for}, which {lost} is not");
        a.evidence.push(Evidence::new(loc, holder, note));
        a.confidence = 0.9 * s.target.confidence;

        let mut path = self.origin(s.target, v, &self.uses[&at].args);
        path.push(Evidence::new(
            program.loc(at),
            holder,
            format!("`{caller}` gets the result of `{callee}`"),
        ));
        path.extend(a.evidence.clone());

        let source = match path.first() {
            Some(e) if path.len() > 2 => {
                let file = e.loc.file.rsplit('/').next().unwrap_or_default();
                format!(" (from `{}`, {file}:{})", short(&e.func), e.loc.line)
            }
            _ => String::new(),
        };
        let (title, mut why) = match s.kind {
            Kind::Partial => (
                format!("`{caller}` checks `{callee}` for {looks_for} but it can fail with {lost}"),
                format!(
                    "`{callee}` can return {lost} on failure{source}. `{caller}` only treats \
                     {looks_for} as failure, so {lost} is handled like success."
                ),
            ),
            Kind::Truth => (
                format!("`{caller}` takes the failure value {lost} of `{callee}` for true"),
                format!(
                    "`{callee}` can return {lost} on failure{source}. `{caller}` only tells 0 \
                     from other values, so {lost} is handled like a positive result."
                ),
            ),
            Kind::Boolean => (
                format!("`{caller}` checks `{callee}` for {looks_for}, but it returns only 0 or 1"),
                format!(
                    "`{callee}` answers with 0 or 1, and other callers tell the two apart. The \
                     test in `{caller}` is never true, so both are handled alike."
                ),
            ),
        };
        if others > 0 {
            let results = count(others, "more result");
            why += &format!(" The same test misses {results} of functions called here.");
        }
        let guarantee = self.guarantee(&s.target.func);
        let assumption = self.store.assume(a);
        let mut finding = Finding::new(
            Family::ReturnDomain,
            &assumption,
            guarantee.into_iter().collect(),
            holder,
            title,
            why,
        );
        finding.cwe = Some(253);
        finding.path = path;
        for f in factors {
            finding.factor(f.name, f.value);
        }
        self.store.report(finding);
    }

    /// Records assumptions that hold.
    fn record(&mut self, at: Point, targets: &[&'a Target]) {
        let program = self.program();
        let u = self.uses[&at].clone();
        let known: Vec<_> = targets
            .iter()
            .map(|t| (*t, self.values.domain(&t.func)))
            .filter(|(_, d)| !d.fail.is_empty())
            .collect();
        let Some((t, first)) = known.first() else {
            return;
        };
        let holder = program.func(at.func).id.as_str();
        let provider = program.name(&t.func).to_string();
        let (caller, callee) = (short(holder), short(&provider));
        let subject = Subject::Return {
            func: provider.clone(),
        };
        if u.tests.is_empty() {
            return;
        }
        let covered = known.iter().all(|(_, d)| {
            let parts = u.parts(&d.fail);
            parts.iter().all(|p| !u.misses(d, sample(p)))
        });
        if !covered {
            return;
        }
        let test = u
            .tests
            .iter()
            .find(|(_, set)| overlap(set, &first.fail) && !overlap(set, &first.ok));
        let (test_at, set) = test.unwrap_or(&u.tests[0]);
        let loc = program.loc(*test_at);
        let mut a = Assumption::new(
            Family::ReturnDomain,
            holder,
            subject,
            Predicate::Values {
                ranges: set.as_slice().to_vec(),
            },
            format!(
                "`{caller}` relies on {} to recognise failures of `{callee}`",
                describe(set)
            ),
            loc,
        );
        a.evidence
            .push(Evidence::new(loc, holder, "tests the result"));
        a.confidence = 0.9;
        let ids: Vec<String> = known
            .iter()
            .filter_map(|(t, _)| self.guarantee(&t.func))
            .collect();
        let id = self.store.assume(a);
        self.store.settle(&id, &ids, Status::Satisfied);
    }

    /// What `f` returns on failure; `None` if that is not known.
    pub fn guarantee(&mut self, f: &FnRef) -> Option<String> {
        let d = self.values.domain(f);
        let set = if d.fail.is_empty() { &d.ok } else { &d.fail };
        if set.is_empty() {
            return None;
        }
        let name = self.program().name(f).to_string();
        let what = if d.fail.is_empty() {
            format!("`{}` returns {}", short(&name), describe(set))
        } else {
            format!("`{}` returns {} on failure", short(&name), describe(set))
        };
        let subject = Subject::Return { func: name.clone() };
        let ranges = set.as_slice().to_vec();
        let predicate = Predicate::Values { ranges };
        let mut g = Guarantee::new(Family::ReturnDomain, &name, subject, predicate, what);
        if f.def().is_some() {
            let items = d.items.iter().filter(|i| overlap(&i.vals, set));
            for i in items.take(8) {
                let vals = describe(&i.vals.intersect(set));
                let note = match &i.via {
                    Some(v) => format!("returns {vals} from `{}`", short(self.program().name(v))),
                    None => format!("returns {vals}"),
                };
                g.evidence
                    .push(Evidence::new(self.program().loc(i.at), &name, note));
            }
            g.confidence = 0.9;
        }
        Some(self.store.guarantee(g))
    }

    /// Whether `v` only comes from library calls that fail for want of
    /// something the system gives, however it was handed on.
    fn needs_failure(&self, t: &Target, v: i64, args: &[Ranges]) -> bool {
        let program = self.program();
        let scarce = |f: &FnRef| match f {
            FnRef::Lib(n) => program.models.get(n).is_some_and(|m| m.scarce),
            FnRef::Def(_) => false,
        };
        let Some(g) = t.func.def() else {
            return scarce(&t.func);
        };
        let items = self.values.domains.get(g).items.iter();
        let mut ways = items.filter(|i| i.vals.contains(v) && i.possible(args));
        ways.clone().next().is_some() && ways.all(|i| i.via.as_ref().is_some_and(scarce))
    }

    /// The statements that hand `v` up to the caller of `t`, origin first.
    pub fn origin(&self, t: &Target, v: i64, args: &[Ranges]) -> Vec<Evidence> {
        let program = self.program();
        let mut out = vec![];
        let mut seen = vec![];
        let mut cur = t.func.def();
        let mut programs = t.programs.clone();
        let mut args = args;
        while let Some(g) = cur.filter(|g| !seen.contains(g)) {
            seen.push(g);
            let Some(item) = self.values.domains.get(g).item(v, &programs, args) else {
                break;
            };
            programs = programs.intersect(&item.programs);
            args = &[];
            let id = &program.func(g).id;
            let value = match Domain::is_vague(&item.vals) {
                true => describe(&item.vals),
                false => v.to_string(),
            };
            if item.ret != item.at {
                let note = format!("returns the {value} chosen above");
                out.push(Evidence::new(program.loc(item.ret), id, note));
            }
            let note = match &item.via {
                Some(via) => format!(
                    "returns the {value} it got from `{}`",
                    short(program.name(via))
                ),
                None if item.ret != item.at => format!("sets the result to {value}"),
                None => format!("returns {value}"),
            };
            out.push(Evidence::new(program.loc(item.at), id, note));
            cur = item.via.as_ref().and_then(FnRef::def);
        }
        out.reverse();
        out
    }
}
