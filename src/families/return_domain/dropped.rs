//! Rights that stay because giving them up failed and nobody looked.
//!
//! `setuid(uid)` can fail for reasons outside the program, and the process
//! then keeps the rights it wanted to be rid of. Code that ignores the result
//! assumes that it cannot fail. That does harm only if the process goes on to
//! do something those rights matter for. No harm is done if
//!
//! * the call takes rights back (`seteuid(0)`, or an id that came from
//!   `geteuid`): a failure then leaves fewer,
//! * it takes the real group, which a process may always do,
//! * the rights are asked for afterwards, given up again, or taken back
//!   before anything is done with them, or
//! * the process ends.
//!
//! Which functions these are is model data (`drops`, `reports_rights`).

use super::uses::Use;
use super::{points, shared_name, written, Assignments};
use crate::contract::*;
use crate::families::{Store, NEEDS_FAILURE};
use crate::ir::*;
use crate::program::expr::{const_int, short, strip_casts};
use crate::program::models::{Drops, FnModel, RightsKind, SinkRole};
use crate::program::{flow, summarize};
use crate::program::{FnIdx, FnRef, Place, Point, Program, Root, Summaries, Target, Via};
use std::collections::{BTreeSet, HashMap};

/// How far variables and callers are followed.
const MAX_DEPTH: u32 = 4;

/// What a process does that its rights matter for.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Deed {
    Serves,
    OpensFiles,
    RunsProgram,
}

impl Deed {
    fn of(m: &FnModel) -> Option<Deed> {
        let sink = |role| m.sinks.iter().any(|s| s.role == role);
        if sink(SinkRole::Command) {
            Some(Deed::RunsProgram)
        } else if sink(SinkRole::Path) {
            Some(Deed::OpensFiles)
        } else if m.sources.iter().any(|s| s.kind.contains("network")) {
            Some(Deed::Serves)
        } else {
            None
        }
    }

    fn text(self) -> &'static str {
        match self {
            Deed::Serves => "read what others send",
            Deed::OpensFiles => "work with files",
            Deed::RunsProgram => "run another program",
        }
    }
}

/// The id a call asks for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Id {
    /// The superuser's, or the one the process has or had.
    Back,
    Real,
    /// -1: no change.
    Same,
    Other,
}

/// What happens after the call, on the way that does most.
#[derive(Default)]
struct After {
    deed: Option<(Deed, Point)>,
    /// Control gets back to the callers.
    returns: bool,
}

pub(super) struct Dropped<'a> {
    program: &'a Program,
    uses: &'a HashMap<Point, Use>,
    /// Per function: everything it does.
    deeds: Summaries<BTreeSet<Deed>>,
    shared: &'a Assignments,
}

/// Every call that gives up rights, with its model.
fn drops(program: &Program) -> Vec<(Point, &Target, Drops)> {
    let sites = program
        .functions()
        .flat_map(|(f, _)| program.calls().sites_in(f));
    let one = |s: &'_ crate::program::CallSite| {
        let mut targets = program.calls().site(s.at)?.callees();
        targets.find_map(|t| Some((s.at, t, program.model(&t.func)?.drops?)))
    };
    sites.filter_map(one).collect()
}

/// Reports them where nobody looks at the result.
pub(super) fn run(
    program: &Program,
    uses: &HashMap<Point, Use>,
    shared: &Assignments,
    store: &mut Store,
) {
    let mut ignored = drops(program);
    // Unreachable calls have no uses.
    ignored.retain(|(at, ..)| uses.get(at).is_some_and(Use::is_ignored));
    if ignored.is_empty() {
        return;
    }
    let deeds = summarize(program, |f, done| {
        let sites = program.calls().sites_in(f).iter();
        sites.flat_map(|s| deeds_at(program, done, s.at)).collect()
    });
    let d = Dropped {
        program,
        uses,
        deeds,
        shared,
    };
    for (at, t, drops) in ignored {
        d.judge(at, t, drops, store);
    }
}

/// What the call at `at` does with the rights of the process.
fn deeds_at(program: &Program, done: &Summaries<BTreeSet<Deed>>, at: Point) -> BTreeSet<Deed> {
    let targets = program.calls().site(at).into_iter();
    let targets = targets.flat_map(|s| s.callees());
    let mut out = BTreeSet::new();
    for t in targets.filter(|t| !matches!(t.via, Via::Signature | Via::Ambiguous)) {
        match &t.func {
            FnRef::Def(g) => out.extend(done.get(*g)),
            f => out.extend(program.model(f).and_then(Deed::of)),
        }
    }
    // Before it ends, a program may remove a file; that is not going on.
    if !program.call_returns(at) {
        out.remove(&Deed::OpensFiles);
    }
    out
}

impl Dropped<'_> {
    fn model(&self, at: Point) -> Option<&FnModel> {
        let mut targets = self.program.calls().site(at)?.callees();
        targets.find_map(|t| self.program.model(&t.func))
    }

    /// The id that `e`, evaluated in `f`, stands for.
    fn id(&self, f: FnIdx, e: &Expr, depth: u32) -> Id {
        // -1 may have been converted to 32 bits.
        match const_int(e) {
            Some(0) => return Id::Back,
            Some(-1 | 0xffff_ffff) => return Id::Same,
            Some(_) => return Id::Other,
            None => {}
        }
        let Some(p) = Place::of(strip_casts(e)).filter(|_| depth < MAX_DEPTH) else {
            return Id::Other;
        };
        let set_at: Vec<Point> = match (shared_name(&p), &p.root) {
            (Some(name), _) => self.shared.get(&name).cloned().unwrap_or_default(),
            (None, Root::Param(n)) if p.path.is_empty() => {
                let Some(i) = self.program.param_index(f, n) else {
                    return Id::Other;
                };
                let callers = self.program.calls().callers(&FnRef::Def(f)).iter();
                return one(callers.map(|c| {
                    let arg = self.program.call(*c).and_then(|c| c.args.get(i as usize));
                    arg.map_or(Id::Other, |a| self.id(c.func, a, depth + 1))
                }));
            }
            _ => {
                let set = points(self.program, f);
                let set = set.filter(|(_, s)| written(s).and_then(Place::of).as_ref() == Some(&p));
                set.map(|(at, _)| at).collect()
            }
        };
        one(set_at
            .into_iter()
            .map(|at| match self.program.stmt(at).map(|s| &s.kind) {
                Some(StmtKind::Assign { src, .. }) => self.id(at.func, src, depth + 1),
                _ => match self.model(at).and_then(|m| m.reports_rights) {
                    Some(r) if r.real => Id::Real,
                    Some(_) => Id::Back,
                    None => Id::Other,
                },
            }))
    }

    fn asked_id(&self, at: Point, d: Drops) -> Id {
        let args = self.program.call(at).map_or(&[][..], |c| c.args);
        let arg = d.id.and_then(|i| args.get(i as usize));
        arg.map_or(Id::Other, |e| self.id(at.func, e, 0))
    }

    /// Whether the rights matter no more once the call at `at` is reached,
    /// or are asked for there.
    fn settles(&self, at: Point, what: RightsKind) -> bool {
        let Some(m) = self.model(at) else {
            return false;
        };
        let again = m.drops.is_some_and(|d| d.what == what);
        let asked = m.reports_rights.is_some_and(|r| r.what == what);
        // The result of asking only tells something if it is looked at.
        again || asked && self.uses.get(&at).is_some_and(Use::checks)
    }

    /// Follows every way on from `at`.
    fn after(&self, at: Point, what: RightsKind) -> After {
        let func = self.program.func(at.func);
        let mut out = After::default();
        let mut seen = BTreeSet::new();
        let mut todo = vec![(at.block, at.stmt + 1)];
        'blocks: while let Some((block, from)) = todo.pop() {
            let b = &func.blocks[block as usize];
            for stmt in from..b.stmts.len() as u32 {
                let here = Point { block, stmt, ..at };
                if self.program.call(here).is_none() {
                    continue;
                }
                if self.settles(here, what) {
                    continue 'blocks;
                }
                if let Some(d) = deeds_at(self.program, &self.deeds, here).pop_last() {
                    // The first of the worst, so that it is found again.
                    let better = |(old, p): (Deed, Point)| (old, here) < (d, p);
                    if out.deed.is_none_or(better) {
                        out.deed = Some((d, here));
                    }
                }
                if !self.program.call_returns(here) {
                    continue 'blocks;
                }
            }
            out.returns |= matches!(b.term.kind, TermKind::Return { .. });
            for s in flow::successors(&b.term.kind) {
                if seen.insert(s) {
                    todo.push((s, 0));
                }
            }
        }
        out
    }

    /// The same, going on in the callers. Also returns the calls left.
    fn afterwards(&self, at: Point, what: RightsKind) -> (After, Vec<Point>) {
        let mut out = self.after(at, what);
        let mut way = vec![];
        let mut level = vec![(at.func, vec![])];
        let mut seen = BTreeSet::from([at.func]);
        for _ in 0..MAX_DEPTH {
            if out.deed.is_some() || !out.returns {
                break;
            }
            let mut next = vec![];
            for (f, left) in std::mem::take(&mut level) {
                for c in self.program.calls().callers(&FnRef::Def(f)) {
                    let here = self.after(*c, what);
                    let left: Vec<Point> = [&left[..], &[*c]].concat();
                    if here.deed.is_some() && out.deed.is_none() {
                        out.deed = here.deed;
                        way = left.clone();
                    }
                    if here.returns && seen.insert(c.func) {
                        next.push((c.func, left));
                    }
                }
            }
            level = next;
        }
        (out, way)
    }

    fn judge(&self, at: Point, t: &Target, drops: Drops, store: &mut Store) {
        let program = self.program;
        let holder = program.func(at.func).id.as_str();
        let provider = program.name(&t.func).to_string();
        let (caller, callee) = (short(holder), short(&provider));
        let subject = Subject::Return {
            func: provider.clone(),
        };
        let loc = program.loc(at);
        let mut a = Assumption::new(
            Family::ReturnDomain,
            holder,
            subject.clone(),
            Predicate::Values { ranges: vec![] },
            format!("`{caller}` assumes `{callee}` gives up rights without fail"),
            loc,
        );
        a.evidence
            .push(Evidence::new(loc, holder, "ignores the result"));
        a.confidence = 0.9 * t.confidence;
        let mut path = a.evidence.clone();
        let assumption = store.assume(a);

        let model = program.model(&t.func);
        let ranges = model.map_or(vec![], |m| m.failure.as_slice().to_vec());
        let predicate = Predicate::Values { ranges };
        let what = format!("`{callee}` can fail, and the process then keeps its rights");
        let guarantee = Guarantee::new(Family::ReturnDomain, &provider, subject, predicate, what);
        let guarantee = store.guarantee(guarantee);
        let mut settle =
            |status| store.settle(&assumption, std::slice::from_ref(&guarantee), status);

        let id = self.asked_id(at, drops);
        if matches!(id, Id::Back | Id::Same) {
            return settle(Status::Satisfied);
        }
        // A process may always go on as its real group. Its real user can
        // have too many processes, on systems that count them here.
        if id == Id::Real && drops.what == RightsKind::Group {
            return settle(Status::Satisfied);
        }
        let (after, way) = self.afterwards(at, drops.what);
        let Some((deed, used_at)) = after.deed else {
            // Nothing is seen that the rights matter for. That says more if
            // the process ends than if the rest is not known.
            return settle(match after.returns {
                true => Status::Unknown,
                false => Status::Satisfied,
            });
        };

        for c in &way {
            let f = &program.func(c.func).id;
            path.push(Evidence::new(program.loc(*c), f, "goes on after the call"));
        }
        let user = &program.func(used_at.func).id;
        let does = program.calls().site(used_at).and_then(|s| {
            let t = s.callees().next()?;
            Some(short(program.name(&t.func)).to_string())
        });
        let does = does.unwrap_or_default();
        path.push(Evidence::new(
            program.loc(used_at),
            user,
            format!("calls `{does}` to {}", deed.text()),
        ));
        let kept = match drops.what {
            RightsKind::User => "its old user id",
            RightsKind::Group => "its old group",
            RightsKind::Groups => "its old supplementary groups",
            RightsKind::Files => "the whole file system in reach",
        };
        let mut finding = Finding::new(
            Family::ReturnDomain,
            &assumption,
            vec![guarantee],
            holder,
            format!("`{caller}` goes on with old rights if `{callee}` fails"),
            format!(
                "`{callee}` can fail, and the process then keeps {kept}. `{caller}` does not \
                 look at the result, and the program goes on to {} (`{does}`) as if the rights \
                 were gone.",
                deed.text()
            ),
        );
        finding.cwe = Some(273);
        finding.path = path;
        finding.factor("nothing shows whether the process had rights to lose", 0.9);
        if id == Id::Real {
            finding.factor("the real user is refused only under a process limit", 0.9);
        } else if drops.what == RightsKind::Groups {
            finding.factor("without rights to lose this call always fails", 0.85);
        } else if model.is_some_and(|m| m.scarce) {
            finding.factor("only if a system call fails", NEEDS_FAILURE);
        }
        if !way.is_empty() {
            finding.factor("the rights are used in a caller", 0.9);
        }
        if t.confidence < 1.0 {
            finding.factor("certainty of the call targets", t.confidence);
        }
        store.report(finding);
    }
}

/// The one id all agree on.
fn one(mut all: impl Iterator<Item = Id>) -> Id {
    let Some(first) = all.next() else {
        return Id::Other;
    };
    match all.all(|x| x == first) {
        true => first,
        false => Id::Other,
    }
}
