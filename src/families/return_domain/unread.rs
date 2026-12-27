//! A callback that is told about an error and does not look.
//!
//! * Guarantee: the code that calls it through a field of a record passes a
//!   status that is not always 0.
//! * Assumption: a function stored in that field which never reads this
//!   parameter takes for granted that nothing went wrong.
//! * Mismatch, if others stored in the same field do read it. If none does,
//!   the parameter is more likely of no use.
//!
//! What a parameter means is not in the code. It is taken for a status if it
//! is a number, or a pointer to one, and is called so, by this function or by
//! most of the others.

use super::matching::Matcher;
use super::points;
use crate::contract::*;
use crate::families::one_cause;
use crate::ir::*;
use crate::program::expr::{const_int, short, stmt_exprs, strip_casts, term_expr, walk};
use crate::program::models::SinkRole;
use crate::program::*;
use std::collections::{BTreeMap, BTreeSet};

/// Record and field.
type Slot = (Name, Name);

/// Words for a status in the name of a parameter.
const WORDS: &[&str] = &[
    "err", "error", "errno", "errcode", "errnum", "status", "failed", "failure",
];

fn is_status_name(name: &str) -> bool {
    let name = name.to_lowercase();
    name.split('_').any(|w| WORDS.contains(&w))
}

fn is_number(t: &Ty) -> bool {
    let elem = t.elem.as_deref();
    t.kind == TyKind::Int || t.kind == TyKind::Ptr && elem.is_some_and(|e| e.kind == TyKind::Int)
}

/// Functions by the record field they are stored in.
fn stored(program: &Program) -> BTreeMap<Slot, BTreeSet<FnIdx>> {
    let mut out: BTreeMap<Slot, BTreeSet<FnIdx>> = BTreeMap::new();
    for i in program.globals().flat_map(|g| &g.init_funcs) {
        if let (Some(r), Some(f), Some(g)) = (&i.record, &i.field, program.find(&i.func)) {
            out.entry((r.as_str().into(), f.as_str().into()))
                .or_default()
                .insert(g);
        }
    }
    for (f, _) in program.functions() {
        for (_, s) in points(program, f) {
            let StmtKind::Assign { dst, src } = &s.kind else {
                continue;
            };
            if let (Expr::Field { record, name, .. }, Expr::Func { id }) = (dst, strip_casts(src)) {
                let slot = out.entry((*record, *name)).or_default();
                slot.extend(program.resolve(f, id).iter().filter_map(FnRef::def));
            }
        }
    }
    out
}

/// Whether the function mentions its parameter at all.
fn reads(func: &Function, param: &str) -> bool {
    let stmts = func.blocks.iter().flat_map(|b| &b.stmts);
    let terms = func.blocks.iter().filter_map(|b| term_expr(&b.term));
    stmts.flat_map(stmt_exprs).chain(terms).any(|e| {
        let mut found = false;
        walk(e, &mut |e| {
            found |= matches!(e, Expr::Var { scope: Scope::Param, name } if name.as_str() == param);
        });
        found
    })
}

/// Whether what `arg` says about the outcome can be anything but 0.
fn tells(program: &Program, at: Point, arg: &Expr) -> bool {
    let arg = strip_casts(arg);
    let place = match arg {
        Expr::Addr { e } => Place::of(e),
        // `&*p` is `p`.
        Expr::Var {
            scope: Scope::Temp, ..
        } => Place::of(arg).map(|p| p.then(Proj::Deref)),
        _ => return const_int(arg) != Some(0),
    };
    let Some(place) = place else {
        return false;
    };
    // `errno = 0; f(&errno);` where `errno` is `*where()`.
    let source = |p: &Place| {
        let stmts = &program.block(at).stmts;
        let var = Place::var(p.root);
        stmts.iter().find_map(|s| match &s.kind {
            StmtKind::Call {
                dst: Some(d),
                callee: Callee::Direct { func },
                args,
            } if args.is_empty() && Place::of(d)? == var => Some(func),
            _ => None,
        })
    };
    if matches!(place.root, Root::Temp(_)) {
        let same = |p: &Place| {
            p.path == place.path && source(p).is_some_and(|s| Some(s) == source(&place))
        };
        let before = &program.block(at).stmts[..at.stmt as usize];
        let last = before.iter().rev().find_map(|s| match &s.kind {
            StmtKind::Assign { dst, src } => same(&Place::of(dst)?).then(|| const_int(src)),
            _ => None,
        });
        return last != Some(Some(0));
    }
    let set = points(program, at.func).filter_map(|(_, s)| match &s.kind {
        StmtKind::Assign { dst, src } => (Place::of(dst)? == place).then_some(const_int(src)),
        StmtKind::Call { dst: Some(dst), .. } => (Place::of(dst)? == place).then_some(None),
        _ => None,
    });
    set.into_iter().any(|v| v != Some(0))
}

impl Matcher<'_, '_> {
    pub(super) fn unread(&mut self) {
        let program = self.values.program;
        let stored = stored(program);
        // Calls through each field.
        let mut calls: BTreeMap<Slot, Vec<Point>> = BTreeMap::new();
        for (f, _) in program.functions() {
            for s in program.calls().sites_in(f) {
                let call = program.call(s.at).expect("sites are calls");
                let Callee::Indirect { expr } = call.callee else {
                    continue;
                };
                let mut e = strip_casts(expr);
                while let Expr::Deref { e: inner } = e {
                    e = strip_casts(inner);
                }
                if let Expr::Field { record, name, .. } = e {
                    let slot = (*record, *name);
                    calls.entry(slot).or_default().push(s.at);
                }
            }
        }
        let mut works: Option<Summaries<bool>> = None;
        let mut done = BTreeSet::new();
        for (slot, functions) in &stored {
            let Some(calls) = calls.get(slot) else {
                continue;
            };
            let most = functions.iter().map(|f| program.func(*f).params.len());
            for i in 0..most.max().unwrap_or(0) {
                let param = |f: &FnIdx| program.func(*f).params.get(i);
                let has = functions.iter().filter(|f| param(f).is_some());
                let (read, unread): (Vec<FnIdx>, Vec<FnIdx>) =
                    has.partition(|f| reads(program.func(**f), &param(f).expect("has it").name));
                if unread.is_empty() || read.is_empty() {
                    continue;
                }
                let named = |f: &&FnIdx| param(f).is_some_and(|p| is_status_name(&p.name));
                let usual = 2 * read.iter().filter(named).count() > read.len();
                let telling = calls.iter().find(|at| {
                    let args = program.call(**at).map_or(&[][..], |c| c.args);
                    args.get(i).is_some_and(|a| tells(program, **at, a))
                });
                for f in &unread {
                    let status = usual || named(&f);
                    if !status || !is_number(&param(f).expect("has it").ty) || !done.insert((*f, i))
                    {
                        continue;
                    }
                    let works = works.get_or_insert_with(|| acts(program));
                    let goes_on = *works.get(*f);
                    self.unread_status(*f, i, telling.copied(), goes_on, (&read, unread.len()));
                }
            }
        }
    }

    fn unread_status(
        &mut self,
        f: FnIdx,
        i: usize,
        telling: Option<Point>,
        goes_on: bool,
        (read, unread): (&[FnIdx], usize),
    ) {
        let program = self.values.program;
        let func = program.func(f);
        let (holder, name) = (func.id.as_str(), short(&func.id));
        let param = &func.params[i].name;
        let subject = Subject::Param {
            func: holder.into(),
            index: i as u32,
            name: param.to_string(),
        };
        let mut a = Assumption::new(
            Family::ReturnDomain,
            holder,
            subject.clone(),
            Predicate::Values { ranges: vec![] },
            format!("`{name}` assumes that it is only called when all went well"),
            &func.loc,
        );
        let note = format!("never reads its parameter `{param}`");
        a.evidence.push(Evidence::new(&func.loc, holder, note));
        a.confidence = 0.8;
        let mut path = a.evidence.clone();
        let assumption = self.store.assume(a);
        let Some(at) = telling else {
            return self.store.settle(&assumption, &[], Status::Unknown);
        };
        let caller = program.func(at.func).id.as_str();
        let mut g = Guarantee::new(
            Family::ReturnDomain,
            caller,
            subject,
            Predicate::Values {
                ranges: vec![(i64::MIN, -1), (1, i64::MAX)],
            },
            format!("`{}` calls it after a failure, too", short(caller)),
        );
        let note = format!("calls it through a pointer and says in `{param}` how it went");
        g.evidence
            .push(Evidence::new(program.loc(at), caller, note));
        path.splice(0..0, g.evidence.clone());
        let guarantee = self.store.guarantee(g);
        let other = program.func(read[0]);
        let note = format!("another function for the same place reads its `{param}`");
        path.push(Evidence::new(&other.loc, &other.id, note));
        let mut finding = Finding::new(
            Family::ReturnDomain,
            &assumption,
            vec![guarantee],
            holder,
            format!("`{name}` never looks at the status in `{param}`"),
            format!(
                "`{}` calls `{name}` whether or not the work was done, and passes the outcome in \
                 `{param}`. `{name}` does not read it, so a failure looks like success. Others \
                 that are called from the same place do read it.",
                short(caller)
            ),
        );
        finding.cwe = Some(391);
        finding.path = path;
        finding.factor("what the parameter means is told by its name", 0.9);
        let total = (read.len() + unread - 1) as u32;
        let share = read.len() as f64 / f64::from(total);
        finding.factor(
            format!("{} of {total} others read it", read.len()),
            0.8 + 0.2 * f64::min(1.0, 2.0 * share - 0.5).max(0.0),
        );
        if !goes_on {
            finding.factor("it only cleans up or takes note", 0.5);
        }
        if let Some((name, value)) = one_cause(unread, read.len() as u32, total) {
            finding.factor(name, value);
        }
        self.store.report(finding);
    }
}

/// Per function: whether it passes data on to the outside world, itself or
/// through what it calls.
fn acts(program: &Program) -> Summaries<bool> {
    summarize(program, |f, done| {
        let sites = program.calls().sites_in(f).iter();
        let mut targets = sites.flat_map(|s| s.callees());
        targets.any(|t| match &t.func {
            _ if matches!(t.via, Via::Signature | Via::Ambiguous) => false,
            FnRef::Def(g) => *done.get(*g),
            f => program.model(f).is_some_and(|m| {
                let sends = |s: &models::Sink| s.reads.is_some() && s.reads == s.buffer;
                let runs = |s: &models::Sink| matches!(s.role, SinkRole::Command);
                m.sinks.iter().any(|s| sends(s) || runs(s))
            }),
        })
    })
}
