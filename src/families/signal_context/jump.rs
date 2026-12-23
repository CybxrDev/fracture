//! A handler that jumps out of what it interrupted.
//!
//! `longjmp` in a handler abandons the interrupted function halfway. That is
//! fine while the program only waits, such as in `read`, and it is why timeouts
//! are written that way. If the code between setting the timer and cancelling
//! it also allocates, prints or takes locks, the jump can leave the heap, a
//! stream or a lock in a state nobody expects.

use super::{is_crash, live_sites, Checker, Class, MIN_CERTAINTY};
use crate::contract::*;
use crate::families::Store;
use crate::ir::*;
use crate::program::expr::{const_int, short, strip_casts, walk};
use crate::program::flow::successors;
use crate::program::models::{FnModel, Hazard, Jump};
use crate::program::*;
use std::collections::{BTreeMap, BTreeSet, HashSet};

/// A jump some handler reaches.
struct Way<'a> {
    handler: &'a FnRef,
    path: Vec<Point>,
    certainty: f64,
}

/// Work that is cut off: the calls that lead there, starting next to where
/// the state was saved.
struct Work {
    path: Vec<Point>,
    name: String,
    class: Class,
    certainty: f64,
}

pub(super) fn run<'a>(c: &Checker, handlers: impl Iterator<Item = &'a FnRef>, store: &mut Store) {
    let p = c.program;
    let mut ways: BTreeMap<Point, Vec<Way>> = BTreeMap::new();
    for handler in handlers {
        let Some(start) = handler.def() else { continue };
        let reach = p.calls().reach(start, |s, t| {
            t.via != Via::Signature && live_sites(p, s.at.func).contains(&s.at)
        });
        let reached = reach.functions().filter_map(FnRef::def);
        for g in reached.chain([start]).collect::<BTreeSet<_>>() {
            for at in live_sites(p, g) {
                if model_at(p, at, |m| m.jump == Some(Jump::Back)).is_none() {
                    continue;
                }
                let (mut path, certainty) = match g == start {
                    true => (vec![], 1.0),
                    false => reach.path_to(&FnRef::Def(g)).expect("it was reached"),
                };
                path.push(at);
                ways.entry(at).or_default().push(Way {
                    handler,
                    path,
                    certainty,
                });
            }
        }
    }
    if ways.is_empty() {
        return;
    }
    let mut saves: Vec<Point> = vec![];
    for &f in &c.ordinary {
        let sites = live_sites(p, f).into_iter();
        saves.extend(sites.filter(|at| model_at(p, *at, |m| m.jump == Some(Jump::Save)).is_some()));
    }
    for (jump, mut ways) in ways {
        ways.sort_by(|a, b| {
            (b.certainty.total_cmp(&a.certainty))
                .then_with(|| a.path.len().cmp(&b.path.len()))
                .then_with(|| a.handler.cmp(b.handler))
        });
        let way = &ways[0];
        let Some(state) = saved_state(p, jump).filter(|_| way.certainty >= MIN_CERTAINTY) else {
            continue;
        };
        let to = saves
            .iter()
            .filter(|s| saved_state(p, **s).as_ref() == Some(&state));
        let cut = to.filter_map(|s| Some((*s, cut_off(c, way, jump.func, *s)?)));
        let best = cut.min_by(|(a, x), (b, y)| {
            let rank = |w: &Work| w.class.weight() * w.certainty;
            (rank(y).total_cmp(&rank(x)))
                .then_with(|| x.path.len().cmp(&y.path.len()))
                .then_with(|| a.cmp(b))
        });
        if let Some((save, work)) = best {
            report(c, jump, way, save, &work, store);
        }
    }
}

/// The model of a library function called at `at`, if it `fits`.
fn model_at(p: &Program, at: Point, fits: impl Fn(&FnModel) -> bool) -> Option<&FnModel> {
    let mut targets = p.calls().site(at)?.callees();
    targets.find_map(|t| p.model(&t.func).filter(|m| fits(m)))
}

/// A name for the state a call saves or restores that means the same in every
/// function: a global, or a field of a type.
fn saved_state(p: &Program, at: Point) -> Option<String> {
    let mut e = strip_casts(p.call(at)?.args.first()?);
    if let Expr::Addr { e: inner } = e {
        e = inner;
    }
    let mut place = Place::of(e)?;
    if let Some((record, field)) = place.field() {
        return Some(format!("{record}.{field}"));
    }
    place.path.clear();
    match place.root {
        Root::Global(g) => Some(g.to_string()),
        _ => None,
    }
}

/// The most harmful work the handler can cut off after the state was saved at
/// `save` and before the timer is cancelled.
fn cut_off(c: &Checker, way: &Way, jumper: FnIdx, save: Point) -> Option<Work> {
    let p = c.program;
    let func = p.func(save.func);
    // The timer often starts later, with a call that is given the function.
    let names_it = |at: Point| {
        let mut found = false;
        for a in p.call(at).map_or(&[][..], |c| c.args) {
            walk(a, &mut |e| {
                if let Expr::Func { id } = e {
                    found |= *id == p.func(jumper).id || id == p.name(way.handler);
                }
            });
        }
        found
    };
    let all = points_after(func, save, &[], |_| false);
    let mut starts: Vec<Point> = all.iter().copied().filter(|at| names_it(*at)).collect();
    if starts.is_empty() {
        starts.push(save);
    }
    let mut best: Option<Work> = None;
    for start in starts {
        let timer = p.call(start).and_then(|c| c.dst.and_then(Place::of));
        let timers = kept_in(func, start, timer);
        let ends = |at: Point| {
            let Some(call) = p.call(at) else { return false };
            let cancelled =
                |a: &Expr| Place::of(strip_casts(a)).is_some_and(|q| timers.contains(&q));
            let zero = |m: &FnModel| {
                let time = m.alarm.and_then(|i| call.args.get(i as usize));
                time.and_then(const_int) == Some(0)
            };
            call.args.iter().any(cancelled)
                || model_at(p, at, zero).is_some()
                || !p.call_returns(at)
        };
        for at in points_after(func, start, &timers, ends) {
            if !c.windows.open(way.handler, at) || names_it(at) {
                continue;
            }
            for w in work_at(p, at) {
                let rank = |w: &Work| w.class.weight() * w.certainty;
                let better = best.as_ref().is_none_or(|b| {
                    rank(&w)
                        .total_cmp(&rank(b))
                        .then_with(|| b.path.len().cmp(&w.path.len()))
                        .then_with(|| (&b.path, &b.name).cmp(&(&w.path, &w.name)))
                        .is_gt()
                });
                if better {
                    best = Some(w);
                }
            }
        }
    }
    best
}

/// Where the result of the call at `at` is kept: its destination, and what
/// that is copied to in the same block.
fn kept_in(func: &Function, at: Point, first: Option<Place>) -> Vec<Place> {
    let mut out: Vec<Place> = first.into_iter().collect();
    for s in &func.blocks[at.block as usize].stmts[at.stmt as usize..] {
        if let StmtKind::Assign { dst, src } = &s.kind {
            let copied = Place::of(strip_casts(src)).is_some_and(|q| out.contains(&q));
            out.extend(Place::of(dst).filter(|_| copied));
        }
    }
    out
}

/// The block a branch leads to if there is no timer, when it asks for that:
/// `if (timer != NULL) cancel(timer);`.
fn without_timer(t: &TermKind, timers: &[Place]) -> Option<u32> {
    let TermKind::Branch { cond, then, els } = t else {
        return None;
    };
    let is_timer = |e: &Expr| Place::of(strip_casts(e)).is_some_and(|p| timers.contains(&p));
    let null = |e: &Expr| matches!(strip_casts(e), Expr::Null) || const_int(e) == Some(0);
    match strip_casts(cond) {
        Expr::Un { op, e } if op == "!" && is_timer(e) => Some(*then),
        Expr::Bin { op, l, r } if is_timer(l) && null(r) || is_timer(r) && null(l) => {
            match op.as_str() {
                "==" => Some(*then),
                "!=" => Some(*els),
                _ => None,
            }
        }
        e if is_timer(e) => Some(*els),
        _ => None,
    }
}

/// Statements that can run after `from` in the same function, while one of
/// `timers` is set, up to those that `end` the way there.
fn points_after(
    func: &Function,
    from: Point,
    timers: &[Place],
    end: impl Fn(Point) -> bool,
) -> Vec<Point> {
    let mut out = vec![];
    let mut seen = HashSet::new();
    let mut todo = vec![(from.block, from.stmt + 1)];
    'ways: while let Some((block, first)) = todo.pop() {
        let b = &func.blocks[block as usize];
        for stmt in first..b.stmts.len() as u32 {
            let at = Point {
                func: from.func,
                block,
                stmt,
            };
            if end(at) {
                continue 'ways;
            }
            out.push(at);
        }
        let never = without_timer(&b.term.kind, timers);
        let next = successors(&b.term.kind).into_iter();
        let next = next.filter(|s| Some(*s) != never);
        todo.extend(next.filter(|s| seen.insert(*s)).map(|s| (s, 0)));
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// Library work with hidden state that the call at `at` does.
fn work_at(p: &Program, at: Point) -> Vec<Work> {
    let class = |f: &FnRef| {
        let m = p.model(f).filter(|m| !m.noreturn)?;
        let telling = |h: &Hazard| matches!(h, Hazard::Heap | Hazard::Stdio | Hazard::Lock);
        let hidden = m.signal_hazards.iter().any(telling);
        Class::of(m).filter(|_| hidden)
    };
    let mut out = vec![];
    for t in p.calls().site(at).into_iter().flat_map(|s| &s.targets) {
        if t.via == Via::Signature {
            continue;
        }
        let mut add = |f: &FnRef, rest: Vec<Point>, certainty: f64| {
            if let Some(class) = class(f) {
                let mut path = vec![at];
                path.extend(rest);
                out.push(Work {
                    path,
                    name: p.name(f).into(),
                    class,
                    certainty: certainty * t.confidence,
                });
            }
        };
        add(&t.func, vec![], 1.0);
        let Some(g) = t.func.def() else { continue };
        let reach = p.calls().reach(g, |s, t| {
            t.via != Via::Signature && live_sites(p, s.at.func).contains(&s.at)
        });
        for f in reach.functions().filter(|f| f.def().is_none()) {
            let (path, certainty) = reach.path_to(f).expect("it was reached");
            add(f, path, certainty);
        }
    }
    out
}

fn report(c: &Checker, jump: Point, way: &Way, save: Point, work: &Work, store: &mut Store) {
    let p = c.program;
    let holder = &p.func(jump.func).id;
    let (name, handler) = (short(holder), short(p.name(way.handler)));
    let saver = &p.func(save.func).id;
    let context = |f: &str| Subject::Context { func: f.into() };
    let mut assumption = Assumption::new(
        Family::SignalContext,
        holder,
        context(holder),
        Predicate::AsyncSignalSafe,
        format!("`{name}` jumps out of a signal handler and assumes that the interrupted code can be abandoned"),
        p.loc(jump),
    );
    let jumps = c.evidence(jump, format!("jumps back to `{}`", short(saver)));
    assumption.evidence.push(jumps.clone());
    let assumption = store.assume(assumption);

    let first = c.evidence(
        work.path[0],
        match work.path.len() {
            1 => format!("calls `{}`, which {}", work.name, work.class.does()),
            _ => format!(
                "gets to `{}`, which {}, before the jump is ruled out",
                work.name,
                work.class.does()
            ),
        },
    );
    let mut guarantee = Guarantee::new(
        Family::SignalContext,
        saver,
        context(saver),
        Predicate::NotAsyncSignalSafe {
            calls: vec![work.name.clone()],
        },
        format!(
            "`{}` calls `{}`, which {}, while the signal can arrive",
            short(saver),
            work.name,
            work.class.does()
        ),
    );
    guarantee.evidence.push(first.clone());
    let guarantee = store.guarantee(guarantee);

    let by = match way.path.len() {
        1 => String::new(),
        _ => format!(", run by signal handler `{handler}`,"),
    };
    let mut finding = Finding::new(
        Family::SignalContext,
        &assumption,
        vec![guarantee],
        holder,
        format!(
            "`{name}`{by} jumps out of whatever the signal interrupts, which may be `{}`",
            work.name
        ),
        format!(
            "The jump abandons the interrupted function halfway. Between saving the state and \
             cancelling the signal, `{}` gets to `{}`, which {}: what it was changing stays \
             half-changed, and a lock it held stays locked, while the program goes on.",
            short(saver),
            work.name,
            work.class.does()
        ),
    );
    finding.cwe = Some(364);
    let saved = "saves the state that the handler jumps back to";
    finding.path.push(c.evidence(save, saved.into()));
    finding.path.push(first);
    for at in work.path.iter().skip(1) {
        let next = work.path.iter().skip_while(|x| *x != at).nth(1);
        let next = next.map_or(work.name.as_str(), |n| short(&p.func(n.func).id));
        finding
            .path
            .push(c.evidence(*at, format!("calls `{next}`")));
    }
    for w in way.path.windows(2) {
        let next = short(&p.func(w[1].func).id);
        finding
            .path
            .push(c.evidence(w[0], format!("calls `{next}` when the signal arrives")));
    }
    finding.path.push(jumps);

    finding.factor(
        format!("the interrupted code {}", work.class.does()),
        0.9 * work.class.weight(),
    );
    let certainty = way.certainty * work.certainty;
    if certainty < 1.0 {
        finding.factor("certainty of the call targets", certainty);
    }
    let installs = c.windows.installed.get(way.handler);
    if installs
        .is_some_and(|all| !all.is_empty() && all.iter().all(|i| i.signal.is_some_and(is_crash)))
    {
        finding.factor("runs only after a crash", 0.3);
    }
    if work.path.len() > 3 {
        let extra = work.path.len() as i32 - 3;
        finding.factor("length of the path", 0.97f64.powi(extra));
    }
    store.report(finding);
}
