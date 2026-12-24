//! Signal context: a signal handler reaches a function that is not
//! async-signal-safe.
//!
//! * Assumptions: whoever installs a handler relies on it being safe to run
//!   between any two instructions of the program.
//! * Guarantees: models say which library functions are async-signal-safe and
//!   why the others are not.
//! * Mismatch: a call path from the handler to one that is not. There is one
//!   finding per handler and [`Class`] of danger.
//!
//! What a handler calls may leave out the unsafe part while a flag is raised
//! that the handler sets: see [`guard`].
//!
//! A handler that jumps out of the interrupted code is a mismatch of its own:
//! see [`jump`].
//!
//! Such a call only does harm if it interrupts code using the same state, so
//! [`window`] works out where the handler can run, and a finding is strong
//! only if ordinary code uses that state there.

mod guard;
mod jump;
mod window;

use super::{FamilyAnalysis, Store};
use crate::contract::*;
use crate::ir::*;
use crate::program::expr::{short, term_expr, walk};
use crate::program::flow::successors;
use crate::program::models::{ContextKind, FnModel, Hazard, LockAction};
use crate::program::*;
use guard::Guard;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use window::{Installed, Windows};

pub struct SignalContext;

/// Findings less certain than this say nothing: they rest on several guessed
/// call targets.
const MIN_CERTAINTY: f64 = 0.2;

/// What an unsafe function endangers. Every function is in one class: the
/// most harmful that applies.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Class {
    Heap,
    Stdio,
    Lock,
    Exit,
    State,
    /// Known to be unsafe, without a reason.
    Other,
}

impl Class {
    fn of(m: &FnModel) -> Option<Class> {
        let has = |h| m.signal_hazards.contains(&h);
        if m.signal_safe != Some(false) {
            None
        } else if m.noreturn && has(Hazard::State) {
            // Ends the process, but runs other code first.
            Some(Class::Exit)
        } else if has(Hazard::Heap) {
            Some(Class::Heap)
        } else if has(Hazard::Stdio) {
            Some(Class::Stdio)
        } else if has(Hazard::Lock) {
            Some(Class::Lock)
        } else if has(Hazard::State) {
            Some(Class::State)
        } else {
            Some(Class::Other)
        }
    }

    /// Completes "`f` ...".
    fn does(self) -> &'static str {
        match self {
            Class::Heap => "uses the heap",
            Class::Stdio => "uses stdio buffers and locks",
            Class::Lock => "takes or changes a lock",
            Class::Exit => "runs exit handlers and flushes stdio",
            Class::State => "uses unprotected static state",
            Class::Other => "is not async-signal-safe",
        }
    }

    fn harm(self) -> &'static str {
        match self {
            Class::Heap => {
                "If the signal arrives while the allocator is working, the heap is inconsistent \
                 and its lock may be held: the handler can corrupt memory or hang."
            }
            Class::Stdio => {
                "If the signal arrives inside another stdio call, the stream's buffer is \
                 inconsistent and its lock may be held: the handler can corrupt output or hang."
            }
            Class::Lock => {
                "If the interrupted code holds the lock, it can never release it while the \
                 handler waits: the program hangs, or data the lock protects is used half-updated."
            }
            Class::Exit => {
                "Exit handlers and stdio flushing then run in the middle of whatever was \
                 interrupted, on state that may be inconsistent or locked."
            }
            Class::State => {
                "If the signal arrives while the same state is in use, the interrupted code \
                 continues with changed data."
            }
            Class::Other => "Its behaviour is undefined if the signal interrupts an unsafe call.",
        }
    }

    fn weight(self) -> f64 {
        match self {
            Class::Heap => 1.0,
            Class::Lock => 0.9,
            Class::Stdio => 0.85,
            Class::Exit => 0.65,
            Class::State | Class::Other => 0.5,
        }
    }
}

/// Calls to library functions that some run of `f` can get to. Code after a
/// call that never returns is left out.
fn live_sites(program: &Program, f: FnIdx) -> BTreeSet<Point> {
    let func = program.func(f);
    let mut out = BTreeSet::new();
    if func.blocks.is_empty() {
        return out;
    }
    let mut seen = HashSet::from([func.entry]);
    let mut todo = vec![func.entry];
    'blocks: while let Some(block) = todo.pop() {
        let b = &func.blocks[block as usize];
        for stmt in 0..b.stmts.len() as u32 {
            let at = Point {
                func: f,
                block,
                stmt,
            };
            if program.call(at).is_some() {
                out.insert(at);
                if !program.call_returns(at) {
                    continue 'blocks;
                }
            }
        }
        todo.extend(
            successors(&b.term.kind)
                .into_iter()
                .filter(|s| seen.insert(*s)),
        );
    }
    out
}

/// An unsafe library function a handler reaches.
struct Unsafe<'a> {
    func: FnRef,
    class: Class,
    model: &'a FnModel,
    path: Vec<Point>,
    certainty: f64,
    /// A flag the handler raises can keep it from getting here.
    put_off: bool,
}

/// Weight of an unsafe call that a flag raised by the handler puts off, unless
/// something else is the case too.
const PUT_OFF: f64 = 0.6;

impl Unsafe<'_> {
    fn weight(&self) -> f64 {
        let locks = &self.model.locks;
        // Trying or releasing cannot wait for the interrupted code.
        let cannot_hang = !locks.is_empty()
            && locks
                .iter()
                .all(|l| matches!(l.op, LockAction::TryAcquire | LockAction::Release));
        match cannot_hang && self.class == Class::Lock {
            true => 0.5,
            false => self.class.weight(),
        }
    }

    fn rank(&self) -> f64 {
        let put_off = if self.put_off { PUT_OFF } else { 1.0 };
        self.weight() * self.certainty * put_off
    }
}

/// A call ordinary code makes to a library function.
struct Use<'a> {
    at: Point,
    name: &'a str,
    /// `None`: a function nothing is known about.
    model: Option<&'a FnModel>,
}

/// How likely ordinary code is hit while using the endangered state.
enum Exposure<'a> {
    Same(&'a Use<'a>),
    /// Interruptible code calls functions nothing is known about.
    Unclear,
    /// Ordinary code uses the state, but only while the handler cannot run.
    Protected(&'a Use<'a>),
    Unused,
}

struct Checker<'a> {
    program: &'a Program,
    ordinary: BTreeSet<FnIdx>,
    windows: Windows,
    uses: Vec<Use<'a>>,
}

impl FamilyAnalysis for SignalContext {
    fn family(&self) -> Family {
        Family::SignalContext
    }

    fn run(&self, program: &Program, store: &mut Store) {
        let mut handlers: BTreeMap<&FnRef, Vec<&Registration>> = BTreeMap::new();
        for r in program.calls().registrations(ContextKind::Signal) {
            handlers.entry(&r.handler).or_default().push(r);
        }
        if handlers.is_empty() {
            return;
        }
        let checker = Checker::new(program, handlers.keys().filter_map(|h| h.def()));
        for (h, registrations) in &handlers {
            checker.check(h, registrations, store);
        }
        jump::run(&checker, handlers.keys().copied(), store);
    }
}

impl<'a> Checker<'a> {
    fn new(program: &'a Program, handlers: impl Iterator<Item = FnIdx>) -> Checker<'a> {
        let certain = |f: FnIdx| {
            let reach = program.calls().reach(f, |_, t| t.via != Via::Signature);
            let reached = reach.functions().filter_map(FnRef::def);
            reached.chain([f]).collect::<Vec<_>>()
        };
        let in_handlers: BTreeSet<FnIdx> = handlers.flat_map(certain).collect();
        // Ordinary code is everything else, and whatever that calls.
        let mut ordinary = BTreeSet::new();
        let mut todo: Vec<FnIdx> = program
            .functions()
            .map(|(f, _)| f)
            .filter(|f| !in_handlers.contains(f))
            .collect();
        while let Some(f) = todo.pop() {
            if ordinary.insert(f) {
                let targets = program.calls().sites_in(f).iter().flat_map(|s| &s.targets);
                let certain = targets.filter(|t| t.via != Via::Signature);
                todo.extend(certain.filter_map(|t| t.func.def()));
            }
        }
        let windows = Windows::new(program, &ordinary);
        let mut uses = vec![];
        for &f in &ordinary {
            for at in live_sites(program, f) {
                let site = program.calls().site(at).expect("live sites are calls");
                if site.targets.is_empty() {
                    let name = "an unresolved function pointer";
                    uses.push(Use {
                        at,
                        name,
                        model: None,
                    });
                }
                for t in &site.targets {
                    let FnRef::Lib(name) = &t.func else { continue };
                    let model = program.model(&t.func).filter(|m| m.signal_safe.is_some());
                    // Ending the process is hardly ever what gets interrupted.
                    if model.is_none_or(|m| m.signal_safe == Some(false) && !m.noreturn) {
                        uses.push(Use { at, name, model });
                    }
                }
            }
        }
        Checker {
            program,
            ordinary,
            windows,
            uses,
        }
    }

    fn check(&self, handler: &FnRef, registrations: &[&Registration], store: &mut Store) {
        let p = self.program;
        let id = p.name(handler);
        let installs = self.installs(handler, registrations);
        let at = installs[0].at;
        let holder = &p.func(at.func).id;
        let context = |func: &str| Subject::Context { func: func.into() };
        let mut assumption = Assumption::new(
            Family::SignalContext,
            holder,
            context(id),
            Predicate::AsyncSignalSafe,
            format!(
                "`{}` installs `{}` as a signal handler and assumes it only does what is safe \
                 while other code is interrupted",
                short(holder),
                short(id)
            ),
            p.loc(at),
        );
        for i in &installs {
            let note = match i.signal {
                Some(s) => format!("installs `{}` for {}", short(id), signal_name(s)),
                None => format!("installs `{}` as a signal handler", short(id)),
            };
            let e = Evidence::new(p.loc(i.at), &p.func(i.at.func).id, note);
            if !assumption.evidence.contains(&e) {
                assumption.evidence.push(e);
            }
        }
        let mut prefix = vec![assumption.evidence[0].clone()];
        if !self.is_library_call(at) {
            let r = registrations[0].at;
            let note = "registers the handler it is given";
            prefix.push(self.evidence(r, note.into()));
        }
        let assumption = store.assume(assumption);

        let (found, unknown) = self.reached(handler);
        if found.is_empty() {
            let status = match unknown {
                true => Status::Unknown,
                false => Status::Satisfied,
            };
            let mut ids = vec![];
            if !unknown {
                let mut g = Guarantee::new(
                    Family::SignalContext,
                    id,
                    context(id),
                    Predicate::AsyncSignalSafe,
                    format!("`{}` calls only async-signal-safe functions", short(id)),
                );
                if let Some(f) = handler.def() {
                    g.evidence
                        .push(Evidence::new(&p.func(f).loc, id, "signal handler"));
                }
                ids.push(store.guarantee(g));
            }
            store.settle(&assumption, &ids, status);
            return;
        }
        let mut classes: BTreeMap<Class, Vec<Unsafe>> = BTreeMap::new();
        for u in found {
            classes.entry(u.class).or_default().push(u);
        }
        for (class, mut calls) in classes {
            calls.sort_by(|a, b| {
                (b.rank().total_cmp(&a.rank()))
                    .then_with(|| a.path.len().cmp(&b.path.len()))
                    .then_with(|| a.path.cmp(&b.path))
                    .then_with(|| a.func.cmp(&b.func))
            });
            let guarantees: Vec<String> = calls
                .iter()
                .map(|u| {
                    let name = p.name(&u.func);
                    let mut g = Guarantee::new(
                        Family::SignalContext,
                        name,
                        context(name),
                        Predicate::NotAsyncSignalSafe {
                            calls: vec![name.into()],
                        },
                        match class {
                            Class::Other => format!("`{name}` is not async-signal-safe"),
                            _ => format!("`{name}` is not async-signal-safe: it {}", class.does()),
                        },
                    );
                    g.confidence = 0.95;
                    store.guarantee(g)
                })
                .collect();
            if calls[0].certainty < MIN_CERTAINTY {
                store.settle(&assumption, &guarantees, Status::Unknown);
                continue;
            }
            let mut finding = self.finding(handler, &installs, &assumption, guarantees, &calls);
            finding.path.splice(0..0, prefix.iter().cloned());
            store.report(finding);
        }
    }

    fn is_library_call(&self, at: Point) -> bool {
        let site = self.program.calls().site(at);
        site.is_some_and(|s| s.callees().all(|t| t.func.def().is_none()))
    }

    /// Where the handler is installed, at least one place.
    fn installs(&self, handler: &FnRef, registrations: &[&Registration]) -> Vec<Installed> {
        if let Some(found) = self.windows.installed.get(handler) {
            let mut found = found.clone();
            found.sort();
            found.dedup();
            // Handlers often install themselves again. Somebody else came first.
            if found.iter().any(|i| self.ordinary.contains(&i.at.func)) {
                found.retain(|i| self.ordinary.contains(&i.at.func));
            }
            return found;
        }
        // Through a table or structure: known to be registered, not where.
        let mut out: Vec<_> = registrations
            .iter()
            .map(|r| Installed {
                at: r.at,
                signal: None,
            })
            .collect();
        out.dedup();
        out
    }

    /// Unsafe functions the handler reaches, and whether it also reaches
    /// something nothing is known about.
    fn reached(&self, handler: &FnRef) -> (Vec<Unsafe<'a>>, bool) {
        let p = self.program;
        let unsafe_model = |f: &FnRef| {
            let m = p.model(f)?;
            Some((m, Class::of(m)?))
        };
        let Some(start) = handler.def() else {
            // A library function as the handler, such as `exit`.
            let known = p.model(handler).is_some_and(|m| m.signal_safe.is_some());
            let found = unsafe_model(handler).map(|(model, class)| Unsafe {
                func: handler.clone(),
                class,
                model,
                path: vec![],
                certainty: 1.0,
                put_off: false,
            });
            return (found.into_iter().collect(), !known);
        };
        let mut live: BTreeMap<FnIdx, BTreeSet<Point>> = BTreeMap::new();
        let mut is_live = |at: Point| {
            live.entry(at.func)
                .or_insert_with(|| live_sites(p, at.func))
                .contains(&at)
        };
        let guard = Guard::new(p, start);
        let mut open: BTreeMap<FnIdx, HashSet<u32>> = BTreeMap::new();
        let mut runs = |at: Point, raised: bool| {
            is_live(at)
                && match at.func == start {
                    true => guard.covers(at) == raised,
                    false if !raised => true,
                    false => {
                        let open = open.entry(at.func).or_insert_with(|| guard.open(at.func));
                        open.contains(&at.block)
                    }
                }
        };
        // A longer path without guesses is better than a short guessed one, and
        // one without a raised flag better than either.
        let mut reach = |raised, guess| {
            let follow =
                |s: &CallSite, t: &Target| (guess || t.via != Via::Signature) && runs(s.at, raised);
            p.calls().reach(start, follow)
        };
        let ways = [
            (false, reach(false, false)),
            (false, reach(false, true)),
            (true, reach(true, false)),
            (true, reach(true, true)),
        ];
        let functions: BTreeSet<&FnRef> = ways.iter().flat_map(|w| w.1.functions()).collect();
        let mut found = vec![];
        let mut unknown = false;
        for f in functions {
            match f {
                FnRef::Def(g) => {
                    let mut sites = p.calls().sites_in(*g).iter();
                    unknown |= sites.any(|s| s.targets.is_empty());
                }
                FnRef::Lib(_) => {
                    unknown |= p.model(f).is_none_or(|m| m.signal_safe.is_none());
                    let Some((model, class)) = unsafe_model(f) else {
                        continue;
                    };
                    let mut paths = ways.iter().filter_map(|w| Some((w.0, w.1.path_to(f)?)));
                    let (raised, (path, certainty)) = paths.next().expect("it was reached");
                    let put_off = raised && path[1..].iter().any(|at| guard.puts_off(*at));
                    found.push(Unsafe {
                        func: f.clone(),
                        class,
                        model,
                        path,
                        certainty,
                        put_off,
                    });
                }
            }
        }
        let mut own = p.calls().sites_in(start).iter();
        unknown |= own.any(|s| s.targets.is_empty());
        (found, unknown)
    }

    /// `calls` are of one class, best first. The path starts at the handler.
    fn finding(
        &self,
        handler: &FnRef,
        installs: &[Installed],
        assumption: &str,
        guarantees: Vec<String>,
        calls: &[Unsafe],
    ) -> Finding {
        let p = self.program;
        let main = &calls[0];
        let class = main.class;
        let (id, bad) = (p.name(handler), p.name(&main.func));
        let name = short(id);
        let title = match main.path.last() {
            None => format!("`{bad}` is a signal handler but {}", class.does()),
            Some(last) => {
                let through = match short(&p.func(last.func).id) {
                    _ if main.path.len() == 1 => String::new(),
                    f => format!(" through `{f}`"),
                };
                match class {
                    Class::Other => {
                        format!("signal handler `{name}` calls unsafe `{bad}`{through}")
                    }
                    _ => format!(
                        "signal handler `{name}` calls `{bad}`{through}, which {}",
                        class.does()
                    ),
                }
            }
        };
        let mut why = format!(
            "`{name}` can run between any two instructions, but `{bad}` is not \
             async-signal-safe. {}",
            class.harm()
        );
        let others: Vec<_> = calls[1..]
            .iter()
            .filter(|u| u.certainty >= MIN_CERTAINTY)
            .map(|u| format!("`{}`", p.name(&u.func)))
            .collect();
        if !others.is_empty() {
            let more = match others.len() {
                0..=5 => String::new(),
                n => format!(" and {} more", n - 5),
            };
            let some = others[..others.len().min(5)].join(", ");
            why += &format!(" The handler also reaches {some}{more}.");
        }
        let mut finding = Finding::new(
            Family::SignalContext,
            assumption,
            guarantees,
            // Not the handler: this keeps ids of its other findings apart.
            bad,
            title,
            why,
        );
        finding.cwe = Some(479);

        for (i, at) in main.path.iter().enumerate() {
            let next = match main.path.get(i + 1) {
                Some(n) => short(&p.func(n.func).id),
                None => bad,
            };
            let site = p.calls().site(*at).expect("paths are made of calls");
            let target = match main.path.get(i + 1) {
                Some(n) => FnRef::Def(n.func),
                None => main.func.clone(),
            };
            let via = site
                .targets
                .iter()
                .find(|t| t.func == target)
                .map_or(Via::Direct, |t| t.via);
            let how = match via {
                Via::Direct => "",
                Via::Ambiguous => " (one of several definitions)",
                Via::Pointer => " through a function pointer",
                Via::Signature => " through a function pointer (guessed from its type)",
                Via::Callback => " by passing it as a callback",
            };
            let effect = match i + 1 == main.path.len() && class != Class::Other {
                true => format!(", which {}", class.does()),
                false => String::new(),
            };
            let who = &p.func(at.func).id;
            let note = format!("calls `{next}`{how}{effect}");
            finding.path.push(Evidence::new(p.loc(*at), who, note));
        }

        finding.factor(format!("`{bad}` {}", class.does()), main.weight());
        if main.certainty < 1.0 {
            finding.factor("certainty of the call targets", main.certainty);
        }
        if main.put_off {
            finding.factor("a flag the handler raises can put this off", PUT_OFF);
        }
        match self.exposure(handler, main) {
            Exposure::Same(u) => {
                finding.factor("ordinary code uses the same state", 1.0);
                let note = format!(
                    "calls `{}`, which the signal can interrupt while the same state is in use",
                    u.name
                );
                finding.path.push(self.evidence(u.at, note));
            }
            Exposure::Unclear => {
                finding.factor("unknown whether ordinary code uses it", 0.5);
                finding.why += " No ordinary code is known to use the same state, but it calls \
                                functions Fracture knows nothing about.";
            }
            Exposure::Protected(u) => {
                finding.factor(
                    "ordinary code uses the state only while the signal cannot be handled",
                    0.2,
                );
                finding.why += " As far as can be seen, that cannot happen: the signal is blocked \
                                or the handler not installed whenever ordinary code uses this \
                                state.";
                let note = format!(
                    "calls `{}`, but the signal is blocked or its handler not installed here",
                    u.name
                );
                finding.path.push(self.evidence(u.at, note));
            }
            Exposure::Unused => {
                finding.factor("no ordinary code found that uses it", 0.3);
                finding.why += " No ordinary code was found that uses the same state.";
            }
        }
        if !p.may_return(handler) {
            // The interrupted code never continues, but the call still runs.
            finding.factor("the handler never returns", 0.9);
        }
        if installs.iter().all(|i| i.signal.is_some_and(is_crash))
            && installs.iter().any(|i| i.signal == Some(11))
        {
            finding.factor("runs only after a crash", 0.6);
        }
        if let Some(flag) = main.path.iter().find_map(|at| self.guard(*at)) {
            finding.factor(
                format!("the call depends on `{flag}`, set by ordinary code"),
                0.7,
            );
        }
        if main.path.len() > 3 {
            let extra = main.path.len() as i32 - 3;
            finding.factor("length of the path", 0.97f64.powi(extra));
        }
        finding
    }

    fn evidence(&self, at: Point, note: String) -> Evidence {
        Evidence::new(self.program.loc(at), &self.program.func(at.func).id, note)
    }

    fn exposure(&self, handler: &FnRef, bad: &Unsafe) -> Exposure<'_> {
        let mut protected = None;
        let mut unclear = false;
        for u in &self.uses {
            let same = u.model.is_some_and(|m| self.same_state(bad, u, m));
            if same && self.windows.open(handler, u.at) {
                return Exposure::Same(u);
            }
            if same {
                protected = protected.or(Some(u));
            } else if u.model.is_none() {
                unclear = unclear || self.windows.open(handler, u.at);
            }
        }
        match protected {
            _ if unclear => Exposure::Unclear,
            Some(u) => Exposure::Protected(u),
            None => Exposure::Unused,
        }
    }

    /// Whether an ordinary call works on what the unsafe one endangers.
    fn same_state(&self, bad: &Unsafe, u: &Use, m: &FnModel) -> bool {
        let has = |h| m.signal_hazards.contains(&h);
        match bad.class {
            Class::Heap => has(Hazard::Heap),
            Class::Stdio => has(Hazard::Stdio),
            Class::Exit => has(Hazard::Heap) || has(Hazard::Stdio),
            Class::Lock => {
                let last = bad.path.last().copied();
                match (
                    last.and_then(|at| self.lock(at, bad.model)),
                    self.lock(u.at, m),
                ) {
                    (Some(a), Some(b)) => a == b,
                    // Another kind of lock, hidden in the library.
                    _ if bad.model.locks.is_empty() || m.locks.is_empty() => {
                        *u.name == *self.program.name(&bad.func)
                    }
                    _ => true,
                }
            }
            Class::State | Class::Other => *u.name == *self.program.name(&bad.func),
        }
    }

    /// A name for the lock a call works on that means the same in every
    /// function: a global, or a field of a type.
    fn lock(&self, at: Point, m: &FnModel) -> Option<String> {
        let arg = m.locks.first()?.arg;
        let e = self.program.call(at)?.args.get(arg as usize)?;
        let place = match expr::strip_casts(e) {
            Expr::Addr { e } => Place::of(e),
            e => Place::of(e),
        }?;
        if let Some((record, field)) = place.field() {
            return Some(format!("{record}.{field}"));
        }
        match place.root {
            Root::Global(g) => Some(g.to_string()),
            _ => None,
        }
    }

    /// The volatile flag that decides whether the call at `at` happens, if
    /// ordinary code sets it: the program may use it to mark where the signal
    /// is safe to handle.
    fn guard(&self, at: Point) -> Option<String> {
        let p = self.program;
        let func = p.func(at.func);
        let leads_to_call = |from: u32| {
            let mut seen = HashSet::from([from]);
            let mut todo = vec![from];
            while let Some(b) = todo.pop() {
                if b == at.block {
                    return true;
                }
                let next = successors(&func.blocks[b as usize].term.kind);
                todo.extend(next.into_iter().filter(|s| seen.insert(*s)));
            }
            false
        };
        for b in &func.blocks {
            let next = successors(&b.term.kind);
            let Some(cond) = term_expr(&b.term).filter(|_| next.len() > 1) else {
                continue;
            };
            let mut flags = vec![];
            walk(cond, &mut |e| {
                if let Expr::Var {
                    scope: Scope::Global,
                    name,
                } = e
                {
                    let ty = p.type_of(at.func, e);
                    if ty.is_some_and(|t| t.volatile || t.atomic || t.s.contains("sig_atomic_t")) {
                        flags.push(name);
                    }
                }
            });
            let Some(flag) = flags.into_iter().find(|f| self.set_by_ordinary_code(f)) else {
                continue;
            };
            let leading = next.iter().filter(|b| leads_to_call(**b)).count();
            if leading > 0 && leading < next.len() {
                return Some(short(flag).into());
            }
        }
        None
    }

    fn set_by_ordinary_code(&self, global: &str) -> bool {
        let functions = self.ordinary.iter().map(|f| self.program.func(*f));
        let mut stmts = functions.flat_map(|f| f.blocks.iter().flat_map(|b| &b.stmts));
        stmts.any(|s| match &s.kind {
            StmtKind::Assign {
                dst:
                    Expr::Var {
                        scope: Scope::Global,
                        name,
                    },
                ..
            } => name == global,
            _ => false,
        })
    }
}

/// Signals raised by the program's own faults. The numbers of SIGBUS and
/// SIGUSR1 swap between platforms, so 7 and 10 only count next to SIGSEGV.
fn is_crash(signal: i64) -> bool {
    matches!(signal, 4..=8 | 10 | 11)
}

/// Names for the numbers that are the same on every platform.
fn signal_name(n: i64) -> String {
    let name = match n {
        1 => "SIGHUP",
        2 => "SIGINT",
        3 => "SIGQUIT",
        4 => "SIGILL",
        5 => "SIGTRAP",
        6 => "SIGABRT",
        8 => "SIGFPE",
        11 => "SIGSEGV",
        13 => "SIGPIPE",
        14 => "SIGALRM",
        15 => "SIGTERM",
        n => return format!("signal {n}"),
    };
    name.into()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scan::{analyze, ScanResult};
    use crate::testkit::*;

    fn scan(u: Unit) -> ScanResult {
        let p = Program::new([u], Models::shipped());
        analyze(&p, &[Family::SignalContext])
    }

    fn lib(name: &str, args: Vec<Expr>) -> S {
        call(None, name, args)
    }

    fn handler(id: &str, body: Vec<S>) -> Function {
        func(id, void()).param("s", int_ty()).body(body)
    }

    /// Sets as opaque records and "block" as 0, unlike on macOS, where the C
    /// fixtures may run.
    #[test]
    fn masks_are_followed_with_the_linux_convention() {
        let set = |n| addr(local(n));
        let main = |how| {
            func("main", int_ty())
                .local("m", ty(TyKind::Record, "sigset_t"))
                .body(vec![
                    lib("sigemptyset", vec![set("m")]),
                    lib("sigaddset", vec![set("m"), int(15)]),
                    lib("sigprocmask", vec![int(0), set("m"), set("old")]),
                    lib("signal", vec![int(15), fun("on_term")]),
                    lib("free", vec![Expr::Null]),
                    lib("sigprocmask", vec![int(how), set("old"), Expr::Null]),
                    lib("pause", vec![]),
                    ret(int(0)),
                ])
        };
        let on_term = || handler("on_term", vec![lib("free", vec![Expr::Null])]);
        let r = scan(unit("/p/a.c").with(on_term()).with(main(2)));
        assert_eq!(r.findings.len(), 1);
        assert_eq!(r.findings[0].confidence, 0.2);

        // Restored first, used afterwards.
        let mut late = main(2);
        late.blocks[0].stmts.swap(4, 5);
        let r = scan(unit("/p/a.c").with(on_term()).with(late));
        assert_eq!(r.findings[0].confidence, 1.0);
    }

    #[test]
    fn guessed_calls_give_weak_findings() {
        let u = unit("/p/a.c")
            .with(handler("release", vec![lib("free", vec![Expr::Null])]))
            .with(handler(
                "on_term",
                vec![icall(None, global("hook"), vec![param("s")])],
            ))
            .with(func("main", int_ty()).body(vec![
                lib("signal", vec![int(15), fun("on_term")]),
                lib("unknown", vec![fun("release")]),
                lib("free", vec![Expr::Null]),
                ret(int(0)),
            ]));
        let r = scan(u);
        assert_eq!(r.findings.len(), 1);
        let f = &r.findings[0];
        assert!(f.confidence <= 0.4, "{:?}", f.factors);
        assert!(f.path.iter().any(|e| e.note.contains("guessed")));
    }

    #[test]
    fn unknown_functions_leave_the_assumption_open() {
        let u = unit("/p/a.c")
            .with(handler("on_term", vec![lib("mystery", vec![])]))
            .with(func("main", int_ty()).body(vec![
                lib("signal", vec![int(15), fun("on_term")]),
                ret(int(0)),
            ]));
        let r = scan(u);
        assert!(r.findings.is_empty());
        assert_eq!(r.assumptions[0].status, Status::Unknown);
    }
}
