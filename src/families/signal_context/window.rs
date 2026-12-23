//! When can a signal handler interrupt ordinary code?
//!
//! For every point of the program that ordinary code runs, this finds which
//! handlers are certainly not installed and which signals are certainly
//! blocked. Both are must-facts: anything not understood counts as "the
//! handler can run here".
//!
//! A fact is a set of bits. Inside a function it is kept relative to the
//! caller's ([`Bits`]), so one pass per function gives both its summary and,
//! once callers are known, the facts at each of its calls.

use crate::ir::*;
use crate::program::expr::{const_int, strip_casts};
use crate::program::models::{ContextKind, FnModel, SetOp};
use crate::program::place::clobber;
use crate::program::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Bits known to be set, given those known on entry: `(entry & keep) | set`.
/// The two never overlap.
#[derive(Debug, Clone, Copy, PartialEq)]
struct Bits {
    keep: u64,
    set: u64,
}

impl Bits {
    const SAME: Bits = Bits { keep: !0, set: 0 };
    const NONE: Bits = Bits { keep: 0, set: 0 };

    fn of(set: u64) -> Bits {
        Bits { keep: 0, set }
    }
    fn at(self, entry: u64) -> u64 {
        entry & self.keep | self.set
    }
    fn with(self, bits: u64) -> Bits {
        Bits {
            keep: self.keep & !bits,
            set: self.set | bits,
        }
    }
    fn without(self, bits: u64) -> Bits {
        Bits {
            keep: self.keep & !bits,
            set: self.set & !bits,
        }
    }
    fn or(self, o: Bits) -> Bits {
        let set = self.set | o.set;
        Bits {
            keep: (self.keep | o.keep) & !set,
            set,
        }
    }
    fn and(self, o: Bits) -> Bits {
        let set = self.set & o.set;
        Bits {
            keep: (self.keep | self.set) & (o.keep | o.set) & !set,
            set,
        }
    }
    /// `self` happening after `first`.
    fn after(self, first: Bits) -> Bits {
        Bits {
            keep: first.keep & self.keep,
            set: first.set & self.keep | self.set,
        }
    }
}

/// A signal set: signals certainly in it.
#[derive(Debug, Clone, Copy, PartialEq)]
struct Set {
    bits: Bits,
    /// Nothing else is in it.
    exact: bool,
}

/// What may be given to `signal` as the handler.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Handler {
    Fn(FnRef),
    /// Default, ignore, or whatever was installed before.
    Other,
    /// This parameter of the function being analysed.
    Param(u32),
    Unknown,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Signal {
    Is(i64),
    Param(u32),
    Unknown,
}

/// A call that sets the handler of a signal.
#[derive(Debug, Clone, PartialEq)]
struct Install {
    handlers: Vec<Handler>,
    signal: Signal,
    /// It happens whenever its function runs.
    always: bool,
    /// The library call that does it.
    site: Point,
}

impl Install {
    fn depends_on_caller(&self) -> bool {
        matches!(self.signal, Signal::Param(_))
            || self.handlers.iter().any(|h| matches!(h, Handler::Param(_)))
    }
}

/// Where a known handler is installed.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Installed {
    /// The call that names the handler: the library call or a project wrapper.
    pub at: Point,
    pub signal: Option<i64>,
}

#[derive(Debug, Clone, PartialEq)]
struct Summary {
    away: Bits,
    blocked: Bits,
    /// Installs of a handler or signal the caller chooses.
    installs: Vec<Install>,
}

impl Default for Summary {
    fn default() -> Self {
        Summary {
            away: Bits::SAME,
            blocked: Bits::SAME,
            installs: vec![],
        }
    }
}

#[derive(Clone)]
struct State {
    /// By number in `Flows::pairs`: this handler is not installed for this
    /// signal.
    away: Bits,
    /// By signal number minus one.
    blocked: Bits,
    sets: PlaceMap<Set>,
    handlers: PlaceMap<Vec<Handler>>,
}

impl Domain for State {
    fn join(&mut self, other: &Self) -> bool {
        let (away, blocked) = (self.away.and(other.away), self.blocked.and(other.blocked));
        let mut changed = away != self.away || blocked != self.blocked;
        (self.away, self.blocked) = (away, blocked);
        changed |= self.sets.join_with(&other.sets, |a, b| {
            let (a, b) = (a?, b?);
            Some(Set {
                bits: a.bits.and(b.bits),
                exact: a.exact && a == b,
            })
        });
        changed |= self.handlers.join_with(&other.handlers, |a, b| {
            let mut all = a?.clone();
            all.extend(b?.iter().cloned());
            all.sort_unstable();
            all.dedup();
            Some(all)
        });
        changed
    }

    fn forget(&mut self, var: &Place) {
        self.sets.kill(var);
        self.handlers.kill(var);
    }
}

/// A handler for a signal; `None` if the signal is not known.
type Pair = (FnRef, Option<i64>);

fn bit(n: i64) -> u64 {
    match n {
        1..=64 => 1 << (n - 1),
        _ => 0,
    }
}

struct Flows<'a> {
    program: &'a Program,
    pairs: &'a [Pair],
    /// Handlers registered at each library call, from the call graph.
    registered: &'a HashMap<Point, BTreeSet<FnRef>>,
    /// The integer that means "block" to the masking functions.
    block: i64,
    /// Signal sets in global variables that one function alone fills.
    globals: &'a BTreeMap<Place, Set>,
    avoidable: RefCell<HashMap<(FnIdx, u32), bool>>,
}

/// Analysis of one function given the summaries of its callees.
struct Pass<'a> {
    flows: &'a Flows<'a>,
    summaries: &'a Summaries<Summary>,
}

/// The storage a pointer argument points to.
fn pointee(e: &Expr) -> Option<Place> {
    match strip_casts(e) {
        Expr::Addr { e } => Place::of(e),
        e => Some(Place::of(e)?.then(Proj::Deref)),
    }
}

fn is_function_pointer(t: &Ty) -> bool {
    t.kind == TyKind::Ptr && t.elem.as_ref().is_some_and(|e| e.kind == TyKind::Func)
}

impl<'a> Flows<'a> {
    fn numbers(&self, wanted: impl Fn(&Pair) -> bool) -> u64 {
        let known = self.pairs.iter().take(64).zip(0..);
        known
            .filter(|(p, _)| wanted(p))
            .map(|(_, i)| 1u64 << i)
            .sum()
    }

    fn avoidable(&self, at: Point) -> bool {
        *self
            .avoidable
            .borrow_mut()
            .entry((at.func, at.block))
            .or_insert_with(|| self.program.avoidable(at.func, at.block))
    }

    fn apply(&self, install: &Install, st: &mut State) {
        let mut unknown = false;
        for h in &install.handlers {
            match h {
                Handler::Fn(f) => {
                    let signal = match install.signal {
                        Signal::Is(s) => Some(s),
                        _ => None,
                    };
                    let here = self.numbers(|(g, s)| g == f && *s == signal);
                    st.away = st.away.without(here);
                }
                Handler::Other => {}
                Handler::Param(_) | Handler::Unknown => {
                    unknown = true;
                    if let Some(any) = self.registered.get(&install.site) {
                        let here = self.numbers(|(g, _)| any.contains(g));
                        st.away = st.away.without(here);
                    }
                }
            }
        }
        if let (false, true, Signal::Is(signal)) = (unknown, install.always, install.signal) {
            let replaced = self.numbers(|(g, s)| {
                *s == Some(signal) && !install.handlers.contains(&Handler::Fn(g.clone()))
            });
            st.away = st.away.with(replaced);
        }
    }
}

impl<'a> Pass<'a> {
    fn program(&self) -> &'a Program {
        self.flows.program
    }

    fn handler(&self, f: FnIdx, e: &Expr, st: &State) -> Vec<Handler> {
        match strip_casts(e) {
            Expr::Func { id } => {
                let found = self.program().resolve(f, id);
                found.into_iter().map(Handler::Fn).collect()
            }
            Expr::Addr { e: inner } | Expr::Deref { e: inner }
                if matches!(strip_casts(inner), Expr::Func { .. }) =>
            {
                self.handler(f, inner, st)
            }
            Expr::Null | Expr::Int { .. } => vec![Handler::Other],
            e => Place::of(e)
                .and_then(|p| st.handlers.get(&p).cloned())
                .unwrap_or_else(|| vec![Handler::Unknown]),
        }
    }

    fn signal(&self, f: FnIdx, e: Option<&Expr>) -> Signal {
        let Some(e) = e else { return Signal::Unknown };
        if let Some(n) = const_int(e) {
            return Signal::Is(n);
        }
        match strip_casts(e) {
            Expr::Var {
                scope: Scope::Param,
                name,
            } => self
                .program()
                .param_index(f, name)
                .map_or(Signal::Unknown, Signal::Param),
            _ => Signal::Unknown,
        }
    }

    fn stored_set(&self, p: &Place, st: &State) -> Option<Set> {
        let known = st.sets.get(p).or_else(|| self.flows.globals.get(p));
        known.copied()
    }

    fn set(&self, e: &Expr, st: &State) -> Option<Set> {
        match strip_casts(e) {
            Expr::Int { v } => Some(Set {
                bits: Bits::of(*v as u64),
                exact: true,
            }),
            Expr::Un { op, e } if op == "~" => {
                let inner = self.set(e, st)?;
                // Of an inexact set, nothing is known to be outside.
                (inner.exact && inner.bits.keep == 0).then(|| Set {
                    bits: Bits::of(!inner.bits.set),
                    exact: true,
                })
            }
            Expr::Bin { op, l, r } if op == "|" || op == "&" => {
                let (l, r) = (self.set(l, st), self.set(r, st));
                if op == "&" {
                    let (l, r) = (l?, r?);
                    return Some(Set {
                        bits: l.bits.and(r.bits),
                        exact: l.exact && r.exact,
                    });
                }
                let unknown = Set {
                    bits: Bits::NONE,
                    exact: false,
                };
                let exact = l.zip(r).is_some_and(|(l, r)| l.exact && r.exact);
                let bits = l.or(Some(unknown))?.bits.or(r.unwrap_or(unknown).bits);
                Some(Set { bits, exact })
            }
            e => self.stored_set(&Place::of(e)?, st),
        }
    }

    /// The handler changes a call makes, seen from the function making it.
    fn installs(&self, at: Point, st: &State) -> Vec<Install> {
        let p = self.program();
        let (Some(call), Some(site)) = (p.call(at), p.calls().site(at)) else {
            return vec![];
        };
        let sure = site.callees().count() == 1;
        let mut out = vec![];
        for t in site.callees() {
            if let Some(g) = t.func.def() {
                for i in &self.summaries.get(g).installs {
                    let mut handlers: Vec<Handler> = vec![];
                    for h in &i.handlers {
                        match h {
                            Handler::Param(n) => match call.args.get(*n as usize) {
                                Some(a) => handlers.extend(self.handler(at.func, a, st)),
                                None => handlers.push(Handler::Unknown),
                            },
                            h => handlers.push(h.clone()),
                        }
                    }
                    let signal = match i.signal {
                        Signal::Param(n) => self.signal(at.func, call.args.get(n as usize)),
                        s => s,
                    };
                    out.push(Install {
                        handlers,
                        signal,
                        always: i.always && sure,
                        site: i.site,
                    });
                }
                continue;
            }
            let registers = p.model(&t.func).map_or(&[][..], |m| &m.registers);
            for r in registers
                .iter()
                .filter(|r| r.context == ContextKind::Signal)
            {
                let Some(arg) = call.args.get(r.arg as usize) else {
                    continue;
                };
                let handlers = if r.fields.is_empty() {
                    self.handler(at.func, arg, st)
                } else if const_int(arg) == Some(0) {
                    continue; // Only asks what is installed.
                } else {
                    let whole = pointee(arg);
                    let stored = st.handlers.iter().filter(|(p, _)| {
                        whole.as_ref().is_some_and(|w| p.is_within(w))
                            && (Some(*p) == whole.as_ref()
                                || p.field()
                                    .is_some_and(|(_, n)| r.fields.iter().any(|f| f == n)))
                    });
                    let found: Vec<_> = stored.flat_map(|(_, h)| h.clone()).collect();
                    match found.is_empty() {
                        true => vec![Handler::Unknown],
                        false => found,
                    }
                };
                let signal = r.signal.and_then(|i| call.args.get(i as usize));
                out.push(Install {
                    handlers,
                    signal: self.signal(at.func, signal),
                    always: sure,
                    site: at,
                });
            }
        }
        out
    }

    fn library_call(&self, m: &FnModel, call: &Call, st: &mut State) {
        let arg = |i: u32| call.args.get(i as usize);
        if let Some(op) = m.signal_set {
            let named = |i| arg(i).and_then(const_int).map(bit);
            let place = match op {
                SetOp::Bit => call.dst.and_then(Place::of),
                _ => arg(0).and_then(pointee),
            };
            let Some(place) = place else { return };
            let old = self.stored_set(&place, st).unwrap_or(Set {
                bits: Bits::NONE,
                exact: false,
            });
            let exactly = |bits| Set {
                bits: Bits::of(bits),
                exact: true,
            };
            let new = match (op, named(1)) {
                (SetOp::Empty, _) => exactly(0),
                (SetOp::Fill, _) => exactly(!0),
                (SetOp::Add, Some(b)) => Set {
                    bits: old.bits.with(b),
                    ..old
                },
                (SetOp::Add, None) => Set {
                    exact: false,
                    ..old
                },
                (SetOp::Remove, Some(b)) => Set {
                    bits: old.bits.without(b),
                    ..old
                },
                (SetOp::Remove, None) => Set {
                    bits: Bits::NONE,
                    exact: false,
                },
                (SetOp::Bit, _) => match named(0) {
                    Some(b) => exactly(b),
                    None => return,
                },
            };
            st.sets.set(place, new);
        }
        if let Some(op) = m.signal_mask {
            let before = st.blocked;
            if let Some(set) = arg(op.set).filter(|s| const_int(s) != Some(0)) {
                let value = pointee(set).and_then(|p| self.stored_set(&p, st));
                let how = arg(op.how)
                    .and_then(const_int)
                    .map(|h| h - self.flows.block);
                st.blocked = match (how, value) {
                    (Some(0), Some(s)) => before.or(s.bits),
                    (Some(0), None) => before,
                    (Some(1), Some(s)) if s.exact && s.bits.keep == 0 => before.without(s.bits.set),
                    (Some(2), Some(s)) => s.bits,
                    _ => Bits::NONE,
                };
            }
            if let Some(old) = arg(op.old).filter(|o| const_int(o) != Some(0)) {
                if let Some(p) = pointee(old) {
                    let now = Set {
                        bits: before,
                        exact: false,
                    };
                    st.sets.set(p, now);
                }
            }
        }
        // The previous settings, stored through the remaining pointers.
        for r in &m.registers {
            if r.context == ContextKind::Signal && !r.fields.is_empty() {
                for (a, i) in call.args.iter().zip(0..) {
                    if let (true, Expr::Addr { e }) = (i != r.arg, strip_casts(a)) {
                        if let Some(p) = Place::of(e) {
                            st.handlers.kill(&p);
                            st.handlers.set(p, vec![Handler::Other]);
                        }
                    }
                }
            }
        }
    }

    /// Whether anything in `f` can change the state or fill a signal set.
    fn matters(&self, f: FnIdx) -> bool {
        let sites = self.program().calls().sites_in(f).iter();
        sites
            .flat_map(|s| s.callees())
            .any(|t| match self.summaries.of(&t.func) {
                Some(s) => *s != Summary::default(),
                None => self.program().model(&t.func).is_some_and(|m| {
                    m.signal_mask.is_some()
                        || m.signal_set.is_some()
                        || m.registers.iter().any(|r| r.context == ContextKind::Signal)
                }),
            })
    }

    fn summarize(&self, f: FnIdx) -> Summary {
        if !self.matters(f) {
            return Summary::default();
        }
        let flow = Flow::run(self.program(), f, self);
        let mut out: Option<(Bits, Bits)> = None;
        let mut installs = vec![];
        flow.replay(self.program(), f, self, |at, step, st| match step {
            Step::Stmt(_) => {
                let here = self.installs(at, st).into_iter();
                // Callers see a call as one step, so they must be told what
                // some ways through it leave out. Here the flow knows.
                installs.extend(here.filter(Install::depends_on_caller).map(|mut i| {
                    i.always &= !self.flows.avoidable(at);
                    i
                }));
            }
            Step::Term(t) if matches!(t.kind, TermKind::Return { .. }) => {
                out = Some(match out {
                    Some((a, b)) => (a.and(st.away), b.and(st.blocked)),
                    None => (st.away, st.blocked),
                });
            }
            Step::Term(_) => {}
        });
        // A wrapper calling itself could add more forever.
        installs.truncate(16);
        let (away, blocked) = out.unwrap_or((Bits::SAME, Bits::SAME));
        Summary {
            away,
            blocked,
            installs,
        }
    }
}

impl Analysis for Pass<'_> {
    type State = State;

    fn entry(&self, f: FnIdx) -> State {
        let mut handlers = PlaceMap::default();
        for (p, i) in self.program().func(f).params.iter().zip(0..) {
            if is_function_pointer(&p.ty) {
                let place = Place::var(Root::Param(p.name.as_str().into()));
                handlers.set(place, vec![Handler::Param(i)]);
            }
        }
        State {
            away: Bits::SAME,
            blocked: Bits::SAME,
            sets: PlaceMap::default(),
            handlers,
        }
    }

    fn stmt(&self, at: Point, stmt: &Stmt, st: &mut State) {
        let p = self.program();
        match &stmt.kind {
            StmtKind::Assign { dst, src } => {
                let set = self.set(src, st);
                let handlers = self.handler(at.func, src, st);
                let Some(place) = Place::of(dst) else { return };
                st.sets.kill(&place);
                st.handlers.kill(&place);
                if !place.is_precise() {
                    return;
                }
                if let Some(set) = set {
                    st.sets.set(place.clone(), set);
                }
                let useful = match p.type_of(at.func, dst) {
                    Some(t) => is_function_pointer(t),
                    // A temporary merging `cond ? handler : SIG_IGN`.
                    None => {
                        matches!(place.root, Root::Temp(_))
                            || (handlers.iter())
                                .any(|h| matches!(h, Handler::Fn(_) | Handler::Param(_)))
                    }
                };
                if useful && !handlers.contains(&Handler::Unknown) {
                    st.handlers.set(place, handlers);
                }
            }
            StmtKind::Call { dst, .. } => {
                let (Some(call), Some(site)) = (p.call(at), p.calls().site(at)) else {
                    return;
                };
                let installs = self.installs(at, st);
                let mut effect: Option<(Bits, Bits)> = None;
                let mut described = false;
                for t in site.callees() {
                    let (a, b) = match self.summaries.of(&t.func) {
                        Some(s) => (s.away, s.blocked),
                        None => (Bits::SAME, Bits::SAME),
                    };
                    effect = Some(match effect {
                        Some((x, y)) => (x.and(a), y.and(b)),
                        None => (a, b),
                    });
                    described |= p.model(&t.func).is_some_and(|m| {
                        m.signal_mask.is_some()
                            || m.signal_set.is_some()
                            || m.registers.iter().any(|r| r.context == ContextKind::Signal)
                    });
                }
                if !described {
                    for c in clobber(stmt, site.targets.iter().any(|t| t.func.def().is_some())) {
                        st.sets.kill(&c);
                        st.handlers.kill(&c);
                    }
                }
                let result = dst.as_ref().and_then(Place::of);
                if let Some(d) = &result {
                    st.sets.kill(d);
                    st.handlers.kill(d);
                }
                if let Some((away, blocked)) = effect {
                    st.away = away.after(st.away);
                    st.blocked = blocked.after(st.blocked);
                }
                for t in site.callees() {
                    if let Some(m) = p.model(&t.func) {
                        self.library_call(m, &call, st);
                    }
                }
                for i in installs.iter().filter(|i| !i.depends_on_caller()) {
                    self.flows.apply(i, st);
                }
                // `signal` and its wrappers return the previous handler.
                let returns_handler = site
                    .callees()
                    .any(|t| p.return_type(&t.func).is_some_and(is_function_pointer));
                if let (Some(d), true, false) = (result, returns_handler, installs.is_empty()) {
                    st.handlers.set(d, vec![Handler::Other]);
                }
            }
            StmtKind::Uninit { .. } | StmtKind::Opaque { .. } => {}
        }
    }
}

/// When each handler can run.
pub(super) struct Windows {
    pairs: Vec<Pair>,
    /// Calls with a tracked, named handler.
    pub installed: BTreeMap<FnRef, Vec<Installed>>,
    /// (away, blocked) just before each call ordinary code makes.
    states: HashMap<Point, (u64, u64)>,
}

impl Windows {
    /// `ordinary` says which functions run outside signal handlers.
    pub fn new(program: &Program, ordinary: &BTreeSet<FnIdx>) -> Windows {
        let mut registered: HashMap<Point, BTreeSet<FnRef>> = HashMap::new();
        for r in program.calls().registrations(ContextKind::Signal) {
            let here = registered.entry(r.at).or_default();
            here.insert(r.handler.clone());
        }
        let mut out = Windows {
            pairs: vec![],
            installed: BTreeMap::new(),
            states: HashMap::new(),
        };
        if registered.is_empty() {
            return out;
        }
        let block = first_mask_operation(program);
        // The first round learns which handlers serve which signals; the
        // second one can then tell what replaces what.
        let none = BTreeMap::new();
        let flows = Flows {
            program,
            pairs: &[],
            registered: &registered,
            block,
            globals: &none,
            avoidable: RefCell::default(),
        };
        let globals;
        (out.installed, globals) = learn(&flows);
        let mut pairs: BTreeSet<Pair> = BTreeSet::new();
        for (f, at) in &out.installed {
            pairs.extend(at.iter().map(|i| (f.clone(), i.signal)));
        }
        for r in program.calls().registrations(ContextKind::Signal) {
            if !out.installed.contains_key(&r.handler) {
                pairs.insert((r.handler.clone(), None));
            }
        }
        out.pairs = pairs.into_iter().collect();
        let flows = Flows {
            pairs: &out.pairs,
            globals: &globals,
            ..flows
        };
        out.states = states(&flows, ordinary);
        out
    }

    /// Whether `handler` may run while ordinary code is inside the call `at`.
    pub fn open(&self, handler: &FnRef, at: Point) -> bool {
        let Some(&(away, blocked)) = self.states.get(&at) else {
            return false; // Never executed.
        };
        let pairs = self.pairs.iter().zip(0u32..);
        pairs.filter(|((h, _), _)| h == handler).any(|((_, s), i)| {
            let gone = i < 64 && away & (1 << i) != 0;
            let held = match s {
                Some(s) => blocked & bit(*s) != 0,
                None => blocked == !0,
            };
            !gone && !held
        })
    }
}

/// Which convention the program's headers use for the first argument of
/// `sigprocmask`: 0, 1, 2 (Linux) or 1, 2, 3 (BSD, macOS).
fn first_mask_operation(p: &Program) -> i64 {
    let mut guess = 0;
    for site in p.functions().flat_map(|(f, _)| p.calls().sites_in(f)) {
        let ops = site
            .callees()
            .filter_map(|t| p.model(&t.func)?.signal_mask.as_ref());
        for op in ops {
            let args = p.call(site.at).expect("sites are calls").args;
            let set = args.get(op.set as usize);
            let Some(set) = set.filter(|s| const_int(s) != Some(0)) else {
                continue;
            };
            match args.get(op.how as usize).and_then(const_int) {
                Some(0) => return 0,
                Some(3) => return 1,
                _ => {}
            }
            // Where sets are plain integers, counting starts at 1.
            let target = match strip_casts(set) {
                Expr::Addr { e } => p.type_of(site.at.func, e),
                e => p.type_of(site.at.func, e).and_then(|t| t.elem.as_deref()),
            };
            if target.is_some_and(|t| t.kind == TyKind::Int) {
                guess = 1;
            }
        }
    }
    guess
}

type Installs = BTreeMap<FnRef, Vec<Installed>>;

/// Finds where each handler is installed, and what global signal sets hold.
fn learn(flows: &Flows) -> (Installs, BTreeMap<Place, Set>) {
    let program = flows.program;
    let summaries = summarize(program, |f, done| {
        let summaries = done;
        Pass { flows, summaries }.summarize(f)
    });
    let pass = Pass {
        flows,
        summaries: &summaries,
    };
    let mut out = Installs::new();
    // `None` once a second function, or an unclear value, is involved.
    let mut globals: BTreeMap<Place, Option<Set>> = BTreeMap::new();
    for (f, _) in program.functions().filter(|(f, _)| pass.matters(*f)) {
        let flow = Flow::run(program, f, &pass);
        let mut filled: BTreeMap<Place, Option<Set>> = BTreeMap::new();
        flow.replay(program, f, &pass, |at, step, st| {
            if let Step::Term(Term {
                kind: TermKind::Return { .. },
                ..
            }) = step
            {
                for (p, set) in st.sets.iter().filter(|(p, _)| p.is_global()) {
                    let now = Some(*set).filter(|s| s.bits.keep == 0);
                    let old = filled.entry(p.clone()).or_insert(now);
                    if *old != now {
                        *old = None;
                    }
                }
            }
            for i in pass.installs(at, st) {
                // The callers say which signal, if there are any.
                if matches!(i.signal, Signal::Param(_))
                    && !program.calls().callers(&FnRef::Def(f)).is_empty()
                {
                    continue;
                }
                let signal = match i.signal {
                    Signal::Is(s) => Some(s),
                    _ => None,
                };
                for h in i.handlers {
                    if let Handler::Fn(h) = h {
                        out.entry(h).or_default().push(Installed { at, signal });
                    }
                }
            }
        });
        for (p, set) in filled {
            globals.entry(p).and_modify(|g| *g = None).or_insert(set);
        }
    }
    let known = globals.into_iter().filter_map(|(p, s)| Some((p, s?)));
    (out, known.collect())
}

/// Runs the facts through the program from its entry points.
fn states(flows: &Flows, ordinary: &BTreeSet<FnIdx>) -> HashMap<Point, (u64, u64)> {
    let program = flows.program;
    let summaries = summarize(program, |f, done| {
        let summaries = done;
        Pass { flows, summaries }.summarize(f)
    });
    let pass = Pass {
        flows,
        summaries: &summaries,
    };
    // Per function: the facts at each call, relative to its entry.
    let mut calls: BTreeMap<FnIdx, Vec<(Point, Bits, Bits)>> = BTreeMap::new();
    for &f in ordinary {
        let mut here = vec![];
        if pass.matters(f) {
            let flow = Flow::run(program, f, &pass);
            flow.replay(program, f, &pass, |at, _, st| {
                if program.calls().site(at).is_some() {
                    here.push((at, st.away, st.blocked));
                }
            });
        } else {
            let sites = super::live_sites(program, f);
            here.extend(sites.into_iter().map(|at| (at, Bits::SAME, Bits::SAME)));
        }
        calls.insert(f, here);
    }

    let mut entry: BTreeMap<FnIdx, (u64, u64)> = BTreeMap::new();
    for &f in ordinary {
        let func = program.func(f);
        let called = program.calls().callers(&FnRef::Def(f)).iter().any(|at| {
            let site = program.calls().site(*at).expect("callers are sites");
            ordinary.contains(&at.func)
                && site
                    .targets
                    .iter()
                    .any(|t| t.func == FnRef::Def(f) && t.via != Via::Signature)
        });
        if func.name == "main" && !func.internal {
            entry.insert(f, (!0, 0)); // Nothing is installed yet.
        } else if !called {
            entry.insert(f, (0, 0));
        }
    }
    let mut todo: BTreeSet<FnIdx> = entry.keys().copied().collect();
    while let Some(f) = todo.pop_first() {
        let (away, blocked) = entry[&f];
        for (at, a, b) in &calls[&f] {
            let site = program.calls().site(*at).expect("recorded calls are sites");
            for t in site.targets.iter().filter(|t| t.via != Via::Signature) {
                let Some(g) = t.func.def() else { continue };
                let now = (a.at(away), b.at(blocked));
                let new = match entry.get(&g) {
                    Some(old) => (old.0 & now.0, old.1 & now.1),
                    None => now,
                };
                if entry.insert(g, new) != Some(new) {
                    todo.insert(g);
                }
            }
        }
    }
    let mut out = HashMap::new();
    for (f, here) in calls {
        // Functions only called from dead code or from each other.
        let (away, blocked) = entry.get(&f).copied().unwrap_or((0, 0));
        out.extend(
            here.into_iter()
                .map(|(at, a, b)| (at, (a.at(away), b.at(blocked)))),
        );
    }
    out
}
