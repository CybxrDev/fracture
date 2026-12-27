//! Who calls whom, including through function pointers and registrations.

use super::expr::{strip_casts, walk};
use super::models::ContextKind;
use super::{FnIdx, Place, Point, Program, ProgramSet, Root};
use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

/// A function that can be called: defined in the program, or a library
/// function known only by name.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum FnRef {
    Def(FnIdx),
    Lib(Name),
}

impl FnRef {
    pub fn def(&self) -> Option<FnIdx> {
        match self {
            FnRef::Def(f) => Some(*f),
            FnRef::Lib(_) => None,
        }
    }
}

/// How a call target was found.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Via {
    /// Called by name. There can be several such targets if several programs
    /// share the call and each defines the name its own way.
    Direct,
    /// Called by name, but one program seems to define it several times.
    Ambiguous,
    /// Through a function pointer whose stored functions were tracked:
    /// record fields, tables, variables, arguments, return values.
    Pointer,
    /// Through a function pointer, guessed from the number and kind of
    /// arguments among functions whose address is taken.
    Signature,
    /// Called back by a library function that received it as an argument
    /// (`qsort`). The call's arguments are *not* this target's arguments.
    Callback,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Target {
    pub func: FnRef,
    pub via: Via,
    /// 1.0 for direct calls. Multiply into findings that rely on this edge.
    pub confidence: f64,
    /// The programs in which this call goes there. A chain of calls only
    /// exists in programs all its steps share.
    pub programs: ProgramSet,
}

/// A call statement with everything it may call. `targets` is empty when a
/// function pointer could not be resolved at all.
#[derive(Debug, Clone)]
pub struct CallSite {
    pub at: Point,
    pub targets: Vec<Target>,
}

impl CallSite {
    /// Targets that receive this call's arguments and produce its result:
    /// all but callbacks. This is what argument and return facts flow through.
    pub fn callees(&self) -> impl Iterator<Item = &Target> {
        self.targets.iter().filter(|t| t.via != Via::Callback)
    }

    pub(super) fn may_return(&self, returns: impl Fn(&FnRef) -> bool) -> bool {
        let mut callees = self.callees().peekable();
        callees.peek().is_none() || callees.any(|t| t.via == Via::Signature || returns(&t.func))
    }
}

/// A function handed to a library function to run later in another context,
/// as described by a model's `registers`. Wrappers need no special care:
/// functions passed to a wrapper's parameter are followed into the library
/// call, so `at` is inside the wrapper and [`mentions`](CallGraph::mentions)
/// says where the handler was named.
#[derive(Debug, Clone)]
pub struct Registration {
    pub context: ContextKind,
    pub handler: FnRef,
    /// The library call that registers it.
    pub at: Point,
    /// Index of that call's argument passed on to the handler, if any.
    pub data: Option<u32>,
    /// Index of that call's argument holding the signal number, if any.
    pub signal: Option<u32>,
}

#[derive(Debug, Default)]
pub struct CallGraph {
    sites: Vec<Vec<CallSite>>,
    callers: HashMap<FnRef, Vec<Point>>,
    registrations: Vec<Registration>,
    mentions: HashMap<FnRef, Vec<Point>>,
    bottom_up: Vec<Vec<FnIdx>>,
}

impl CallGraph {
    /// Call sites in a function, ordered by block and statement.
    pub fn sites_in(&self, f: FnIdx) -> &[CallSite] {
        self.sites.get(f.0 as usize).map_or(&[], |v| v)
    }

    /// The call site at a point, if that statement is a call.
    pub fn site(&self, at: Point) -> Option<&CallSite> {
        let sites = self.sites_in(at.func);
        let i = sites.binary_search_by_key(&at, |s| s.at).ok()?;
        Some(&sites[i])
    }

    /// Points that may call `f`, by any [`Via`]. Works for library functions.
    pub fn callers(&self, f: &FnRef) -> &[Point] {
        self.callers.get(f).map_or(&[], |v| v)
    }

    /// Signal handlers, thread entry points and exit handlers.
    pub fn registrations(&self, context: ContextKind) -> impl Iterator<Item = &Registration> {
        self.registrations
            .iter()
            .filter(move |r| r.context == context)
    }

    /// Where a function's address is taken inside function bodies.
    pub fn mentions(&self, f: &FnRef) -> &[Point] {
        self.mentions.get(f).map_or(&[], |v| v)
    }

    /// Strongly connected components, callees before callers. Components with
    /// several functions (or a self-call) are recursive. Registered handlers
    /// are not calls and add no edges.
    pub fn bottom_up(&self) -> &[Vec<FnIdx>] {
        &self.bottom_up
    }

    /// Breadth-first search over calls from `start`. `follow` decides whether
    /// to take an edge (for example, to skip [`Via::Signature`]). Every path
    /// found is possible within one program.
    pub fn reach(&self, start: FnIdx, mut follow: impl FnMut(&CallSite, &Target) -> bool) -> Reach {
        let mut reach = Reach {
            start,
            steps: BTreeMap::new(),
        };
        let mut todo = VecDeque::from([start]);
        while let Some(f) = todo.pop_front() {
            for site in self.sites_in(f) {
                for t in &site.targets {
                    if t.func == FnRef::Def(start)
                        || reach.steps.contains_key(&t.func)
                        || !follow(site, t)
                    {
                        continue;
                    }
                    let programs = match reach.steps.get(&FnRef::Def(f)) {
                        Some((_, _, so_far)) => so_far.intersect(&t.programs),
                        None => t.programs.clone(),
                    };
                    if programs.is_empty() {
                        continue;
                    }
                    let step = (site.at, t.confidence, programs);
                    reach.steps.insert(t.func.clone(), step);
                    todo.extend(t.func.def());
                }
            }
        }
        reach
    }
}

/// Everything reachable from one function, with a shortest path to each.
#[derive(Debug, Clone)]
pub struct Reach {
    pub start: FnIdx,
    /// The call that leads there, its confidence, and the programs in which
    /// the whole path exists.
    steps: BTreeMap<FnRef, (Point, f64, ProgramSet)>,
}

impl Reach {
    /// Reached functions, `start` excluded, in a deterministic order.
    pub fn functions(&self) -> impl Iterator<Item = &FnRef> {
        self.steps.keys()
    }

    pub fn contains(&self, f: &FnRef) -> bool {
        *f == FnRef::Def(self.start) || self.steps.contains_key(f)
    }

    /// The calls leading from `start` to `f`, outermost first, and the product
    /// of their confidences.
    pub fn path_to(&self, f: &FnRef) -> Option<(Vec<Point>, f64)> {
        let (mut path, mut confidence) = (vec![], 1.0);
        let mut cur = f.clone();
        while cur != FnRef::Def(self.start) {
            let (at, c, _) = self.steps.get(&cur)?;
            path.push(*at);
            confidence *= c;
            cur = FnRef::Def(at.func);
        }
        path.reverse();
        Some((path, confidence))
    }
}

/// Something that can hold a function pointer. Fields are shared by all
/// objects of a record type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Slot<'a> {
    Field(&'a str, &'a str),
    Global(&'a str),
    Local(FnIdx, &'a str),
    Param(FnIdx, u32),
    Return(FnIdx),
}

/// Flow-insensitive propagation of functions between slots.
struct Slots<'a> {
    p: &'a Program,
    ids: HashMap<Slot<'a>, u32>,
    holds: Vec<BTreeSet<FnRef>>,
    flows_to: Vec<Vec<u32>>,
    dirty: Vec<u32>,
}

impl<'a> Slots<'a> {
    fn id(&mut self, s: Slot<'a>) -> u32 {
        let next = self.holds.len() as u32;
        let id = *self.ids.entry(s).or_insert(next);
        if id == next {
            self.holds.push(BTreeSet::new());
            self.flows_to.push(vec![]);
        }
        id
    }

    fn of(&self, f: FnIdx, e: &'a Expr) -> Option<Slot<'a>> {
        match e {
            Expr::Cast { e, .. } | Expr::Deref { e } | Expr::Addr { e } => self.of(f, e),
            Expr::Index { base, .. } => self.of(f, base),
            Expr::Field { record, name, .. } => Some(Slot::Field(record, name)),
            Expr::Var {
                scope: Scope::Global,
                name,
            } => Some(Slot::Global(name)),
            Expr::Var {
                scope: Scope::Param,
                name,
            } => Some(Slot::Param(f, self.p.param_index(f, name)?)),
            Expr::Var { name, .. } => Some(Slot::Local(f, name)),
            _ => None,
        }
    }

    fn put(&mut self, to: Slot<'a>, func: FnRef) {
        let id = self.id(to);
        if self.holds[id as usize].insert(func) {
            self.dirty.push(id);
        }
    }

    /// `to = e`, evaluated in `f`.
    fn assign(&mut self, f: FnIdx, to: Slot<'a>, e: &'a Expr) {
        for func in self.functions_in(f, e) {
            self.put(to, func);
        }
        if let Some(from) = self.of(f, e) {
            self.link(from, to);
        }
    }

    fn link(&mut self, from: Slot<'a>, to: Slot<'a>) {
        let (from, to) = (self.id(from), self.id(to));
        if from != to && !self.flows_to[from as usize].contains(&to) {
            self.flows_to[from as usize].push(to);
            self.dirty.push(from);
        }
    }

    /// Functions named directly by `e`: `f`, `&f`, `(cast)f`.
    fn functions_in(&self, f: FnIdx, e: &Expr) -> Vec<FnRef> {
        match e {
            Expr::Func { id } => self.p.resolve(f, id),
            Expr::Cast { e, .. } | Expr::Addr { e } | Expr::Deref { e } => self.functions_in(f, e),
            _ => vec![],
        }
    }

    fn settle(&mut self) {
        while let Some(from) = self.dirty.pop() {
            for to in self.flows_to[from as usize].clone() {
                let new: Vec<_> = self.holds[from as usize]
                    .difference(&self.holds[to as usize])
                    .cloned()
                    .collect();
                if !new.is_empty() {
                    self.holds[to as usize].extend(new);
                    self.dirty.push(to);
                }
            }
        }
    }

    /// Everything `e` may evaluate to, as functions.
    fn values(&self, f: FnIdx, e: &'a Expr) -> BTreeSet<FnRef> {
        let mut out: BTreeSet<_> = self.functions_in(f, e).into_iter().collect();
        if let Some(id) = self.of(f, e).and_then(|s| self.ids.get(&s)) {
            out.extend(self.holds[*id as usize].iter().cloned());
        }
        out
    }

    /// Binds a call's arguments and result to a defined target.
    fn bind(&mut self, at: Point, target: FnIdx) {
        let p = self.p;
        let call = p.call(at).expect("bind is given calls");
        for (i, a) in call
            .args
            .iter()
            .enumerate()
            .take(p.func(target).params.len())
        {
            self.assign(at.func, Slot::Param(target, i as u32), a);
        }
        if let Some(dst) = call.dst.and_then(|d| self.of(at.func, d)) {
            self.link(Slot::Return(target), dst);
        }
    }
}

pub(super) fn build(p: &Program) -> CallGraph {
    let mut slots = Slots {
        p,
        ids: HashMap::new(),
        holds: vec![],
        flows_to: vec![],
        dirty: vec![],
    };
    let mut sites: Vec<Vec<CallSite>> = vec![];
    let mut mentions: HashMap<FnRef, Vec<Point>> = HashMap::new();
    let mut taken: BTreeSet<FnRef> = BTreeSet::new();

    for g in p.globals() {
        for i in &g.init_funcs {
            let slot = match (&i.record, &i.field) {
                (Some(r), Some(f)) => Slot::Field(r, f),
                _ => Slot::Global(&g.id),
            };
            for f in p.resolve_anywhere(&i.func) {
                taken.insert(f.clone());
                slots.put(slot, f);
            }
        }
    }

    // Direct calls and assignments.
    for (f, func) in p.functions() {
        let mut here = vec![];
        for b in &func.blocks {
            for (i, s) in b.stmts.iter().enumerate() {
                let at = Point {
                    func: f,
                    block: b.id,
                    stmt: i as u32,
                };
                for e in super::expr::stmt_exprs(s) {
                    note_mentions(p, at, e, &mut mentions);
                }
                match &s.kind {
                    StmtKind::Assign { dst, src } => {
                        if let Some(to) = slots.of(f, dst) {
                            slots.assign(f, to, src);
                        }
                    }
                    StmtKind::Call { callee, .. } => {
                        let targets = match callee {
                            Callee::Direct { func } => by_name(p, f, func),
                            // `(*f)()` or `(&f)()` on a function by name.
                            Callee::Indirect { expr } => match strip_casts(expr) {
                                Expr::Func { id } => by_name(p, f, id),
                                _ => vec![],
                            },
                        };
                        for t in &targets {
                            if let FnRef::Def(g) = t.func {
                                slots.bind(at, g);
                            }
                        }
                        here.push(CallSite { at, targets });
                    }
                    _ => {}
                }
            }
            if let TermKind::Return { value: Some(e) } = &b.term.kind {
                let at = Point {
                    func: f,
                    block: b.id,
                    stmt: b.stmts.len() as u32,
                };
                note_mentions(p, at, e, &mut mentions);
                slots.assign(f, Slot::Return(f), e);
            }
        }
        here.sort_by_key(|s| s.at);
        sites.push(here);
    }
    taken.extend(mentions.keys().cloned());
    slots.settle();

    // Function pointers. Each resolved call can feed new functions to others,
    // so repeat until nothing changes (or enough).
    for _ in 0..8 {
        let mut changed = false;
        for site in sites.iter_mut().flatten() {
            let call = p.call(site.at).expect("sites are calls");
            let Callee::Indirect { expr } = call.callee else {
                continue;
            };
            for func in slots.values(site.at.func, expr) {
                let programs = p.shared_programs(site.at.func, &func);
                if accepts(p, &func, call.args.len())
                    && !programs.is_empty()
                    && !site.targets.iter().any(|t| t.func == func)
                {
                    if let FnRef::Def(g) = func {
                        slots.bind(site.at, g);
                    }
                    site.targets.push(Target {
                        func,
                        via: Via::Pointer,
                        confidence: 0.9,
                        programs,
                    });
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
        slots.settle();
    }

    let mut registrations = vec![];
    for site in sites.iter_mut().flatten() {
        let call = p.call(site.at).expect("sites are calls");
        if site.targets.is_empty() {
            site.targets = by_signature(p, site.at.func, &call, &taken);
        }
        let models: Vec<_> = site
            .targets
            .iter()
            .filter_map(|t| p.model(&t.func))
            .collect();
        let here = |f: &FnRef| !p.shared_programs(site.at.func, f).is_empty();
        let mut callbacks = BTreeSet::new();
        for m in models {
            for &i in &m.callbacks {
                if let Some(a) = call.args.get(i as usize) {
                    callbacks.extend(slots.values(site.at.func, a));
                }
            }
            for r in &m.registers {
                let Some(a) = call.args.get(r.arg as usize) else {
                    continue;
                };
                let handlers = if r.fields.is_empty() {
                    slots.values(site.at.func, a)
                } else {
                    stored_in_fields(&slots, site.at.func, a, &r.fields)
                };
                let handlers = handlers.into_iter().filter(here);
                registrations.extend(handlers.map(|handler| Registration {
                    context: r.context,
                    handler,
                    at: site.at,
                    data: r.data,
                    signal: r.signal,
                }));
            }
        }
        site.targets
            .extend(callbacks.into_iter().filter(here).map(|func| Target {
                programs: p.shared_programs(site.at.func, &func),
                func,
                via: Via::Callback,
                confidence: 0.95,
            }));
    }

    let mut callers: HashMap<FnRef, Vec<Point>> = HashMap::new();
    for site in sites.iter().flatten() {
        for t in &site.targets {
            callers.entry(t.func.clone()).or_default().push(site.at);
        }
    }
    let bottom_up = components(&sites);
    CallGraph {
        sites,
        callers,
        registrations,
        mentions,
        bottom_up,
    }
}

fn by_name(p: &Program, from: FnIdx, id: &str) -> Vec<Target> {
    let found = p.resolve(from, id);
    let programs: Vec<_> = found.iter().map(|f| p.shared_programs(from, f)).collect();
    // Of the versions of one function, each is certain: the call is compiled as
    // often as they are, and goes to every one of them.
    let place = |i: usize| found[i].def().map(|f| &p.func(f).loc.file);
    // Certain if in each program only one can be meant.
    let clash = |i: usize| {
        let others = programs.iter().enumerate();
        let mut others = others.filter(|(j, _)| place(*j) != place(i));
        found.len() > 1 && (programs[i].is_empty() || others.any(|(_, o)| o.meets(&programs[i])))
    };
    let target = |(i, func): (usize, &FnRef)| {
        let (via, confidence) = match clash(i) {
            false => (Via::Direct, 1.0),
            true => (Via::Ambiguous, 0.8),
        };
        Target {
            func: func.clone(),
            via,
            confidence,
            programs: programs[i].clone(),
        }
    };
    found.iter().enumerate().map(target).collect()
}

fn note_mentions(p: &Program, at: Point, e: &Expr, out: &mut HashMap<FnRef, Vec<Point>>) {
    walk(e, &mut |e| {
        if let Expr::Func { id } = e {
            for f in p.resolve(at.func, id) {
                let points = out.entry(f).or_default();
                if points.last() != Some(&at) {
                    points.push(at);
                }
            }
        }
    });
}

/// Functions stored in any of `fields` of the structure `arg` points to: by
/// `f` or its initialiser if that is visible, else in any structure within
/// `f`, else anywhere.
fn stored_in_fields<'a>(
    slots: &Slots<'a>,
    f: FnIdx,
    arg: &Expr,
    fields: &[String],
) -> BTreeSet<FnRef> {
    let is_one = |name: &str| fields.iter().any(|x| x == name);
    let root = |e: &Expr| match strip_casts(e) {
        Expr::Addr { e } => Place::of(e).map(|p| p.root),
        e => Place::of(e).map(|p| p.root),
    };
    let mut out = BTreeSet::new();
    let mut found = false;
    let p: &'a Program = slots.p;
    let target = root(arg);
    let mut own = BTreeSet::new();
    let mut own_found = false;
    if let Some(Root::Global(g)) = &target {
        for i in p.global(g).iter().flat_map(|g| &g.init_funcs) {
            if i.field.as_deref().is_some_and(is_one) {
                own_found = true;
                own.extend(p.resolve_anywhere(&i.func));
            }
        }
    }
    for s in p.func(f).blocks.iter().flat_map(|b| &b.stmts) {
        let StmtKind::Assign { dst, src } = &s.kind else {
            continue;
        };
        if matches!(dst, Expr::Field { name, .. } if is_one(name)) {
            let values = slots.values(f, src);
            if target.is_some() && root(dst) == target {
                own_found = true;
                own.extend(values.iter().cloned());
            }
            found = true;
            out.extend(values);
        }
    }
    if own_found {
        return own;
    }
    if !found {
        for (slot, id) in &slots.ids {
            if matches!(slot, Slot::Field(_, name) if is_one(name)) {
                out.extend(slots.holds[*id as usize].iter().cloned());
            }
        }
    }
    out
}

fn accepts(p: &Program, f: &FnRef, args: usize) -> bool {
    match f {
        FnRef::Def(f) => {
            let f = p.func(*f);
            f.params.len() == args || f.variadic && f.params.len() <= args
        }
        FnRef::Lib(n) => p
            .decl(n)
            .is_none_or(|d| d.params.len() == args || d.variadic && d.params.len() <= args),
    }
}

/// Guesses targets of an unresolved function pointer. Gives up when so many
/// functions fit that the answer would say nothing.
fn by_signature(
    p: &Program,
    from: FnIdx,
    call: &super::Call,
    taken: &BTreeSet<FnRef>,
) -> Vec<Target> {
    let Callee::Indirect { .. } = call.callee else {
        return vec![];
    };
    let fits = |f: &&FnRef| {
        let FnRef::Def(g) = f else { return false };
        let g = p.func(*g);
        g.params.len() == call.args.len()
            && !g.variadic
            && (call.dst.is_none() || g.ret.kind != TyKind::Void)
            && g.params.iter().zip(call.args).all(|(param, a)| {
                let arg = match strip_casts(a) {
                    Expr::Addr { .. } | Expr::Str { .. } | Expr::Null => Some(TyKind::Ptr),
                    Expr::Int { .. } => Some(TyKind::Int),
                    a => p.type_of(from, a).map(|t| t.kind),
                };
                match arg {
                    Some(TyKind::Ptr | TyKind::Array) => param.ty.kind == TyKind::Ptr,
                    Some(TyKind::Int) => param.ty.kind != TyKind::Record,
                    Some(TyKind::Record) => param.ty.kind == TyKind::Record,
                    _ => true,
                }
            })
    };
    let mut fitting: Vec<_> = taken.iter().filter(fits).collect();
    if fitting.len() > 16 {
        return vec![];
    }
    // Being in the same program does not make a common signature telling, so
    // the others only leave after the count.
    fitting.retain(|f| !p.shared_programs(from, f).is_empty());
    let confidence = match fitting.len() {
        0..=4 => 0.4,
        _ => 0.2,
    };
    fitting
        .into_iter()
        .map(|f| Target {
            func: f.clone(),
            programs: p.shared_programs(from, f),
            via: Via::Signature,
            confidence,
        })
        .collect()
}

/// Tarjan's algorithm without recursion. Components come out callees first.
fn components(sites: &[Vec<CallSite>]) -> Vec<Vec<FnIdx>> {
    const NEW: u32 = u32::MAX;
    let callees: Vec<Vec<u32>> = sites
        .iter()
        .map(|s| {
            let defs = s
                .iter()
                .flat_map(|s| &s.targets)
                .filter_map(|t| t.func.def());
            defs.map(|f| f.0)
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect()
        })
        .collect();
    let n = sites.len();
    let (mut index, mut low) = (vec![NEW; n], vec![0u32; n]);
    let mut on_stack: HashSet<u32> = HashSet::new();
    let (mut stack, mut out, mut counter) = (vec![], vec![], 0);
    for start in 0..n as u32 {
        if index[start as usize] != NEW {
            continue;
        }
        let mut frames = vec![(start, 0usize)];
        while let Some((v, next)) = frames.last_mut() {
            let v = *v;
            if *next == 0 {
                index[v as usize] = counter;
                low[v as usize] = counter;
                counter += 1;
                stack.push(v);
                on_stack.insert(v);
            }
            if let Some(&w) = callees[v as usize].get(*next) {
                *next += 1;
                if index[w as usize] == NEW {
                    frames.push((w, 0));
                } else if on_stack.contains(&w) {
                    low[v as usize] = low[v as usize].min(index[w as usize]);
                }
                continue;
            }
            frames.pop();
            if let Some((parent, _)) = frames.last() {
                low[*parent as usize] = low[*parent as usize].min(low[v as usize]);
            }
            if low[v as usize] == index[v as usize] {
                let mut scc = vec![];
                loop {
                    let w = stack.pop().expect("v is on the stack");
                    on_stack.remove(&w);
                    scc.push(FnIdx(w));
                    if w == v {
                        break;
                    }
                }
                scc.sort();
                out.push(scc);
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::Models;
    use crate::testkit::*;

    fn targets(p: &Program, f: &str) -> Vec<(String, Via)> {
        p.calls().sites_in(p.find(f).unwrap())[0]
            .targets
            .iter()
            .map(|t| (p.name(&t.func).to_string(), t.via))
            .collect()
    }

    fn leaf(id: &str) -> Function {
        func(id, void()).param("x", int_ty()).body(vec![ret_void()])
    }

    #[test]
    fn resolves_tables_fields_variables_and_arguments() {
        let ops = InitFunc {
            record: Some("ops".into()),
            field: Some("run".into()),
            func: "from_table".into(),
        };
        let u = unit("/p/a.c")
            .with_global("the_ops", ty(TyKind::Record, "struct ops"), vec![ops])
            .with(leaf("from_table"))
            .with(leaf("assigned"))
            .with(leaf("passed"))
            .with(leaf("returned"))
            .with(func("by_field", void()).param("o", ptr()).body(vec![icall(
                None,
                arrow(param("o"), "ops", "run"),
                vec![int(1)],
            )]))
            .with(func("by_var", void()).body(vec![
                if_(global("g"), vec![set(local("fp"), fun("assigned"))], vec![]),
                icall(None, deref(local("fp")), vec![int(1)]),
            ]))
            .with(func("apply", void()).param("cb", ptr()).body(vec![icall(
                None,
                param("cb"),
                vec![int(1)],
            )]))
            .with(func("user", void()).body(vec![call(None, "apply", vec![fun("passed")])]))
            .with(func("pick", ptr()).body(vec![ret(fun("returned"))]))
            .with(func("by_ret", void()).body(vec![
                call(Some(temp("%1")), "pick", vec![]),
                icall(None, temp("%1"), vec![int(1)]),
            ]));
        let p = Program::new([u], Models::default());
        assert_eq!(
            targets(&p, "by_field"),
            [("from_table".into(), Via::Pointer)]
        );
        assert_eq!(targets(&p, "by_var"), [("assigned".into(), Via::Pointer)]);
        assert_eq!(targets(&p, "apply"), [("passed".into(), Via::Pointer)]);
        let f = p.find("by_ret").unwrap();
        let t = &p.calls().sites_in(f)[1].targets[0];
        assert_eq!(p.name(&t.func), "returned");
    }

    #[test]
    fn falls_back_to_signatures_with_low_confidence() {
        let u = unit("/p/a.c")
            .with(leaf("fits"))
            .with(func("wrong_arity", void()).body(vec![ret_void()]))
            .with(func("take", void()).body(vec![call(
                None,
                "unknown",
                vec![fun("fits"), fun("wrong_arity")],
            )]))
            .with(func("f", void()).param("h", ptr()).body(vec![icall(
                None,
                param("h"),
                vec![int(3)],
            )]));
        let p = Program::new([u], Models::default());
        assert_eq!(targets(&p, "f"), [("fits".into(), Via::Signature)]);
        assert!(p.calls().sites_in(p.find("f").unwrap())[0].targets[0].confidence < 0.5);
    }

    #[test]
    fn registrations_follow_wrappers_and_structures() {
        let u = unit("/p/a.c")
            .with(leaf("on_alarm"))
            .with(leaf("worker"))
            .with(leaf("compare"))
            .with(
                func("my_signal", void())
                    .param("s", int_ty())
                    .param("h", ptr())
                    .body(vec![
                        set(field(local("sa"), "sigaction", "sa_handler"), param("h")),
                        call(
                            None,
                            "sigaction",
                            vec![param("s"), addr(local("sa")), Expr::Null],
                        ),
                    ]),
            )
            .with(func("main", int_ty()).body(vec![
                call(None, "my_signal", vec![int(14), fun("on_alarm")]),
                call(
                    None,
                    "pthread_create",
                    vec![addr(local("t")), Expr::Null, fun("worker"), Expr::Null],
                ),
                call(
                    None,
                    "qsort",
                    vec![local("a"), int(1), int(1), fun("compare")],
                ),
            ]));
        let p = Program::new([u], Models::shipped());
        let names = |c| {
            p.calls()
                .registrations(c)
                .map(|r| p.name(&r.handler).to_string())
                .collect::<Vec<_>>()
        };
        assert_eq!(names(ContextKind::Signal), ["on_alarm"]);
        assert_eq!(names(ContextKind::Thread), ["worker"]);
        let handler = FnRef::Def(p.find("on_alarm").unwrap());
        assert_eq!(
            p.calls().mentions(&handler)[0].func,
            p.find("main").unwrap()
        );
        let main = p.find("main").unwrap();
        let reach = p.calls().reach(main, |_, _| true);
        assert!(reach.contains(&FnRef::Def(p.find("compare").unwrap())));
        assert!(!reach.contains(&FnRef::Def(p.find("worker").unwrap())));
        let (path, _) = reach.path_to(&FnRef::Lib("sigaction".into())).unwrap();
        assert_eq!(path.len(), 2);
    }

    #[test]
    fn a_registered_structure_brings_only_its_own_handler() {
        let init = InitFunc {
            record: Some("sigaction".into()),
            field: Some("sa_handler".into()),
            func: "prepared".into(),
        };
        let install = |s: Expr| call(None, "sigaction", vec![int(1), addr(s), Expr::Null]);
        let u = unit("/p/a.c")
            .with_global("ready", ty(TyKind::Record, "struct sigaction"), vec![init])
            .with(leaf("prepared"))
            .with(leaf("assigned"))
            .with(func("main", int_ty()).body(vec![
                set(
                    field(local("sa"), "sigaction", "sa_handler"),
                    fun("assigned"),
                ),
                install(local("sa")),
                install(global("ready")),
            ]));
        let p = Program::new([u], Models::shipped());
        let names: Vec<_> = p
            .calls()
            .registrations(ContextKind::Signal)
            .map(|r| p.name(&r.handler))
            .collect();
        assert_eq!(names, ["assigned", "prepared"]);
    }

    #[test]
    fn components_are_bottom_up() {
        let c = |id: &str, callees: &[&str]| {
            func(id, void()).body(callees.iter().map(|c| call(None, c, vec![])).collect())
        };
        let u = unit("/p/a.c")
            .with(c("top", &["even", "leaf"]))
            .with(c("even", &["odd"]))
            .with(c("odd", &["even", "leaf"]))
            .with(c("leaf", &[]));
        let p = Program::new([u], Models::default());
        let order: Vec<Vec<&str>> = p
            .calls()
            .bottom_up()
            .iter()
            .map(|s| s.iter().map(|f| p.func(*f).id.as_str()).collect())
            .collect();
        assert_eq!(order, [vec!["leaf"], vec!["even", "odd"], vec!["top"]]);
    }
}
