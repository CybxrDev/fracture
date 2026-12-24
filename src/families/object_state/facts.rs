//! What a function tests, sets and calls about each object, and what it does
//! with the object afterwards.
//!
//! Every test, assignment and call is a numbered fact about one object. Which
//! facts hold on all paths, and which on some, is a bit vector per block, so
//! large functions stay cheap.

use crate::ir::*;
use crate::program::expr::{const_int, stmt_exprs, strip_casts, term_expr};
use crate::program::flow::{edges, reverse_postorder, EdgeKind};
use crate::program::models::SinkRole;
use crate::program::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;

/// A record's field, by number.
pub type FieldId = u32;
/// A function, by number.
pub type FnId = u32;

/// Numbers for names, so that facts are cheap to compare.
#[derive(Default)]
pub struct Names {
    fields: RefCell<(
        HashMap<(Arc<str>, Arc<str>), FieldId>,
        Vec<(Arc<str>, Arc<str>)>,
    )>,
    funcs: RefCell<(HashMap<FnRef, FnId>, Vec<FnRef>)>,
}

impl Names {
    pub fn field(&self, record: &str, name: &str) -> FieldId {
        let mut all = self.fields.borrow_mut();
        let key = (Arc::from(record), Arc::from(name));
        if let Some(id) = all.0.get(&key) {
            return *id;
        }
        let id = all.1.len() as FieldId;
        all.1.push(key.clone());
        all.0.insert(key, id);
        id
    }

    /// Globals share the numbers of fields.
    pub fn global(&self, name: &str) -> FieldId {
        self.field("", name)
    }

    /// The object and field a place names.
    pub fn split(&self, p: &Place) -> Option<(Place, FieldId)> {
        let Some(Proj::Field { record, name }) = p.path.last() else {
            return None;
        };
        let mut base = p.clone();
        base.path.pop();
        Some((base, self.field(record, name)))
    }

    pub fn field_name(&self, f: FieldId) -> (Arc<str>, Arc<str>) {
        self.fields.borrow().1[f as usize].clone()
    }

    pub fn func(&self, f: &FnRef) -> FnId {
        let mut all = self.funcs.borrow_mut();
        if let Some(id) = all.0.get(f) {
            return *id;
        }
        let id = all.1.len() as FnId;
        all.1.push(f.clone());
        all.0.insert(f.clone(), id);
        id
    }

    pub fn func_ref(&self, f: FnId) -> FnRef {
        self.funcs.borrow().1[f as usize].clone()
    }
}

/// What a test is about, seen from the object.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Topic {
    /// A field, or only the bits of it in the mask.
    Field(FieldId, Option<i64>),
    /// The value itself, where it is not an object.
    Value,
    /// What this function returned for the object.
    Result(FnId, u32),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Known {
    /// Tested, and in these values since.
    Is(Topic, Ranges),
    /// Mentioned in a condition that says nothing exact.
    Looked(Topic),
    /// Assigned here.
    Set(FieldId),
    /// All of it was overwritten.
    Reset,
    /// Given to this function as this argument.
    Called(FnId, u32),
}

/// `base` is the object: `*p`, a structure within it, or a variable. For
/// [`Topic::Value`] it is the variable itself.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Fact {
    pub base: Place,
    pub what: Known,
}

/// Something done with an object that may rely on its state.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Key {
    /// What the pointer in the field leads to is used.
    Follow(FieldId),
    Read(FieldId),
    /// Assigned, a constant if it is one.
    Write(FieldId, Option<i64>),
    /// The object is passed as this argument.
    Call(FnId, u32),
}

/// Facts by number, and whether each holds on all paths.
pub type KnownFacts = Rc<[(u32, bool)]>;

#[derive(Debug, Clone)]
pub struct Event {
    pub key: Key,
    pub at: Point,
    pub base: Place,
    /// Facts about the object, its parts and what contains it, by number, and
    /// whether they hold on all paths.
    pub known: KnownFacts,
}

/// One argument of a call.
#[derive(Debug, Clone, Default)]
pub struct Arg {
    /// The place whose value is passed.
    pub value: Option<Place>,
    /// The object it points to.
    pub object: Option<Place>,
    pub constant: Option<i64>,
}

#[derive(Debug, Clone)]
pub struct CallRec {
    pub at: Point,
    pub args: Vec<Arg>,
    /// Facts about any of the arguments.
    pub known: KnownFacts,
}

#[derive(Debug, Default)]
pub struct Facts {
    pub facts: Vec<Fact>,
    pub events: Vec<Event>,
    pub calls: Vec<CallRec>,
    /// Objects made here, which nobody else has seen.
    pub fresh: BTreeSet<Place>,
    /// Objects destroyed here.
    pub freed: BTreeSet<Place>,
}

/// Sorted numbers.
pub type Set = Vec<u32>;
/// Larger sets are cut: they only serve to stay quiet.
const MAX_SET: usize = 1024;

fn add_all(a: &mut Set, b: &[u32]) {
    if b.is_empty() || b.iter().all(|x| a.binary_search(x).is_ok()) {
        return;
    }
    a.extend_from_slice(b);
    a.sort_unstable();
    a.dedup();
    a.truncate(MAX_SET);
}

pub fn has(a: &[u32], x: u32) -> bool {
    a.binary_search(&x).is_ok()
}

pub fn meet(a: &[u32], b: &[u32]) -> bool {
    a.iter().any(|x| has(b, *x))
}

/// What a function does, itself or in what it calls, with what a parameter
/// leads to.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Traits {
    pub tests: Set,
    pub writes: Set,
    pub reads: Set,
    /// Pointers in fields that are followed: `p->data[0]`.
    pub follows: Set,
    /// Functions the object itself is passed to.
    pub calls: Set,
    /// The value of the parameter itself is tested.
    pub tested: bool,
    pub frees: bool,
}

#[derive(Debug, Clone, Default, PartialEq)]
pub struct Summary {
    pub params: Vec<Traits>,
    /// Returns an object made inside.
    pub fresh: bool,
    /// (object parameter, field, parameter with the new value).
    pub setters: Vec<(u32, FieldId, u32)>,
    /// Globals written, itself or in what it calls. See [`Names::global`].
    pub globals: Rc<Set>,
}

/// Where the only assignment to a variable got its value.
enum Def {
    Value(Place),
    Address(Place),
    Call(Point),
    /// `x & mask`.
    Masked(Place, i64),
}

/// What variables stand for, ignoring the order of assignments.
pub struct Origins {
    defs: HashMap<Root, Def>,
    /// Every call whose result a variable may hold.
    calls: HashMap<Root, Vec<Point>>,
}

impl Origins {
    pub fn new(f: FnIdx, func: &Function) -> Origins {
        let mut defs: HashMap<Root, Option<Def>> = HashMap::new();
        let mut calls: HashMap<Root, Vec<Point>> = HashMap::new();
        for b in &func.blocks {
            for (s, stmt) in b.stmts.iter().zip(0..) {
                let at = Point {
                    func: f,
                    block: b.id,
                    stmt,
                };
                for e in stmt_exprs(s) {
                    // Changed behind our back.
                    if let Expr::Addr { e } = strip_casts(e) {
                        if let Some(p) = Place::of(e).filter(|p| p.path.is_empty()) {
                            defs.insert(p.root, None);
                        }
                    }
                }
                let (dst, def) = match &s.kind {
                    StmtKind::Assign { dst, src } => {
                        let def = match strip_casts(src) {
                            Expr::Addr { e } => Place::of(e).map(Def::Address),
                            Expr::Bin { op, l, r } if op == "&" => {
                                Place::of(l).and_then(|p| const_int(r).map(|m| Def::Masked(p, m)))
                            }
                            e => Place::of(e).map(Def::Value),
                        };
                        (dst, def)
                    }
                    StmtKind::Call { dst: Some(dst), .. } => (dst, Some(Def::Call(at))),
                    _ => continue,
                };
                let Some(p) = Place::of(dst).filter(|p| p.path.is_empty()) else {
                    continue;
                };
                if matches!(p.root, Root::Global(_)) {
                    continue;
                }
                if let Some(Def::Call(at)) = def {
                    calls.entry(p.root.clone()).or_default().push(at);
                }
                let first = !defs.contains_key(&p.root) && !matches!(p.root, Root::Param(_));
                defs.insert(p.root, def.filter(|_| first));
            }
        }
        let defs = defs.into_iter().filter_map(|(r, d)| Some((r, d?)));
        Origins {
            defs: defs.collect(),
            calls,
        }
    }

    /// The first name of the storage or value.
    pub fn canon(&self, mut p: Place) -> Place {
        for _ in 0..8 {
            let (from, skip) = match self.defs.get(&p.root) {
                Some(Def::Value(q)) => (q, 0),
                Some(Def::Address(q)) if p.path.first() == Some(&Proj::Deref) => (q, 1),
                _ => break,
            };
            let mut q = from.clone();
            q.path.extend_from_slice(&p.path[skip..]);
            if q.path.len() > 12 {
                break;
            }
            p = q;
        }
        p
    }

    /// The calls whose results the variable may hold.
    pub fn made_by(&self, p: &Place) -> &[Point] {
        self.calls.get(&p.root).map_or(&[], |c| c)
    }
}

/// Collects the facts of one function at a time.
pub struct Collector<'a> {
    pub program: &'a Program,
    pub names: &'a Names,
    /// For a close look at single functions: a test of a field is an event
    /// like other reads, repeated events are kept, and a field handed to a
    /// function does not count as looked at.
    pub tests: bool,
}

/// How an expression is evaluated.
#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Read,
    Follow,
    Address,
    /// As part of a condition.
    Test,
}

/// What a statement does to the facts, in order.
enum Act {
    Event(Key, Place),
    Call(Vec<Arg>),
    Kill(Place),
    Gen(u32),
}

impl<'a> Collector<'a> {
    pub fn arg(&self, f: FnIdx, o: &Origins, e: &Expr) -> Arg {
        let e = strip_casts(e);
        if let Expr::Addr { e } = e {
            return Arg {
                object: Place::of(e).map(|p| o.canon(p)),
                ..Arg::default()
            };
        }
        let Some(p) = Place::of(e) else {
            return Arg {
                constant: const_int(e),
                ..Arg::default()
            };
        };
        let kind = self.program.type_of(f, e).map(|t| t.kind);
        let p = o.canon(p);
        match kind {
            Some(TyKind::Array) => Arg {
                object: Some(p),
                ..Arg::default()
            },
            Some(TyKind::Ptr) | None => {
                let object = match (o.defs.get(&p.root), p.path.is_empty()) {
                    (Some(Def::Address(q)), true) => o.canon(q.clone()),
                    _ => p.clone().then(Proj::Deref),
                };
                Arg {
                    value: Some(p),
                    object: Some(object),
                    constant: None,
                }
            }
            _ => Arg {
                value: Some(p),
                ..Arg::default()
            },
        }
    }

    fn is_pointer(&self, f: FnIdx, e: &Expr) -> bool {
        let ty = self.program.type_of(f, e);
        ty.is_some_and(|t| t.kind == TyKind::Ptr)
    }

    /// Calls `f` with every field `e` uses, and how.
    fn uses(
        &self,
        func: FnIdx,
        o: &Origins,
        e: &Expr,
        mode: Mode,
        f: &mut dyn FnMut(Place, FieldId, Mode),
    ) {
        match e {
            Expr::Field { base, .. } => {
                if mode != Mode::Address {
                    if let Some((b, x)) = Place::of(e).and_then(|p| self.names.split(&o.canon(p))) {
                        f(b, x, mode);
                    }
                }
                self.uses(func, o, base, Mode::Address, f);
            }
            Expr::Deref { e } => {
                let inner = match mode {
                    Mode::Address => Mode::Read,
                    _ => Mode::Follow,
                };
                self.uses(func, o, e, inner, f)
            }
            Expr::Index { base, idx } => {
                let inner = match (self.is_pointer(func, base), mode) {
                    (true, Mode::Address) => Mode::Read,
                    (true, _) => Mode::Follow,
                    (false, _) => Mode::Address,
                };
                self.uses(func, o, base, inner, f);
                // Choosing a function by a field is a test of that field.
                let ty = self.program.type_of(func, e);
                let chosen = ty.is_some_and(|t| {
                    let func = |t: &Ty| t.kind == TyKind::Func;
                    t.kind == TyKind::Record || t.elem.as_deref().is_some_and(func)
                });
                let how = if chosen { Mode::Test } else { Mode::Read };
                self.uses(func, o, idx, how, f);
            }
            Expr::Addr { e } => self.uses(func, o, e, Mode::Address, f),
            Expr::Cast { e, .. } => self.uses(func, o, e, mode, f),
            Expr::Un { op, e } => {
                let mode = match mode {
                    // `ok = !p->busy` is a test whose result is kept.
                    Mode::Follow | Mode::Read if op == "!" => Mode::Test,
                    Mode::Follow => Mode::Read,
                    m => m,
                };
                self.uses(func, o, e, mode, f)
            }
            Expr::Bin { op, l, r } if Rel::parse(op).is_some() => {
                self.uses(func, o, l, Mode::Test, f);
                self.uses(func, o, r, Mode::Test, f);
            }
            Expr::Bin { l, r, .. } => {
                // Pointer arithmetic keeps following the pointer.
                self.uses(func, o, l, mode, f);
                let mode = if mode == Mode::Follow {
                    Mode::Read
                } else {
                    mode
                };
                self.uses(func, o, r, mode, f);
            }
            // A pointer copied from a field into a variable first.
            Expr::Var { .. } if mode == Mode::Follow => {
                if let Some((b, x)) = Place::of(e).and_then(|p| self.names.split(&o.canon(p))) {
                    f(b, x, mode);
                }
            }
            _ => {}
        }
    }

    /// What passing one way out of a block says.
    fn proves(&self, f: FnIdx, o: &Origins, kind: &EdgeKind) -> Vec<Fact> {
        let mut out = vec![];
        let exact = match kind {
            EdgeKind::Always => return out,
            EdgeKind::Cond(t) => t.values().map(|(e, r)| (e, r, vec![t.lhs, t.rhs])),
            EdgeKind::Case { value, values } => Some((*value, values.clone(), vec![*value])),
        };
        let mut looked = |e: &Expr| {
            self.uses(f, o, e, Mode::Test, &mut |base, x, mode| {
                if mode == Mode::Test {
                    out.push(Fact {
                        base,
                        what: Known::Looked(Topic::Field(x, None)),
                    });
                }
            });
            // Compared with something that is not constant, or after a cast.
            if let Some(p) = Place::of(strip_casts(e)) {
                let p = o.canon(p);
                match self.names.split(&p) {
                    None => out.push(Fact {
                        base: p,
                        what: Known::Looked(Topic::Value),
                    }),
                    // A copy of the field, in a variable.
                    Some((base, x)) if self.tests => out.push(Fact {
                        base,
                        what: Known::Looked(Topic::Field(x, None)),
                    }),
                    Some(_) => {}
                }
            }
        };
        let Some((e, ranges, sides)) = exact else {
            if let EdgeKind::Cond(t) = kind {
                looked(t.lhs);
                looked(t.rhs);
            }
            return out;
        };
        let mut e = strip_casts(e);
        let mut mask = None;
        if let Expr::Bin { op, l, r } = e {
            if let (true, Some(m)) = (op == "&", const_int(r)) {
                (e, mask) = (strip_casts(l), Some(m));
            }
        }
        let Some(p) = Place::of(e) else {
            sides.into_iter().for_each(&mut looked);
            return out;
        };
        let mut p = o.canon(p);
        if let Some(Def::Masked(q, m)) = o.defs.get(&p.root).filter(|_| p.path.is_empty()) {
            (p, mask) = (o.canon(q.clone()), Some(*m));
        }
        if let Some(Def::Call(at)) = o.defs.get(&p.root).filter(|_| p.path.is_empty()) {
            let site = self.program.calls().site(*at).filter(|s| is_chosen(s));
            let call = self.program.call(*at).expect("defined by a call");
            for t in site.into_iter().flat_map(|s| s.callees()) {
                for (a, i) in call.args.iter().zip(0..) {
                    if let Some(base) = self.arg(f, o, a).object {
                        let g = self.names.func(&t.func);
                        let what = Known::Is(Topic::Result(g, i), ranges.clone());
                        out.push(Fact { base, what });
                    }
                }
            }
        }
        out.push(match self.names.split(&p) {
            Some((base, x)) => Fact {
                base,
                what: Known::Is(Topic::Field(x, mask), ranges),
            },
            None => Fact {
                base: p,
                what: Known::Is(Topic::Value, ranges),
            },
        });
        out
    }

    /// `summaries` holds at least everything `f` calls.
    pub fn collect(&self, f: FnIdx, summaries: &Summaries<Rc<Summary>>) -> Facts {
        let program = self.program;
        let func = program.func(f);
        let origins = Origins::new(f, func);
        let o = &origins;
        let mut out = Facts::default();
        let mut ids: HashMap<Fact, u32> = HashMap::new();
        let mut fact = |facts: &mut Vec<Fact>, x: Fact| {
            *ids.entry(x).or_insert_with_key(|x| {
                facts.push(x.clone());
                facts.len() as u32 - 1
            })
        };
        let n = func.blocks.len();
        let mut acts: Vec<Vec<(u32, Act)>> = Vec::with_capacity(n);
        let mut ways: Vec<Vec<(u32, Vec<u32>)>> = Vec::with_capacity(n);
        for b in &func.blocks {
            let mut here: Vec<(u32, Act)> = vec![];
            let mut returns = true;
            for (s, i) in b.stmts.iter().zip(0..) {
                let at = Point {
                    func: f,
                    block: b.id,
                    stmt: i,
                };
                let dst = match &s.kind {
                    StmtKind::Assign { dst, .. } => Some(dst),
                    StmtKind::Call { dst, .. } => dst.as_ref(),
                    _ => None,
                };
                for e in stmt_exprs(s) {
                    let written = dst.is_some_and(|d| std::ptr::eq(d, e));
                    self.uses(f, o, e, Mode::Read, &mut |base, x, mode| match mode {
                        Mode::Follow => here.push((i, Act::Event(Key::Follow(x), base))),
                        Mode::Read if !written => here.push((i, Act::Event(Key::Read(x), base))),
                        Mode::Test => {
                            if self.tests {
                                here.push((i, Act::Event(Key::Read(x), base.clone())));
                            }
                            let what = Known::Looked(Topic::Field(x, None));
                            let id = fact(&mut out.facts, Fact { base, what });
                            here.push((i, Act::Gen(id)));
                        }
                        _ => {}
                    });
                }
                if let Some(call) = as_call(s) {
                    if let Callee::Indirect { expr } = call.callee {
                        self.uses(f, o, expr, Mode::Follow, &mut |base, x, mode| {
                            if mode == Mode::Follow {
                                here.push((i, Act::Event(Key::Follow(x), base)));
                            }
                        });
                    }
                    let args: Vec<Arg> = call.args.iter().map(|a| self.arg(f, o, a)).collect();
                    // A field's value handed over to be judged elsewhere.
                    let judged = args.iter().filter(|_| !self.tests);
                    for p in judged.filter_map(|a| a.value.as_ref()) {
                        if let Some((base, x)) = self.names.split(p) {
                            let what = Known::Looked(Topic::Field(x, None));
                            let id = fact(&mut out.facts, Fact { base, what });
                            here.push((i, Act::Gen(id)));
                        }
                    }
                    here.push((i, Act::Call(args.clone())));
                    self.after_call(at, &args, summaries, &mut out, &mut here, &mut fact);
                    returns = program.call_returns(at);
                }
                if let Some(dst) = dst {
                    if let Some(p) = Place::of(dst).map(|p| o.canon(p)) {
                        if let (Some((base, x)), Some(_)) = (self.names.split(&p), p.field()) {
                            let value = match &s.kind {
                                StmtKind::Assign { src, .. } => const_int(src),
                                _ => None,
                            };
                            here.push((i, Act::Event(Key::Write(x, value), base.clone())));
                            here.push((i, Act::Kill(p)));
                            let what = Known::Set(x);
                            let id = fact(&mut out.facts, Fact { base, what });
                            here.push((i, Act::Gen(id)));
                        } else if Place::of(dst).is_some_and(|d| d == p) {
                            // Not `q = p`, where `q` is another name for `p`.
                            // `*p = v` replaces the object; `p = v` leaves it.
                            let whole = !p.path.is_empty();
                            here.push((i, Act::Kill(p.clone())));
                            if whole {
                                let what = Known::Reset;
                                let id = fact(&mut out.facts, Fact { base: p, what });
                                here.push((i, Act::Gen(id)));
                            }
                        }
                    }
                }
                if !returns {
                    break;
                }
            }
            if returns {
                if let Some(e) = term_expr(&b.term) {
                    let i = b.stmts.len() as u32;
                    self.uses(f, o, e, Mode::Test, &mut |base, x, mode| {
                        if mode == Mode::Follow {
                            here.push((i, Act::Event(Key::Follow(x), base)));
                        } else if mode == Mode::Test && self.tests {
                            here.push((i, Act::Event(Key::Read(x), base)));
                        }
                    });
                    if let TermKind::Return { .. } = b.term.kind {
                        self.uses(f, o, e, Mode::Read, &mut |base, x, mode| {
                            if mode == Mode::Read {
                                here.push((i, Act::Event(Key::Read(x), base)));
                            }
                        });
                    }
                }
                let known = edges(program, f, b.id).into_iter().map(|e| {
                    let proved = self.proves(f, o, &e.kind);
                    let ids = proved.into_iter().map(|x| fact(&mut out.facts, x));
                    (e.to, ids.collect())
                });
                ways.push(known.collect());
            } else {
                ways.push(vec![]);
            }
            acts.push(here);
        }
        self.solve(f, func, &acts, &ways, &mut out);
        out
    }

    /// What a call says about the objects it is given, once it is back.
    fn after_call(
        &self,
        at: Point,
        args: &[Arg],
        summaries: &Summaries<Rc<Summary>>,
        out: &mut Facts,
        here: &mut Vec<(u32, Act)>,
        fact: &mut dyn FnMut(&mut Vec<Fact>, Fact) -> u32,
    ) {
        let program = self.program;
        let Some(site) = program.calls().site(at) else {
            return;
        };
        let o_dst = program.call(at).and_then(|c| c.dst).and_then(Place::of);
        let sure = is_chosen(site);
        for t in site.callees() {
            let g = self.names.func(&t.func);
            let model = program.model(&t.func);
            let summary = summaries.of(&t.func);
            let makes = match (&summary, model) {
                (Some(s), _) => s.fresh,
                (_, Some(m)) => m.allocates.iter().any(|a| a.out.is_none()),
                _ => false,
            };
            if let (true, Some(d)) = (makes, &o_dst) {
                out.fresh.insert(d.clone().then(Proj::Deref));
            }
            for (a, i) in args.iter().zip(0..) {
                let Some(object) = &a.object else {
                    // Only whether the value was judged there matters.
                    if let (Some(v), None, true) = (&a.value, model, sure) {
                        let what = Known::Called(g, i);
                        let id = fact(
                            &mut out.facts,
                            Fact {
                                base: v.clone(),
                                what,
                            },
                        );
                        here.push((at.stmt, Act::Gen(id)));
                    }
                    continue;
                };
                let frees = match (&summary, model) {
                    (Some(s), _) => s.params.get(i as usize).is_some_and(|p| p.frees),
                    (_, Some(m)) => m.frees.iter().any(|x| x.arg == i),
                    _ => false,
                };
                if frees {
                    out.freed.insert(object.clone());
                }
                let fills = model.is_some_and(|m| {
                    let into = |s: &models::Sink| {
                        s.role == SinkRole::Size && s.buffer == Some(i) && s.reads != Some(i)
                    };
                    m.sinks.iter().any(into)
                });
                let what = if fills {
                    here.push((at.stmt, Act::Kill(object.clone())));
                    Known::Reset
                } else if model.is_some() || !sure {
                    continue;
                } else {
                    Known::Called(g, i)
                };
                let base = object.clone();
                let id = fact(&mut out.facts, Fact { base, what });
                here.push((at.stmt, Act::Gen(id)));
            }
        }
    }

    /// Finds which facts hold where, and records the events with them.
    fn solve(
        &self,
        f: FnIdx,
        func: &Function,
        acts: &[Vec<(u32, Act)>],
        ways: &[Vec<(u32, Vec<u32>)>],
        out: &mut Facts,
    ) {
        if func.blocks.is_empty() {
            return;
        }
        let words = out.facts.len().div_ceil(64);
        let mut by_root: HashMap<&Root, Vec<u32>> = HashMap::new();
        for (x, i) in out.facts.iter().zip(0..) {
            by_root.entry(&x.base.root).or_default().push(i);
        }
        // What an assignment to a place makes untrue: facts about objects
        // reached through it, and about its value.
        let killed = |p: &Place| -> Vec<u32> {
            let field = self.names.split(p);
            let facts = by_root.get(&p.root).into_iter().flatten().copied();
            let gone = |i: &u32| {
                let x = &out.facts[*i as usize];
                if x.base.is_within(p) {
                    return true;
                }
                let topic = match &x.what {
                    Known::Is(t, _) | Known::Looked(t) => t,
                    _ => return false,
                };
                // Kept as `Looked`: see below.
                let Some((base, field)) = &field else {
                    return false;
                };
                matches!(topic, Topic::Field(y, _) if y == field)
                    && matches!(x.what, Known::Is(..))
                    && x.base == *base
            };
            facts.filter(gone).collect()
        };
        let mut kills: HashMap<&Place, Vec<u32>> = HashMap::new();
        for a in acts.iter().flatten() {
            if let Act::Kill(p) = &a.1 {
                kills.entry(p).or_insert_with(|| killed(p));
            }
        }
        // A field's old value stays "looked at" after it changes, so only the
        // must-half is dropped for these.
        type Bits = (Vec<u64>, Vec<u64>);
        let set = |b: &mut Vec<u64>, i: u32| b[i as usize / 64] |= 1 << (i % 64);
        let unset = |b: &mut Vec<u64>, i: u32| b[i as usize / 64] &= !(1 << (i % 64));
        let step = |a: &Act, st: &mut Bits| match a {
            Act::Kill(p) => {
                for i in &kills[p] {
                    unset(&mut st.0, *i);
                    if out.facts[*i as usize].base.is_within(p) {
                        unset(&mut st.1, *i);
                    }
                }
            }
            Act::Gen(i) => {
                set(&mut st.0, *i);
                set(&mut st.1, *i);
            }
            _ => {}
        };
        let order = reverse_postorder(func);
        let mut entry: Vec<Option<Bits>> = vec![None; func.blocks.len()];
        entry[func.entry as usize] = Some((vec![0; words], vec![0; words]));
        let mut todo = BTreeSet::from([(order[func.entry as usize], func.entry)]);
        while let Some((_, b)) = todo.pop_first() {
            let mut st = entry[b as usize].clone().expect("queued with a state");
            acts[b as usize].iter().for_each(|a| step(&a.1, &mut st));
            for (to, proved) in &ways[b as usize] {
                let mut there = st.clone();
                for i in proved {
                    set(&mut there.0, *i);
                    set(&mut there.1, *i);
                }
                let slot = &mut entry[*to as usize];
                let changed = match slot {
                    None => {
                        *slot = Some(there);
                        true
                    }
                    Some(old) => {
                        let mut changed = false;
                        for (a, b) in old.0.iter_mut().zip(&there.0) {
                            changed |= *a & b != *a;
                            *a &= b;
                        }
                        for (a, b) in old.1.iter_mut().zip(&there.1) {
                            changed |= *a | b != *a;
                            *a |= b;
                        }
                        changed
                    }
                };
                if changed {
                    todo.insert((order[*to as usize], *to));
                }
            }
        }

        // Settings: global numbers that something is tested for.
        let setting = |p: &Place| {
            let Root::Global(g) = &p.root else {
                return false;
            };
            let global = self.program.global(g);
            p.path.is_empty() && global.is_some_and(|g| g.ty.kind == TyKind::Int)
        };
        let settings: Vec<&Root> = match self.tests {
            true => {
                let facts = out.facts.iter().filter(|x| setting(&x.base));
                facts.map(|x| &x.base.root).collect()
            }
            false => vec![],
        };
        let mut events = vec![];
        let mut calls = vec![];
        let mut seen: HashSet<(Key, Place, KnownFacts)> = HashSet::new();
        for (b, st) in entry.iter().enumerate() {
            let Some(mut st) = st.clone() else { continue };
            let known = |st: &Bits, about: &dyn Fn(&Place) -> bool, roots: &[&Root]| {
                let mut found: Vec<(u32, bool)> = vec![];
                let mut roots = roots.to_vec();
                roots.sort_unstable();
                roots.dedup();
                for r in roots {
                    for &i in by_root.get(r).into_iter().flatten() {
                        let bit = |b: &[u64]| b[i as usize / 64] >> (i % 64) & 1 == 1;
                        if bit(&st.1) && about(&out.facts[i as usize].base) {
                            found.push((i, bit(&st.0)));
                        }
                    }
                }
                Rc::<[(u32, bool)]>::from(found)
            };
            for (stmt, a) in &acts[b] {
                let at = Point {
                    func: f,
                    block: b as u32,
                    stmt: *stmt,
                };
                match a {
                    Act::Event(key, base) => {
                        // What holds the pointer to the object, and what that
                        // is a field of.
                        let holds = |p: &Place| match &base.path[..] {
                            [rest @ .., Proj::Deref] => {
                                let outer = rest.split_last().map(|x| x.1);
                                p.path == rest || Some(&p.path[..]) == outer
                            }
                            _ => false,
                        };
                        let near = |p: &Place| {
                            p.is_within(base)
                                || contains(p, base)
                                || self.tests && (holds(p) || setting(p))
                        };
                        let mut roots = settings.clone();
                        roots.push(&base.root);
                        let known = known(&st, &near, &roots);
                        if self.tests || seen.insert((*key, base.clone(), known.clone())) {
                            events.push(Event {
                                key: *key,
                                at,
                                base: base.clone(),
                                known,
                            });
                        }
                    }
                    Act::Call(args) => {
                        let mut all = vec![];
                        for a in args {
                            all.extend(a.object.iter().chain(&a.value));
                        }
                        let near = |p: &Place| {
                            all.iter().any(|a| p.is_within(a) || contains(p, a))
                                || self.tests && setting(p)
                        };
                        let mut roots = settings.clone();
                        roots.extend(all.iter().map(|p| &p.root));
                        let known = known(&st, &near, &roots);
                        calls.push(CallRec {
                            at,
                            args: args.clone(),
                            known,
                        });
                    }
                    _ => {}
                }
                step(a, &mut st);
            }
        }
        out.events = events;
        out.calls = calls;
    }

    /// What callers need to know. Needs no paths.
    pub fn summarize(&self, f: FnIdx, done: &Summaries<Rc<Summary>>) -> Rc<Summary> {
        let program = self.program;
        let func = program.func(f);
        let o = Origins::new(f, func);
        let mut out = Summary {
            params: vec![Traits::default(); func.params.len()],
            ..Summary::default()
        };
        let index: BTreeMap<&str, u32> = func
            .params
            .iter()
            .map(|p| p.name.as_str())
            .zip(0..)
            .collect();
        let param = |p: &Place| match &p.root {
            Root::Param(n) => index.get(&**n).copied(),
            _ => None,
        };
        let mut globals: Set = vec![];
        let mut shared: Vec<Rc<Set>> = vec![];
        // Found here, in any order, and in callees, kept sorted.
        let mut new: Vec<Traits> = out.params.clone();
        let mut inherited = new.clone();
        for b in &func.blocks {
            for (s, stmt) in b.stmts.iter().zip(0..) {
                let at = Point {
                    func: f,
                    block: b.id,
                    stmt,
                };
                let dst = match &s.kind {
                    StmtKind::Assign { dst, .. } => Some(dst),
                    StmtKind::Call { dst, .. } => dst.as_ref(),
                    _ => None,
                };
                for e in stmt_exprs(s) {
                    let written = dst.is_some_and(|d| std::ptr::eq(d, e));
                    self.uses(f, &o, e, Mode::Read, &mut |base, x, mode| {
                        let Some(i) = param(&base) else { return };
                        let t = &mut new[i as usize];
                        match mode {
                            Mode::Test => t.tests.push(x),
                            Mode::Read if written => t.writes.push(x),
                            Mode::Follow => {
                                t.reads.push(x);
                                t.follows.push(x);
                            }
                            _ => t.reads.push(x),
                        }
                    });
                }
                if let Some(p) = dst.and_then(Place::of).map(|p| o.canon(p)) {
                    if let Root::Global(g) = &p.root {
                        globals.push(self.names.global(g));
                    }
                    let src = match &s.kind {
                        StmtKind::Assign { src, .. } => Place::of(src).map(|p| o.canon(p)),
                        _ => None,
                    };
                    if let (Some((base, x)), Some(src)) = (self.names.split(&p), src) {
                        if let (Some(i), Some(j)) = (param(&base), param(&src)) {
                            if base.path == [Proj::Deref] && src.path.is_empty() {
                                out.setters.push((i, x, j));
                            }
                        }
                    }
                }
                let (Some(call), Some(site)) = (as_call(s), program.calls().site(at)) else {
                    continue;
                };
                let sure = is_chosen(site);
                for t in site.callees().filter(|t| t.via != Via::Signature) {
                    let g = self.names.func(&t.func);
                    let summary = done.of(&t.func);
                    let model = program.model(&t.func);
                    shared.extend(summary.map(|s| s.globals.clone()));
                    for (a, j) in call.args.iter().zip(0..) {
                        let a = self.arg(f, &o, a);
                        let through = a.object.as_ref().or(a.value.as_ref());
                        let Some(i) = through.and_then(param) else {
                            continue;
                        };
                        let whole = a.value.as_ref().is_some_and(|p| p.path.is_empty());
                        let t = &mut new[i as usize];
                        if let Some((_, x)) = a.value.as_ref().and_then(|p| self.names.split(p)) {
                            t.tests.push(x);
                        }
                        if model.is_none() && a.object.is_some() {
                            t.calls.push(g);
                        }
                        let Some(inner) = summary.and_then(|s| s.params.get(j as usize)) else {
                            let frees = |m: &models::FnModel| m.frees.iter().any(|x| x.arg == j);
                            t.frees |= whole && model.is_some_and(frees);
                            continue;
                        };
                        t.tested |= whole && inner.tested;
                        t.frees |= whole && inner.frees;
                        let t = &mut inherited[i as usize];
                        if sure {
                            add_all(&mut t.tests, &inner.tests);
                        }
                        add_all(&mut t.writes, &inner.writes);
                        add_all(&mut t.reads, &inner.reads);
                        add_all(&mut t.follows, &inner.follows);
                        if whole {
                            add_all(&mut t.calls, &inner.calls);
                        }
                    }
                }
            }
            for e in edges(program, f, b.id) {
                for x in self.proves(f, &o, &e.kind) {
                    let Some(i) = param(&x.base) else { continue };
                    let t = &mut new[i as usize];
                    match x.what {
                        Known::Is(Topic::Field(y, _), _) | Known::Looked(Topic::Field(y, _)) => {
                            t.tests.push(y)
                        }
                        Known::Is(Topic::Value, _) | Known::Looked(Topic::Value)
                            if x.base.path.is_empty() =>
                        {
                            t.tested = true
                        }
                        _ => {}
                    }
                }
            }
            if let Some(e) = term_expr(&b.term) {
                self.uses(f, &o, e, Mode::Read, &mut |base, x, mode| {
                    if let (Some(i), Mode::Follow) = (param(&base), mode) {
                        new[i as usize].reads.push(x);
                        new[i as usize].follows.push(x);
                    }
                });
            }
            if let TermKind::Return { value: Some(e) } = &b.term.kind {
                self.uses(f, &o, e, Mode::Read, &mut |base, x, mode| {
                    if let (Some(i), true) = (param(&base), mode != Mode::Test) {
                        new[i as usize].reads.push(x);
                    }
                });
                // `return p->ready` lets the caller test it.
                let mut value = strip_casts(e);
                while let Expr::Bin { l, .. } | Expr::Un { e: l, .. } | Expr::Cast { e: l, .. } =
                    value
                {
                    value = l;
                }
                if let Some(p) = Place::of(value).map(|p| o.canon(p)) {
                    if let (Some(i), Some((_, x))) = (param(&p), self.names.split(&p)) {
                        new[i as usize].tests.push(x);
                    }
                    let makes = |at: &Point| {
                        let site = program.calls().site(*at);
                        site.is_some_and(|s| {
                            s.callees().any(|t| match done.of(&t.func) {
                                Some(s) => s.fresh,
                                None => program
                                    .model(&t.func)
                                    .is_some_and(|m| m.allocates.iter().any(|a| a.out.is_none())),
                            })
                        })
                    };
                    out.fresh |= p.path.is_empty() && o.made_by(&p).iter().any(makes);
                }
            }
        }
        for (t, more) in new.iter_mut().zip(&inherited) {
            t.sort();
            add_all(&mut t.tests, &more.tests);
            add_all(&mut t.writes, &more.writes);
            add_all(&mut t.reads, &more.reads);
            add_all(&mut t.follows, &more.follows);
            add_all(&mut t.calls, &more.calls);
        }
        out.params = new;
        out.setters.sort_unstable();
        out.setters.dedup();
        // Often the same set all the way up.
        shared.retain(|s| !s.is_empty());
        shared.sort_by_key(|s| std::cmp::Reverse(s.len()));
        shared.dedup_by(|a, b| Rc::ptr_eq(a, b));
        globals.sort_unstable();
        globals.dedup();
        let within = |a: &[u32], b: &[u32]| a.iter().all(|x| has(b, *x));
        out.globals = match shared.first() {
            Some(big) if within(&globals, big) && shared.iter().all(|s| within(s, big)) => {
                big.clone()
            }
            _ => {
                shared.iter().for_each(|s| globals.extend(s.iter()));
                globals.sort_unstable();
                globals.dedup();
                Rc::new(globals)
            }
        };
        Rc::new(out)
    }
}

impl Traits {
    fn sort(&mut self) {
        for s in [
            &mut self.tests,
            &mut self.writes,
            &mut self.reads,
            &mut self.follows,
            &mut self.calls,
        ] {
            s.sort_unstable();
            s.dedup();
            s.truncate(MAX_SET);
        }
    }
}

/// Whether it is known what a call does. What one handler of a table tests
/// says nothing about the call that picks one of them.
fn is_chosen(site: &CallSite) -> bool {
    site.callees().count() <= 3
}

/// Whether the object `outer` has `inner` as a part: no pointer in between.
pub fn contains(outer: &Place, inner: &Place) -> bool {
    inner
        .strip_prefix(outer)
        .is_some_and(|rest| !rest.contains(&Proj::Deref))
}
