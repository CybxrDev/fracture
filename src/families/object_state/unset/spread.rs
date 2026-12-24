//! Where a new object goes after its maker gave it away: into the parameters
//! of functions, into fields and globals, and from there to whoever loads
//! them. Fields are kept apart by name, not by object, so everything that is
//! ever stored in `queue.head` can come out of any other `queue.head`.

use super::super::facts::{Collector, Facts, FieldId, Key, Known, Origins, Topic};
use super::made::*;
use crate::ir::*;
use crate::program::expr::{stmt_exprs, strip_casts, term_expr, walk};
use crate::program::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::rc::Rc;
use std::sync::Arc;

/// Steps before the search ends: only reached if everything is connected.
const MAX_STEPS: usize = 400_000;

/// Something that holds a pointer.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Node {
    /// A variable, from this assignment on; from the start without one.
    Var(FnIdx, Root, Option<Spot>),
    /// What the parameter points to: `*out`.
    Out(FnIdx, u32),
    Ret(FnIdx),
    Field(FieldId),
    Global(Arc<str>),
    /// Code outside the program that is given objects of this type.
    Outside(RecId),
}

/// Block and statement.
type Spot = (u32, u32);

/// The node, the object by number, and whether it only gets here if some
/// other field of the object has the right value.
pub type Stop = (Node, u32, bool);

#[derive(Debug, Clone)]
struct Arrival {
    fields: Mask,
    from: Option<Stop>,
    at: Point,
    certainty: f64,
}

#[derive(Debug, Default)]
struct Visit {
    /// Fields that are not set while the call that brought the object here
    /// runs, and those that are not set later either.
    now: Mask,
    later: Mask,
    from: Vec<Arrival>,
}

/// A read of a field that may not be set.
pub struct Hit {
    pub object: u32,
    pub field: Mask,
    pub at: Point,
    /// Read only if some other field has the right value.
    pub guarded: bool,
    /// From the maker's gift to the read, exclusive.
    pub path: Vec<Point>,
    /// Kept somewhere on the way, so other code has time to set the field.
    pub kept: bool,
    /// How often it was put somewhere and found there by name.
    pub places: usize,
    pub certainty: f64,
}

/// Names of fields and globals, by who uses them.
#[derive(Default)]
pub struct Index<'a> {
    fields: HashMap<(&'a str, &'a str), Vec<FnIdx>>,
    globals: HashMap<&'a str, Vec<FnIdx>>,
    written: HashMap<(&'a str, &'a str), Vec<FnIdx>>,
    /// Records of which a whole one is written.
    whole: HashMap<&'a str, Vec<FnIdx>>,
    /// The first functions that read it.
    read: HashMap<(&'a str, &'a str), Vec<Point>>,
    /// Pointer fields and globals whose address is taken, by what they
    /// point to: a list may be extended through it.
    lent: HashMap<&'a str, BTreeSet<Node>>,
}

fn push(list: &mut Vec<FnIdx>, f: FnIdx) {
    if list.last() != Some(&f) {
        list.push(f);
    }
}

impl<'a> Index<'a> {
    pub fn new(world: &World<'a>) -> Index<'a> {
        let program = world.program;
        let mut out = Index::default();
        for (f, func) in program.functions() {
            for b in &func.blocks {
                let spot = |stmt: usize| Point {
                    func: f,
                    block: b.id,
                    stmt: stmt as u32,
                };
                for (i, s) in b.stmts.iter().enumerate() {
                    let dst = match &s.kind {
                        StmtKind::Assign { dst, .. } => Some(dst),
                        StmtKind::Call { dst, args, .. } => {
                            for a in args {
                                let t = program.type_of(f, strip_casts(a));
                                if let Some(r) = t.and_then(pointee) {
                                    out.given(world, s, f, r, a, args);
                                }
                            }
                            dst.as_ref()
                        }
                        _ => None,
                    };
                    for e in stmt_exprs(s) {
                        out.expr(world, spot(i), e, dst.is_some_and(|d| std::ptr::eq(d, e)));
                    }
                }
                term_expr(&b.term)
                    .into_iter()
                    .for_each(|e| out.expr(world, spot(b.stmts.len()), e, false));
            }
        }
        out
    }

    /// `memset(p, 0, n)` and the like.
    fn given(&mut self, w: &World<'a>, s: &Stmt, f: FnIdx, r: &'a str, a: &Expr, args: &[Expr]) {
        let StmtKind::Call {
            callee: Callee::Direct { func },
            ..
        } = &s.kind
        else {
            return;
        };
        let i = args.iter().position(|x| std::ptr::eq(x, a));
        let model = w.program.models.get(func);
        if let (Some(m), Some(i)) = (model, i) {
            if fills_argument(m, i as u32) {
                push(self.whole.entry(r).or_default(), f);
            }
        }
    }

    fn expr(&mut self, world: &World<'a>, at: Point, e: &'a Expr, written: bool) {
        let f = at.func;
        if written {
            match e {
                Expr::Field { record, name, .. } => {
                    push(self.written.entry((record, name)).or_default(), f)
                }
                Expr::Deref { .. } => {
                    let t = world.program.type_of(f, e);
                    if let Some(r) = t.and_then(|t| t.record.as_deref()) {
                        push(self.whole.entry(r).or_default(), f);
                    }
                }
                _ => {}
            }
        }
        fields_read(e, written, &mut |e| {
            if let Expr::Field { record, name, .. } = e {
                let all = self.read.entry((record, name)).or_default();
                if all.len() < 4 && all.last().is_none_or(|p| p.func != at.func) {
                    all.push(at);
                }
            }
        });
        walk(e, &mut |x| match x {
            Expr::Field { record, name, .. } => {
                push(self.fields.entry((record, name)).or_default(), f)
            }
            Expr::Var {
                scope: Scope::Global,
                name,
            } => push(self.globals.entry(name).or_default(), f),
            Expr::Addr { e } => {
                if let Expr::Field { record, name, .. } = &**e {
                    push(self.written.entry((record, name)).or_default(), f);
                }
                let node = match &**e {
                    Expr::Field { record, name, .. } => {
                        Node::Field(world.names.field(record, name))
                    }
                    Expr::Var {
                        scope: Scope::Global,
                        name,
                    } => Node::Global(name.as_str().into()),
                    _ => return,
                };
                if let Some(r) = world.program.type_of(f, e).and_then(pointee) {
                    self.lent.entry(r).or_default().insert(node);
                }
            }
            _ => {}
        });
    }

    /// The fields of a record that are read anywhere.
    pub fn read(&self, shape: &Shape) -> Mask {
        let names = shape.fields.iter();
        names
            .filter(|n| self.read.contains_key(&(&*shape.name, &***n)))
            .fold(0, |m, n| m | shape.bit(n))
    }

    /// Some of the reads of a field, each in another function.
    pub fn readers(&self, record: &str, field: &str) -> Vec<Point> {
        self.read.get(&(record, field)).cloned().unwrap_or_default()
    }

    /// Who writes the field, or whole objects of its type.
    pub fn writers(&self, record: &str, field: &str) -> Vec<FnIdx> {
        let one = self.written.get(&(record, field));
        let all = self.whole.get(record);
        one.into_iter().chain(all).flatten().copied().collect()
    }
}

struct Edge {
    to: Node,
    at: Point,
    certainty: f64,
    /// Which argument it is, where it is passed to a function.
    passed: Option<u32>,
}

struct View {
    origins: Origins,
    fills: HashMap<Root, Fill>,
    flows: HashMap<Node, Vec<Edge>>,
    reads: HashMap<Node, Vec<(Point, FieldId)>>,
}

pub struct Spread<'a> {
    pub world: &'a World<'a>,
    pub done: &'a Summaries<Rc<Summary>>,
    pub index: &'a Index<'a>,
    pub objects: &'a [Made],
    views: HashMap<FnIdx, Rc<View>>,
    lives: HashMap<(FnIdx, Root, Option<Spot>), Rc<Vec<(u32, u32, u32)>>>,
    close: HashMap<FnIdx, Rc<Facts>>,
    seen: HashMap<Stop, Visit>,
    todo: VecDeque<Stop>,
    hits: Vec<(Stop, Mask, Point)>,
    /// Functions without callers, by the type of their parameters.
    entries: HashMap<String, Vec<(FnIdx, u32)>>,
}

/// What is done with the object.
#[derive(Clone, Copy)]
enum Use {
    Read(Mask),
    Passed(u32),
}

/// What a test says about an object that lacks a field.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Guard {
    None,
    /// Another field was tested, with an unknown outcome for this object.
    Some,
    /// This object does not get past it, or the field was set by then.
    Safe,
}

impl<'a> Spread<'a> {
    pub fn new(
        world: &'a World<'a>,
        done: &'a Summaries<Rc<Summary>>,
        index: &'a Index<'a>,
        objects: &'a [Made],
    ) -> Spread<'a> {
        let mut entries: HashMap<String, Vec<(FnIdx, u32)>> = HashMap::new();
        for (f, func) in world.program.functions() {
            if world.program.calls().callers(&FnRef::Def(f)).is_empty() {
                for (p, i) in func.params.iter().zip(0..) {
                    if let Some(r) = pointee(&p.ty) {
                        entries.entry(r.to_string()).or_default().push((f, i));
                    }
                }
            }
        }
        Spread {
            world,
            done,
            index,
            objects,
            views: HashMap::new(),
            lives: HashMap::new(),
            close: HashMap::new(),
            seen: HashMap::new(),
            todo: VecDeque::new(),
            hits: vec![],
            entries,
        }
    }

    /// What holds the pointer in a place.
    fn node(&self, f: FnIdx, p: &Place) -> Option<Node> {
        let mut path = &p.path[..];
        while let Some((Proj::Index(_), rest)) = path.split_last() {
            path = rest;
        }
        Some(match (path.last(), &p.root) {
            (None, Root::Global(g)) => Node::Global(g.clone()),
            (None, r) => Node::Var(f, r.clone(), None),
            (Some(Proj::Field { record, name }), _) => {
                Node::Field(self.world.names.field(record, name))
            }
            (Some(Proj::Deref), Root::Param(n)) if path.len() == 1 => {
                Node::Out(f, self.world.program.param_index(f, n)?)
            }
            _ => return None,
        })
    }

    fn view(&mut self, f: FnIdx) -> Rc<View> {
        if let Some(v) = self.views.get(&f) {
            return v.clone();
        }
        let program = self.world.program;
        let mut flows: HashMap<Node, Vec<Edge>> = HashMap::new();
        let mut reads: HashMap<Node, Vec<(Point, FieldId)>> = HashMap::new();
        let mut flow = |from: Option<Node>,
                        to: Option<Node>,
                        at: Point,
                        certainty: f64,
                        passed: Option<u32>| {
            if let (Some(from), Some(mut to)) = (from, to) {
                if from != to {
                    if let Node::Var(g, _, spot) = &mut to {
                        *spot = (*g == f && passed.is_none()).then_some((at.block, at.stmt));
                    }
                    flows.entry(from).or_default().push(Edge {
                        to,
                        at,
                        certainty,
                        passed,
                    });
                }
            }
        };
        let node = |e: &Expr| self.node(f, &Place::of(strip_casts(e))?);
        let mut read = |e: &Expr, written: bool, at: Point| {
            fields_read(e, written, &mut |e| {
                let Some(p) = Place::of(e) else { return };
                let Some(k) = object_at(program, &p) else {
                    return;
                };
                let Some((record, name)) = top_field(program, &p.path[k + 1..]) else {
                    return;
                };
                let holder = Place {
                    root: p.root.clone(),
                    path: p.path[..k].to_vec(),
                };
                if let Some(n) = self.node(f, &holder) {
                    let field = self.world.names.field(record, name);
                    reads.entry(n).or_default().push((at, field));
                }
            });
        };
        for b in &program.func(f).blocks {
            for (s, stmt) in b.stmts.iter().zip(0..) {
                let at = Point {
                    func: f,
                    block: b.id,
                    stmt,
                };
                match &s.kind {
                    StmtKind::Assign { dst, src } => {
                        flow(node(src), node(dst), at, 1.0, None);
                        read(src, false, at);
                        read(dst, true, at);
                    }
                    StmtKind::Call { dst, args, callee } => {
                        args.iter().for_each(|a| read(a, false, at));
                        if let Callee::Indirect { expr } = callee {
                            read(expr, false, at);
                        }
                        dst.iter().for_each(|d| read(d, true, at));
                        let site = program.calls().site(at);
                        for t in site.into_iter().flat_map(|s| s.callees()) {
                            let same = program.model(&t.func).and_then(|m| m.returns_arg);
                            let same = same.and_then(|i| args.get(i as usize));
                            if let (Some(a), Some(d)) = (same, dst) {
                                flow(node(a), node(d), at, 1.0, None);
                            }
                            let Some(g) = t.func.def().filter(|_| t.via != Via::Signature) else {
                                continue;
                            };
                            let c = t.confidence;
                            if let Some(d) = dst {
                                flow(Some(Node::Ret(g)), node(d), at, c, None);
                            }
                            for ((a, p), i) in args.iter().zip(&program.func(g).params).zip(0..) {
                                match strip_casts(a) {
                                    Expr::Addr { e } => {
                                        flow(node(e), Some(Node::Out(g, i)), at, c, None);
                                        flow(Some(Node::Out(g, i)), node(e), at, c, None);
                                    }
                                    a => {
                                        let param = Root::Param(p.name.as_str().into());
                                        flow(
                                            node(a),
                                            Some(Node::Var(g, param, None)),
                                            at,
                                            c,
                                            Some(i),
                                        );
                                        if let Expr::Var {
                                            scope: Scope::Param,
                                            name,
                                        } = a
                                        {
                                            let own = program.param_index(f, name);
                                            let own = own.map(|j| Node::Out(f, j));
                                            flow(Some(Node::Out(g, i)), own, at, c, None);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            let at = Point {
                func: f,
                block: b.id,
                stmt: b.stmts.len() as u32,
            };
            if let Some(e) = term_expr(&b.term) {
                read(e, false, at);
            }
            if let TermKind::Return { value: Some(e) } = &b.term.kind {
                flow(node(e), Some(Node::Ret(f)), at, 1.0, None);
            }
        }
        let view = Rc::new(View {
            origins: Origins::new(f, program.func(f)),
            fills: self.world.fills(f, self.done),
            flows,
            reads,
        });
        self.views.insert(f, view.clone());
        view
    }

    /// Where a variable still has the value it got there: blocks with the
    /// first and last statement.
    fn live(&mut self, f: FnIdx, root: &Root, spot: Option<Spot>) -> Rc<Vec<(u32, u32, u32)>> {
        let key = (f, root.clone(), spot);
        if let Some(l) = self.lives.get(&key) {
            return l.clone();
        }
        let blocks = &self.world.program.func(f).blocks;
        let sets = |s: &Stmt| {
            let dst = match &s.kind {
                StmtKind::Assign { dst, .. } | StmtKind::Call { dst: Some(dst), .. } => dst,
                _ => return false,
            };
            matches!(dst, Expr::Var { .. }) && Place::of(dst).is_some_and(|p| p.root == *root)
        };
        let mut out = vec![];
        let start = spot.map_or((self.world.program.func(f).entry, 0), |(b, s)| (b, s + 1));
        let mut seen = HashSet::new();
        let mut todo = vec![start];
        while let Some((b, from)) = todo.pop() {
            let block = &blocks[b as usize];
            let mut rest = block.stmts.iter().zip(0..).skip(from as usize);
            match rest.find(|(s, _)| sets(s)) {
                Some((_, i)) => out.push((b, from, i)),
                None => {
                    out.push((b, from, block.stmts.len() as u32));
                    let next = flow::successors(&block.term.kind);
                    todo.extend(next.into_iter().filter(|n| seen.insert(*n)).map(|n| (n, 0)));
                }
            }
        }
        let out = Rc::new(out);
        self.lives.insert(key, out.clone());
        out
    }

    /// The fields of an object that `f` sets through this variable.
    fn filled(&mut self, f: FnIdx, root: &Root, shape: &Shape) -> Mask {
        let view = self.view(f);
        let first = view.origins.canon(Place::var(root.clone()));
        let fills = [Some(root), first.path.is_empty().then_some(&first.root)];
        let fills = fills.into_iter().flatten();
        fills
            .filter_map(|r| view.fills.get(r))
            .fold(0, |m, fill| m | self.world.covered(shape, fill))
    }

    /// What the callers of `f` set in the object it returns.
    fn filled_by_callers(&mut self, f: FnIdx, shape: &Shape) -> Mask {
        let program = self.world.program;
        let mut out = 0;
        for at in program.calls().callers(&FnRef::Def(f)) {
            let dst = program.call(*at).and_then(|c| c.dst).and_then(Place::of);
            if let Some(p) = dst.filter(|p| p.path.is_empty() && !p.is_global()) {
                out |= self.filled(at.func, &p.root, shape);
            }
        }
        out
    }

    fn arrive(&mut self, stop: Stop, now: Mask, later: Mask, how: Arrival) {
        if now | later == 0 {
            return;
        }
        let v = self.seen.entry(stop.clone()).or_default();
        let new = (now & !v.now) | (later & !v.later);
        if new != 0 {
            v.now |= now;
            v.later |= later;
            v.from.push(Arrival { fields: new, ..how });
            self.todo.push_back(stop);
        }
    }

    /// Follows every object, and returns the reads it gets to.
    pub fn run(mut self) -> Vec<Hit> {
        for (m, i) in self.objects.iter().zip(0..) {
            let shape = self.world.shape(m.rec);
            let asked = shape.judged & self.index.read(&shape);
            let mut later = if m.remains { m.unset & asked } else { 0 };
            if later != 0 && m.to_caller {
                later &= !self.filled_by_callers(m.at.func, &shape);
            }
            for g in &m.gifts {
                let how = Arrival {
                    fields: 0,
                    from: None,
                    at: g.at,
                    certainty: 1.0,
                };
                match &g.to {
                    To::Read(..) => {}
                    To::Argument(f, n) => {
                        let Some(p) = self.world.program.func(*f).params.get(*n as usize) else {
                            continue;
                        };
                        let node = Node::Var(*f, Root::Param(p.name.as_str().into()), None);
                        self.arrive((node, i, false), g.unset & asked, later, how);
                    }
                    To::Stored(p) => {
                        if let Some(node) = self.node(m.at.func, p) {
                            self.arrive((node, i, false), later, later, how);
                        } else {
                            self.lend(&(Node::Outside(m.rec), i, false), later, how);
                        }
                    }
                    To::Returned => {
                        let node = Node::Ret(m.at.func);
                        let unset = g.unset & asked;
                        self.arrive((node, i, false), unset, unset, how);
                    }
                }
            }
        }
        let mut steps = 0;
        while let Some(stop) = self.todo.pop_front() {
            steps += 1;
            if steps > MAX_STEPS {
                break;
            }
            self.visit(stop);
        }
        self.found()
    }

    /// Stored through a pointer to a pointer: into any that was lent.
    fn lend(&mut self, stop: &Stop, later: Mask, how: Arrival) {
        let shape = self.world.shape(self.objects[stop.1 as usize].rec);
        let lent = self.index.lent.get(&*shape.name);
        for n in lent.into_iter().flatten() {
            self.arrive((n.clone(), stop.1, stop.2), later, later, how.clone());
        }
    }

    fn visit(&mut self, stop: Stop) {
        let program = self.world.program;
        let visit = &self.seen[&stop];
        let (mut now, mut later) = (visit.now, visit.later);
        let object = &self.objects[stop.1 as usize];
        let shape = self.world.shape(object.rec);
        let users: Vec<FnIdx> = match &stop.0 {
            Node::Var(f, root, _) => {
                let e = match root {
                    Root::Param(n) => (Scope::Param, n),
                    Root::Local(n) => (Scope::Local, n),
                    Root::Temp(n) => (Scope::Temp, n),
                    Root::Global(n) => (Scope::Global, n),
                };
                let e = Expr::Var {
                    scope: e.0,
                    name: e.1.to_string(),
                };
                let other = program.type_of(*f, &e).is_some_and(|t| {
                    let to = t.elem.as_ref().filter(|_| t.kind == TyKind::Ptr);
                    to.is_some_and(|e| e.kind == TyKind::Record) && pointee(t) != Some(&*shape.name)
                });
                if other {
                    return;
                }
                vec![*f]
            }
            Node::Field(id) => {
                let (r, n) = self.world.names.field_name(*id);
                let users = self.index.fields.get(&(&*r, &*n));
                users.cloned().unwrap_or_default()
            }
            Node::Global(g) => self.index.globals.get(&**g).cloned().unwrap_or_default(),
            Node::Out(f, _) | Node::Ret(f) => {
                let callers = program.calls().callers(&FnRef::Def(*f));
                let mut users: Vec<FnIdx> = callers
                    .iter()
                    .filter(|at| !(matches!(stop.0, Node::Ret(_)) && self.takes(**at)))
                    .map(|at| at.func)
                    .collect();
                if callers.is_empty() {
                    let rec = Node::Outside(object.rec);
                    let how = Arrival {
                        fields: 0,
                        from: Some(stop.clone()),
                        at: self.seen[&stop].from[0].at,
                        certainty: 0.8,
                    };
                    self.arrive((rec, stop.1, stop.2), later, later, how);
                }
                if matches!(stop.0, Node::Out(..)) {
                    users.push(*f);
                }
                users.sort_unstable();
                users.dedup();
                users
            }
            Node::Outside(_) => {
                let entries = self.entries.get(&*shape.name).cloned();
                for (f, i) in entries.unwrap_or_default() {
                    let name = &program.func(f).params[i as usize].name;
                    let node = Node::Var(f, Root::Param(name.as_str().into()), None);
                    let how = Arrival {
                        fields: 0,
                        from: Some(stop.clone()),
                        at: Point {
                            func: f,
                            block: program.func(f).entry,
                            stmt: 0,
                        },
                        certainty: 1.0,
                    };
                    self.arrive((node, stop.1, stop.2), later, later, how);
                }
                return;
            }
        };
        for f in users {
            let view = self.view(f);
            let (key, live) = match &stop.0 {
                Node::Var(_, root, spot) => {
                    let live = self.live(f, root, *spot);
                    (Node::Var(f, root.clone(), None), Some(live))
                }
                n => (n.clone(), None),
            };
            let live = |at: &Point| {
                let within =
                    |x: &(u32, u32, u32)| x.0 == at.block && (x.1..=x.2).contains(&at.stmt);
                live.as_ref().is_none_or(|l| l.iter().any(within))
            };
            let reads = view.reads.get(&key).into_iter().flatten();
            for (at, field) in reads.filter(|r| live(&r.0)) {
                let (record, name) = self.world.names.field_name(*field);
                let bit = match *record == *shape.name {
                    true => shape.bit(&name),
                    false => 0,
                };
                if bit & now != 0 {
                    self.hits.push((stop.clone(), bit, *at));
                }
            }
            if let Node::Var(_, root, _) = &stop.0 {
                let filled = self.filled(f, root, &shape);
                now &= !filled;
                later &= !filled;
                if now | later == 0 {
                    return;
                }
            }
            let flows = view.flows.get(&key).into_iter().flatten();
            for e in flows.filter(|e| live(&e.at)) {
                let mut guarded = stop.2;
                if let Some(i) = e.passed {
                    match self.tested(e.at, Use::Passed(i), object, &shape) {
                        Guard::None => {}
                        Guard::Some => guarded = true,
                        Guard::Safe => continue,
                    }
                }
                let now = match e.to {
                    Node::Var(..) => now,
                    _ => later,
                };
                let how = Arrival {
                    fields: 0,
                    from: Some(stop.clone()),
                    at: e.at,
                    certainty: e.certainty,
                };
                // `p->next = make(); p = p->next; p->x = 1;`
                let mut loaded = 0;
                if matches!(
                    (&stop.0, &e.to),
                    (Node::Ret(_), Node::Field(_) | Node::Global(_))
                ) {
                    for e in view.flows.get(&e.to).into_iter().flatten() {
                        if let Node::Var(g, root, _) = &e.to {
                            if *g == f {
                                loaded |= self.filled(f, root, &shape);
                            }
                        }
                    }
                }
                let (now, later) = (now & !loaded, later & !loaded);
                self.arrive((e.to.clone(), stop.1, guarded), now, later, how);
            }
        }
    }

    /// Whether the function with this call goes on as the object's maker.
    fn takes(&self, at: Point) -> bool {
        let site = self.world.program.calls().site(at);
        let mut callees = site.into_iter().flat_map(|s| s.callees());
        callees.all(|t| self.done.of(&t.func).is_some_and(|s| s.gives.is_some()))
    }

    fn close(&mut self, f: FnIdx) -> Rc<Facts> {
        let world = self.world;
        let found = self.close.entry(f).or_insert_with(|| {
            let c = Collector {
                program: world.program,
                names: world.names,
                tests: true,
            };
            Rc::new(c.collect(f, world.traits))
        });
        found.clone()
    }

    /// What was tested or done before a read of `field`, or before the object
    /// is passed on.
    fn tested(&mut self, at: Point, used: Use, object: &Made, shape: &Shape) -> Guard {
        let field = match used {
            Use::Read(field) => Some(field),
            Use::Passed(_) => None,
        };
        let facts = self.close(at.func);
        let theirs = self.close(object.origin.func);
        let names = self.world.names;
        let top = |p: &Place| {
            let mut p = p.clone();
            while p.path.last().is_some_and(|x| *x != Proj::Deref) {
                p.path.pop();
            }
            p
        };
        let bit = |x: FieldId, base: &Place| {
            // A part of an embedded structure stands for all of it.
            let rest = &base.path[top(base).path.len()..];
            let (record, name) = match top_field(self.world.program, rest) {
                Some((r, n)) => (r.clone(), n.clone()),
                None => names.field_name(x),
            };
            if *record == *shape.name {
                shape.bit(&name)
            } else {
                0
            }
        };
        let mut best = None;
        let mut cases = vec![];
        match used {
            Use::Read(want) => {
                for e in facts.events.iter().filter(|e| e.at == at) {
                    let (Key::Read(x) | Key::Follow(x)) = e.key else {
                        continue;
                    };
                    if bit(x, &e.base) == want {
                        cases.push((top(&e.base), e.known.clone()));
                    }
                }
            }
            Use::Passed(i) => {
                for c in facts.calls.iter().filter(|c| c.at == at) {
                    let arg = c.args.get(i as usize);
                    let object = arg.and_then(|a| a.object.clone());
                    cases.extend(object.map(|o| (o, c.known.clone())));
                }
            }
        }
        for (base, known) in cases {
            let mut guard = Guard::None;
            // Compared with another pointer, such as the end of a list.
            let mut holder = base.clone();
            holder.path.pop();
            let part = names.split(&holder);
            for (i, must) in known.iter() {
                let fact = &facts.facts[*i as usize];
                let compared = match (&fact.what, &part) {
                    (Known::Looked(Topic::Value), _) => fact.base == holder,
                    (Known::Looked(Topic::Field(x, _)), Some((b, y))) => fact.base == *b && x == y,
                    _ => false,
                };
                // A setting that the maker looks at as well.
                let shared = matches!(
                    fact.what,
                    Known::Is(Topic::Value, _) | Known::Looked(Topic::Value)
                ) && fact.base.is_global()
                    && fact.base.path.is_empty()
                    && fact.base != holder
                    && theirs.facts.iter().any(|x| {
                        let test = matches!(
                            x.what,
                            Known::Is(Topic::Value, _) | Known::Looked(Topic::Value)
                        );
                        test && x.base == fact.base
                    });
                if *must && (compared || shared) {
                    guard = guard.max(Guard::Some);
                }
                if top(&fact.base) != base {
                    continue;
                }
                let new = match &fact.what {
                    Known::Set(x) if Some(bit(*x, &fact.base)) == field => Guard::Safe,
                    Known::Reset if field.is_some() && fact.base == base => Guard::Safe,
                    Known::Called(g, n) if field.is_some() && fact.base == base => {
                        let g = names.func_ref(*g);
                        let fill = self.done.of(&g).and_then(|s| s.fills.get(*n as usize));
                        let filled = fill.map_or(0, |x| self.world.covered(shape, x));
                        match field.is_some_and(|w| w & filled != 0) {
                            true => Guard::Safe,
                            false => Guard::None,
                        }
                    }
                    Known::Is(Topic::Field(x, mask), values) if *must => {
                        let b = bit(*x, &fact.base);
                        let known = object.consts.get(&b.trailing_zeros()).filter(|_| b != 0);
                        match known.map(|v| mask.map_or(*v, |m| v & m)) {
                            _ if Some(b) == field => Guard::None,
                            Some(v) if !values.contains(v) => Guard::Safe,
                            Some(_) => Guard::None,
                            None => Guard::Some,
                        }
                    }
                    Known::Looked(Topic::Field(x, _)) if *must => {
                        let b = bit(*x, &fact.base);
                        let (record, name) = names.field_name(*x);
                        let r = self.world.program.record(&record);
                        let f = r.and_then(|r| r.fields.iter().find(|f| f.name == *name));
                        let number = f.is_some_and(|f| f.ty.kind == TyKind::Int);
                        match number && Some(b) != field {
                            true => Guard::Some,
                            false => Guard::None,
                        }
                    }
                    Known::Is(Topic::Result(..), _) if *must => Guard::Some,
                    _ => Guard::None,
                };
                guard = guard.max(new);
            }
            best = Some(best.map_or(guard, |b: Guard| b.min(guard)));
        }
        best.unwrap_or(match field {
            // Nothing is known about how it is read.
            Some(_) => Guard::Safe,
            None => Guard::None,
        })
    }

    fn found(mut self) -> Vec<Hit> {
        let hits = std::mem::take(&mut self.hits);
        let mut seen = HashSet::new();
        let mut asked: BTreeMap<(Point, u32, Mask), Guard> = BTreeMap::new();
        let mut out = vec![];
        for (stop, field, at) in hits {
            if !seen.insert((stop.clone(), field, at)) {
                continue;
            }
            let object = &self.objects[stop.1 as usize];
            let shape = self.world.shape(object.rec);
            let guard = match asked.get(&(at, stop.1, field)) {
                Some(g) => *g,
                None => {
                    let g = self.tested(at, Use::Read(field), object, &shape);
                    asked.insert((at, stop.1, field), g);
                    g
                }
            };
            if guard == Guard::Safe {
                continue;
            }
            let mut path = vec![];
            let (mut kept, mut places, mut certainty) = (false, 0, 1.0);
            let mut cur = Some(stop.clone());
            while let Some(s) = cur {
                kept |= !matches!(s.0, Node::Var(..));
                places += usize::from(matches!(s.0, Node::Field(_) | Node::Global(_)));
                let from = &self.seen[&s].from;
                let how = from.iter().find(|a| a.fields & field != 0);
                let Some(how) = how else { break };
                path.push(how.at);
                certainty *= how.certainty;
                cur = how.from.clone();
                if path.len() > 40 {
                    break;
                }
            }
            path.reverse();
            out.push(Hit {
                object: stop.1,
                field,
                at,
                guarded: stop.2 || guard == Guard::Some,
                path,
                kept,
                places,
                certainty,
            });
        }
        out
    }
}
