//! Finds which sources are untrusted: the best path from a place where
//! untrusted data enters to every name it reaches.

use super::objects::{Objects, Slot, MAX_DEPTH};
use super::taint::{Link, Node, Shared};
use super::value::{Num, Src, INF};
use crate::ir::*;
use crate::program::expr::strip_casts;
use crate::program::{FnIdx, FnRef, Point, Program};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};
use std::rc::Rc;

/// Longer paths and weaker ones are not worth following.
const MIN: f64 = 0.3;

/// From here on, a path from a real source supports what decoding suggests.
const SUPPORT: f64 = 0.5;

/// How a name got untrusted data.
#[derive(Debug, Clone)]
pub struct Reach {
    pub confidence: f64,
    /// Interval of the value under that name.
    pub lo: Num,
    pub hi: Num,
    /// The length of a string that is there.
    pub measured: bool,
    /// Kind of the first source, and where it is.
    pub kind: String,
    pub text: String,
    pub origin: Point,
    /// The step that brought it here: from which name, and where.
    pub from: Option<(Node, Point)>,
    /// The way to this name, if it does not follow from `from`.
    pub trail: Option<Rc<[(Node, Point)]>>,
    /// It was put together from the bytes of a buffer on the way.
    pub decoded: bool,
}

/// Confidence that data of this kind is chosen by an attacker.
fn strength(kind: &str) -> f64 {
    match kind {
        "network" => 1.0,
        "user" => 0.9,
        "file" | "file or network" => 0.85,
        "command line" => 0.75,
        "environment" => 0.75,
        _ => 0.7,
    }
}

/// Whether a name stands for a number, not for what memory holds.
fn is_number(s: &Src) -> bool {
    matches!(
        s,
        Src::Param(_)
            | Src::ParamField(..)
            | Src::Part(..)
            | Src::Field(_)
            | Src::Global(_)
            | Src::Call(_, 0)
    )
}

struct Item(f64, Node);

impl PartialEq for Item {
    fn eq(&self, o: &Self) -> bool {
        self.cmp(o) == Ordering::Equal
    }
}
impl Eq for Item {}
impl PartialOrd for Item {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for Item {
    fn cmp(&self, o: &Self) -> Ordering {
        self.0.total_cmp(&o.0).then_with(|| o.1.cmp(&self.1))
    }
}

/// How likely it is that data taken from `here` at `at` is what was put there.
fn hop(program: &Program, here: &Reach, from: &Src, to: &Src, at: Point, writers: usize) -> f64 {
    let shared = matches!(
        from,
        Src::Field(_) | Src::FieldMem(_) | Src::Global(_) | Src::GlobalMem(_)
    );
    if !shared {
        return if matches!(to, Src::Read(_) | Src::Part(..)) {
            1.0
        } else {
            0.97
        };
    }
    // Any object of the type, at any time. Code that lies together usually
    // works on the same one; the more functions fill such objects, the less
    // likely it is that this one is meant.
    let last = here.trail.as_ref().and_then(|t| t.last()).map(|t| t.1);
    let put = last.or(here.from.as_ref().map(|f| f.1));
    match put.map(|p| p.func) {
        Some(f) if f == at.func => 1.0,
        Some(f) if program.func(f).loc.file == program.func(at.func).loc.file => 0.97,
        _ => 0.9 * (FEW as f64 / writers.max(FEW) as f64).powf(0.2),
    }
}

/// What the checks on the way leave of the confidence.
fn step(link: &Link, to: &Src) -> f64 {
    if link.trusted {
        return 0.0;
    }
    let limited = match (link.bounds.unchecked(), to) {
        (true, _) => 1.0,
        // Limits on numbers matter; those on what a string holds do not.
        (_, Src::ParamMem(_) | Src::ParamFieldMem(..) | Src::FieldMem(_) | Src::GlobalMem(_)) => {
            1.0
        }
        (false, _) if link.bounds.passed().iter().all(|c| c.wraps) => 0.8,
        (false, _) => 0.5,
    };
    limited * link.confidence
}

/// This many functions filling a field say nothing against it.
const FEW: usize = 4;

/// How likely it is that what comes out of a container for anything is what
/// was put there.
const ANYTHING: f64 = 0.5;

/// Fields and parameters declared as `void *` that are used as pointers to
/// several different structures. What one user keeps there says little about
/// what another finds.
fn containers(program: &Program) -> BTreeSet<Node> {
    fn record(t: &Ty) -> Option<String> {
        let to = t.elem.as_deref().filter(|_| t.kind == TyKind::Ptr)?;
        to.record.clone().filter(|_| to.kind == TyKind::Record)
    }
    let void = |t: &Ty| t.elem.as_ref().is_some_and(|e| e.kind == TyKind::Void);
    let mut views: BTreeMap<Node, BTreeSet<String>> = BTreeMap::new();
    let mut add = |n: Node, to: Option<String>| {
        views.entry(n).or_default().extend(to);
    };
    let field = |f: FnIdx, e: &Expr| match strip_casts(e) {
        e @ Expr::Field { record, name, .. } if program.type_of(f, e).is_some_and(void) => {
            Some((None, Src::FieldMem(Slot::of_type(record, name))))
        }
        _ => None,
    };
    // The frontend drops casts between pointers; the pointer keeps its type.
    let points_to = |f: FnIdx, e: &Expr| match strip_casts(e) {
        Expr::Addr { e } => {
            let t = program.type_of(f, e).filter(|t| t.kind == TyKind::Record);
            t.and_then(|t| t.record.clone())
        }
        e => program.type_of(f, e).and_then(record),
    };
    for (f, func) in program.functions() {
        for (b, block) in func.blocks.iter().enumerate() {
            for (s, i) in block.stmts.iter().zip(0..) {
                match &s.kind {
                    StmtKind::Assign { dst, src } => {
                        for (x, other) in [(src, dst), (dst, src)] {
                            if let Some(n) = field(f, x) {
                                add(n, program.type_of(f, other).and_then(record));
                            }
                        }
                    }
                    StmtKind::Call { args, .. } => {
                        let at = Point {
                            func: f,
                            block: b as u32,
                            stmt: i,
                        };
                        let callees = program.calls().site(at).into_iter();
                        let callees = callees.flat_map(|s| s.callees());
                        for g in callees.filter_map(|t| t.func.def()) {
                            for (j, (a, p)) in args.iter().zip(&program.func(g).params).enumerate()
                            {
                                if let Some(n) = field(f, a) {
                                    add(n, record(&p.ty));
                                }
                                if void(&p.ty) {
                                    let n = (Some(g), Src::ParamMem(j as u32));
                                    add(n, points_to(f, a));
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    views.retain(|_, v| v.len() > 2);
    views.into_keys().collect()
}

/// Fields that lead to structures made of nothing but pointers to more of
/// them. Such a list keeps memory that is not in use: what it held before is
/// not what its next user finds.
fn free_lists(program: &Program) -> BTreeSet<Node> {
    fn to(t: &Ty) -> Option<&str> {
        match t.kind {
            TyKind::Ptr | TyKind::Array => to(t.elem.as_deref()?),
            TyKind::Record => t.record.as_deref(),
            _ => None,
        }
    }
    let empty = |name: &str| {
        let r = program.record(name);
        r.is_some_and(|r| {
            let own = |t: &Ty| t.kind == TyKind::Ptr && to(t) == Some(name);
            !r.fields.is_empty() && r.fields.iter().all(|f| own(&f.ty))
        })
    };
    let mut out = BTreeSet::new();
    for r in program.records() {
        for f in &r.fields {
            if f.ty.kind != TyKind::Record && to(&f.ty).is_some_and(empty) {
                out.insert((None, Src::FieldMem(Slot::of_type(&r.name, &f.name))));
            }
        }
    }
    out
}

/// How likely it is that a pointer to a structure whose origin is not known
/// points to one that is embedded in another.
const EMBEDDED: f64 = 0.9;

/// The names under which a value that was read as `n` may have been stored:
/// `n` itself and, for a field of a parameter's object, those of the objects
/// it may stand for.
pub fn aliases(objects: &Objects, n: &Node) -> Vec<Node> {
    let mut out = vec![n.clone()];
    match n {
        (Some(f), Src::ParamField(i, s)) => {
            out.extend(objects.homes((*f, *i), s).map(|s| (None, Src::Field(s))))
        }
        (Some(f), Src::ParamFieldMem(i, s)) => {
            out.extend(objects.homes((*f, *i), s).map(|s| (None, Src::FieldMem(s))))
        }
        _ => {}
    }
    out
}

/// Connects everything. `used` are the names of the values that matter.
pub fn trace(
    program: &Program,
    objects: &Objects,
    shared: &Shared,
    used: &BTreeSet<Node>,
) -> BTreeMap<Node, Reach> {
    let mut real = BTreeMap::new();
    for (s, o) in &shared.origins {
        let Src::Call(at, _) = s else { continue };
        let confidence = strength(&o.kind);
        let reach = Reach {
            confidence,
            lo: -INF,
            hi: INF,
            measured: false,
            kind: o.kind.clone(),
            text: o.text.clone(),
            origin: *at,
            from: None,
            trail: None,
            decoded: false,
        };
        real.insert((None, s.clone()), reach);
    }
    let graph = Graph::new(program, objects, shared, used);
    // First without the integers that only look like external data. If one of
    // them turns out to come from a real source, both speak for it.
    let reached = graph.follow(real.clone());
    for (s, (at, sure)) in &shared.decoded {
        let n = (None, s.clone());
        let looks = strength("decoded") * sure;
        if let Some(r) = reached.get(&n).filter(|r| r.confidence >= SUPPORT) {
            let way = path(&reached, &n);
            let reach = Reach {
                confidence: 1.0 - (1.0 - looks) * (1.0 - r.confidence),
                from: None,
                trail: Some(way.into_iter().map(|(n, at)| (n.clone(), at)).collect()),
                decoded: true,
                ..r.clone()
            };
            real.insert(n, reach);
            continue;
        }
        let reach = Reach {
            confidence: looks,
            lo: -INF,
            hi: INF,
            measured: false,
            kind: "decoded".into(),
            text: "bytes of a buffer".into(),
            origin: *at,
            from: None,
            trail: None,
            decoded: true,
        };
        real.insert(n, reach);
    }
    graph.follow(real)
}

struct Graph<'a> {
    program: &'a Program,
    /// `void *` fields that hold many different structures.
    containers: BTreeSet<Node>,
    free: BTreeSet<Node>,
    next: BTreeMap<Node, Vec<(&'a Node, Point, &'a Link)>>,
    /// Fields of an object handed on to another function.
    passed: BTreeMap<Node, Vec<(Node, Point, f64)>>,
    /// Other names of the same field.
    also: BTreeMap<Node, BTreeSet<Node>>,
    /// How many functions put something under a name.
    writers: BTreeMap<&'a Node, usize>,
}

/// Names a field, or its content.
type Make = fn(Slot) -> Src;

/// The slot of a field's name, and how to name another slot the same way.
fn slot(s: &Src) -> Option<(&Slot, Make)> {
    match s {
        Src::Field(s) => Some((s, Src::Field)),
        Src::FieldMem(s) => Some((s, Src::FieldMem)),
        _ => None,
    }
}

impl<'a> Graph<'a> {
    fn new(
        program: &'a Program,
        objects: &Objects,
        shared: &'a Shared,
        used: &BTreeSet<Node>,
    ) -> Self {
        let mut next: BTreeMap<_, Vec<_>> = BTreeMap::new();
        let mut funcs: BTreeMap<_, BTreeSet<_>> = BTreeMap::new();
        let mut names: BTreeSet<Node> = BTreeSet::new();
        for ((to, from, at), link) in &shared.links {
            for from in aliases(objects, from) {
                if from != *to {
                    next.entry(from).or_default().push((to, *at, link));
                }
            }
            funcs.entry(to).or_default().insert(at.func);
            names.insert(to.clone());
        }
        let writers = funcs.into_iter().map(|(n, f)| (n, f.len())).collect();
        let mut also: BTreeMap<Node, BTreeSet<Node>> = BTreeMap::new();
        for n in names.iter().chain(next.keys()).chain(used) {
            for n in aliases(objects, n) {
                let Some((s, make)) = slot(&n.1) else {
                    continue;
                };
                for short in objects.suffixes(s) {
                    let short = (None, make(short));
                    also.entry(short.clone()).or_default().insert(n.clone());
                    also.entry(n.clone()).or_default().insert(short);
                }
            }
        }
        Graph {
            program,
            containers: containers(program),
            free: free_lists(program),
            passed: passed(objects, next.keys().chain(used)),
            next,
            also,
            writers,
        }
    }

    /// The best path to every name that `out` leads to.
    fn follow(&self, mut out: BTreeMap<Node, Reach>) -> BTreeMap<Node, Reach> {
        let start = out.iter().map(|(n, r)| Item(r.confidence, n.clone()));
        let mut todo: BinaryHeap<Item> = start.collect();
        while let Some(Item(c, n)) = todo.pop() {
            let here = &out[&n];
            if here.confidence > c {
                continue;
            }
            if self.is_among(&self.free, &n) {
                continue;
            }
            let here = here.clone();
            let writers = self.writers.get(&n).copied().unwrap_or(0);
            for (to, at, link) in self.next.get(&n).into_iter().flatten() {
                let mut near = hop(self.program, &here, &n.1, &to.1, *at, writers);
                if self.is_among(&self.containers, &n) {
                    near *= ANYTHING;
                }
                let confidence = c * near * step(link, &to.1);
                if confidence < MIN || out.get(*to).is_some_and(|r| r.confidence >= confidence) {
                    continue;
                }
                let (mut lo, mut hi) = (link.bounds.lo, link.bounds.hi);
                if link.bounds.raw {
                    (lo, hi) = (lo.max(here.lo), hi.min(here.hi));
                }
                if link.bounds.neg {
                    lo = -INF;
                }
                let reach = Reach {
                    confidence,
                    lo,
                    hi,
                    measured: link.bounds.measured || is_number(&to.1) && here.measured,
                    from: Some((n.clone(), *at)),
                    trail: None,
                    ..here.clone()
                };
                out.insert((*to).clone(), reach);
                todo.push(Item(confidence, (*to).clone()));
            }
            let put = here.trail.as_ref().and_then(|t| t.last()).map(|t| t.1);
            let put = put
                .or(here.from.as_ref().map(|f| f.1))
                .unwrap_or(here.origin);
            let also = self.also.get(&n).into_iter().flatten();
            let also = also.map(|to| (to, put, EMBEDDED));
            let passed = self.passed.get(&n).into_iter().flatten();
            for (to, at, near) in also.chain(passed.map(|(to, at, c)| (to, *at, 0.97 * c))) {
                let confidence = c * near;
                if confidence < MIN || out.get(to).is_some_and(|r| r.confidence >= confidence) {
                    continue;
                }
                let reach = Reach {
                    confidence,
                    from: Some((n.clone(), at)),
                    trail: None,
                    ..here.clone()
                };
                out.insert(to.clone(), reach);
                todo.push(Item(confidence, to.clone()));
            }
        }
        out
    }

    fn is_among(&self, fields: &BTreeSet<Node>, n: &Node) -> bool {
        match &n.1 {
            Src::FieldMem(s) | Src::ParamFieldMem(_, s) => {
                fields.contains(&(None, Src::FieldMem(s.typed())))
            }
            Src::ParamMem(_) => fields.contains(n),
            _ => false,
        }
    }
}

/// Where a parameter's object is handed on, for the fields somebody reads.
fn passed<'n>(
    objects: &Objects,
    read: impl Iterator<Item = &'n Node>,
) -> BTreeMap<Node, Vec<(Node, Point, f64)>> {
    let mut into: BTreeMap<_, Vec<_>> = BTreeMap::new();
    for p in &objects.passes {
        into.entry(p.to).or_default().push(p);
    }
    let mut out: BTreeMap<Node, Vec<(Node, Point, f64)>> = BTreeMap::new();
    let mut seen: BTreeSet<Node> = read.cloned().collect();
    let mut todo: Vec<Node> = seen.iter().cloned().collect();
    while let Some(n) = todo.pop() {
        let (i, s, make): (_, _, fn(u32, Slot) -> Src) = match &n.1 {
            Src::ParamField(i, s) => (i, s, Src::ParamField),
            Src::ParamFieldMem(i, s) => (i, s, Src::ParamFieldMem),
            _ => continue,
        };
        let g = n.0.expect("parameters have owners");
        for p in into.get(&(g, *i)).into_iter().flatten() {
            let (f, k) = p.from;
            // Only closed objects need this: others have a name everywhere.
            if !objects.of(f).params[k as usize].closed {
                continue;
            }
            let s = p.inside.join(s);
            if s.path().len() > MAX_DEPTH {
                continue;
            }
            let from = (Some(f), make(k, s));
            if from == n {
                continue;
            }
            out.entry(from.clone())
                .or_default()
                .push((n.clone(), p.at, p.confidence));
            if seen.insert(from.clone()) {
                todo.push(from);
            }
        }
    }
    out
}

/// Ways this much weaker than the best one are still as good an explanation.
const AS_GOOD: f64 = 0.9;
/// How many callers up two functions are looked at to see what joins them.
const MAX_CALLERS: u32 = 4;

/// The functions above `f`, and how many calls away.
fn above(program: &Program, f: FnIdx) -> BTreeMap<FnIdx, u32> {
    let mut out = BTreeMap::from([(f, 0)]);
    let mut last = vec![f];
    for depth in 1..=MAX_CALLERS {
        let mut next = vec![];
        for f in last {
            for at in program.calls().callers(&FnRef::Def(f)) {
                if !out.contains_key(&at.func) {
                    out.insert(at.func, depth);
                    next.push(at.func);
                }
            }
        }
        last = next;
    }
    out
}

/// Calls between two functions, by way of a common caller.
fn distance(a: &BTreeMap<FnIdx, u32>, b: &BTreeMap<FnIdx, u32>) -> u32 {
    let common = a.iter().filter_map(|(f, x)| Some(x + b.get(f)?));
    common.min().unwrap_or(2 * MAX_CALLERS + 1)
}

/// Like [`path`], for data that the function `reader` finds under the name
/// `n`. If several functions are about equally likely to have put it there,
/// the one closest to the reader is shown: a name has one best path, but its
/// readers may belong to different parts of the program.
pub fn path_for(
    program: &Program,
    objects: &Objects,
    shared: &Shared,
    reached: &BTreeMap<Node, Reach>,
    n: &Node,
    reader: FnIdx,
) -> Vec<(Node, Point)> {
    let mut out: Vec<(Node, Point)> = vec![];
    let mut seen = BTreeSet::new();
    let mut reader = reader;
    let mut n = n.clone();
    while let Some(r) = reached.get(&n) {
        if !seen.insert(n.clone()) || out.len() > 40 {
            // Went in a circle: keep to the best path.
            let whole = path(reached, &n);
            out.extend(whole.into_iter().rev().map(|(n, at)| (n.clone(), at)));
            break;
        }
        let known = match &r.trail {
            // The way to a decoded number ends with itself.
            Some(way) => match way[..] {
                [.., ref from, (_, at)] => Some((from.0.clone(), at)),
                _ => None,
            },
            None => r.from.clone(),
        };
        let Some(mut step) = known else {
            out.push((n, r.origin));
            break;
        };
        if matches!(n.1, Src::Field(_) | Src::FieldMem(_)) {
            let first = Point {
                func: FnIdx(0),
                block: 0,
                stmt: 0,
            };
            let links = shared.links.range((n.clone(), (None, Src::Plain), first)..);
            let mut ways: Vec<(f64, Node, Point)> = vec![];
            for ((_, from, at), link) in links.take_while(|(k, _)| k.0 == n) {
                for from in aliases(objects, from) {
                    let Some(x) = reached.get(&from).filter(|x| x.kind == r.kind) else {
                        continue;
                    };
                    let c = x.confidence * self::step(link, &n.1);
                    if !seen.contains(&from) {
                        ways.push((c, from, *at));
                    }
                }
            }
            let best = ways.iter().map(|w| w.0).fold(0.0, f64::max);
            let from_here = above(program, reader);
            let near = |w: &(f64, Node, Point)| distance(&from_here, &above(program, w.2.func));
            let good = ways
                .into_iter()
                .filter(|w| w.0 >= best * AS_GOOD && best > 0.0);
            // The first of equals, so that the order of names decides.
            let chosen = good.map(|w| (near(&w), w)).reduce(|a, b| {
                let better = b.0 < a.0 || b.0 == a.0 && b.1 .0 > a.1 .0;
                if better {
                    b
                } else {
                    a
                }
            });
            if let Some((_, (_, from, at))) = chosen {
                step = (from, at);
                reader = at.func;
            }
        } else {
            reader = step.1.func;
        }
        out.push((n, step.1));
        n = step.0;
    }
    out.reverse();
    out
}

/// The names on the way from the source to `n`, source first.
pub fn path<'a>(reached: &'a BTreeMap<Node, Reach>, n: &Node) -> Vec<(&'a Node, Point)> {
    let mut out: Vec<(&Node, Point)> = vec![];
    let mut cur = reached.get_key_value(n);
    while let Some((n, r)) = cur {
        let at = r.from.as_ref().map_or(r.origin, |f| f.1);
        if out.len() > 40 {
            break;
        }
        if let Some(way) = &r.trail {
            out.extend(way.iter().rev().map(|(n, at)| (n, *at)));
            break;
        }
        out.push((n, at));
        cur = r.from.as_ref().and_then(|(p, _)| reached.get_key_value(p));
    }
    out.reverse();
    out
}
