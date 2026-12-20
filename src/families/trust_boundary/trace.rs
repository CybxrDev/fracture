//! Finds which sources are untrusted: the best path from a place where
//! untrusted data enters to every name it reaches.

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
        Src::Param(_) | Src::Field(..) | Src::Global(_) | Src::Call(_, 0)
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
        Src::Field(..) | Src::FieldMem(..) | Src::Global(_) | Src::GlobalMem(_)
    );
    if !shared {
        return if matches!(to, Src::Read(_)) {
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
        (_, Src::ParamMem(_) | Src::FieldMem(..) | Src::GlobalMem(_)) => 1.0,
        (false, _) if link.bounds.checks.iter().all(|c| c.wraps) => 0.8,
        (false, _) => 0.5,
    };
    limited * link.confidence
}

/// This many functions filling a field say nothing against it.
const FEW: usize = 4;

/// How likely it is that what comes out of a container for anything is what
/// was put there.
const ANYTHING: f64 = 0.5;

/// Fields declared as `void *` that are used as pointers to several different
/// structures. What one user keeps there says little about what another finds.
fn containers(program: &Program) -> BTreeSet<Src> {
    let record = |t: &Ty| -> Option<String> {
        let to = t.elem.as_deref().filter(|_| t.kind == TyKind::Ptr)?;
        to.record.clone().filter(|_| to.kind == TyKind::Record)
    };
    let mut views: BTreeMap<Src, BTreeSet<String>> = BTreeMap::new();
    let mut view = |f: FnIdx, e: &Expr, as_type: Option<&Ty>| {
        let e = strip_casts(e);
        let Expr::Field {
            record: r, name, ..
        } = e
        else {
            return;
        };
        let void = |t: &Ty| t.elem.as_ref().is_some_and(|e| e.kind == TyKind::Void);
        if let (Some(to), true) = (
            as_type.and_then(record),
            program.type_of(f, e).is_some_and(void),
        ) {
            let field = Src::FieldMem(r.as_str().into(), name.as_str().into());
            views.entry(field).or_default().insert(to);
        }
    };
    for (f, func) in program.functions() {
        for s in func.blocks.iter().flat_map(|b| &b.stmts) {
            match &s.kind {
                StmtKind::Assign { dst, src } => {
                    view(f, src, program.type_of(f, dst));
                    view(f, dst, program.type_of(f, src));
                }
                StmtKind::Call {
                    callee: Callee::Direct { func },
                    args,
                    ..
                } => {
                    for g in program.resolve(f, func).iter().filter_map(FnRef::def) {
                        for (a, p) in args.iter().zip(&program.func(g).params) {
                            view(f, a, Some(&p.ty));
                        }
                    }
                }
                _ => {}
            }
        }
    }
    views.retain(|_, v| v.len() > 2);
    views.into_keys().collect()
}

pub fn trace(program: &Program, shared: &Shared) -> BTreeMap<Node, Reach> {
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
    let graph = Graph::new(program, shared);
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
    containers: BTreeSet<Src>,
    next: BTreeMap<&'a Node, Vec<(&'a Node, Point, &'a Link)>>,
    /// How many functions put something under a name.
    writers: BTreeMap<&'a Node, usize>,
}

impl<'a> Graph<'a> {
    fn new(program: &'a Program, shared: &'a Shared) -> Self {
        let mut next: BTreeMap<_, Vec<_>> = BTreeMap::new();
        let mut funcs: BTreeMap<_, BTreeSet<_>> = BTreeMap::new();
        for ((to, from, at), link) in &shared.links {
            next.entry(from).or_default().push((to, *at, link));
            funcs.entry(to).or_default().insert(at.func);
        }
        let writers = funcs.into_iter().map(|(n, f)| (n, f.len())).collect();
        Graph {
            program,
            containers: containers(program),
            next,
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
            let here = here.clone();
            let writers = self.writers.get(&n).copied().unwrap_or(0);
            for (to, at, link) in self.next.get(&n).into_iter().flatten() {
                let mut near = hop(self.program, &here, &n.1, &to.1, *at, writers);
                if self.containers.contains(&n.1) {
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
        }
        out
    }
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
