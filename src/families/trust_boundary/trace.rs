//! Finds which sources are untrusted: the best path from a place where
//! untrusted data enters to every name it reaches.

use super::taint::{Link, Node, Shared};
use super::value::{Num, Src, INF};
use crate::program::Point;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BinaryHeap};

/// Longer paths and weaker ones are not worth following.
const MIN: f64 = 0.15;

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
}

/// Confidence that data of this kind is chosen by an attacker.
fn strength(kind: &str) -> f64 {
    match kind {
        "network" => 1.0,
        "user" => 0.9,
        "file" => 0.85,
        "command line" => 0.75,
        "environment" => 0.75,
        _ => 0.7,
    }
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

fn step(link: &Link, from: &Src, to: &Src) -> f64 {
    if link.trusted {
        return 0.0;
    }
    let shared = |s: &Src| {
        matches!(
            s,
            Src::Field(..) | Src::FieldMem(..) | Src::Global(_) | Src::GlobalMem(_)
        )
    };
    let hop = match (shared(from), to) {
        // Any object of the type, at any time.
        (true, _) => 0.95,
        (_, Src::Read(_)) => 1.0,
        _ => 0.98,
    };
    let limited = match (link.bounds.checks.is_empty(), to) {
        (true, _) => 1.0,
        // Limits on numbers matter; those on what a string holds do not.
        (_, Src::ParamMem(_) | Src::FieldMem(..) | Src::GlobalMem(_)) => 1.0,
        (false, _) if link.bounds.checks.iter().all(|c| c.wraps) => 0.8,
        (false, _) => 0.5,
    };
    hop * limited * link.confidence
}

pub fn trace(shared: &Shared) -> BTreeMap<Node, Reach> {
    let mut out: BTreeMap<Node, Reach> = BTreeMap::new();
    let mut todo = BinaryHeap::new();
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
        };
        out.insert((None, s.clone()), reach);
        todo.push(Item(confidence, (None, s.clone())));
    }
    for at in &shared.decoded {
        let n = (None, Src::Read(*at));
        let reach = Reach {
            confidence: strength("decoded"),
            lo: -INF,
            hi: INF,
            measured: false,
            kind: "decoded".into(),
            text: "bytes of a buffer".into(),
            origin: *at,
            from: None,
        };
        todo.push(Item(reach.confidence, n.clone()));
        out.insert(n, reach);
    }
    let mut next: BTreeMap<&Node, Vec<(&Node, Point, &Link)>> = BTreeMap::new();
    for ((to, from, at), link) in &shared.links {
        next.entry(from).or_default().push((to, *at, link));
    }
    while let Some(Item(c, n)) = todo.pop() {
        let here = &out[&n];
        if here.confidence > c {
            continue;
        }
        let here = here.clone();
        for (to, at, link) in next.get(&n).into_iter().flatten() {
            let confidence = c * step(link, &n.1, &to.1);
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
                measured: link.bounds.measured || link.bounds.raw && here.measured,
                from: Some((n.clone(), *at)),
                ..here.clone()
            };
            out.insert((*to).clone(), reach);
            todo.push(Item(confidence, (*to).clone()));
        }
    }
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
        out.push((n, at));
        cur = r.from.as_ref().and_then(|(p, _)| reached.get_key_value(p));
    }
    out.reverse();
    out
}
