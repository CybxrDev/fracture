//! Decides about the places that [`super::growth`] and [`super::limits`]
//! found by their shape, now that it is known where values come from.

use super::growth::{Ask, Growth, Level};
use super::limits::{Below, Entries, Late};
use super::probe::Probe;
use super::taint::{node, Node};
use super::value::{Num, Src, Val};
use super::{input_text, Judge};
use crate::contract::*;
use crate::families::Store;
use crate::ir::Loc;
use crate::program::expr::show;
use crate::program::*;

/// How certain a comparison that cannot work is a mistake, whoever chooses
/// the numbers.
const POINTLESS: f64 = 0.65;

/// Everything found by shape, in one program.
#[derive(Default)]
pub struct Shapes {
    pub growths: Vec<Growth>,
    pub below: Vec<Below>,
    pub late: Vec<Late>,
    pub entries: Vec<Entries>,
    pub probe: Probe,
}

impl Shapes {
    pub fn of(program: &Program) -> Shapes {
        let mut out = Shapes::default();
        let growths = super::growth::Growths::new(program);
        for (f, _) in program.functions() {
            let probe = &mut out.probe;
            let shape = super::loops::Shape::of(program, f);
            let late = super::limits::late(program, f, shape.as_ref(), probe);
            out.late.extend(late);
            out.entries
                .extend(super::limits::entries(program, f, probe));
            if let Some(shape) = shape {
                out.growths.extend(growths.find(&shape, probe));
                out.below.extend(super::limits::below(&shape, probe));
            }
        }
        out
    }

    /// Names of the values that matter here.
    pub fn used(&self) -> impl Iterator<Item = Node> + '_ {
        self.probe.answers().flat_map(|(at, a)| {
            let all = a.val.sources().chain(a.mem.sources());
            all.map(move |(s, _)| node(at.func, s))
        })
    }
}

/// An assumption about a number, and what its finding says.
struct Claim<'a> {
    at: Point,
    /// The number, and what it has to stay below.
    what: &'a str,
    by: Option<String>,
    statement: String,
    evidence: Evidence,
}

impl Judge<'_> {
    pub fn shapes(&self, all: &Shapes, store: &mut Store) {
        for g in &all.growths {
            self.growth(g, &all.probe, store);
        }
        for b in &all.below {
            self.below(b, &all.probe, store);
        }
        for l in &all.late {
            self.late(l, &all.probe, store);
        }
        for e in &all.entries {
            self.entries(e, &all.probe, store);
        }
    }

    /// The likeliest untrusted source of a value.
    fn worst(&self, f: FnIdx, v: &Val) -> Option<(Node, f64)> {
        let found = v.sources().filter_map(|(s, _)| {
            let (n, r) = self.find(f, s).or_else(|| self.filled(s))?;
            Some((n, r.confidence))
        });
        found.reduce(likelier)
    }

    /// The same for something that is only tested. Comparisons on the way do
    /// not make its origin less certain: they are how input is taken apart.
    fn decides(&self, f: FnIdx, v: &Val) -> Option<(Node, f64)> {
        let deeper = v.sources().flat_map(|(s, _)| self.taint.stands_for(s));
        let deeper = deeper.filter_map(|s| {
            let (n, r) = self.find(f, &s)?;
            Some((n, r.confidence))
        });
        self.worst(f, v).into_iter().chain(deeper).reduce(likelier)
    }

    /// If `s` is what a call returned that also handed out input, what it
    /// returned depends on that input.
    fn filled(&self, s: &Src) -> Option<(Node, &super::trace::Reach)> {
        let Src::Call(at, 0) = s else { return None };
        let from = (None, Src::Call(*at, 1));
        let to = (None, Src::Call(*at, u32::MAX));
        let all = self.reached.range(from..to).map(|(n, r)| (n.clone(), r));
        all.reduce(|a, b| match b.1.confidence > a.1.confidence {
            true => b,
            false => a,
        })
    }

    fn claim(&self, c: &Claim, store: &mut Store) -> String {
        let func = self.program().func(c.at.func);
        let mut a = Assumption::new(
            Family::TrustBoundary,
            &func.id,
            Subject::Object {
                func: func.id.clone(),
                path: c.what.into(),
            },
            Predicate::Bounded { by: c.by.clone() },
            format!("`{}` assumes that {}", func.name, c.statement),
            self.program().loc(c.at),
        );
        a.evidence.push(c.evidence.clone());
        store.assume(a)
    }

    fn note(&self, at: Point, text: impl Into<String>) -> Evidence {
        let program = self.program();
        Evidence::new(program.loc(at), &program.func(at.func).id, text)
    }

    /// A comparison, as a guarantee.
    fn compares(&self, at: Point, what: &str, text: String, store: &mut Store) -> String {
        let func = self.program().func(at.func);
        let loc: &Loc = self.program().loc(at);
        let mut g = Guarantee::new(
            Family::TrustBoundary,
            &func.id,
            Subject::Object {
                func: func.id.clone(),
                path: what.into(),
            },
            Predicate::Bounded { by: None },
            format!("`{}` {text}", func.name),
        );
        g.evidence.push(Evidence::new(loc, &func.id, text));
        store.guarantee(g)
    }

    /// Whether the input decides when a loop ends, and by what.
    fn endless<'g>(&self, l: &'g Level, room: u64, probe: &Probe) -> Option<(&'g Ask, Node, f64)> {
        let ask = |a: &'g Ask, limit: bool| {
            if a.counted || a.extent.is_some_and(|n| n <= room) {
                return None;
            }
            let v = probe.get(a.at, &a.e)?;
            let v = if a.content { &v.mem } else { &v.val };
            // A count that was compared with anything may well fit.
            let known =
                |v: &Val| v.hull().1 <= Num::from(room) || v.sources().any(|(_, b)| !b.unchecked());
            if limit && !a.content && known(v) {
                return None;
            }
            let (n, c) = match limit {
                true => self.worst(a.at.func, v)?,
                false => self.decides(a.at.func, v)?,
            };
            Some((a, n, c))
        };
        let limits: Vec<_> = l.limits.iter().map(|a| ask(a, true)).collect();
        if limits.iter().any(|l| l.is_none()) {
            return None;
        }
        let ends = l.ends.iter().map(|a| ask(a, false));
        let all = limits.into_iter().chain(ends).flatten();
        all.reduce(|a, b| if b.2 > a.2 { b } else { a })
    }

    fn growth(&self, g: &Growth, probe: &Probe, store: &mut Store) {
        let (n, array) = (&g.position, &g.array);
        let name = &self.program().func(g.at.func).name;
        let writes = match g.index {
            Some(_) => format!("writes to `{array}` at `{n}`, which moves on in every round"),
            None => format!("writes to `{array}` through `{n}`, which moves on in every round"),
        };
        let id = self.claim(
            &Claim {
                at: g.at,
                what: n,
                by: Some(array.clone()),
                statement: format!("`{array}` has room for one more element at `{n}`"),
                evidence: self.note(g.at, writes.clone()),
            },
            store,
        );
        let index = g.index.as_ref().and_then(|i| probe.get(g.at, i));
        let small = index.is_some_and(|a| {
            let checked = a.val.0.values().all(|b| !b.unchecked());
            a.val.hull().1 < Num::from(g.room) || checked
        });
        if g.looked.is_some() || small {
            let by: Vec<String> = g
                .looked
                .iter()
                .map(|at| self.compares(*at, n, format!("looks at `{n}` on the way"), store))
                .collect();
            store.settle(&id, &by, Status::Satisfied);
            return;
        }
        let mut levels = g.levels.iter();
        let Some((ask, source, sure)) = levels.find_map(|l| self.endless(l, g.room, probe)) else {
            return;
        };
        let (reach, mut path, origin) = self.way(g.at.func, &source, store);
        let mut guarantees = vec![origin];
        let ended = show(&ask.e);
        path.push(self.note(ask.at, format!("goes on or stops by `{ended}`")));
        path.push(self.note(g.at, writes));
        for at in g.elsewhere.iter().chain(&g.caller) {
            let text = format!("compares `{n}`, but not on the way to this write");
            guarantees.push(self.compares(*at, n, text, store));
        }
        let mut f = Finding::new(
            Family::TrustBoundary,
            &id,
            guarantees,
            &self.program().func(reach.origin.func).id,
            format!(
                "`{name}` fills `{array}` at `{n}` for as long as the input goes on, and never \
                 compares `{n}` with its {} elements",
                g.room
            ),
            format!(
                "The loop ends by `{ended}`, {}. Every round moves `{n}` on, and nothing on the \
                 way looks at how far it is. Enough input makes it write past the end of \
                 `{array}`.",
                input_text(&reach.kind)
            ),
        );
        f.cwe = Some(787);
        f.path = path;
        f.factor(format!("untrusted: {}", reach.kind), sure);
        let after = g.elsewhere.is_some_and(|at| at.func == g.at.func);
        match (g.caller, g.elsewhere) {
            (Some(_), _) => f.factor("the caller looks at the position", 0.5),
            // Nobody else can have looked at a variable of its own. Whoever
            // does so afterwards may know why that is early enough.
            (_, Some(_)) if after && !g.shared => {
                f.factor("the position is compared after the loop", 0.8)
            }
            (_, Some(_)) => f.factor("the position is compared elsewhere", 1.0),
            _ => f.factor("the position is compared nowhere", 0.9),
        }
        store.report(f);
    }

    fn below(&self, b: &Below, probe: &Probe, store: &mut Store) {
        let (n, i, k) = (show(&b.n), &b.counter, b.k);
        let name = &self.program().func(b.at.func).name;
        let tests = format!("goes on while `{i}` is below `{n} - {k}`");
        let id = self.claim(
            &Claim {
                at: b.at,
                what: &n,
                by: None,
                statement: format!("`{n}` is at least {k}"),
                evidence: self.note(b.at, tests.clone()),
            },
            store,
        );
        let Some(a) = probe.get(b.at, &b.n) else {
            return;
        };
        let mut worst: Option<(Node, f64, bool)> = None;
        for (s, x) in a.val.sources() {
            let Some((node, r)) = self.find(b.at.func, s) else {
                continue;
            };
            let lo = if x.raw { x.lo.max(r.lo) } else { x.lo };
            // `n + 1` is 0 only if it wraps.
            if lo >= Num::from(k) || x.wrapped {
                continue;
            }
            let measured = x.measured || r.measured;
            // Limits from above, passed on the way, say nothing about 0.
            let one = Val::of(s.clone(), x.clone());
            let (node, sure) = self
                .decides(b.at.func, &one)
                .unwrap_or((node, r.confidence));
            if worst.as_ref().is_none_or(|w| w.1 < sure) {
                worst = Some((node, sure, measured));
            }
        }
        if a.val.hull().0 >= Num::from(k) {
            let text = format!("makes sure that `{n}` is at least {k}");
            let g = self.compares(b.at, &n, text, store);
            store.settle(&id, &[g], Status::Satisfied);
            return;
        }
        let Some((source, sure, measured)) = worst else {
            return;
        };
        let (reach, mut path, origin) = self.way(b.at.func, &source, store);
        path.push(self.note(b.at, tests));
        path.push(self.note(b.access, format!("uses memory at `{i}`")));
        let mut f = Finding::new(
            Family::TrustBoundary,
            &id,
            vec![origin],
            &self.program().func(reach.origin.func).id,
            format!("`{name}` runs a loop up to `{n} - {k}`, but `{n}` can be 0"),
            format!(
                "`{n}` is {}, and unsigned. Nothing rules out that it is less than {k}. Then \
                 `{n} - {k}` is not negative but huge, and the loop runs far past the end.",
                input_text(&reach.kind)
            ),
        );
        f.cwe = Some(191);
        f.path = path;
        f.factor(format!("untrusted: {}", reach.kind), sure);
        if measured {
            f.factor("the length of a string, seldom empty", 0.8);
        }
        if b.other {
            f.factor("something else limits the counter", 0.5);
        }
        store.report(f);
    }

    fn late(&self, l: &Late, probe: &Probe, store: &mut Store) {
        let name = &self.program().func(l.at.func).name;
        let (x, d) = (&l.product, &l.by);
        let id = self.claim(
            &Claim {
                at: l.at,
                what: x,
                by: Some(l.limit.clone()),
                statement: format!(
                    "`{x}` has not wrapped when it is compared with `{}`",
                    l.limit
                ),
                evidence: self.note(l.multiplied, format!("multiplies `{x}` by `{d}`")),
            },
            store,
        );
        let text = format!(
            "compares `{x}` with `{}`, after the multiplication",
            l.limit
        );
        let mut guarantees = vec![self.compares(l.at, x, text.clone(), store)];
        let factors = l.factors.iter();
        let values = factors.filter_map(|e| probe.get(l.multiplied, e));
        let from = values.filter_map(|a| self.worst(l.at.func, &a.val));
        let from = from.reduce(likelier);
        let mut path = vec![];
        let mut violator = self.program().func(l.at.func).id.clone();
        if let Some((n, _)) = &from {
            let (reach, way, origin) = self.way(l.at.func, n, store);
            violator = self.program().func(reach.origin.func).id.clone();
            guarantees.push(origin);
            path = way;
        }
        path.push(self.note(l.multiplied, format!("multiplies `{x}` by `{d}`")));
        path.push(self.note(l.at, text));
        let mut f = Finding::new(
            Family::TrustBoundary,
            &id,
            guarantees,
            &violator,
            format!("`{name}` checks `{x}` for overflow only after multiplying by `{d}`"),
            format!(
                "`{}` is the most that `{x}` may be before it is multiplied by `{d}`. Here `{x}` \
                 is the product already. If it has wrapped, it can be small enough to pass.",
                l.limit
            ),
        );
        f.cwe = Some(190);
        f.path = path;
        f.factor(
            match from {
                Some(_) => "a check that comes too late, on untrusted numbers",
                None => "a check that comes too late",
            },
            either(POINTLESS, from.map_or(0.0, |f| f.1)),
        );
        store.report(f);
    }

    fn entries(&self, e: &Entries, probe: &Probe, store: &mut Store) {
        let (i, array) = (show(&e.index), &e.array);
        let name = &self.program().func(e.at.func).name;
        let compared = match e.at.func == e.access.func {
            true => format!("compares `{i}` with `sizeof {array}`"),
            false => format!("passes `sizeof {array}` as a number of elements"),
        };
        let id = self.claim(
            &Claim {
                at: e.at,
                what: &i,
                by: Some(format!("sizeof {array}")),
                statement: format!("`sizeof {array}` is the number of its elements"),
                evidence: self.note(e.at, compared.clone()),
            },
            store,
        );
        let Some(a) = probe.get(e.access, &e.index) else {
            return;
        };
        let own = e.at.func == e.access.func;
        if own && a.val.hull().1 < Num::from(e.len) {
            store.settle(&id, &[], Status::Satisfied);
            return;
        }
        let from = self.worst(e.access.func, &a.val);
        if own && from.is_some() {
            // Reported where the value is used.
            return;
        }
        let g = self.compares(e.at, &i, compared.clone(), store);
        let mut f = Finding::new(
            Family::TrustBoundary,
            &id,
            vec![g],
            &self.program().func(e.at.func).id,
            format!("`{name}` takes `sizeof {array}` for the number of its elements"),
            format!(
                "`{array}` has {} elements in {} bytes. An index between the two passes the \
                 comparison and lies outside the array.",
                e.len, e.size
            ),
        );
        f.cwe = Some(131);
        f.path = vec![
            self.note(e.at, compared),
            self.note(e.access, format!("uses `{i}` as an index")),
        ];
        f.factor(
            "a comparison with bytes instead of elements",
            either(POINTLESS, from.map_or(0.0, |f| f.1)),
        );
        store.report(f);
    }
}

fn likelier(a: (Node, f64), b: (Node, f64)) -> (Node, f64) {
    if b.1 > a.1 {
        b
    } else {
        a
    }
}

/// Two reasons for the same conclusion.
fn either(a: f64, b: f64) -> f64 {
    1.0 - (1.0 - a) * (1.0 - b)
}
