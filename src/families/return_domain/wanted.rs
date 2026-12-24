//! Lengths that were only wanted.
//!
//! `snprintf` returns the length the whole text would have had. If that is
//! not less than the size it was given, the text was cut, and the result
//! points behind the buffer. Code that uses it as a length of, or an index
//! into, the same buffer assumes that the text always fits.
//!
//! * Guarantee: the result, from the model (`returns_wanted`), or from a
//!   project function that hands such a result on.
//! * Satisfied: an upper limit on the result was tested on the way, whatever
//!   it is; or the text is seen to fit, see [`Texts`]; or the size was
//!   computed from the lengths of the parts, or from what the same text wanted
//!   the first time.
//! * Mismatch: the result reaches a use without any of these.
//!
//! The result is followed through sums and differences (`n += snprintf(..)`,
//! `left -= n`, `p += n`), into the arguments of project functions, and
//! through structure fields to the function that sends the buffer.

use super::text::{Longest, Texts};
use super::Assignments;
use crate::contract::*;
use crate::families::Store;
use crate::ir::*;
use crate::program::expr::{const_int, short, show, stmt_exprs, strip_casts, term_expr, walk};
use crate::program::flow::{EdgeKind, Test};
use crate::program::models::{SinkRole, Wanted};
use crate::program::place::clobber;
use crate::program::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// How many calls a buffer and its length are followed into.
const MAX_DEPTH: u32 = 3;

/// A length nobody has compared with the size yet.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Len {
    /// Returned by the call at this block and statement.
    Call(u32, u32),
    /// Left in a field by another function: index into [`Wants::left`].
    Field(usize),
    /// A parameter, to learn what the function does with it.
    Param(u32),
}

/// What an expression is made of.
#[derive(Debug, Clone, Default, PartialEq)]
struct Value {
    plus: BTreeSet<Len>,
    minus: BTreeSet<Len>,
    /// For a pointer computed from another: where it started. `Some(None)` if
    /// that differs between paths.
    base: Option<Option<Place>>,
    /// Contains a measured length: a size made of it is made to fit.
    measured: bool,
    /// Lengths to which something was added. A size that is more than a text
    /// wanted is made to fit that text.
    roomy: BTreeSet<Len>,
}

impl Value {
    fn is_plain(&self) -> bool {
        *self == Value::default()
    }

    fn merge(&mut self, other: &Value) {
        self.plus.extend(&other.plus);
        self.minus.extend(&other.minus);
        self.roomy.extend(&other.roomy);
        self.measured |= other.measured;
    }

    fn on_either_path(&mut self, other: &Value) {
        let roomy = self.roomy.intersection(&other.roomy).copied().collect();
        self.merge(other);
        self.roomy = roomy;
    }

    fn without(&mut self, gone: &BTreeSet<Len>) {
        self.plus.retain(|l| !gone.contains(l));
        self.minus.retain(|l| !gone.contains(l));
    }
}

#[derive(Clone)]
struct State {
    aliases: Aliases,
    vals: PlaceMap<Value>,
    /// The buffer each call wrote to.
    buffers: BTreeMap<Len, Place>,
    /// Fields set in this function, which therefore no longer hold what
    /// another one left there.
    set: BTreeSet<Place>,
    /// Lengths of others that were compared here.
    limited: BTreeSet<Len>,
}

impl Domain for State {
    fn join(&mut self, other: &Self) -> bool {
        let mut changed = self.aliases.join(&other.aliases);
        changed |= self.vals.join_with(&other.vals, |a, b| {
            let (Some(x), Some(y)) = (a, b) else {
                // On the other path the pointer is what it is.
                let mut v = a.or(b)?.clone();
                v.base = v.base.map(|_| None);
                v.roomy.clear();
                return Some(v);
            };
            let mut v = x.clone();
            v.on_either_path(y);
            if x.base != y.base {
                v.base = Some(None);
            }
            Some(v)
        });
        for (l, p) in &other.buffers {
            if !self.buffers.contains_key(l) {
                self.buffers.insert(*l, p.clone());
                changed = true;
            }
        }
        let (set, limited) = (self.set.len(), self.limited.len());
        self.set.retain(|p| other.set.contains(p));
        self.limited.retain(|l| other.limited.contains(l));
        changed | (set != self.set.len()) | (limited != self.limited.len())
    }

    fn forget(&mut self, var: &Place) {
        self.vals.kill(var);
        self.aliases.kill(var);
    }
}

/// A field by record and name.
type FieldId = (String, String);

fn field_id(p: &Place) -> Option<FieldId> {
    match p.path.last()? {
        Proj::Field { record, name } => Some((record.to_string(), name.to_string())),
        _ => None,
    }
}

/// A length and its buffer, both left in fields.
struct Left {
    length: FieldId,
    buffer: FieldId,
    /// The call that returned the length.
    from: Point,
}

/// How a length is relied on.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum How {
    Writes,
    Reads,
    /// What is left of the size wraps around or is negative.
    Room,
    /// A pointer behind the text is passed on.
    Passes,
}

impl How {
    fn text(self) -> &'static str {
        match self {
            How::Writes => "writes at that place in the buffer",
            How::Reads => "reads that much of the buffer",
            How::Room => "subtracts it from the size to get the room left",
            How::Passes => "passes on a pointer that far into the buffer",
        }
    }
}

/// Told of a length, how it is used, on which buffer and in which callee.
type Found<'f> = dyn FnMut(Len, How, &Place, Option<FnIdx>) + 'f;

/// The same, with the pointer into the buffer and all lengths in the value.
type Note<'f> = dyn FnMut(&Expr, &BTreeSet<Len>, How, Option<FnIdx>) + 'f;

/// Parameters that are a buffer and its length, and what is done with them.
type Extents = Vec<(u32, u32, How)>;

struct Hit {
    at: Point,
    len: Len,
    how: How,
    /// The project function that does it.
    inside: Option<FnIdx>,
}

/// A call whose result may be more than was written.
struct Wanting {
    wanted: Wanted,
    /// The text is seen to fit.
    fits: bool,
    doubt: Doubt,
}

/// Why the text may not fit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Doubt {
    TooLong,
    NoLimit,
    /// The size is not known, but no part of the text can be very long.
    SizeUnknown,
    /// Short pieces, added in a loop.
    Rounds,
    /// All that is not known is the length of some constants.
    Constants,
}

impl Doubt {
    fn factor(self) -> (&'static str, f64) {
        match self {
            Doubt::TooLong => ("the longest text is longer than the buffer", 0.9),
            Doubt::NoLimit => ("no limit on the length of the text is seen", 0.85),
            Doubt::SizeUnknown => ("every part of the text has a limit", 0.6),
            Doubt::Rounds => ("short pieces, added an unknown number of times", 0.65),
            Doubt::Constants => ("only the length of some constants is not known", 0.5),
        }
    }
}

struct Wants<'a> {
    program: &'a Program,
    shared: &'a Assignments,
    /// Project functions that hand on such a result.
    wrappers: &'a Summaries<Option<Wanted>>,
    left: Vec<Left>,
    /// Which arguments of a function are a buffer and its length.
    extents: RefCell<HashMap<FnIdx, Extents>>,
}

/// The analysis of one function.
struct Track<'a> {
    wants: &'a Wants<'a>,
    f: FnIdx,
    calls: BTreeMap<(u32, u32), Wanting>,
    /// Treat integer parameters as lengths.
    params: bool,
}

pub(super) fn run(program: &Program, shared: &Assignments, store: &mut Store) {
    let wrappers = summarize(program, |f, done| {
        let wants = Wants::new(program, shared, done);
        let track = Track::new(&wants, f, false);
        track.calls.values().any(|c| !c.fits).then_some(())?;
        track.handed_on()
    });
    let mut wants = Wants::new(program, shared, &wrappers);
    let mut hits = vec![];
    for (f, _) in program.functions() {
        let track = Track::new(&wants, f, false);
        if track.calls.is_empty() {
            continue;
        }
        let (found, left) = track.look();
        track.record(&found, store);
        hits.extend(found.into_iter().map(|h| (f, h)));
        wants.left.extend(left);
    }
    // A length used where it was made says it all.
    let known: BTreeSet<Point> = hits.iter().filter_map(|(f, h)| h.origin(*f)).collect();
    wants.left.retain(|l| !known.contains(&l.from));
    if !wants.left.is_empty() {
        for (f, func) in program.functions() {
            if !wants.mentions_left(func) {
                continue;
            }
            let track = Track::new(&wants, f, false);
            let (found, _) = track.look();
            let theirs = found.into_iter().filter(|h| matches!(h.len, Len::Field(_)));
            hits.extend(theirs.map(|h| (f, h)));
        }
    }
    wants.report(hits, store);
}

impl Hit {
    fn origin(&self, func: FnIdx) -> Option<Point> {
        match self.len {
            Len::Call(block, stmt) => Some(Point { func, block, stmt }),
            _ => None,
        }
    }
}

impl<'a> Wants<'a> {
    fn new(
        program: &'a Program,
        shared: &'a Assignments,
        wrappers: &'a Summaries<Option<Wanted>>,
    ) -> Self {
        Wants {
            program,
            shared,
            wrappers,
            left: vec![],
            extents: RefCell::default(),
        }
    }

    /// If the call at `at` returns a wanted length: its arguments.
    fn wanted(&self, at: Point) -> Option<Wanted> {
        let mut targets = self.program.calls().site(at)?.callees();
        targets.find_map(|t| match &t.func {
            FnRef::Def(g) if t.confidence == 1.0 => *self.wrappers.get(*g),
            FnRef::Def(_) => None,
            f => self.program.model(f)?.returns_wanted,
        })
    }

    fn mentions_left(&self, func: &Function) -> bool {
        let mut found = false;
        let terms = func.blocks.iter().filter_map(|b| term_expr(&b.term));
        let stmts = func.blocks.iter().flat_map(|b| &b.stmts);
        for e in stmts.flat_map(stmt_exprs).chain(terms) {
            walk(e, &mut |e| {
                if let Expr::Field { record, name, .. } = e {
                    let mut left = self.left.iter();
                    found |= left.any(|l| (&l.length.0, &l.length.1) == (record, name));
                }
            });
        }
        found
    }

    /// Pairs of parameters of `g` that it takes for a buffer and its length,
    /// without a limit of its own.
    fn extents(&self, g: FnIdx, depth: u32) -> Extents {
        if let Some(known) = self.extents.borrow().get(&g) {
            return known.clone();
        }
        // Also ends recursion.
        self.extents.borrow_mut().insert(g, vec![]);
        if depth >= MAX_DEPTH {
            return vec![];
        }
        let track = Track::new(self, g, true);
        let flow = Flow::run(self.program, g, &track);
        let mut out: BTreeSet<(u32, u32, How)> = BTreeSet::new();
        flow.replay(self.program, g, &track, |at, step, st| {
            track.uses(at, step, st, depth + 1, &mut |len, how, base, _| {
                let Len::Param(n) = len else { return };
                if let Root::Param(p) = &base.root {
                    if let (true, Some(p)) = (base.path.is_empty(), self.program.param_index(g, p))
                    {
                        out.insert((p, n, how));
                    }
                }
            });
        });
        let out: Vec<_> = out.into_iter().collect();
        self.extents.borrow_mut().insert(g, out.clone());
        out
    }
}

impl<'a> Track<'a> {
    fn new(wants: &'a Wants<'a>, f: FnIdx, params: bool) -> Self {
        let mut t = Track {
            wants,
            f,
            calls: BTreeMap::new(),
            params,
        };
        for site in wants.program.calls().sites_in(f) {
            if let Some(wanted) = wants.wanted(site.at) {
                let at = (site.at.block, site.at.stmt);
                let w = Wanting {
                    wanted,
                    fits: false,
                    doubt: Doubt::NoLimit,
                };
                t.calls.insert(at, w);
            }
        }
        if !t.calls.is_empty() {
            t.find_fitting();
        }
        t
    }

    fn program(&self) -> &'a Program {
        self.wants.program
    }

    fn point(&self, (block, stmt): (u32, u32)) -> Point {
        let func = self.f;
        Point { func, block, stmt }
    }

    /// Whether the call at `at` makes the same text as the one `len` is from.
    fn same_text(&self, len: Len, at: Point) -> bool {
        let Len::Call(block, stmt) = len else {
            return false;
        };
        let other = self.point((block, stmt));
        let (Some(a), Some(b)) = (self.program().call(at), self.program().call(other)) else {
            return false;
        };
        let wanted = |at: Point| self.calls.get(&(at.block, at.stmt)).map(|w| w.wanted);
        let Some(w) = wanted(at).filter(|w| wanted(other) == Some(*w)) else {
            return false;
        };
        a.args.len() == b.args.len()
            && a.args.iter().zip(b.args).zip(0u32..).all(|((x, y), i)| {
                i == w.buffer || i == w.size || x == y || self.is_va_list(x) && self.is_va_list(y)
            })
    }

    /// Whether `e` is a `va_list` of this function, or one it made a copy of.
    fn is_va_list(&self, e: &Expr) -> bool {
        let Some(list) = Place::of(strip_casts(e)) else {
            return false;
        };
        let stmts = self.program().func(self.f).blocks.iter();
        stmts.flat_map(|b| &b.stmts).any(|s| {
            let StmtKind::Call {
                callee: Callee::Direct { func },
                args,
                ..
            } = &s.kind
            else {
                return false;
            };
            let mut named = false;
            if func == "va_start" || func == "va_copy" {
                for a in args {
                    walk(a, &mut |x| named |= Place::of(x).as_ref() == Some(&list));
                }
            }
            named
        })
    }

    /// Marks the calls whose text fits, also if several share one buffer.
    fn find_fitting(&mut self) {
        let program = self.program();
        let shared = self.wants.shared;
        let texts = Texts { program, shared };
        // By buffer: its size, the longest text, and the calls.
        let mut groups: Vec<Group> = vec![];
        let mut fitting: Vec<(u32, u32)> = vec![];
        let mut doubts: Vec<((u32, u32), Doubt)> = vec![];
        for (id, w) in &self.calls {
            let Some(call) = program.call(self.point(*id)) else {
                continue;
            };
            let arg = |i: u32| call.args.get(i as usize);
            let (Some(buffer), Some(size)) = (arg(w.wanted.buffer), arg(w.wanted.size)) else {
                continue;
            };
            let Some(base) = root_of(buffer) else {
                continue;
            };
            let array = array_len(program, self.f, buffer);
            let size = const_int(size).and_then(|n| u64::try_from(n).ok());
            let room = size.or(array);
            let mut text = texts.wanted(self.f, w.wanted, &call);
            // In a loop, text may be added again and again.
            let adds = Place::of(buffer).is_none() || size.is_none();
            let known = text;
            if self.in_loop(id.0) && adds {
                text = None;
            }
            let doubt = match (known, size) {
                (None, _) => Doubt::NoLimit,
                (Some(t), _) if t.constants => Doubt::Constants,
                (_, None) if text.is_none() => Doubt::Rounds,
                (_, None) => Doubt::SizeUnknown,
                _ => Doubt::TooLong,
            };
            doubts.push((*id, doubt));
            match groups.iter_mut().find(|g| g.0 == base) {
                Some(g) => {
                    g.1 = g.1.zip(room).map(|(a, b)| a.max(b)).or(g.1).or(room);
                    g.2 = g.2.zip(text).map(|(a, b)| a.plus(b));
                    g.3.push(*id);
                }
                None => groups.push((base, room, text, vec![*id])),
            }
            let alone = fits(text, size);
            if alone {
                fitting.push(*id);
            }
        }
        for (_, room, text, ids) in groups {
            if fits(text, room) {
                fitting.extend(ids);
            }
        }
        for (id, doubt) in doubts {
            self.calls.get_mut(&id).expect("a call").doubt = doubt;
        }
        for id in fitting {
            self.calls.get_mut(&id).expect("a call").fits = true;
        }
    }

    fn in_loop(&self, block: u32) -> bool {
        let blocks = &self.program().func(self.f).blocks;
        let next = |b: u32| flow::successors(&blocks[b as usize].term.kind);
        let mut todo = next(block);
        let mut seen = BTreeSet::new();
        while let Some(b) = todo.pop() {
            if b == block {
                return true;
            }
            if seen.insert(b) {
                todo.extend(next(b));
            }
        }
        false
    }

    fn is_pointer(&self, e: &Expr) -> bool {
        let ty = self.program().type_of(self.f, e);
        ty.is_some_and(|t| matches!(t.kind, TyKind::Ptr | TyKind::Array))
    }

    fn eval(&self, e: &Expr, st: &State) -> Value {
        match e {
            Expr::Cast { e, .. } => self.eval(e, st),
            Expr::Addr { e } => match strip_casts(e) {
                Expr::Index { base, idx } => {
                    let mut v = self.eval(base, st);
                    v.base = Some(self.base(base, st));
                    v.merge(&self.eval(idx, st));
                    v
                }
                Expr::Deref { e } => self.eval(e, st),
                _ => Value::default(),
            },
            Expr::Bin { op, l, r } if op == "+" || op == "-" => {
                let mut v = self.eval(l, st);
                let mut other = self.eval(r, st);
                if op == "-" {
                    std::mem::swap(&mut other.plus, &mut other.minus);
                    other.measured = false;
                    other.roomy.clear();
                    // The distance of two pointers.
                    if self.is_pointer(l) && self.is_pointer(r) {
                        v.base = None;
                        v.merge(&other);
                        return v;
                    }
                }
                let pointer = match (self.is_pointer(l), self.is_pointer(r)) {
                    (true, _) => Some(l),
                    (_, true) => Some(r),
                    _ => None,
                };
                v.base = pointer.map(|p| self.base(p, st));
                let more = |e: &Expr| op == "+" && const_int(e).is_some_and(|n| n > 0);
                if more(l) || more(r) {
                    let lens = v.plus.iter().chain(&other.plus);
                    v.roomy.extend(lens.copied().collect::<Vec<_>>());
                }
                v.merge(&other);
                v
            }
            Expr::Bin { op, l, r } if op == "*" || op == "/" => Value {
                measured: self.eval(l, st).measured || self.eval(r, st).measured,
                ..Value::default()
            },
            _ => {
                let Some(p) = Place::of(e) else {
                    return Value::default();
                };
                let names = st.aliases.names(&p);
                let known = names.iter().find_map(|n| st.vals.get(n)).cloned();
                let mut v = known.unwrap_or_default();
                if let Some(id) = field_id(&p) {
                    let mut left = self.wants.left.iter().enumerate();
                    let left = left.find(|(_, l)| l.length == id);
                    if let Some(len) = left.map(|(i, _)| Len::Field(i)) {
                        let here = names.iter().any(|n| st.set.contains(n));
                        if !here && !st.limited.contains(&len) {
                            v.plus.insert(len);
                        }
                    }
                }
                v
            }
        }
    }

    /// The buffer a pointer started from.
    fn base(&self, e: &Expr, st: &State) -> Option<Place> {
        match strip_casts(e) {
            Expr::Addr { .. } | Expr::Bin { .. } => match self.eval(e, st).base {
                Some(b) => b,
                // `&x`, for a buffer that is no array.
                None => match strip_casts(e) {
                    Expr::Addr { e } => Some(st.aliases.storage(&Place::of(e)?)),
                    _ => None,
                },
            },
            e => {
                let p = Place::of(e)?;
                let names = st.aliases.names(&p);
                match names.iter().find_map(|n| st.vals.get(n)?.base.clone()) {
                    Some(b) => b,
                    None => Some(st.aliases.canonical(&p)),
                }
            }
        }
    }

    /// Whether `base` is the buffer whose text has this length.
    fn same_buffer(&self, len: Len, base: &Place, st: &State) -> bool {
        match len {
            Len::Call(..) => st.buffers.get(&len) == Some(base),
            Len::Field(i) => field_id(base).as_ref() == Some(&self.wants.left[i].buffer),
            Len::Param(_) => true,
        }
    }

    /// Finds every use of a length as such in one step.
    fn uses(&self, at: Point, step: Step, st: &State, depth: u32, found: &mut Found) {
        let mut note = |pointer: &Expr, lens: &BTreeSet<Len>, how, inside| {
            let Some(base) = self.base(pointer, st) else {
                return;
            };
            for l in lens {
                if self.same_buffer(*l, &base, st) {
                    found(*l, how, &base, inside);
                }
            }
        };
        let mut access = |e: &Expr, how| {
            accessed(e, &mut |pointer, idx, outermost| {
                let mut v = self.eval(pointer, st);
                if let Some(i) = idx {
                    v.merge(&self.eval(i, st));
                }
                let how = if outermost { how } else { How::Reads };
                note(pointer, &v.plus, how, None);
            });
        };
        match step {
            Step::Stmt(s) => match &s.kind {
                StmtKind::Assign { dst, src } => {
                    access(src, How::Reads);
                    access(dst, How::Writes);
                }
                StmtKind::Call { dst, args, callee } => {
                    for a in args {
                        access(a, How::Reads);
                    }
                    if let Callee::Indirect { expr } = callee {
                        access(expr, How::Reads);
                    }
                    if let Some(d) = dst {
                        access(d, How::Writes);
                    }
                    self.passed(at, args, st, depth, &mut note);
                }
                _ => {}
            },
            Step::Term(t) => {
                if let Some(e) = term_expr(t) {
                    access(e, How::Reads);
                }
            }
        }
    }

    fn passed(&self, at: Point, args: &[Expr], st: &State, depth: u32, note: &mut Note) {
        let vals: Vec<Value> = args.iter().map(|a| self.eval(a, st)).collect();
        let Some(site) = self.program().calls().site(at) else {
            return;
        };
        for t in site.callees().filter(|t| t.confidence == 1.0) {
            if let Some(m) = self.program().model(&t.func) {
                for s in m.sinks.iter().filter(|s| s.role == SinkRole::Size) {
                    let Some(v) = vals.get(s.arg as usize) else {
                        continue;
                    };
                    let on = |i: Option<u32>| args.get(i? as usize);
                    if let Some(b) = on(s.reads) {
                        note(b, &v.plus, How::Reads, None);
                    }
                    if let Some(b) = on(s.buffer) {
                        if s.reads != s.buffer {
                            note(b, &v.plus, How::Writes, None);
                        }
                        note(b, &v.minus, How::Room, None);
                    }
                }
            }
            if let FnRef::Def(g) = &t.func {
                if vals.iter().any(|v| !v.plus.is_empty()) {
                    for (b, n, how) in self.wants.extents(*g, depth) {
                        if let (Some(b), Some(v)) = (args.get(b as usize), vals.get(n as usize)) {
                            note(b, &v.plus, how, Some(*g));
                        }
                    }
                }
            }
            for (a, v) in args.iter().zip(&vals) {
                if self.is_pointer(a) && !v.plus.is_empty() {
                    note(a, &v.plus, How::Passes, t.func.def());
                }
            }
        }
    }

    /// If the function returns such a length for a buffer and a size it was
    /// given: which parameters these are.
    fn handed_on(&self) -> Option<Wanted> {
        let program = self.program();
        let flow = Flow::run(program, self.f, self);
        let mut out = None;
        flow.replay(program, self.f, self, |_, step, st| {
            let Step::Term(Term {
                kind: TermKind::Return { value: Some(e) },
                ..
            }) = step
            else {
                return;
            };
            for l in self.eval(e, st).plus {
                let Len::Call(block, stmt) = l else { continue };
                let w = self.calls[&(block, stmt)].wanted;
                let call = program.call(self.point((block, stmt)));
                let size = call.and_then(|c| Place::of(c.args.get(w.size as usize)?));
                let index = |p: &Place| match &p.root {
                    Root::Param(n) if p.path.is_empty() => program.param_index(self.f, n),
                    _ => None,
                };
                let buffer = st.buffers.get(&l).and_then(index);
                if let (Some(buffer), Some(size)) = (buffer, size.as_ref().and_then(index)) {
                    out = Some(Wanted {
                        buffer,
                        size,
                        format: None,
                        text: None,
                    });
                }
            }
        });
        out
    }

    /// All uses in this function, and what it leaves for others.
    fn look(&self) -> (Vec<Hit>, Vec<Left>) {
        let program = self.program();
        let flow = Flow::run(program, self.f, self);
        let mut hits = vec![];
        let mut left: Vec<Left> = vec![];
        flow.replay(program, self.f, self, |at, step, st| {
            self.uses(at, step, st, 0, &mut |len, how, _, inside| {
                hits.push(Hit {
                    at,
                    len,
                    how,
                    inside,
                });
            });
            let ends = matches!(step, Step::Term(t) if matches!(t.kind, TermKind::Return { .. }));
            if !ends {
                return;
            }
            for (p, v) in st.vals.iter() {
                let Some(length) = field_id(p) else { continue };
                if !p.is_indirect() && !p.is_global() {
                    continue;
                }
                for l in &v.plus {
                    let Len::Call(block, stmt) = *l else { continue };
                    let from = self.point((block, stmt));
                    let Some(buffer) = st.buffers.get(l).and_then(field_id) else {
                        continue;
                    };
                    if !left.iter().any(|x| x.from == from) {
                        left.push(Left {
                            length: length.clone(),
                            buffer,
                            from,
                        });
                    }
                }
            }
        });
        (hits, left)
    }

    /// Records the calls whose result does no harm.
    fn record(&self, hits: &[Hit], store: &mut Store) {
        for (id, w) in &self.calls {
            let at = self.point(*id);
            if !w.fits || hits.iter().any(|h| h.origin(self.f) == Some(at)) {
                continue;
            }
            let a = self
                .wants
                .assumption(self.f, at, at, "the text always fits");
            let id = store.assume(a);
            let g = self.wants.guarantee(at, store);
            store.settle(&id, &[g], Status::Satisfied);
        }
    }

    /// A function that is given a length, and the object that holds the pointer
    /// to the buffer, puts a buffer there that is long enough.
    fn make_room(&self, call: &Stmt, args: &[Expr], st: &mut State) {
        let vals = args.iter().map(|a| self.eval(a, st));
        let mut told: BTreeSet<Len> = vals.flat_map(|v| v.plus).collect();
        let objects = clobber(call, true);
        told.retain(|l| {
            let buffer = st.buffers.get(l);
            buffer.is_some_and(|b| objects.iter().any(|o| b.is_within(o)))
        });
        for v in st.vals.values_mut() {
            v.without(&told);
        }
    }

    /// Forgets lengths for which an upper limit is known.
    fn limit(&self, lens: BTreeSet<Len>, st: &mut State) {
        if lens.is_empty() {
            return;
        }
        for v in st.vals.values_mut() {
            v.without(&lens);
        }
        st.limited.extend(lens);
    }

    /// Lengths for which the test shows an upper limit.
    fn limited_by(&self, t: &Test, st: &State) -> BTreeSet<Len> {
        let (l, r) = (self.eval(t.lhs, st), self.eval(t.rhs, st));
        // `left > 0` says nothing if `left` cannot be negative.
        let wraps = |e: &Expr, other: &Expr| {
            let ty = self.program().type_of(self.f, e);
            const_int(other).is_some() && ty.is_some_and(|t| t.signed == Some(false))
        };
        let below = |small: &Value, large: &Value, large_e, small_e| {
            let mut out = small.plus.clone();
            if !wraps(large_e, small_e) {
                out.extend(&large.minus);
            }
            out
        };
        match t.rel {
            Rel::Lt | Rel::Le => below(&l, &r, t.rhs, t.lhs),
            Rel::Gt | Rel::Ge => below(&r, &l, t.lhs, t.rhs),
            Rel::Eq => [l.plus, l.minus, r.plus, r.minus]
                .into_iter()
                .flatten()
                .collect(),
            Rel::Ne => BTreeSet::new(),
        }
    }
}

impl Analysis for Track<'_> {
    type State = State;

    fn entry(&self, f: FnIdx) -> State {
        let mut st = State {
            aliases: Aliases::default(),
            vals: PlaceMap::default(),
            buffers: BTreeMap::new(),
            set: BTreeSet::new(),
            limited: BTreeSet::new(),
        };
        if self.params {
            for (i, p) in (0u32..).zip(&self.program().func(f).params) {
                if p.ty.kind == TyKind::Int {
                    let v = Value {
                        plus: [Len::Param(i)].into(),
                        ..Value::default()
                    };
                    st.vals
                        .set(Place::var(Root::Param(p.name.as_str().into())), v);
                }
            }
        }
        st
    }

    fn stmt(&self, at: Point, stmt: &Stmt, st: &mut State) {
        let program = self.program();
        let (dst, value) = match &stmt.kind {
            StmtKind::Assign { dst, src } => {
                let mut value = self.eval(src, st);
                if value.base.is_none() && self.is_pointer(dst) {
                    value.base = self.base(src, st).map(Some);
                }
                (dst, value)
            }
            StmtKind::Call { dst, args, .. } => {
                let id = (at.block, at.stmt);
                let len = Len::Call(at.block, at.stmt);
                let mut value = Value::default();
                if let Some(w) = self.calls.get(&id) {
                    let arg = |i: u32| args.get(i as usize);
                    let (buffer, size) = (arg(w.wanted.buffer), arg(w.wanted.size));
                    let size_is = size.map(|e| self.eval(e, st)).unwrap_or_default();
                    let only_measures = size.and_then(const_int) == Some(0)
                        || buffer.is_some_and(|b| const_int(b) == Some(0));
                    let base = buffer.and_then(|b| self.base(b, st));
                    value.measured = true;
                    let enough = size_is.measured
                        || size_is.minus.is_empty()
                            && size_is.roomy.iter().any(|l| self.same_text(*l, at));
                    if let (false, Some(base)) = (only_measures || enough || w.fits, base) {
                        value.measured = false;
                        value.plus.insert(len);
                        st.buffers.insert(len, base);
                    }
                } else {
                    let targets = program.calls().site(at).into_iter();
                    let mut targets = targets.flat_map(|s| s.callees());
                    let measures = |t: &Target| program.model(&t.func)?.measures;
                    value.measured = targets.any(|t| measures(t).is_some());
                }
                let targets = program.calls().site(at);
                let targets = targets.map_or(&[][..], |s| &s.targets);
                let project = targets.iter().any(|t| t.func.def().is_some());
                if project {
                    self.make_room(stmt, args, st);
                }
                for p in clobber(stmt, project) {
                    for l in st.aliases.locations(&p) {
                        st.vals.kill(&l);
                    }
                }
                st.aliases.call(stmt, project);
                let written = |p: &Place| program.may_write(project, p);
                st.vals.retain(|p, _| !written(p));
                st.aliases.forget_all(written);
                let Some(dst) = dst else { return };
                (dst, value)
            }
            _ => return,
        };
        let Some(place) = Place::of(dst) else { return };
        // A pointer that moves along its buffer stays in it. Otherwise a
        // buffer known by this name is no longer meant.
        let moves = value.base == Some(Some(st.aliases.canonical(&place)))
            || value.base.is_some() && value.base == Some(self.base(dst, st));
        if !moves {
            let gone = st.buffers.iter().filter(|(_, b)| b.is_within(&place));
            let gone: BTreeSet<Len> = gone.map(|(l, _)| *l).collect();
            st.buffers.retain(|l, _| !gone.contains(l));
            for v in st.vals.values_mut() {
                v.without(&gone);
            }
        }
        let locations = st.aliases.locations(&place);
        for l in &locations {
            st.vals.kill(l);
        }
        match &stmt.kind {
            StmtKind::Assign { src, .. } => st.aliases.assign(&place, src),
            _ => st.aliases.kill(&place),
        }
        for l in locations.into_iter().filter(Place::is_precise) {
            if field_id(&l).is_some() {
                st.set.insert(l.clone());
            }
            let mut value = value.clone();
            // Said by absence, so that paths that did not move it agree.
            if value.base == Some(Some(l.clone())) {
                value.base = None;
            }
            if !value.is_plain() {
                st.vals.set(l, value);
            }
        }
    }

    fn edge(&self, edge: &Edge, st: &mut State) -> bool {
        let limited = match &edge.kind {
            EdgeKind::Cond(t) => self.limited_by(t, st),
            EdgeKind::Case { value, values } => {
                let v = self.eval(value, st);
                let open = values.contains(i64::MAX);
                if open {
                    BTreeSet::new()
                } else {
                    v.plus
                }
            }
            EdgeKind::Always => return true,
        };
        self.limit(limited, st);
        true
    }
}

impl Wants<'_> {
    fn assumption(&self, f: FnIdx, call: Point, at: Point, what: &str) -> Assumption {
        let program = self.program;
        let holder = program.func(f).id.as_str();
        let callee = self.callee(call);
        Assumption::new(
            Family::ReturnDomain,
            holder,
            Subject::Return {
                func: callee.clone(),
            },
            Predicate::Bounded { by: None },
            format!(
                "`{}` takes the result of `{}` for the length written: {what}",
                short(holder),
                short(&callee)
            ),
            program.loc(at),
        )
    }

    fn callee(&self, call: Point) -> String {
        let site = self.program.calls().site(call);
        let target = site.and_then(|s| s.callees().next());
        target.map_or(String::new(), |t| self.program.name(&t.func).to_string())
    }

    fn guarantee(&self, call: Point, store: &mut Store) -> String {
        let callee = self.callee(call);
        let what = format!(
            "`{}` returns the length the whole text would have, also if it was cut",
            short(&callee)
        );
        store.guarantee(Guarantee::new(
            Family::ReturnDomain,
            &callee,
            Subject::Return {
                func: callee.clone(),
            },
            Predicate::Values {
                ranges: vec![(0, i64::from(i32::MAX))],
            },
            what,
        ))
    }

    /// One finding per function and buffer: the most certain, or the first
    /// of these.
    fn report(&self, hits: Vec<(FnIdx, Hit)>, store: &mut Store) {
        let program = self.program;
        let mut best: Vec<Best> = vec![];
        let mut doubts: HashMap<FnIdx, BTreeMap<(u32, u32), Wanting>> = HashMap::new();
        for (f, hit) in hits {
            let from = match hit.len {
                Len::Field(i) => self.left[i].from,
                _ => hit.origin(f).expect("a call"),
            };
            let calls = doubts.entry(from.func);
            let calls = calls.or_insert_with(|| Track::new(self, from.func, false).calls);
            let made = &calls[&(from.block, from.stmt)];
            let call = program.call(from).expect("a call");
            let buffer = call.args.get(made.wanted.buffer as usize).and_then(root_of);
            let new = Best {
                factors: factors(f, from, &hit, made.doubt),
                f,
                buffer,
                from,
                hit,
            };
            let same = |b: &&mut Best| (b.f, &b.buffer, b.from.func) == (f, &new.buffer, from.func);
            match best.iter_mut().find(same) {
                Some(old) if new.confidence() > old.confidence() => *old = new,
                Some(_) => {}
                None => best.push(new),
            }
        }
        for b in best {
            self.report_one(b.f, b.from, &b.hit, b.factors, store);
        }
    }

    fn report_one(
        &self,
        f: FnIdx,
        from: Point,
        hit: &Hit,
        factors: Vec<(&str, f64)>,
        store: &mut Store,
    ) {
        let program = self.program;
        let holder = program.func(f).id.as_str();
        let maker = program.func(from.func).id.as_str();
        let callee = self.callee(from);
        let (caller, callee) = (short(holder), short(&callee));
        let loc = program.loc(hit.at);
        let mut a = self.assumption(f, from, hit.at, hit.how.text());
        let mut note = hit.how.text().to_string();
        if let Some(g) = hit.inside {
            note += &format!(", in `{}`", short(&program.func(g).id));
        }
        a.evidence.push(Evidence::new(loc, holder, note.clone()));
        a.confidence = 0.9;
        let mut path = vec![Evidence::new(
            program.loc(from),
            maker,
            format!("`{callee}` returns the length the whole text would have"),
        )];
        path.extend(a.evidence.clone());
        let w = self.wanted(from).expect("a wanted length");
        let call = program.call(from).expect("a call");
        let size = call.args.get(w.size as usize).map(show);
        let assumption = store.assume(a);
        let guarantee = self.guarantee(from, store);
        let mut finding = Finding::new(
            Family::ReturnDomain,
            &assumption,
            vec![guarantee],
            holder,
            format!("`{caller}` takes what `{callee}` wanted to write for what it wrote"),
            format!(
                "`{callee}` returns the length the whole text would have, which can be more than \
                 the size it was given (`{}`). `{caller}` {note} without comparing the two.",
                size.unwrap_or_default()
            ),
        );
        finding.cwe = Some(match hit.how {
            How::Reads => 125,
            _ => 787,
        });
        finding.path = path;
        for (name, value) in factors {
            finding.factor(name, value);
        }
        store.report(finding);
    }
}

/// A use to report.
struct Best {
    f: FnIdx,
    buffer: Option<Place>,
    from: Point,
    hit: Hit,
    factors: Vec<(&'static str, f64)>,
}

impl Best {
    fn confidence(&self) -> f64 {
        self.factors.iter().map(|(_, v)| v).product()
    }
}

/// How sure it is that a use in `f` of the result of `from` does harm.
fn factors(f: FnIdx, from: Point, hit: &Hit, doubt: Doubt) -> Vec<(&'static str, f64)> {
    let mut out = vec![doubt.factor()];
    if hit.inside.is_some() {
        out.push(("used in a function it is passed to", 0.95));
    }
    if hit.how == How::Passes {
        out.push(("what is done with the pointer is not known", 0.8));
    }
    if from.func != f {
        out.push(("the length is kept in a field in between", 0.9));
    }
    out
}

/// A buffer, its size, the longest text of all calls that write to it, and
/// these calls.
type Group = (Place, Option<u64>, Option<Longest>, Vec<(u32, u32)>);

fn fits(text: Option<Longest>, size: Option<u64>) -> bool {
    let known = text.filter(|t| !t.constants).zip(size);
    known.is_some_and(|(t, s)| t.chars < s)
}

/// The variable a buffer expression starts from: `buf` in `&buf[n]`.
fn root_of(e: &Expr) -> Option<Place> {
    match strip_casts(e) {
        Expr::Bin { l, .. } => root_of(l),
        Expr::Addr { e } => match strip_casts(e) {
            Expr::Index { base, .. } => root_of(base),
            Expr::Deref { e } => root_of(e),
            e => Place::of(e),
        },
        e => Place::of(e),
    }
}

fn array_len(program: &Program, f: FnIdx, e: &Expr) -> Option<u64> {
    let e = strip_casts(e);
    let base = match e {
        Expr::Bin { l, .. } => return array_len(program, f, l),
        Expr::Addr { e } => match strip_casts(e) {
            Expr::Index { base, .. } => base,
            e => e,
        },
        e => e,
    };
    let ty = program.type_of(f, base)?;
    ty.len.filter(|_| ty.kind == TyKind::Array)
}

/// Every pointer that is followed to evaluate `e` or to store to it, with the
/// index added to it, and whether that is the access `e` itself stands for.
fn accessed<'e>(e: &'e Expr, f: &mut dyn FnMut(&'e Expr, Option<&'e Expr>, bool)) {
    fn visit<'e>(
        e: &'e Expr,
        outermost: bool,
        f: &mut dyn FnMut(&'e Expr, Option<&'e Expr>, bool),
    ) {
        match e {
            Expr::Deref { e } => {
                f(e, None, outermost);
                visit(e, false, f);
            }
            Expr::Index { base, idx } => {
                f(base, Some(idx), outermost);
                visit(base, false, f);
                visit(idx, false, f);
            }
            // Only computes an address.
            Expr::Addr { e } => match strip_casts(e) {
                Expr::Deref { e } => visit(e, false, f),
                Expr::Index { base, idx } => {
                    visit(base, false, f);
                    visit(idx, false, f);
                }
                Expr::Field { base, .. } => {
                    if let Expr::Deref { e } = strip_casts(base) {
                        visit(e, false, f);
                    }
                }
                _ => {}
            },
            Expr::Field { base, .. } => visit(base, outermost, f),
            Expr::Cast { e, .. } | Expr::Un { e, .. } => visit(e, false, f),
            Expr::Bin { l, r, .. } => {
                visit(l, false, f);
                visit(r, false, f);
            }
            _ => {}
        }
    }
    visit(e, true, f);
}
