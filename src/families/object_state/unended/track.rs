//! Which bytes in memory end with a zero, followed through a function.
//!
//! Memory is named by [`Place`]s in one normal form ([`Tracker::norm`]):
//! elements of an array are the array, and what a pointer leads to is
//! `p, Deref`. A parameter `p` also has the name `p@`, which stays what the
//! caller passed when `p` moves on. Facts are stored under every known name.

use super::size::{Atom, Size};
use crate::ir::*;
use crate::program::expr::{const_int, show, strip_casts, walk};
use crate::program::flow::EdgeKind;
use crate::program::models::{FnModel, SinkRole};
use crate::program::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

/// Longer places, and more of them, are not passed on to callers.
const MAX_LEN: usize = 6;
const MAX_SPOTS: usize = 48;
/// Calls a filled buffer is followed out of.
const MAX_CHAIN: usize = 6;
/// More targets of one call are not told apart.
const MAX_TARGETS: usize = 4;
/// Needs behind calls that are less certain are not passed on.
const MIN_CERTAINTY: f64 = 0.7;

/// What a function returns, as a place.
const RESULT: &str = "@result";

/// Where the bytes come from, and what is odd about them.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    /// Read from outside the program.
    Outside,
    /// Copied out of such bytes.
    Copied,
    /// Copied with a length that came from outside.
    Counted,
    /// A string copied with exactly its length.
    Exact,
    /// Copied into one byte less than there is, which stays unset.
    Spare,
    /// As much of a string as fits.
    Cut,
}

/// Why no zero follows.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Gap {
    /// The buffer ends with the last byte.
    Full,
    /// What follows was never set.
    Bare,
    /// Nothing is known about what follows.
    Unknown,
}

/// A call that filled a buffer without a zero at the end.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Fill {
    /// The library call.
    pub at: Point,
    /// Calls it happened in, from the inside out.
    pub chain: Vec<Point>,
    pub kind: Kind,
    pub gap: Gap,
    /// Where the size of the buffer was known, or else where it was filled.
    pub owner: Point,
    /// Bytes stored, counted from the start of the buffer.
    count: Option<Size>,
    pub certainty: u8,
}

/// What may be stored somewhere. Without an entry only `given` holds.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct Mem {
    /// Set aside here without being set: how large, if that is known.
    room: Option<Option<Size>>,
    /// Set to zero from the start, and for how long.
    clear: Option<Option<Size>>,
    /// A zero was stored at this position.
    zero: Option<Option<Size>>,
    /// Not touched since the function began, on some path.
    pub given: bool,
    /// Ends with a zero, or is of no interest, on some path.
    pub ended: bool,
    /// Who saw to that, where it is worth telling.
    pub by: Option<Point>,
    pub fill: Option<Rc<Fill>>,
}

impl Mem {
    fn given() -> Mem {
        Mem {
            given: true,
            ..Mem::default()
        }
    }

    fn ended(by: Option<Point>) -> Mem {
        Mem {
            ended: true,
            by,
            ..Mem::default()
        }
    }

    /// Keeps what is known about the memory, not about what is in it.
    fn end(&mut self, by: Option<Point>) {
        (self.given, self.ended, self.by, self.fill) = (false, true, by, None);
    }

    fn join(&self, o: &Mem) -> Mem {
        let same = |a: &Option<Option<Size>>, b: &Option<Option<Size>>| match (a, b) {
            (Some(a), Some(b)) => Some(if a == b { a.clone() } else { None }),
            _ => None,
        };
        let least = |a: Option<Point>, b: Option<Point>| match (a, b) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        };
        let fill = match (&self.fill, &o.fill) {
            (Some(a), Some(b)) if b < a => Some(b.clone()),
            (a, b) => a.clone().or_else(|| b.clone()),
        };
        Mem {
            room: same(&self.room, &o.room),
            clear: same(&self.clear, &o.clear),
            zero: same(&self.zero, &o.zero),
            given: self.given | o.given,
            ended: self.ended | o.ended,
            by: least(self.by, o.by),
            fill,
        }
    }

    fn sizes(&mut self) -> impl Iterator<Item = &mut Option<Size>> {
        let all = [&mut self.room, &mut self.clear, &mut self.zero];
        all.into_iter().filter_map(Option::as_mut)
    }
}

/// A pointer into the middle of something, and how far.
type Inside = (Place, Option<Size>);

#[derive(Clone, Default)]
pub struct State {
    mem: PlaceMap<Mem>,
    vals: PlaceMap<Size>,
    inside: PlaceMap<Inside>,
    /// Variables that hold a byte of some buffer.
    loads: PlaceMap<Place>,
    /// Numbers and structures read from outside.
    outside: PlaceMap<()>,
    /// Numbers of bytes that calls stored in cleared memory, with the most
    /// that would fit: any fewer leave a zero.
    results: PlaceMap<(Place, Size)>,
    aliases: Aliases,
}

impl Domain for State {
    fn join(&mut self, o: &Self) -> bool {
        let absent = Mem::given();
        let mut changed = self.mem.join_with(&o.mem, |a, b| {
            let new = a.unwrap_or(&absent).join(b.unwrap_or(&absent));
            (new != absent).then_some(new)
        });
        changed |= self.vals.join_with(&o.vals, |_, _| None);
        changed |= self.inside.join_with(&o.inside, |a, b| {
            let ((p, n), (q, m)) = (a?, b?);
            (p == q).then(|| (p.clone(), if n == m { n.clone() } else { None }))
        });
        changed |= self.loads.join_with(&o.loads, |_, _| None);
        changed |= self.results.join_with(&o.results, |_, _| None);
        changed |= self.outside.join_with(&o.outside, |_, _| Some(()));
        changed | self.aliases.join(&o.aliases)
    }

    fn forget(&mut self, var: &Place) {
        // Something else is described by it.
        if self.inside.iter().any(|(_, (p, _))| p.root == var.root) {
            return;
        }
        self.mem.kill(var);
        self.vals.kill(var);
        self.inside.kill(var);
        self.loads.kill(var);
        self.outside.kill(var);
        self.results.kill(var);
        self.aliases.kill(var);
    }
}

/// Somewhere a string is needed.
#[derive(Debug, Clone, PartialEq)]
pub struct Need {
    pub at: Point,
    /// The callee that needs it, and its name for it.
    pub via: Option<(FnIdx, Place)>,
    /// Certainty of the call targets.
    pub certainty: f64,
    /// Ended on other paths.
    pub partly: bool,
}

/// What a function does to memory it shares with its caller.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct Summary {
    /// Strings it relies on, by its own names.
    pub needs: BTreeMap<Place, Need>,
    /// What it leaves, also under [`RESULT`].
    pub leaves: BTreeMap<Place, Mem>,
    /// Pointers and numbers it changes.
    writes: BTreeSet<Place>,
    outside: BTreeSet<Place>,
    /// Too much to tell.
    wild: bool,
    /// The parameter that is a format like that of `printf`.
    format: Option<u32>,
    /// Some buffer is filled here, or known to be when it is needed.
    pub meets: bool,
}

/// Types by name, remembered: they are asked for all the time.
pub struct Types<'a> {
    program: &'a Program,
    fields: RefCell<HashMap<(Name, Name), Option<&'a Ty>, Fast>>,
    /// Of the variables of one function.
    roots: RefCell<(FnIdx, HashMap<Root, Option<&'a Ty>, Fast>)>,
}

impl<'a> Types<'a> {
    pub fn new(program: &'a Program) -> Types<'a> {
        Types {
            program,
            fields: RefCell::default(),
            roots: RefCell::new((FnIdx(0), HashMap::default())),
        }
    }

    fn root(&self, f: FnIdx, root: &Root) -> Option<&'a Ty> {
        let mut roots = self.roots.borrow_mut();
        if roots.0 != f {
            *roots = (f, HashMap::default());
        }
        if let Some(ty) = roots.1.get(root) {
            return *ty;
        }
        let program = self.program;
        let func = program.func(f);
        let named = |all: &'a [Var], n: &str| all.iter().find(|v| v.name == n).map(|v| &v.ty);
        let ty = match root {
            Root::Param(n) => named(&func.params, n.trim_end_matches('@')),
            Root::Local(n) => named(&func.locals, n),
            Root::Global(g) => program.global(g).map(|g| &g.ty),
            Root::Temp(n) => program.temp_type(f, *n),
        };
        roots.1.insert(*root, ty);
        ty
    }

    fn field(&self, record: &Name, name: &Name) -> Option<&'a Ty> {
        let find = || {
            let r = self.program.record(record)?;
            r.fields.iter().find(|x| x.name == *name).map(|x| &x.ty)
        };
        let key = (*record, *name);
        *self.fields.borrow_mut().entry(key).or_insert_with(find)
    }
}

pub struct Tracker<'a, 'd> {
    pub program: &'a Program,
    pub types: &'d Types<'a>,
    pub done: &'d Summaries<Rc<Summary>>,
}

/// A string needed by a call, seen from the caller.
pub struct Wanted {
    pub place: Place,
    pub via: Option<(FnIdx, Place)>,
    pub certainty: f64,
}

/// The arguments a format prints as strings without a limit.
fn strings_in(format: &str) -> Vec<usize> {
    let mut out = vec![];
    let mut arg = 0;
    let mut rest = format.bytes().peekable();
    while let Some(c) = rest.next() {
        if c != b'%' {
            continue;
        }
        let mut limited = false;
        while let Some(c) = rest.next_if(|c| b"-+ #0'123456789.*hlLjztq".contains(c)) {
            limited |= c == b'.';
            // Numbered arguments are not followed.
            arg += usize::from(c == b'*');
        }
        match rest.next() {
            Some(b'%') => {}
            Some(b's') => {
                if !limited {
                    out.push(arg);
                }
                arg += 1;
            }
            Some(b'$') | None => return vec![],
            // `%m` takes no argument.
            Some(b'm') => {}
            Some(_) => arg += 1,
        }
    }
    out
}

fn is_char(ty: Option<&Ty>) -> bool {
    ty.is_some_and(|t| t.kind == TyKind::Int && t.bits == Some(8))
}

impl<'a> Tracker<'a, '_> {
    // ---- Names ----

    /// The normal form of a place, and its type.
    fn norm(&self, f: FnIdx, p: &Place) -> (Place, Option<&'a Ty>) {
        let mut ty = self.types.root(f, &p.root);
        let mut out = Place::var(p.root);
        for step in &p.path {
            let kind = ty.map(|t| t.kind);
            match step {
                Proj::Field { record, name } => {
                    ty = self.types.field(record, name);
                    out.path.push(*step);
                }
                _ => {
                    if kind != Some(TyKind::Array) {
                        out.path.push(Proj::Deref);
                    }
                    ty = ty.and_then(|t| t.elem.as_deref());
                }
            }
        }
        (out, ty)
    }

    /// The place itself in its steadiest spelling.
    fn resolve(&self, f: FnIdx, p: &Place, st: &State) -> Place {
        self.norm(f, &st.aliases.storage(p)).0
    }

    /// Every spelling of a place in normal form, the steadiest first.
    fn spellings(&self, f: FnIdx, p: &Place, st: &State) -> Vec<Place> {
        let mut out = vec![self.resolve(f, p, st)];
        for q in st.aliases.locations(p) {
            let q = self.norm(f, &q).0;
            if !out.contains(&q) {
                out.push(q);
            }
        }
        out
    }

    /// The memory a pointer or array expression leads to, and how far into it.
    pub fn memory(&self, f: FnIdx, e: &Expr, st: &State) -> Option<Inside> {
        match strip_casts(e) {
            Expr::Bin { op, l, r } if op == "+" || op == "-" => {
                let (base, off, by) = match self.memory(f, l, st) {
                    Some((b, o)) => (b, o, r),
                    None if op == "+" => {
                        let (b, o) = self.memory(f, r, st)?;
                        (b, o, l)
                    }
                    None => return None,
                };
                let sign = if op == "+" { 1 } else { -1 };
                let bytes = is_char(self.program.type_of(f, l).and_then(|t| t.elem.as_deref()));
                let by = self
                    .size(f, by, st)
                    .filter(|n| bytes || n.known() == Some(0));
                Some((base, off.and_then(|o| o.add(&by?, sign))))
            }
            Expr::Addr { e } => match &**e {
                Expr::Index { base, idx } => {
                    let (b, off) = self.memory(f, base, st)?;
                    let bytes = is_char(self.program.type_of(f, e));
                    let by = self.size(f, idx, st);
                    let by = by.filter(|n| bytes || n.known() == Some(0));
                    Some((b, off.and_then(|o| o.add(&by?, 1))))
                }
                e => Some((self.resolve(f, &Place::of(e)?, st), Some(Size::constant(0)))),
            },
            e => {
                let p = Place::of(e)?;
                let (q, ty) = self.norm(f, &p);
                match ty.map(|t| t.kind) {
                    Some(TyKind::Array) => {}
                    Some(TyKind::Ptr) | None => {
                        if let Some(found) = st.inside.get(&q) {
                            return Some(found.clone());
                        }
                        let there = self.resolve(f, &p.then(Proj::Deref), st);
                        return Some((there, Some(Size::constant(0))));
                    }
                    _ => return None,
                }
                Some((self.resolve(f, &p, st), Some(Size::constant(0))))
            }
        }
    }

    /// A number of bytes as a sum.
    fn size(&self, f: FnIdx, e: &Expr, st: &State) -> Option<Size> {
        match strip_casts(e) {
            Expr::Int { v } => Some(Size::constant(*v)),
            Expr::Sizeof { v, .. } => Some(Size::constant(i64::try_from(*v).ok()?)),
            Expr::Bin { op, l, r } => {
                let known = match (op.as_str(), self.size(f, l, st), self.size(f, r, st)) {
                    ("+", Some(a), Some(b)) => a.add(&b, 1),
                    ("-", Some(a), Some(b)) => a.add(&b, -1),
                    ("*", Some(a), Some(b)) => a.times(&b),
                    _ => None,
                };
                known.or_else(|| self.text(f, e, st))
            }
            e => {
                let p = Place::of(e)?;
                if !p.is_precise() {
                    return None;
                }
                let names = st.aliases.names(&p);
                let known = names.iter().find_map(|n| st.vals.get(&self.norm(f, n).0));
                known.cloned().or_else(|| {
                    let p = self.norm(f, &st.aliases.canonical(&p)).0;
                    Some(Size::of(Atom::Place(p)))
                })
            }
        }
    }

    /// An expression only known by how it is written.
    fn text(&self, f: FnIdx, e: &Expr, st: &State) -> Option<Size> {
        let mut places = vec![];
        let mut simple = true;
        walk(strip_casts(e), &mut |e| match e {
            Expr::Var { .. } | Expr::Field { .. } | Expr::Deref { .. } => {
                if let Some(p) = Place::of(e) {
                    simple &= !matches!(p.root, Root::Temp(_));
                    places.push(self.resolve(f, &p, st));
                }
            }
            Expr::Index { .. } | Expr::Opaque { .. } => simple = false,
            _ => {}
        });
        simple.then(|| Size::of(Atom::Text(show(strip_casts(e)), places)))
    }

    // ---- Facts ----

    /// What is stored at a place. The second value is true if it is one field
    /// of something that was filled as a whole.
    pub fn look(&self, f: FnIdx, p: &Place, st: &State) -> (Mem, bool) {
        let names = self.spellings(f, p, st);
        if let Some(m) = names.iter().find_map(|n| st.mem.get(n)) {
            return (m.clone(), false);
        }
        for n in &names {
            let mut n = n.clone();
            while let Some(Proj::Field { .. }) = n.path.pop() {
                match st.mem.get(&n) {
                    Some(m) if m.fill.is_some() => return (m.clone(), true),
                    Some(m) if !m.given => {
                        // Cleared, or set by something not looked into.
                        let mut m = m.clone();
                        m.room = m.room.map(|_| None);
                        m.clear = m.clear.map(|_| None);
                        m.zero = None;
                        return (m, true);
                    }
                    _ => {}
                }
            }
        }
        (Mem::given(), false)
    }

    fn put(&self, f: FnIdx, p: &Place, m: Mem, st: &mut State) {
        for n in self.spellings(f, p, st) {
            st.mem.kill(&n);
            st.mem.set(n, m.clone());
        }
    }

    /// Nobody needs to worry about a buffer that was only suspected.
    fn settle(&self, f: FnIdx, p: &Place, st: &mut State) {
        let (mut m, _) = self.look(f, p, st);
        if m.fill.is_some() || m.given {
            m.end(None);
            self.put(f, p, m, st);
        }
    }

    /// The storage `dst` gets another value.
    fn overwrite(&self, f: FnIdx, dst: &Place, st: &mut State) {
        self.overwrite_all(f, std::slice::from_ref(dst), st);
    }

    fn overwrite_all(&self, f: FnIdx, all: &[Place], st: &mut State) {
        if all.is_empty() {
            return;
        }
        let mut names = vec![];
        for dst in all {
            names.extend(self.spellings(f, dst, st));
        }
        names.sort_unstable();
        names.dedup();
        for n in &names {
            st.mem.kill(n);
            st.vals.kill(n);
            st.inside.kill(n);
            st.loads.kill(n);
            st.outside.kill(n);
            st.results.kill(n);
        }
        let gone = |p: &Place| {
            let ours = names.iter().skip_while(|n| n.root < p.root);
            let mut ours = ours.take_while(|n| n.root == p.root);
            ours.any(|n| p.is_within(n))
        };
        st.vals.retain(|_, v| !v.places().any(gone));
        st.inside.retain(|_, (p, _)| !gone(p));
        let moved = |n: &Option<Size>| n.as_ref().is_some_and(|n| n.places().any(gone));
        if st.inside.iter().any(|(_, (_, n))| moved(n)) {
            let all = st.inside.values_mut().filter(|(_, n)| moved(n));
            all.for_each(|(_, n)| *n = None);
        }
        st.loads.retain(|_, p| !gone(p));
        st.results
            .retain(|_, (p, n)| !gone(p) && !n.places().any(gone));
        let counted = |m: &Mem| m.fill.as_ref().is_some_and(|x| moved(&x.count));
        let sized = |m: &Mem| {
            let all = [&m.room, &m.clear, &m.zero];
            all.into_iter().flatten().any(moved)
        };
        if st.mem.iter().any(|(_, m)| counted(m) || sized(m)) {
            for m in st.mem.values_mut() {
                if counted(m) {
                    let mut x = m.fill.as_deref().expect("tested").clone();
                    x.count = None;
                    m.fill = Some(Rc::new(x));
                }
                m.sizes().filter(|s| moved(s)).for_each(|s| *s = None);
            }
        }
        for dst in all {
            st.aliases.kill(dst);
        }
    }

    /// Everything known below a place, by the way that leads there.
    fn below(&self, f: FnIdx, p: &Place, st: &State) -> Vec<(Vec<Proj>, Mem)> {
        for n in self.spellings(f, p, st) {
            let found: Vec<_> = st
                .mem
                .iter()
                .filter_map(|(q, m)| Some((q.strip_prefix(&n)?.to_vec(), m.clone())))
                .collect();
            if !found.is_empty() {
                return found;
            }
        }
        vec![]
    }

    fn is_outside(&self, f: FnIdx, e: &Expr, st: &State) -> bool {
        let mut found = false;
        walk(e, &mut |e| {
            if found {
                return;
            }
            let Some(p) = Place::of(e) else { return };
            for mut n in self.spellings(f, &p, st) {
                let content = st.mem.get(&n).and_then(|m| m.fill.as_ref());
                found |=
                    content.is_some_and(|x| x.kind <= Kind::Copied) && is_char(self.norm(f, &p).1);
                loop {
                    found |= st.outside.get(&n).is_some();
                    if !matches!(n.path.pop(), Some(Proj::Field { .. })) {
                        break;
                    }
                }
            }
        });
        found
    }

    /// Whether `count` bytes at `p` leave no zero behind them.
    fn judge(&self, f: FnIdx, p: &Place, m: &Mem, count: Option<&Size>) -> Option<Gap> {
        let ty = self.norm(f, p).1;
        let array = ty.filter(|t| t.kind == TyKind::Array);
        // A last member of length 0 or 1 is often longer than it says.
        let len = array.and_then(|t| {
            let bits = t.elem.as_ref()?.bits?;
            let bytes = t.len? as i64 * i64::from(bits / 8);
            (t.len? > 1).then(|| Size::constant(bytes))
        });
        let past = |n: &Size| n.minus(count?);
        let lasting = array.is_some()
            && match &p.root {
                Root::Global(_) => !p.is_indirect(),
                Root::Local(n) => {
                    let locals = &self.program.func(f).locals;
                    locals.iter().any(|v| v.name == *n && v.is_static)
                }
                _ => false,
            };
        let clear = match (&m.clear, lasting) {
            (Some(Some(n)), _) => Some(Some(n.clone())),
            (Some(None), _) | (None, true) => Some(len.clone()),
            (None, false) => None,
        };
        let known = |n: &Option<Size>| n.as_ref().and_then(past);
        if let Some(n) = &clear {
            return match known(n) {
                Some(..=0) => Some(Gap::Full),
                _ => None,
            };
        }
        if let Some(at) = &m.zero {
            if known(at).is_none_or(|past| past >= 0) {
                return None;
            }
        }
        let size = match &m.room {
            Some(Some(n)) => Some(n.clone()),
            _ => len,
        };
        Some(match (known(&size), m.room.is_some()) {
            (Some(..=0), _) => Gap::Full,
            (_, true) => Gap::Bare,
            _ => Gap::Unknown,
        })
    }

    // ---- Statements ----

    fn store_byte(&self, at: Point, base: &Expr, idx: Option<&Expr>, src: &Expr, st: &mut State) {
        let f = at.func;
        let Some((p, off)) = self.memory(f, base, st) else {
            return;
        };
        let off = match idx {
            Some(i) => off.and_then(|o| o.add(&self.size(f, i, st)?, 1)),
            None => off,
        };
        match const_int(src) {
            Some(0) => {
                let (mut m, _) = self.look(f, &p, st);
                m.end(Some(at));
                if off.as_ref().and_then(Size::known) != Some(0) {
                    m.zero = Some(off);
                }
                self.put(f, &p, m, st);
            }
            Some(_) => {}
            // Any byte could be the zero.
            None => self.settle(f, &p, st),
        }
    }

    fn assign(&self, at: Point, dst: &Expr, src: &Expr, st: &mut State) {
        let f = at.func;
        let Some(d) = Place::of(dst) else { return };
        if is_char(self.program.type_of(f, dst)) {
            match dst {
                Expr::Index { base, idx } => return self.store_byte(at, base, Some(idx), src, st),
                Expr::Deref { e } => return self.store_byte(at, e, None, src, st),
                _ => {}
            }
        }
        let (d, ty) = (d.clone(), self.norm(f, &d).1);
        let nd = self.norm(f, &d).0;
        let src = strip_casts(src);
        // A zero in the next field ends the one before it.
        if let (Some(0), Some(Proj::Field { .. })) = (const_int(src), nd.path.last()) {
            let mut whole = d.clone();
            whole.path.pop();
            if self.look(f, &whole, st).0.fill.is_some() {
                self.settle(f, &whole, st);
            }
        }
        let sp = Place::of(src);
        let points = matches!(ty.map(|t| t.kind), Some(TyKind::Ptr) | None);
        let mut copied: Vec<(Vec<Proj>, Mem)> = vec![];
        let mut inside = None;
        let mut referent = src.clone();
        if points {
            if let Expr::Str { .. } = src {
                copied.push((vec![Proj::Deref], Mem::ended(None)));
            } else if let Some((b, off)) = self.memory(f, src, st) {
                if off.as_ref().and_then(Size::known) == Some(0) {
                    for (mut rest, m) in self.below(f, &b, st) {
                        rest.insert(0, Proj::Deref);
                        copied.push((rest, m));
                    }
                    let array = sp.as_ref().and_then(|p| self.norm(f, p).1);
                    if array.is_some_and(|t| t.kind == TyKind::Array) {
                        referent = Expr::Addr {
                            e: Box::new(src.clone()),
                        };
                    }
                }
                if !b.is_within(&nd) {
                    inside = Some((b, off));
                }
            }
        } else if let Some(p) = &sp {
            copied = self.below(f, p, st);
        }
        let number = ty.is_some_and(|t| t.kind == TyKind::Int);
        let val = number.then(|| self.size(f, src, st)).flatten();
        let outside = self.is_outside(f, src, st);
        let load = match src {
            Expr::Index { base: e, .. } | Expr::Deref { e }
                if number && is_char(self.program.type_of(f, src)) =>
            {
                self.memory(f, e, st).map(|x| x.0)
            }
            _ => None,
        };
        let from = sp.as_ref().map(|p| self.norm(f, p).0);
        let result = from.as_ref().and_then(|p| st.results.get(p)).cloned();
        let load = load.or_else(|| st.loads.get(from.as_ref()?).cloned());
        self.overwrite(f, &d, st);
        st.aliases.assign(&d, &referent);
        if let Some(r) = result.filter(|_| number) {
            st.results.set(nd.clone(), r);
        }
        if d.is_precise() {
            if let Some(v) = val.filter(|v| !v.places().any(|p| p.is_within(&nd))) {
                st.vals.set(nd.clone(), v);
            }
            if let Some(i) = inside {
                st.inside.set(nd.clone(), i);
            }
        }
        if outside && !points {
            st.outside.set(nd.clone(), ());
        }
        if let Some(l) = load.filter(|_| number) {
            st.loads.set(nd.clone(), l);
        }
        for (rest, m) in copied {
            let mut p = nd.clone();
            p.path.extend(rest);
            if p.path.len() <= MAX_LEN {
                st.mem.set(self.norm(f, &p).0, m);
            }
        }
    }

    fn library(&self, at: Point, name: &str, m: Option<&FnModel>, certainty: f64, st: &mut State) {
        let f = at.func;
        let call = self.program.call(at).expect("given a call");
        let none = FnModel::default();
        let m = m.unwrap_or(&none);
        let arg = |i: u32| call.args.get(i as usize);
        let size = |all: &[u32], st: &State| {
            all.iter().try_fold(Size::constant(1), |n, i| {
                n.times(&self.size(f, arg(*i)?, st)?)
            })
        };
        // What the result is, before anything changes.
        let new = m
            .allocates
            .iter()
            .any(|a| a.out.is_none() && a.kind == "heap");
        let sizes: Vec<u32> = m
            .sinks
            .iter()
            .filter(|s| s.role == SinkRole::AllocSize)
            .map(|s| s.arg)
            .collect();
        let room = (!sizes.is_empty()).then(|| size(&sizes, st));
        let moved = m.frees.iter().find(|x| x.on_success_only);
        let moved = moved.and_then(|x| self.memory(f, arg(x.arg)?, st));
        let moved = moved.map(|(p, _)| self.look(f, &p, st).0);
        let from = |i: Option<u32>, st: &State| self.memory(f, arg(i?)?, st).map(|x| x.0);
        let measured = from(m.measures, st);
        let part = m.flows.iter().find(|x| x.to.is_none());
        let part_of = part.and_then(|x| from(Some(x.from), st));
        let outside = part.is_some_and(|x| arg(x.from).is_some_and(|a| self.is_outside(f, a, st)))
            || m.sources.iter().any(|s| s.out.is_none());

        let mut result = None;
        let mut handled: BTreeSet<u32> = m.strings.iter().copied().collect();
        if let Some(w) = &m.wipes {
            handled.insert(w.arg);
            if let Some((p, off)) = arg(w.arg).and_then(|a| self.memory(f, a, st)) {
                let zero = w
                    .value
                    .is_none_or(|v| arg(v).and_then(const_int) == Some(0));
                let n = size(&[w.size], st).and_then(|n| n.add(&off?, 1));
                let (mut mem, _) = self.look(f, &p, st);
                self.overwrite(f, &p, st);
                mem.end(zero.then_some(at));
                mem.zero = None;
                mem.clear = zero.then_some(n);
                self.put(f, &p, mem, st);
            }
        }
        for x in &m.fills {
            handled.insert(x.to);
            handled.extend(x.from);
            let Some((p, off)) = arg(x.to).and_then(|a| self.memory(f, a, st)) else {
                continue;
            };
            let bytes = size(&x.size, st);
            let count = bytes.as_ref().and_then(|n| n.add(off.as_ref()?, 1));
            let (mut mem, _) = self.look(f, &p, st);
            let kind = match x.from.and_then(arg) {
                None => Some(Kind::Outside),
                Some(src) => {
                    let counted = x.size.iter().filter_map(|i| arg(*i));
                    let counted = { counted }.any(|e| self.is_outside(f, e, st));
                    self.copied(f, src, x.text, &p, &mem, bytes.as_ref(), counted, st)
                }
            };
            let ty = self.norm(f, &p).1.map(|t| t.kind);
            if let Some(TyKind::Int | TyKind::Float | TyKind::Ptr) = ty {
                if !is_char(self.norm(f, &p).1) {
                    self.overwrite(f, &p, st);
                    if kind.is_some_and(|k| k <= Kind::Counted) {
                        st.outside.set(p, ());
                    }
                    continue;
                }
            }
            self.overwrite_contents(f, &p, st);
            if ty == Some(TyKind::Record) && kind.is_some_and(|k| k <= Kind::Copied) {
                st.outside.set(p.clone(), ());
            }
            let gap = kind.and_then(|k| Some((k, self.judge(f, &p, &mem, count.as_ref())?)));
            // One byte is a byte and not a string.
            let gap = gap.filter(|_| count.as_ref().and_then(Size::known) != Some(1));
            // Offsets would have to be added to the result.
            if let (Some(n), Some(Some(_)), true) = (&count, &mem.clear, count == bytes) {
                result = Some((p.clone(), n.clone()));
            }
            // A part of a string is replaced, and its end stays.
            if x.from.is_some() && (mem.given || mem.ended) {
                if gap.is_some_and(|(_, g)| g != Gap::Full) {
                    continue;
                }
            }
            mem.end(None);
            if let Some((kind, gap)) = gap {
                mem.ended = false;
                mem.zero = None;
                mem.fill = Some(Rc::new(Fill {
                    at,
                    chain: vec![],
                    kind,
                    gap,
                    owner: at,
                    count,
                    certainty: (certainty * 100.0) as u8,
                }));
            }
            self.put(f, &p, mem, st);
        }
        if let Some(s) = &m.seeks {
            handled.insert(s.arg);
            if s.byte.is_none_or(|b| arg(b).and_then(const_int) == Some(0)) {
                if let Some((p, _)) = arg(s.arg).and_then(|a| self.memory(f, a, st)) {
                    self.settle(f, &p, st);
                }
            }
        }
        let decl = self.program.decl(name);
        for (a, i) in call.args.iter().zip(0u32..) {
            let reads = m.sinks.iter().any(|s| s.reads == Some(i));
            let ty = decl.and_then(|d| d.params.get(i as usize));
            let constant = ty.is_some_and(|t| t.s.trim_start().starts_with("const"));
            let variadic = decl.is_some_and(|d| d.variadic && i as usize >= d.params.len());
            let into = |to: Option<u32>, rest: bool| to.is_some_and(|t| t == i || rest && i > t);
            let writes = m.flows.iter().any(|x| into(x.to, false))
                || m.sources.iter().any(|x| into(x.out, x.rest));
            let format = m.sinks.iter().any(|s| s.role == SinkRole::Format);
            if m.fills.iter().any(|x| x.to == i) || m.wipes.is_some_and(|w| w.arg == i) {
                continue;
            }
            if !writes && (handled.contains(&i) || reads || constant || variadic && format) {
                continue;
            }
            if let Expr::Addr { e } = strip_casts(a) {
                if let Some(p) = Place::of(e).filter(|_| !matches!(**e, Expr::Index { .. })) {
                    if !matches!(self.norm(f, &p).1.map(|t| t.kind), Some(TyKind::Array)) {
                        self.overwrite(f, &p, st);
                        if m.sources.iter().any(|x| into(x.out, x.rest)) {
                            st.outside.set(self.norm(f, &p).0, ());
                        }
                        continue;
                    }
                }
            }
            let Some((p, _)) = self.memory(f, a, st) else {
                continue;
            };
            if writes {
                let (mut mem, _) = self.look(f, &p, st);
                self.overwrite_contents(f, &p, st);
                mem.end(Some(at));
                mem.zero = None;
                self.put(f, &p, mem, st);
            } else {
                self.settle(f, &p, st);
            }
        }

        let Some(dst) = call.dst else { return };
        if let Some(a) = m.returns_arg.and_then(arg) {
            return self.assign(at, dst, a, st);
        }
        let Some(d) = Place::of(dst) else { return };
        self.overwrite(f, &d, st);
        let (nd, ty) = self.norm(f, &d);
        let there = self.norm(f, &nd.clone().then(Proj::Deref)).0;
        let number = ty.is_some_and(|t| t.kind == TyKind::Int);
        if new {
            let mut mem = match (&room, moved) {
                (Some(_), Some(old)) if old != Mem::given() => old,
                (Some(_), _) => Mem::default(),
                (None, _) => Mem::ended(Some(at)),
            };
            mem.clear = room.clone().filter(|_| m.clears);
            mem.ended |= m.clears;
            mem.room = room;
            st.mem.set(there, mem);
        } else if let Some(p) = measured {
            st.vals.set(nd.clone(), Size::of(Atom::Length(p)));
        } else if let (Some(p), false) = (part_of, number) {
            st.inside.set(nd.clone(), (p, None));
        }
        if outside && number {
            st.outside.set(nd.clone(), ());
        }
        if let (Some(r), true) = (result, number) {
            st.results.set(nd, r);
        }
    }

    /// Fields of a structure that is filled anew are gone with it.
    fn overwrite_contents(&self, f: FnIdx, p: &Place, st: &mut State) {
        for n in self.spellings(f, p, st) {
            st.mem.kill(&n);
            st.outside.kill(&n);
        }
    }

    /// Whether a copy can lack a zero, and why.
    #[allow(clippy::too_many_arguments)]
    fn copied(
        &self,
        f: FnIdx,
        src: &Expr,
        text: bool,
        to: &Place,
        mem: &Mem,
        bytes: Option<&Size>,
        counted: bool,
        st: &State,
    ) -> Option<Kind> {
        if let Expr::Str { v } = strip_casts(src) {
            let n = bytes?.known()?;
            return (n <= v.len() as i64).then_some(Kind::Exact);
        }
        let (from, off) = self.memory(f, src, st).unzip();
        if let (Some(p), Some(n)) = (&from, bytes) {
            let length = Atom::Length(p.clone());
            if n.terms.contains_key(&length) {
                let end = off.flatten().and_then(|o| n.add(&o, 1));
                let past = end.and_then(|e| e.minus(&Size::of(length)));
                return past.is_some_and(|n| n <= 0).then_some(Kind::Exact);
            }
        }
        let length = |p: &Place| {
            let t = self.norm(f, p).1.filter(|t| t.kind == TyKind::Array)?;
            i64::try_from(t.len?).ok()
        };
        if text {
            let n = bytes?.known();
            // The longest string there fits, with its zero.
            let longest = from.as_ref().and_then(length);
            if longest.is_some_and(|l| n.is_some_and(|n| l <= n)) {
                return None;
            }
            let room = match &mem.room {
                Some(Some(r)) => Some(r.clone()),
                _ => length(to).map(Size::constant),
            };
            // A smaller copy may be meant to take a part of the string.
            let whole = room.and_then(|r| r.minus(bytes?)).is_some_and(|d| d <= 1);
            return whole.then_some(Kind::Cut);
        }
        if let Some(p) = &from {
            let (m, _) = self.look(f, p, st);
            if m.fill.as_ref().is_some_and(|x| x.kind <= Kind::Copied) {
                return Some(Kind::Copied);
            }
            if m.ended {
                return None;
            }
        }
        if counted {
            return Some(Kind::Counted);
        }
        let room = mem.room.as_ref()?.as_ref()?;
        (room.known().is_none() && room.minus(bytes?) == Some(1)).then_some(Kind::Spare)
    }

    /// `n REL most` holds: if that means that a call stored fewer bytes than
    /// were cleared, a zero follows them.
    fn fewer(&self, f: FnIdx, n: &Expr, rel: Rel, most: &Expr, st: &mut State) {
        let Some(p) = Place::of(strip_casts(n)) else {
            return;
        };
        let names = self.spellings(f, &p, st);
        let Some((buffer, room)) = names.iter().find_map(|n| st.results.get(n)).cloned() else {
            return;
        };
        let past = self.size(f, most, st).and_then(|m| m.minus(&room));
        let fewer = past.is_some_and(|d| match rel {
            Rel::Lt | Rel::Eq => d <= 0 && (rel == Rel::Lt || d < 0),
            Rel::Le => d < 0,
            Rel::Ne => d == 0,
            _ => false,
        });
        if fewer {
            self.settle(f, &buffer, st);
        }
    }

    /// A place of the callee `g` as the caller names it.
    fn translate(&self, at: Point, g: FnIdx, p: &Place, st: &State) -> Option<Place> {
        let f = at.func;
        let call = self.program.call(at)?;
        let (base, rest) = match &p.root {
            Root::Global(_) => return Some(p.clone()),
            Root::Param(n) => {
                let i = self.program.param_index(g, n.trim_end_matches('@'))?;
                (call.args.get(i as usize)?, &p.path[..])
            }
            Root::Temp(n) if **n == *RESULT => (call.dst?, &p.path[..]),
            _ => return None,
        };
        if rest.first() != Some(&Proj::Deref) {
            return None;
        }
        let (mut out, _) = self.memory(f, base, st)?;
        // `void *` leads to different things in different calls.
        if let Some(Proj::Field { record, .. }) = rest.get(1) {
            let there = self.norm(f, &out).1;
            if there.is_some_and(|t| t.record.as_ref().is_some_and(|r| **r != **record)) {
                return None;
            }
        }
        out.path.extend_from_slice(&rest[1..]);
        (out.path.len() <= MAX_LEN + 2).then(|| self.norm(f, &out).0)
    }

    /// A number of the callee's in the caller's words.
    fn size_here(&self, at: Point, g: FnIdx, n: &Size, st: &State) -> Option<Size> {
        n.renamed(|a| {
            let Atom::Place(p) = a else { return None };
            match (&p.root, p.path.is_empty()) {
                (Root::Param(n), true) => {
                    let i = self.program.param_index(g, n.strip_suffix('@')?)?;
                    self.size(at.func, self.program.call(at)?.args.get(i as usize)?, st)
                }
                _ => Some(Size::of(Atom::Place(self.translate(at, g, p, st)?))),
            }
        })
    }

    /// What a callee leaves somewhere, as the caller sees it.
    fn left(
        &self,
        at: Point,
        t: (FnIdx, f64),
        m: &Mem,
        before: &Mem,
        p: &Place,
        st: &State,
    ) -> Mem {
        let mut m = m.clone();
        for s in m.sizes() {
            *s = s.take().and_then(|n| self.size_here(at, t.0, &n, st));
        }
        if m.room.is_none() {
            m.room.clone_from(&before.room);
        }
        if m.clear.is_none() {
            m.clear.clone_from(&before.clear);
        }
        if m.zero.is_none() && m.fill.is_none() {
            m.zero.clone_from(&before.zero);
        }
        if m.by.is_some() {
            m.by = Some(at);
        }
        if let Some(x) = m.fill.take() {
            let mut x = (*x).clone();
            x.count = x.count.and_then(|n| self.size_here(at, t.0, &n, st));
            // Round and round in recursion says nothing new.
            let again = x.at.func == at.func || x.chain.iter().any(|c| c.func == at.func);
            x.chain.push(at);
            x.certainty = (f64::from(x.certainty) * t.1) as u8;
            let gap = match x.gap {
                Gap::Unknown => {
                    x.owner = at;
                    let mut here = before.clone();
                    here.room.clone_from(&m.room);
                    self.judge(at.func, p, &here, x.count.as_ref())
                }
                known => Some(known),
            };
            match gap {
                Some(gap) if x.chain.len() <= MAX_CHAIN && !again => {
                    x.gap = gap;
                    m.fill = Some(Rc::new(x));
                }
                _ => m.ended = true,
            }
        }
        m
    }

    fn defined(&self, at: Point, g: FnIdx, certainty: f64, st: &mut State) {
        let f = at.func;
        let call = self.program.call(at).expect("given a call");
        let done = self.done.get(g).clone();
        if done.wild {
            self.opaque(at, st);
        }
        // Where things are has to be asked before they change.
        let here = |st: &State, p: &Place| self.translate(at, g, p, st);
        let ours = |p: &Place| !matches!(p.root, Root::Temp(_));
        let mut news: Vec<(Place, Mem)> = vec![];
        for (q, m) in done.leaves.iter().filter(|(q, _)| ours(q)) {
            if let Some(p) = here(st, q) {
                let (before, _) = self.look(f, &p, st);
                let mut new = self.left(at, (g, certainty), m, &before, &p, st);
                if m.given {
                    new.given = false;
                    new = new.join(&before);
                }
                news.push((p, new));
            }
        }
        let results = done.leaves.iter().filter(|(q, _)| !ours(q));
        let results: Vec<(&Place, Mem)> = results
            .map(|(q, m)| {
                let new = self.left(at, (g, certainty), m, &Mem::given(), q, st);
                (q, new)
            })
            .collect();
        let writes: Vec<Place> = done.writes.iter().filter_map(|q| here(st, q)).collect();
        let outside: Vec<Place> = done.outside.iter().filter_map(|q| here(st, q)).collect();
        self.overwrite_all(f, &writes, st);
        // What happens to globals is not passed on.
        let ends = |(p, m): &(&Place, &Mem)| p.is_global() && m.fill.is_some();
        let ended: Vec<Place> = st.mem.iter().filter(ends).map(|x| x.0.clone()).collect();
        for p in ended {
            let mut m = st.mem.get(&p).expect("just found").clone();
            m.end(None);
            st.mem.set(p, m);
        }
        for p in outside {
            st.outside.set(p, ());
        }
        for (p, m) in news {
            for n in self.spellings(f, &p, st) {
                st.mem.set(n, m.clone());
            }
        }
        if let Some(d) = call.dst.and_then(Place::of) {
            self.overwrite(f, &d, st);
            let nd = self.norm(f, &d).0;
            for (q, m) in results {
                let mut p = nd.clone();
                p.path.extend(q.path.iter().cloned());
                if q.path.is_empty() {
                    continue;
                }
                st.mem.set(self.norm(f, &p).0, m);
            }
            let result = Place::var(Root::Temp(RESULT.into()));
            if done.outside.contains(&result) {
                st.outside.set(nd, ());
            }
        }
    }

    /// A call that may do anything with what it is given.
    fn opaque(&self, at: Point, st: &mut State) {
        let f = at.func;
        let call = self.program.call(at).expect("given a call");
        for a in call.args {
            let Some((p, _)) = self.memory(f, a, st) else {
                continue;
            };
            for (rest, mut m) in self.below(f, &p, st) {
                m.end(None);
                let mut q = p.clone();
                q.path.extend(rest);
                self.put(f, &q, m, st);
            }
            self.settle(f, &p, st);
        }
        for p in place::clobber(self.program.stmt(at).expect("a call"), true) {
            if !matches!(self.norm(f, &p).1.map(|t| t.kind), Some(TyKind::Array)) {
                st.vals
                    .retain(|q, v| !q.is_within(&p) && !v.places().any(|q| q.is_within(&p)));
            }
        }
    }

    fn call(&self, at: Point, st: &mut State) {
        let site = self.program.calls().site(at);
        let targets: Vec<&Target> = site.map_or(vec![], |s| s.callees().collect());
        let unsure = targets.is_empty()
            || targets.len() > MAX_TARGETS
            || targets.iter().any(|t| t.via == Via::Signature);
        if unsure {
            self.opaque(at, st);
            let dst = self.program.call(at).and_then(|c| Place::of(c.dst?));
            if let Some(d) = dst {
                self.overwrite(at.func, &d, st);
            }
            return;
        }
        let before = (targets.len() > 1).then(|| st.clone());
        // One of several functions, and which one may depend on the caller.
        let certainty = |t: &Target| t.confidence / targets.len() as f64;
        for (i, t) in targets.iter().enumerate() {
            let run = |st: &mut State| match &t.func {
                FnRef::Def(g) => self.defined(at, *g, certainty(t), st),
                FnRef::Lib(n) => {
                    let m = self.program.model(&t.func);
                    self.library(at, n, m, certainty(t), st)
                }
            };
            if i == 0 {
                run(st);
            } else {
                let mut other = before.clone().expect("several targets");
                run(&mut other);
                st.join(&other);
            }
        }
    }

    // ---- What a function needs and leaves ----

    fn may_be_text(&self, f: FnIdx, p: &Place) -> bool {
        let mut ty = self.norm(f, p).1;
        while let Some(t) = ty.filter(|t| t.kind == TyKind::Array) {
            ty = t.elem.as_deref();
        }
        ty.is_none_or(|t| t.kind == TyKind::Void || is_char(Some(t)))
    }

    /// Strings that the call at `at` relies on.
    pub fn needs(&self, at: Point, st: &State) -> Vec<Wanted> {
        let (Some(call), Some(site)) = (self.program.call(at), self.program.calls().site(at))
        else {
            return vec![];
        };
        let mut out = vec![];
        let place = |a: Option<&Expr>| self.memory(at.func, a?, st).map(|x| x.0);
        for t in site.callees().filter(|t| t.via != Via::Signature) {
            let mut add = |place: Option<Place>, via| {
                if let Some(place) = place {
                    out.push(Wanted {
                        place,
                        via,
                        certainty: t.confidence,
                    });
                }
            };
            let mut format = None;
            if let Some(m) = self.program.model(&t.func) {
                for i in &m.strings {
                    add(place(call.args.get(*i as usize)), None);
                }
                let f = m.sinks.iter().find(|s| s.role == SinkRole::Format);
                // `sscanf` writes to its arguments.
                let scans = m.flows.iter().any(|x| Some(x.from) < f.map(|s| s.arg));
                let scans = scans || m.sources.iter().any(|s| s.rest);
                format = f.filter(|_| !scans).map(|s| s.arg);
            }
            if let Some(g) = t.func.def() {
                let done = self.done.get(g);
                for q in done.needs.keys() {
                    // `void *` can hide that it is no text here.
                    let here = self.translate(at, g, q, st);
                    let here = here.filter(|p| self.may_be_text(at.func, p));
                    add(here, Some((g, q.clone())));
                }
                format = done.format.filter(|_| self.program.func(g).variadic);
            }
            let Some(i) = format.map(|i| i as usize) else {
                continue;
            };
            if let Some(Expr::Str { v }) = call.args.get(i).map(strip_casts) {
                for n in strings_in(v) {
                    add(place(call.args.get(i + 1 + n)), None);
                }
            }
        }
        out
    }

    /// The parameter this call hands on as a format, with a list of values.
    fn hands_format(&self, at: Point, st: &State) -> Option<u32> {
        let call = self.program.call(at)?;
        for t in self.program.calls().site(at)?.callees() {
            let i = match t.func.def() {
                Some(g) if self.program.func(g).variadic => None,
                Some(g) => self.done.get(g).format,
                None => {
                    let sinks = self.program.model(&t.func).map(|m| &m.sinks);
                    let mut sinks = sinks.into_iter().flatten();
                    sinks.find(|s| s.role == SinkRole::Format).map(|s| s.arg)
                }
            };
            let Some(i) = i else { continue };
            let values = call.args.get(i as usize + 1);
            let list = values.and_then(|v| self.program.type_of(at.func, v));
            if !list.is_some_and(|t| t.s.contains("va_list")) {
                continue;
            }
            let format = call
                .args
                .get(i as usize)
                .and_then(|e| Place::of(strip_casts(e)));
            let format = format.map(|p| st.aliases.canonical(&p));
            if let Some(Root::Param(n)) = format.filter(|p| p.path.is_empty()).map(|p| p.root) {
                return self.program.param_index(at.func, n.trim_end_matches('@'));
            }
        }
        None
    }

    fn concerned(&self, f: FnIdx) -> bool {
        let sites = self.program.calls().sites_in(f).iter();
        let mut targets = sites.flat_map(|s| s.callees());
        let calls = targets.any(|t| match t.func.def() {
            Some(g) => {
                let s = self.done.get(g);
                !s.needs.is_empty()
                    || !s.leaves.is_empty()
                    || s.format.is_some()
                    || s.wild
                    || !s.outside.is_empty()
            }
            None => self.program.model(&t.func).is_none_or(|m| {
                !m.strings.is_empty()
                    || !m.fills.is_empty()
                    || m.allocates.iter().any(|a| a.kind == "heap")
                    || m.sinks.iter().any(|s| s.role == SinkRole::Format)
            }),
        });
        calls || self.writes_out(f)
    }

    /// Whether it stores through a pointer.
    fn writes_out(&self, f: FnIdx) -> bool {
        let stmts = self.program.func(f).blocks.iter().flat_map(|b| &b.stmts);
        { stmts }.any(|s| match &s.kind {
            StmtKind::Assign { dst, .. } | StmtKind::Call { dst: Some(dst), .. } => Place::of(dst)
                .is_some_and(|p| p.is_indirect() || p.path.contains(&Proj::Index(None))),
            _ => false,
        })
    }

    pub fn summarize(&self, f: FnIdx) -> Rc<Summary> {
        if !self.concerned(f) {
            return Rc::default();
        }
        let shared = |p: &Place| {
            p.path.len() <= MAX_LEN
                && match &p.root {
                    Root::Param(n) => n.ends_with('@') && p.path.first() == Some(&Proj::Deref),
                    _ => false,
                }
        };
        let mut out = Summary::default();
        let mut end: Option<BTreeMap<Place, Mem>> = None;
        let flow = Flow::run(self.program, f, self);
        flow.replay(self.program, f, self, |at, step, st| match step {
            Step::Stmt(s) => {
                let dst = match &s.kind {
                    StmtKind::Assign { dst, .. } => Some(dst),
                    StmtKind::Call { dst, .. } => dst.as_ref(),
                    _ => None,
                };
                if let Some(p) = dst.and_then(Place::of) {
                    let (p, ty) = (self.resolve(f, &p, st), self.norm(f, &p).1);
                    if shared(&p) && !is_char(ty) {
                        out.writes.insert(p);
                    }
                }
                if !matches!(s.kind, StmtKind::Call { .. }) {
                    return;
                }
                for t in self
                    .program
                    .calls()
                    .site(at)
                    .iter()
                    .flat_map(|s| s.callees())
                {
                    let Some(g) = t.func.def() else { continue };
                    let writes = self.done.get(g).writes.iter();
                    let writes = writes.filter_map(|q| self.translate(at, g, q, st));
                    out.writes.extend(writes.filter(|p| shared(p)));
                }
                out.format = out.format.or_else(|| self.hands_format(at, st));
                for w in self.needs(at, st) {
                    let (m, _) = self.look(f, &w.place, st);
                    out.meets |= m.fill.is_some() || !m.given && m.by.is_some();
                    let full = out.needs.len() >= MAX_SPOTS;
                    if m.given && shared(&w.place) && !full {
                        let certainty = w.certainty
                            * w.via.as_ref().map_or(1.0, |(g, q)| {
                                self.done.get(*g).needs.get(q).map_or(1.0, |n| n.certainty)
                            });
                        if certainty < MIN_CERTAINTY {
                            continue;
                        }
                        let new = Need {
                            at,
                            via: w.via,
                            certainty,
                            partly: m.ended,
                        };
                        let old = out.needs.get(&w.place);
                        if old.is_none_or(|o| {
                            (o.partly, o.via.is_some()) > (new.partly, new.via.is_some())
                        }) {
                            out.needs.insert(w.place, new);
                        }
                    }
                }
            }
            Step::Term(Term {
                kind: TermKind::Return { value },
                ..
            }) => {
                let mut here: BTreeMap<Place, Mem> = BTreeMap::new();
                for (p, m) in st.mem.iter().filter(|(p, _)| shared(p)) {
                    here.insert(p.clone(), m.clone());
                }
                if let Some(e) = value {
                    let result = Place::var(Root::Temp(RESULT.into()));
                    if self.is_outside(f, e, st) {
                        out.outside.insert(result.clone());
                    }
                    if let Some((p, off)) = self.memory(f, e, st) {
                        if off.as_ref().and_then(Size::known) == Some(0) {
                            for (rest, m) in self.below(f, &p, st) {
                                let mut q = result.clone().then(Proj::Deref);
                                q.path.extend(rest);
                                here.insert(q, m);
                            }
                        }
                    }
                }
                for (p, _) in st.outside.iter().filter(|(p, _)| shared(p)) {
                    out.outside.insert(p.clone());
                }
                // A path that returns nothing says nothing about the result.
                let absent = |p: &Place| match &p.root {
                    Root::Temp(_) => None,
                    _ => Some(Mem::given()),
                };
                end = Some(match end.take() {
                    None => here,
                    Some(old) => {
                        let keys: BTreeSet<&Place> = old.keys().chain(here.keys()).collect();
                        let both = keys.into_iter().map(|p| {
                            let a = old.get(p).cloned().or_else(|| absent(p));
                            let b = here.get(p).cloned().or_else(|| absent(p));
                            let m = match (a, b) {
                                (Some(a), Some(b)) => a.join(&b),
                                (a, b) => a.or(b).expect("a key of one of them"),
                            };
                            (p.clone(), m)
                        });
                        both.collect()
                    }
                });
            }
            _ => {}
        });
        // In recursion a need must not hang on itself, less sure each round.
        for (p, n) in &mut out.needs {
            if let Some(old) = self.done.last(f).needs.get(p) {
                if (old.partly, -old.certainty) <= (n.partly, -n.certainty) {
                    n.clone_from(old);
                }
            }
        }
        out.leaves = end.unwrap_or_default();
        out.leaves
            .retain(|_, m| !m.given || m.fill.is_some() || m.by.is_some());
        // Only what is likely to matter, if there is too much.
        if out.leaves.len() > MAX_SPOTS {
            out.leaves.retain(|_, m| m.fill.is_some());
        }
        while out.leaves.len() > MAX_SPOTS {
            out.leaves.pop_last();
        }
        if out.writes.len() > 2 * MAX_SPOTS {
            out.writes.clear();
            out.wild = true;
        }
        Rc::new(out)
    }
}

impl Analysis for Tracker<'_, '_> {
    type State = State;

    fn entry(&self, f: FnIdx) -> State {
        let mut st = State::default();
        let func = self.program.func(f);
        for p in &func.params {
            let entry = Expr::Var {
                scope: Scope::Param,
                name: format!("{}@", p.name).into(),
            };
            let p = Place::var(Root::Param(p.name));
            st.aliases.assign(&p, &entry);
        }
        // Those with an initialiser: what it does not mention is zero.
        let bare: BTreeSet<&str> = func
            .blocks
            .iter()
            .flat_map(|b| &b.stmts)
            .filter_map(|s| match &s.kind {
                StmtKind::Uninit { var } => Some(var.as_str()),
                _ => None,
            })
            .collect();
        for v in &func.locals {
            let whole = matches!(v.ty.kind, TyKind::Array | TyKind::Record);
            if whole && !v.is_static && !bare.contains(v.name.as_str()) {
                let mut m = Mem::ended(None);
                m.clear = Some(None);
                st.mem.set(Place::var(Root::Local(v.name)), m);
            }
        }
        st
    }

    fn stmt(&self, at: Point, stmt: &Stmt, st: &mut State) {
        match &stmt.kind {
            StmtKind::Assign { dst, src } => self.assign(at, dst, src, st),
            StmtKind::Call { .. } => self.call(at, st),
            StmtKind::Uninit { var } => {
                let p = Place::var(Root::Local(var.as_str().into()));
                self.overwrite(at.func, &p, st);
                let kind = self.norm(at.func, &p).1.map(|t| t.kind);
                if let Some(TyKind::Array | TyKind::Record) = kind {
                    let m = Mem {
                        room: Some(None),
                        ..Mem::default()
                    };
                    st.mem.set(p, m);
                }
            }
            StmtKind::Opaque { .. } => {}
        }
    }

    fn edge(&self, edge: &Edge, st: &mut State) -> bool {
        if let EdgeKind::Cond(t) = &edge.kind {
            self.fewer(edge.from.func, t.lhs, t.rel, t.rhs, st);
            self.fewer(edge.from.func, t.rhs, t.rel.flip(), t.lhs, st);
        }
        // Whoever looks for the zero, or at the last byte, knows what to do.
        let zero = match &edge.kind {
            EdgeKind::Always => false,
            EdgeKind::Cond(t) => {
                matches!(t.rel, Rel::Eq | Rel::Ne)
                    && (const_int(t.rhs) == Some(0) || const_int(t.lhs) == Some(0))
            }
            EdgeKind::Case { .. } => {
                // One of the cases, not only the default.
                let term = &self.program.block(edge.from).term.kind;
                matches!(term, TermKind::Switch { cases, .. }
                    if cases.iter().any(|c| c.lo <= 0 && c.hi >= 0))
            }
        };
        let f = edge.from.func;
        let Some((e, _)) = edge.values().filter(|_| zero) else {
            return true;
        };
        let e = strip_casts(e);
        let looked = match e {
            Expr::Index { base: b, .. } | Expr::Deref { e: b }
                if is_char(self.program.type_of(f, e)) =>
            {
                self.memory(f, b, st).map(|x| x.0)
            }
            e => Place::of(e).and_then(|p| st.loads.get(&self.norm(f, &p).0).cloned()),
        };
        if let Some(p) = looked {
            self.settle(f, &p, st);
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn formats_name_strings_without_a_limit() {
        assert_eq!(strings_in("%s: %d %-10s %%s %s"), [0, 2, 3]);
        assert_eq!(strings_in("%.*s %s %.8s"), [2]);
        assert_eq!(strings_in("%2$s"), [] as [usize; 0]);
    }
}
