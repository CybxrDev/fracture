//! Which object a structure field belongs to.
//!
//! Without this, a field has one name per structure type, and input stored in
//! one object is suspected in all others. Three cases are told apart:
//! * a *closed* object is a local variable whose address is only handed to
//!   functions that do not keep it. Everything that happens to it is seen, so
//!   its fields need no name outside its function;
//! * an object behind a parameter is named by that parameter. What it stands
//!   for is known at each call;
//! * any other object may be reached from anywhere. Its fields are named by
//!   type, but one embedded in another structure is named by its place there.

use crate::ir::*;
use crate::program::expr::{const_int, stmt_exprs, strip_casts, term_expr, walk};
use crate::program::*;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::Arc;

/// Structures nested deeper than this, and parameters that stand for more
/// embedded objects than this, are named by type only.
pub const MAX_DEPTH: usize = 4;
const MAX_HOMES: usize = 12;
/// A parameter that stands for more types of structures than this is not
/// followed: whatever it is used for depends on more than the call shows.
const MAX_TYPES: usize = 3;
/// Rounds over the program to learn which parameters are kept somewhere.
const MAX_ROUNDS: usize = 6;

/// A field, by the fields that lead to it from the object around it, or from
/// a global variable. An empty path means the whole object.
///
/// Slots are compared all the time, so each is kept once and has a number.
#[derive(Clone)]
pub struct Slot(Arc<Fields>);

struct Fields {
    number: u32,
    root: Option<Name>,
    path: Vec<Proj>,
}

type Known = HashMap<Vec<Proj>, Slot>;

thread_local! {
    /// The slots of the program being analysed, by root.
    static KNOWN: RefCell<HashMap<Option<Name>, Known>> = RefCell::default();
    static COUNT: Cell<u32> = const { Cell::new(0) };
}

impl PartialEq for Slot {
    fn eq(&self, o: &Slot) -> bool {
        self.0.number == o.0.number
    }
}
impl Eq for Slot {}
impl PartialOrd for Slot {
    fn partial_cmp(&self, o: &Slot) -> Option<std::cmp::Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for Slot {
    fn cmp(&self, o: &Slot) -> std::cmp::Ordering {
        self.0.number.cmp(&o.0.number)
    }
}
impl std::hash::Hash for Slot {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        self.0.number.hash(h)
    }
}

impl Slot {
    fn at(root: Option<&Name>, path: &[Proj]) -> Slot {
        KNOWN.with_borrow_mut(|all| {
            let root = root.cloned();
            let known = all.entry(root).or_default();
            if let Some(s) = known.get(path) {
                return s.clone();
            }
            let number = COUNT.get();
            COUNT.set(number + 1);
            let s = Slot(Arc::new(Fields {
                number,
                root,
                path: path.to_vec(),
            }));
            known.insert(path.to_vec(), s.clone());
            s
        })
    }

    /// Starts anew, so that the numbers do not depend on earlier programs.
    fn forget_all() {
        KNOWN.take();
        COUNT.set(0);
    }

    pub fn new(path: &[Proj]) -> Slot {
        Slot::at(None, path)
    }

    pub fn of_type(record: &str, name: &str) -> Slot {
        Slot::new(&[Proj::Field {
            record: record.into(),
            name: name.into(),
        }])
    }

    pub fn path(&self) -> &[Proj] {
        &self.0.path
    }

    /// The structure that declares the field.
    pub fn record(&self) -> &str {
        match self.path().last() {
            Some(Proj::Field { record, .. }) => record,
            _ => "",
        }
    }

    /// The field named by the type of the structure that declares it.
    pub fn typed(&self) -> Slot {
        Slot::new(&self.path()[self.path().len().saturating_sub(1)..])
    }

    /// The field `inner` of the object that is `self`.
    pub fn join(&self, inner: &Slot) -> Slot {
        if self.is_anonymous() {
            return inner.clone();
        }
        let path: Vec<Proj> = self.path().iter().chain(inner.path()).cloned().collect();
        Slot::at(self.0.root.as_ref(), &path)
    }

    fn is_anonymous(&self) -> bool {
        self.0.root.is_none() && self.path().is_empty()
    }
}

impl std::fmt::Debug for Slot {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{:?}{:?}", self.0.root, self.path())
    }
}

impl std::fmt::Display for Slot {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        for (i, p) in self.path().iter().enumerate() {
            if let Proj::Field { name, .. } = p {
                write!(f, "{}{name}", if i > 0 { "." } else { "" })?;
            }
        }
        Ok(())
    }
}

/// How the field a place names is known.
#[derive(Debug, Clone, PartialEq)]
pub enum Named {
    /// It belongs to a closed object.
    Private,
    /// It belongs to what this parameter points to.
    Param(u32, Slot),
    Shared(Slot),
}

/// What a parameter may point to.
#[derive(Debug, Clone, Default)]
pub struct Points {
    /// Never assigned in the function, nor used as an array of structures.
    direct: bool,
    /// Kept somewhere that outlives the call.
    kept: bool,
    /// Some callers pass a closed object: what happens to it is told to them.
    pub closed: bool,
    /// Where else the object may lie. Anonymous: anywhere.
    pub homes: BTreeSet<Slot>,
}

/// The objects one function works with.
#[derive(Debug, Clone, Default)]
pub struct Facts {
    /// Pointer variables that only ever point to one place.
    targets: HashMap<Root, Place>,
    /// Local variables that are no closed objects.
    open: HashSet<Name>,
    names: Vec<Name>,
    /// Local variables that one statement sets.
    fixed: HashSet<Name>,
    pub params: Vec<Points>,
    /// Answers of [`Facts::name`].
    named: RefCell<HashMap<Place, Option<Named>, Fast>>,
}

fn all_fields(path: &[Proj]) -> bool {
    path.iter().all(|p| matches!(p, Proj::Field { .. }))
}

/// The local variables that one statement of a function names as its target.
fn set_once(func: &Function) -> HashSet<Name> {
    let mut sets: HashMap<Name, u32> = HashMap::new();
    for s in func.blocks.iter().flat_map(|b| &b.stmts) {
        if let StmtKind::Assign { dst, .. } | StmtKind::Call { dst: Some(dst), .. } = &s.kind {
            if let Expr::Var {
                scope: Scope::Local,
                name,
            } = dst
            {
                *sets.entry(*name).or_default() += 1;
            }
        }
    }
    let once = sets.into_iter().filter(|(_, n)| *n == 1);
    once.map(|(name, _)| name).collect()
}

impl Facts {
    /// Whether a local variable gets its value from one statement.
    pub fn is_fixed(&self, r: &Root) -> bool {
        matches!(r, Root::Local(n) if self.fixed.contains(n))
    }

    fn param(&self, r: &Root) -> Option<usize> {
        let Root::Param(n) = r else { return None };
        self.names.iter().position(|x| x == n)
    }

    /// `p` with pointer variables replaced by what they point to.
    fn resolve(&self, p: &Place) -> Place {
        let mut p = p.clone();
        for _ in 0..4 {
            let Some(Proj::Deref) = p.path.first() else {
                break;
            };
            let Some(t) = self.targets.get(&p.root) else {
                break;
            };
            let mut q = t.clone();
            q.path.extend_from_slice(&p.path[1..]);
            p = q;
        }
        p
    }

    /// The same storage, spelled by the variable or parameter that owns it if
    /// that is known.
    pub fn owned(&self, p: &Place) -> Place {
        if !matches!(p.path.first(), Some(Proj::Deref)) || !self.targets.contains_key(&p.root) {
            return p.clone();
        }
        let q = self.resolve(p);
        let depth = q.path.iter().filter(|x| **x == Proj::Deref).count();
        match q.root {
            Root::Local(_) => q,
            Root::Param(_) if depth <= p.path.iter().filter(|x| **x == Proj::Deref).count() => q,
            _ => p.clone(),
        }
    }

    /// Names the field that ends `path`, a prefix of a place's path.
    pub fn name(&self, root: &Root, path: &[Proj]) -> Option<Named> {
        if !matches!(path.last(), Some(Proj::Field { .. })) {
            return None;
        }
        let p = Place {
            root: *root,
            path: path.to_vec(),
        };
        if let Some(known) = self.named.borrow().get(&p) {
            return known.clone();
        }
        let n = self.find_name(&p);
        self.named.borrow_mut().insert(p, n.clone());
        n
    }

    fn find_name(&self, p: &Place) -> Option<Named> {
        let p = self.resolve(p);
        let start = p
            .path
            .iter()
            .rposition(|x| !matches!(x, Proj::Field { .. }));
        let start = start.map_or(0, |i| i + 1);
        let fields = &p.path[start..];
        if fields.len() > MAX_DEPTH {
            return Some(Named::Shared(Slot::new(&fields[fields.len() - 1..])));
        }
        Some(match &p.root {
            Root::Local(n) if start == 0 && !self.open.contains(n) => Named::Private,
            Root::Global(g) if start == 0 => Named::Shared(Slot::at(Some(g), fields)),
            r @ Root::Param(_) if start == 1 && p.path[0] == Proj::Deref => match self.param(r) {
                Some(i) if self.params[i].direct => Named::Param(i as u32, Slot::new(fields)),
                _ => Named::Shared(Slot::new(fields)),
            },
            _ => Named::Shared(Slot::new(fields)),
        })
    }

    /// Whether everything that happens to the object `p` is followed: it is
    /// closed, or belongs to a parameter that may stand for a closed one.
    pub fn followed(&self, p: &Place) -> bool {
        match &p.root {
            Root::Local(n) => all_fields(&p.path) && !self.open.contains(n),
            r @ Root::Param(_) => {
                let i = self
                    .param(r)
                    .filter(|_| p.path.first() == Some(&Proj::Deref) && all_fields(&p.path[1..]));
                i.is_some_and(|i| self.params[i].direct && self.params[i].closed)
            }
            _ => false,
        }
    }
}

/// A pointer handed from a parameter of one function to one of another.
pub struct Pass {
    pub from: (FnIdx, u32),
    pub inside: Slot,
    pub to: (FnIdx, u32),
    pub at: Point,
    pub confidence: f64,
}

/// The objects of the whole program.
#[derive(Default)]
pub struct Objects {
    pub facts: Vec<Arc<Facts>>,
    pub passes: Vec<Pass>,
    /// Embedded objects and variables whose address is kept somewhere, so
    /// that they are also reached by type alone.
    loose: HashSet<Slot>,
}

/// What a pointer expression points to.
#[derive(Debug, Clone, PartialEq)]
enum Target {
    At(Place),
    Null,
    Other,
}

struct Builder<'a> {
    program: &'a Program,
    facts: Vec<Facts>,
    /// The object inside a parameter's that a function returns.
    returns: Vec<Option<(u32, Vec<Proj>)>>,
    /// The structures each parameter is used as.
    types: Vec<Vec<BTreeSet<Name>>>,
    loose: HashSet<Slot>,
    changed: bool,
}

fn is_record(t: &Ty) -> bool {
    t.kind == TyKind::Record
}

impl Builder<'_> {
    fn target(&self, f: FnIdx, e: &Expr) -> Target {
        let facts = &self.facts[f.0 as usize];
        let e = strip_casts(e);
        if const_int(e) == Some(0) || *e == Expr::Null {
            return Target::Null;
        }
        let place = match e {
            Expr::Addr { e } => Place::of(e),
            Expr::Var { .. } => Place::of(e).map(|p| p.then(Proj::Deref)),
            _ => None,
        };
        let Some(p) = place else {
            return Target::Other;
        };
        let p = facts.resolve(&p);
        let plain = |x: &Proj| !matches!(x, Proj::Index(_));
        let known = match (&p.root, p.path.first()) {
            (Root::Param(_), Some(Proj::Deref)) => {
                facts.param(&p.root).is_some_and(|i| facts.params[i].direct)
            }
            (Root::Local(_) | Root::Temp(_), Some(Proj::Deref)) => p.path.len() > 1,
            _ => true,
        };
        let ends =
            matches!(p.path.last(), None | Some(Proj::Field { .. })) || p.path[..] == [Proj::Deref];
        match known && ends && p.path.iter().all(plain) && p.path.len() <= 2 * MAX_DEPTH {
            true => Target::At(p),
            false => Target::Other,
        }
    }

    /// The pointer is kept: its object can be reached from elsewhere.
    fn keep(&mut self, f: FnIdx, t: &Target) {
        let Target::At(p) = t else { return };
        self.keep_place(f, p);
    }

    fn keep_place(&mut self, f: FnIdx, p: &Place) {
        let facts = &mut self.facts[f.0 as usize];
        let start = p
            .path
            .iter()
            .rposition(|x| !matches!(x, Proj::Field { .. }));
        let start = start.map_or(0, |i| i + 1);
        match &p.root {
            Root::Local(n) if start == 0 => {
                self.changed |= facts.open.insert(*n);
                return;
            }
            r @ Root::Param(_) if start == 1 && p.path[0] == Proj::Deref => {
                if let Some(i) = facts.param(r) {
                    let old = std::mem::replace(&mut facts.params[i].kept, true);
                    self.changed |= !old;
                }
            }
            _ => {}
        }
        let root = match &p.root {
            Root::Global(g) if start == 0 => Some(g),
            _ => None,
        };
        let slot = Slot::at(root, &p.path[start..]);
        if !slot.is_anonymous() {
            self.loose.insert(slot);
        }
    }

    /// Parameters that are assigned, and variables that point to one place.
    fn pointers(&mut self, f: FnIdx) {
        let program = self.program;
        let func = program.func(f);
        let mut seen: BTreeMap<Root, Vec<Target>> = BTreeMap::new();
        for b in &func.blocks {
            for (s, i) in b.stmts.iter().zip(0..) {
                let (dst, target) = match &s.kind {
                    StmtKind::Assign { dst, src } => (dst, self.target(f, src)),
                    StmtKind::Call { dst: Some(dst), .. } => {
                        let at = Point {
                            func: f,
                            block: b.id,
                            stmt: i,
                        };
                        (dst, self.result(at))
                    }
                    _ => continue,
                };
                if let Expr::Var { .. } = dst {
                    let root = Place::of(dst).expect("a variable is a place").root;
                    seen.entry(root).or_default().push(target);
                }
            }
            let calls = b.stmts.iter().flat_map(stmt_exprs);
            for e in calls.chain(term_expr(&b.term)) {
                walk(e, &mut |x| {
                    // `&p` lets others change `p`.
                    if let Expr::Addr { e } = x {
                        if let (Expr::Var { .. }, Some(p)) = (&**e, Place::of(e)) {
                            let is_pointer = |t: &Ty| t.kind == TyKind::Ptr;
                            if program.type_of(f, e).is_some_and(is_pointer) {
                                seen.entry(p.root).or_default().push(Target::Other);
                            }
                        }
                    }
                });
            }
        }
        let mut lost = vec![];
        for (root, all) in seen {
            let mut all: Vec<Target> = all.into_iter().filter(|t| *t != Target::Null).collect();
            let facts = &mut self.facts[f.0 as usize];
            if let Some(i) = facts.param(&root) {
                if std::mem::take(&mut facts.params[i].direct) {
                    facts.params[i].kept = true;
                    self.changed = true;
                }
                lost.append(&mut all);
                continue;
            }
            if !matches!(root, Root::Local(_) | Root::Temp(_)) {
                continue;
            }
            match &all[..] {
                [Target::At(p), rest @ ..] if rest.iter().all(|t| *t == all[0]) => {
                    if p.root != root && facts.targets.get(&root) != Some(p) {
                        facts.targets.insert(root, p.clone());
                        self.changed = true;
                    }
                }
                _ => {
                    self.changed |= facts.targets.remove(&root).is_some();
                    lost.append(&mut all);
                }
            }
        }
        for t in lost {
            self.keep(f, &t);
        }
    }

    /// What the call here returns a pointer to.
    fn result(&self, at: Point) -> Target {
        let mut out = Target::Null;
        let Some(site) = self.program.calls().site(at) else {
            return Target::Other;
        };
        for t in site.callees() {
            let own = t
                .func
                .def()
                .and_then(|g| self.returns[g.0 as usize].clone());
            let arg = own.and_then(|(i, path)| {
                let call = self.program.call(at)?;
                match self.target(at.func, call.args.get(i as usize)?) {
                    Target::At(mut p) => {
                        p.path.extend(path);
                        Some(Target::At(p))
                    }
                    _ => None,
                }
            });
            let new = arg.unwrap_or(Target::Other);
            if out != Target::Null && out != new {
                return Target::Other;
            }
            out = new;
        }
        match out {
            Target::Null => Target::Other,
            t => t,
        }
    }

    /// Finds pointers that leave a function, or are used as arrays.
    fn leaks(&mut self, f: FnIdx) {
        let program = self.program;
        let func = program.func(f);
        let pointee = |e: &Expr| -> bool {
            let t = program.type_of(f, e);
            t.is_some_and(|t| t.kind == TyKind::Ptr && t.elem.as_deref().is_some_and(is_record))
        };
        let mut kept: Vec<Target> = vec![];
        let mut returned: Option<Target> = None;
        let mut types: Vec<(Place, BTreeSet<Name>)> = vec![];
        for b in &func.blocks {
            let exprs = b.stmts.iter().flat_map(stmt_exprs);
            for e in exprs.chain(term_expr(&b.term)) {
                walk(e, &mut |x| match x {
                    Expr::Index { base, .. } if pointee(strip_casts(base)) => {
                        kept.push(self.target(f, base))
                    }
                    Expr::Field { base, record, .. } => {
                        types.extend(Place::of(base).map(|p| (p, [*record].into())))
                    }
                    Expr::Bin { op, l, r } if op == "+" || op == "-" => {
                        for e in [l, r] {
                            if pointee(strip_casts(e))
                                || matches!(strip_casts(e), Expr::Addr { .. })
                            {
                                kept.push(self.target(f, e));
                            }
                        }
                    }
                    _ => {}
                });
            }
            for (s, i) in b.stmts.iter().zip(0..) {
                match &s.kind {
                    StmtKind::Assign { dst, src } => {
                        let variable = matches!(
                            dst,
                            Expr::Var {
                                scope: Scope::Local | Scope::Temp | Scope::Param,
                                ..
                            }
                        );
                        if !variable {
                            kept.push(self.target(f, src));
                        }
                    }
                    StmtKind::Call { dst, args, .. } => {
                        let at = Point {
                            func: f,
                            block: b.id,
                            stmt: i,
                        };
                        let by_value = |e: &Expr| {
                            let whole = program.type_of(f, e).is_some_and(is_record);
                            whole.then(|| Place::of(e)).flatten().map(Target::At)
                        };
                        kept.extend(dst.iter().chain(args).filter_map(by_value));
                        let site = program.calls().site(at);
                        for (a, j) in args.iter().zip(0..) {
                            let known = site.is_some_and(|s| {
                                let mut all = s.callees().peekable();
                                all.peek().is_some()
                                    && all.all(|t| match &t.func {
                                        FnRef::Def(g) => {
                                            let ps = &self.facts[g.0 as usize].params;
                                            ps.get(j).is_some_and(|p| !p.kept)
                                        }
                                        lib => program.model(lib).is_some(),
                                    })
                            });
                            for g in site.iter().flat_map(|s| s.callees()) {
                                let Some(g) = g.func.def() else { continue };
                                let used = self.types[g.0 as usize].get(j);
                                if let (Some(used), Target::At(p)) = (used, self.target(f, a)) {
                                    types.push((p, used.clone()));
                                }
                            }
                            if !known {
                                kept.push(self.target(f, a));
                            }
                        }
                    }
                    _ => {}
                }
            }
            if let TermKind::Return { value: Some(e) } = &b.term.kind {
                if program.type_of(f, e).is_some_and(is_record) {
                    kept.extend(Place::of(e).map(Target::At));
                }
                match (self.target(f, e), &returned) {
                    (Target::Null, _) => {}
                    (t, None) => returned = Some(t),
                    (t, Some(old)) if t == *old => {}
                    (t, Some(_)) => {
                        kept.push(t);
                        kept.extend(returned.replace(Target::Other));
                    }
                }
            }
        }
        let own = match &returned {
            Some(Target::At(p)) if p.path.first() == Some(&Proj::Deref) => {
                let facts = &self.facts[f.0 as usize];
                let i = facts.param(&p.root).filter(|_| all_fields(&p.path[1..]));
                i.map(|i| (i as u32, p.path[1..].to_vec()))
            }
            _ => None,
        };
        if own.is_none() {
            kept.extend(returned);
        }
        if self.returns[f.0 as usize] != own {
            self.returns[f.0 as usize] = own;
            self.changed = true;
        }
        for t in kept {
            self.keep(f, &t);
        }
        for (p, new) in types {
            let facts = &mut self.facts[f.0 as usize];
            let p = facts.resolve(&p);
            let Some(i) = facts.param(&p.root).filter(|_| p.path[..] == [Proj::Deref]) else {
                continue;
            };
            let all = &mut self.types[f.0 as usize][i];
            let before = all.len();
            all.extend(new);
            self.changed |= all.len() != before;
            if all.len() > MAX_TYPES {
                facts.params[i].kept = true;
            }
        }
    }

    /// Finds what the parameters may stand for, callers first.
    fn homes(&mut self) -> Vec<Pass> {
        let program = self.program;
        let mut passes: Vec<Pass> = vec![];
        let mut anywhere: BTreeSet<FnIdx> = BTreeSet::new();
        let mut called: BTreeSet<FnIdx> = BTreeSet::new();
        for (f, _) in program.functions() {
            for site in program.calls().sites_in(f) {
                let Some(call) = program.call(site.at) else {
                    continue;
                };
                for t in &site.targets {
                    let Some(g) = t.func.def() else { continue };
                    if t.via == Via::Callback {
                        anywhere.insert(g);
                        continue;
                    }
                    called.insert(g);
                    let count = self.facts[g.0 as usize].params.len();
                    for (a, j) in call.args.iter().zip(0..count) {
                        let target = self.target(f, a);
                        let facts = &self.facts[f.0 as usize];
                        let home = match target {
                            Target::Null => continue,
                            Target::Other => Slot::new(&[]),
                            Target::At(p) => {
                                let mut last = p.path.iter();
                                let last = last.rposition(|x| !matches!(x, Proj::Field { .. }));
                                let start = last.map_or(0, |i| i + 1);
                                let path = &p.path[start..];
                                match &p.root {
                                    Root::Local(n) if start == 0 && !facts.open.contains(n) => {
                                        self.facts[g.0 as usize].params[j].closed = true;
                                        continue;
                                    }
                                    Root::Global(g) if start == 0 => Slot::at(Some(g), path),
                                    r @ Root::Param(_) if start == 1 => {
                                        let i = facts.param(r).expect("it is a parameter");
                                        passes.push(Pass {
                                            from: (f, i as u32),
                                            inside: Slot::new(path),
                                            to: (g, j as u32),
                                            at: site.at,
                                            confidence: t.confidence,
                                        });
                                        continue;
                                    }
                                    _ => Slot::new(path),
                                }
                            }
                        };
                        self.facts[g.0 as usize].params[j].homes.insert(home);
                    }
                }
            }
        }
        for (f, _) in program.functions() {
            if anywhere.contains(&f) || !called.contains(&f) {
                for p in &mut self.facts[f.0 as usize].params {
                    p.homes.insert(Slot::new(&[]));
                }
            }
        }
        let mut leaving: BTreeMap<FnIdx, Vec<usize>> = BTreeMap::new();
        for (i, p) in passes.iter().enumerate() {
            leaving.entry(p.from.0).or_default().push(i);
        }
        let mut todo: Vec<FnIdx> = leaving.keys().copied().collect();
        while let Some(f) = todo.pop() {
            for &i in &leaving[&f] {
                let p = &passes[i];
                let from = self.facts[f.0 as usize].params[p.from.1 as usize].clone();
                let to = &mut self.facts[p.to.0 .0 as usize].params[p.to.1 as usize];
                let before = (to.closed, to.homes.len());
                to.closed |= from.closed;
                for h in &from.homes {
                    let h = h.join(&p.inside);
                    if h.path().len() >= MAX_DEPTH || to.homes.len() >= MAX_HOMES {
                        // By its type, then, which is always right.
                        self.loose.insert(h);
                        to.homes.insert(Slot::new(&[]));
                    } else {
                        to.homes.insert(h);
                    }
                }
                let after = (to.closed, to.homes.len());
                if before != after && leaving.contains_key(&p.to.0) && !todo.contains(&p.to.0) {
                    todo.push(p.to.0);
                }
            }
        }
        passes
    }
}

impl Objects {
    pub fn new(program: &Program) -> Objects {
        Slot::forget_all();
        let facts = program.functions().map(|(_, func)| {
            let statics = func.locals.iter().filter(|v| v.is_static);
            let own = Points {
                direct: true,
                ..Points::default()
            };
            Facts {
                targets: HashMap::new(),
                open: statics.map(|v| v.name.as_str().into()).collect(),
                names: func.params.iter().map(|p| p.name.as_str().into()).collect(),
                fixed: set_once(func),
                params: vec![own; func.params.len()],
                named: RefCell::default(),
            }
        });
        let mut b = Builder {
            program,
            facts: facts.collect(),
            returns: vec![None; program.len()],
            types: program
                .functions()
                .map(|(_, f)| vec![BTreeSet::new(); f.params.len()])
                .collect(),
            loose: HashSet::new(),
            changed: true,
        };
        for _ in 0..MAX_ROUNDS {
            if !std::mem::take(&mut b.changed) {
                break;
            }
            for f in program.calls().bottom_up().iter().flatten() {
                // Pointers may be copied through several variables.
                b.pointers(*f);
                b.pointers(*f);
                b.leaks(*f);
            }
        }
        let passes = b.homes();
        Objects {
            facts: b.facts.into_iter().map(Arc::new).collect(),
            passes,
            loose: b.loose,
        }
    }

    pub fn of(&self, f: FnIdx) -> &Arc<Facts> {
        &self.facts[f.0 as usize]
    }

    /// The names by type under which a field of a parameter's object is known
    /// elsewhere.
    pub fn homes<'a>(
        &'a self,
        (f, i): (FnIdx, u32),
        s: &'a Slot,
    ) -> impl Iterator<Item = Slot> + 'a {
        self.of(f).params[i as usize]
            .homes
            .iter()
            .map(|h| h.join(s))
    }

    /// Other names of the same field: through a pointer to an embedded
    /// structure, if there may be one that is not followed.
    pub fn suffixes(&self, s: &Slot) -> Vec<Slot> {
        let first = usize::from(s.0.root.is_none());
        let part = |n: usize| Slot::at(s.0.root.as_ref(), &s.path()[..n]);
        let kept = (first..s.path().len()).filter(|n| self.loose.contains(&part(*n)));
        kept.map(|n| Slot::new(&s.path()[n..])).collect()
    }
}
