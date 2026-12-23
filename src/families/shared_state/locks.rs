//! What a function knows about the locks it touches, and how locks and shared
//! objects are named so that the same rule is recognised in every function.

use crate::ir::TyKind;
use crate::program::models::LockAction;
use crate::program::*;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::sync::Arc;

/// The function has not touched the lock: its callers may hold it.
const UNTOUCHED: u8 = 1;
/// Taken here.
const HELD: u8 = 2;
/// Taken here and released again, or not obtained.
const RELEASED: u8 = 4;
/// Released on behalf of the caller.
const GIVEN_UP: u8 = 8;
/// Given up, then taken again: as the caller left it.
const TAKEN_BACK: u8 = 16;

/// The state of one lock, as the set of cases different paths lead to.
#[derive(Debug, Clone, PartialEq)]
pub struct Hold {
    ways: u8,
    /// On some path held together with others, as for reading.
    pub shared: bool,
    /// Where it was released, or could not be taken.
    pub left: Option<Point>,
}

/// Locks by the place they are stored in. Absent means untouched.
pub type Locks = PlaceMap<Hold>;

/// A lock's state at one point, judged.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Judged {
    Untouched,
    Held {
        shared: bool,
    },
    Released(Option<Point>),
    /// Held on some paths, released on others.
    Partly(Option<Point>),
    /// Taken on some paths only: the others may know the caller holds it.
    Unclear,
}

impl Hold {
    pub const NONE: Hold = Hold {
        ways: UNTOUCHED,
        shared: false,
        left: None,
    };

    fn each(&self, step: impl Fn(u8) -> u8) -> u8 {
        (0..5)
            .map(|i| 1 << i)
            .filter(|w| self.ways & w != 0)
            .fold(0, |all, w| all | step(w))
    }

    pub fn take(&self, shared: bool) -> Hold {
        Hold {
            ways: self.each(|w| match w {
                GIVEN_UP | TAKEN_BACK => TAKEN_BACK,
                _ => HELD,
            }),
            shared,
            left: None,
        }
    }

    pub fn release(&self, at: Point) -> Hold {
        Hold {
            ways: self.each(|w| match w {
                HELD | RELEASED => RELEASED,
                _ => GIVEN_UP,
            }),
            shared: false,
            left: Some(at),
        }
    }

    /// Trying to take it failed.
    pub fn fail(&self, at: Point) -> Hold {
        Hold {
            ways: self.each(|w| if w == UNTOUCHED { RELEASED } else { w }),
            shared: self.shared,
            left: Some(at),
        }
    }

    pub fn or(&self, other: &Hold) -> Hold {
        Hold {
            ways: self.ways | other.ways,
            shared: self.shared || other.shared,
            left: match (self.left, other.left) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            },
        }
    }

    /// What is left for callers to know. `None` if nothing changed for them.
    pub fn exported(&self) -> Option<Hold> {
        let ways = self.each(|w| if w == RELEASED { UNTOUCHED } else { w });
        (ways != UNTOUCHED).then_some(Hold {
            ways,
            shared: self.shared,
            left: None,
        })
    }

    /// The state after a call at `at` whose exported effect is `effect`.
    pub fn after(&self, effect: &Hold, at: Point) -> Hold {
        let mut out: Option<Hold> = None;
        let mut add = |h: Hold| {
            out = Some(match &out {
                Some(o) => o.or(&h),
                None => h,
            })
        };
        if effect.ways & HELD != 0 {
            add(self.take(effect.shared));
        }
        if effect.ways & GIVEN_UP != 0 {
            add(self.release(at));
        }
        if effect.ways & (UNTOUCHED | TAKEN_BACK | RELEASED) != 0 {
            add(self.clone());
        }
        out.unwrap_or_else(|| self.clone())
    }

    pub fn is_held(&self) -> bool {
        matches!(self.judge(), Judged::Held { .. })
    }

    /// It is released after having been taken on some path.
    pub fn was_released(&self) -> bool {
        self.ways & RELEASED != 0
    }

    pub fn may_be_held(&self) -> bool {
        self.ways & (HELD | TAKEN_BACK) != 0
    }

    pub fn judge(&self) -> Judged {
        let has = |w| self.ways & w != 0;
        match (
            has(HELD | TAKEN_BACK),
            has(RELEASED | GIVEN_UP),
            has(UNTOUCHED),
        ) {
            (true, false, false) => Judged::Held {
                shared: self.shared,
            },
            (true, true, false) => Judged::Partly(self.left),
            (true, _, true) => Judged::Unclear,
            (false, true, _) => Judged::Released(self.left),
            (false, false, _) => Judged::Untouched,
        }
    }
}

/// A piece of shared state, the same in every function that uses it.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Key {
    /// Record type of the object, or id of the global it is part of.
    pub owner: Arc<str>,
    /// `stats.count`, `slots[]`; empty for a plain global.
    pub fields: String,
    /// Not the pointer itself but what it leads to.
    pub contents: bool,
}

impl Key {
    pub fn show(&self) -> String {
        let owner = expr::short(&self.owner);
        let star = if self.contents { "*" } else { "" };
        match self.fields.is_empty() {
            true => format!("{star}{owner}"),
            false => format!("{star}{owner}.{}", self.fields),
        }
    }
}

/// Splits places into object and field, and names locks.
pub struct Names<'a> {
    program: &'a Program,
    home_made: HashMap<FnIdx, LockAction>,
    locks: RefCell<HashMap<Place, Option<Arc<str>>>>,
}

/// Records with at most this many fields can be a wrapped lock.
const WRAPPER_FIELDS: usize = 2;

impl<'a> Names<'a> {
    pub fn new(program: &'a Program) -> Names<'a> {
        Names {
            program,
            home_made: home_made(program),
            locks: RefCell::default(),
        }
    }

    /// What a function named like a lock operation should do to the lock its
    /// first parameter points to.
    pub fn home_made(&self, f: FnIdx) -> Option<LockAction> {
        self.home_made.get(&f).copied()
    }

    /// Whether this is the kind of object such functions work on.
    pub fn is_home_made(&self, record: &str) -> bool {
        let mut all = self.home_made.keys();
        all.any(|f| first_record(self.program, *f) == Some(record))
    }

    /// Whether step `n` of the path leads to another object: through a
    /// pointer, as `p[i]` may, or to one record of an array.
    fn follows(&self, p: &Place, n: usize) -> bool {
        if let (Proj::Index(_), Some(Proj::Field { .. })) = (&p.path[n], p.path.get(n + 1)) {
            return true;
        }
        let kind = |t: Option<&crate::ir::Ty>| t.is_some_and(|t| t.kind == TyKind::Ptr);
        match p.path[n] {
            Proj::Deref => true,
            Proj::Field { .. } => false,
            Proj::Index(_) if n == 0 => match &p.root {
                Root::Global(g) => kind(self.program.global(g).map(|g| &g.ty)),
                Root::Param(_) => true,
                _ => false,
            },
            Proj::Index(_) => match &p.path[n - 1] {
                Proj::Field { record, name } => {
                    let r = self.program.record(record);
                    kind(r.and_then(|r| Some(&r.fields.iter().find(|f| f.name == **name)?.ty)))
                }
                Proj::Deref => true,
                Proj::Index(_) => false,
            },
        }
    }

    /// Where the innermost object named by the first `end` steps starts.
    fn segment(&self, p: &Place, end: usize) -> usize {
        (0..end)
            .rev()
            .find(|n| self.follows(p, *n))
            .map_or(0, |n| n + 1)
    }

    /// The object a place belongs to, as the length of its prefix, and the
    /// name of the place within any such object.
    pub fn split(&self, p: &Place) -> Option<(usize, Key)> {
        let is_field = |x: &Proj| matches!(x, Proj::Field { .. });
        let mut end = p.path.len();
        let mut start = self.segment(p, end);
        let mut contents = false;
        if start > 0 && !p.path[start..].iter().any(is_field) {
            contents = true;
            end = start - 1;
            start = self.segment(p, end);
        }
        let steps = &p.path[start..end];
        let owner = match (&p.root, steps.iter().find(|x| is_field(x))) {
            (Root::Global(g), _) if start == 0 => g.clone(),
            (_, Some(Proj::Field { record, .. })) => record.clone(),
            _ => return None,
        };
        let fields = show_steps(steps);
        Some((
            start,
            Key {
                owner,
                fields,
                contents,
            },
        ))
    }

    /// A name for "this lock of some object", such as `session.mu`. A small
    /// record around a lock is named by the field that holds it.
    pub fn lock(&self, p: &Place) -> Option<Arc<str>> {
        if let Some(n) = self.locks.borrow().get(p) {
            return n.clone();
        }
        let name = self.lock_name(p);
        self.locks.borrow_mut().insert(p.clone(), name.clone());
        name
    }

    fn lock_name(&self, p: &Place) -> Option<Arc<str>> {
        let start = self.segment(p, p.path.len());
        let own = &p.path[start..];
        let record = own.iter().find_map(|x| match x {
            Proj::Field { record, .. } => Some(&**record),
            _ => None,
        });
        let small = record.is_none_or(|r| {
            let r = self.program.record(r);
            r.is_some_and(|r| r.fields.len() <= WRAPPER_FIELDS)
        });
        if small && start > 0 {
            let outer = Place {
                root: p.root.clone(),
                path: p.path[..start - 1].to_vec(),
            };
            if let Some(outer) = self.lock(&outer).filter(|_| start > 1) {
                return Some(match own {
                    [] => outer,
                    _ => format!("{outer}->{}", show_steps(own)).into(),
                });
            }
        }
        match (record, &p.root) {
            (Some(r), _) => Some(format!("{r}.{}", show_steps(own)).into()),
            (None, Root::Global(g)) if start == 0 => {
                Some(format!("{}{}", expr::short(g), show_steps(own)).into())
            }
            _ => None,
        }
    }

    /// Type of the field or global a place names, ignoring array elements.
    pub fn ty(&self, p: &Place) -> Option<&'a crate::ir::Ty> {
        let mut ty = match p.field() {
            Some((record, name)) => {
                let r = self.program.record(record)?;
                &r.fields.iter().find(|f| f.name == name)?.ty
            }
            None => match &p.root {
                Root::Global(g) => &self.program.global(g)?.ty,
                _ => return None,
            },
        };
        while let (TyKind::Array, Some(e)) = (ty.kind, &ty.elem) {
            ty = e;
        }
        Some(ty)
    }
}

/// The record the first parameter points to.
pub fn first_record(program: &Program, f: FnIdx) -> Option<&str> {
    let ty = &program.func(f).params.first()?.ty;
    ty.elem.as_ref()?.record.as_deref()
}

/// Functions that come as `x_lock` and `x_unlock` for the same record. Whether
/// they are locks is for their code to say: see `Tracker::summarize`.
fn home_made(program: &Program) -> HashMap<FnIdx, LockAction> {
    let mut by_name: BTreeMap<(&str, &str), Vec<FnIdx>> = BTreeMap::new();
    for (f, func) in program.functions() {
        if let Some(r) = first_record(program, f) {
            by_name.entry((r, &func.name)).or_default().push(f);
        }
    }
    let mut out = HashMap::new();
    for ((record, name), unlock) in &by_name {
        let Some(stem) = name.strip_suffix("unlock") else {
            continue;
        };
        for (word, action) in [
            ("lock", LockAction::Acquire),
            ("trylock", LockAction::TryAcquire),
        ] {
            let name = format!("{stem}{word}");
            let Some(lock) = by_name.get(&(*record, name.as_str())) else {
                continue;
            };
            out.extend(lock.iter().map(|f| (*f, action)));
            out.extend(unlock.iter().map(|f| (*f, LockAction::Release)));
        }
    }
    out
}

fn show_steps(steps: &[Proj]) -> String {
    let mut out = String::new();
    for s in steps {
        match s {
            Proj::Field { name, .. } => {
                if !out.is_empty() {
                    out.push('.');
                }
                out.push_str(name);
            }
            Proj::Index(_) => out.push_str("[]"),
            Proj::Deref => out.push('*'),
        }
    }
    out
}
