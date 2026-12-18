//! Access paths ("places"), maps keyed by them, and simple must-aliasing.

use super::expr::{const_int, strip_casts};
use crate::ir::{Expr, Scope, Stmt, StmtKind};
use std::collections::btree_map::{BTreeMap, Entry};
use std::fmt;
use std::sync::Arc;

/// The variable a [`Place`] starts from. Globals use their program-wide id;
/// everything else is private to one function.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Root {
    Param(Arc<str>),
    Local(Arc<str>),
    Temp(Arc<str>),
    Global(Arc<str>),
}

/// One step from a storage location to another.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Proj {
    Deref,
    Field {
        record: Arc<str>,
        name: Arc<str>,
    },
    /// `None` when the index is not a constant: some unknown element.
    Index(Option<i64>),
}

/// A normalised lvalue: a root followed by projections. `p->f[2]` is
/// `p, Deref, Field f, Index 2`. Casts are dropped, and `*&x` is `x`.
///
/// The derived order sorts every place directly after its prefixes, which
/// [`PlaceMap`] relies on.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Place {
    pub root: Root,
    pub path: Vec<Proj>,
}

impl Place {
    pub fn var(root: Root) -> Place {
        Place { root, path: vec![] }
    }

    /// The place an lvalue expression names. `None` for anything that is not
    /// an lvalue, such as constants, arithmetic, or `&x`.
    pub fn of(e: &Expr) -> Option<Place> {
        match e {
            Expr::Var { scope, name } => {
                let name = Arc::from(name.as_str());
                Some(Place::var(match scope {
                    Scope::Local => Root::Local(name),
                    Scope::Param => Root::Param(name),
                    Scope::Temp => Root::Temp(name),
                    Scope::Global => Root::Global(name),
                }))
            }
            Expr::Deref { e } => match strip_casts(e) {
                Expr::Addr { e } => Place::of(e),
                e => Some(Place::of(e)?.then(Proj::Deref)),
            },
            Expr::Field { base, record, name } => Some(Place::of(base)?.then(Proj::Field {
                record: record.as_str().into(),
                name: name.as_str().into(),
            })),
            Expr::Index { base, idx } => Some(Place::of(base)?.then(Proj::Index(const_int(idx)))),
            Expr::Cast { e, .. } => Place::of(e),
            _ => None,
        }
    }

    /// This place extended by one projection.
    pub fn then(mut self, p: Proj) -> Place {
        self.path.push(p);
        self
    }

    /// True when `prefix` is this place or contains it, so that overwriting
    /// `prefix` overwrites this place. An unknown index matches any index.
    pub fn is_within(&self, prefix: &Place) -> bool {
        self.root == prefix.root
            && self.path.len() >= prefix.path.len()
            && self
                .path
                .iter()
                .zip(&prefix.path)
                .all(|(a, b)| match (a, b) {
                    (Proj::Index(a), Proj::Index(b)) => a.is_none() || b.is_none() || a == b,
                    _ => a == b,
                })
    }

    /// The projections after `prefix`, if this place literally extends it.
    pub fn strip_prefix(&self, prefix: &Place) -> Option<&[Proj]> {
        (self.root == prefix.root)
            .then(|| self.path.strip_prefix(&prefix.path[..]))
            .flatten()
    }

    fn extended(&self, rest: &[Proj]) -> Place {
        let mut p = self.clone();
        p.path.extend_from_slice(rest);
        p
    }

    /// False when an unknown index is involved: the place then stands for
    /// several locations, and nothing learnt about it is a must-fact.
    pub fn is_precise(&self) -> bool {
        !self.path.contains(&Proj::Index(None))
    }

    pub fn is_global(&self) -> bool {
        matches!(self.root, Root::Global(_))
    }

    /// True when reading the place goes through a pointer.
    pub fn is_indirect(&self) -> bool {
        self.path.contains(&Proj::Deref)
    }

    /// The last `(record, field)` on the path: how other functions would name
    /// the same field of the same type of object.
    pub fn field(&self) -> Option<(&str, &str)> {
        self.path.iter().rev().find_map(|p| match p {
            Proj::Field { record, name } => Some((&**record, &**name)),
            _ => None,
        })
    }
}

impl fmt::Display for Place {
    /// C-like text, e.g. `ctx->conn.fd`.
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let (Root::Param(n) | Root::Local(n) | Root::Temp(n) | Root::Global(n)) = &self.root;
        let mut s = super::expr::short(n).to_string();
        let mut path = self.path.iter().peekable();
        while let Some(p) = path.next() {
            match (p, path.peek()) {
                (Proj::Deref, Some(Proj::Field { name, .. })) => {
                    path.next();
                    s = format!("{s}->{name}");
                }
                (Proj::Deref, None) => s = format!("*{s}"),
                (Proj::Deref, _) => s = format!("(*{s})"),
                (Proj::Field { name, .. }, _) => s = format!("{s}.{name}"),
                (Proj::Index(Some(i)), _) => s = format!("{s}[{i}]"),
                (Proj::Index(None), _) => s = format!("{s}[..]"),
            }
        }
        f.write_str(&s)
    }
}

/// Facts keyed by place. The usual store inside a dataflow state.
#[derive(Debug, Clone, PartialEq)]
pub struct PlaceMap<V>(BTreeMap<Place, V>);

impl<V> Default for PlaceMap<V> {
    fn default() -> Self {
        PlaceMap(BTreeMap::new())
    }
}

impl<V: Clone + PartialEq> PlaceMap<V> {
    pub fn get(&self, p: &Place) -> Option<&V> {
        self.0.get(p)
    }

    pub fn set(&mut self, p: Place, v: V) {
        self.0.insert(p, v);
    }

    pub fn remove(&mut self, p: &Place) -> Option<V> {
        self.0.remove(p)
    }

    pub fn iter(&self) -> impl Iterator<Item = (&Place, &V)> {
        self.0.iter()
    }

    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        self.0.values_mut()
    }

    pub fn retain(&mut self, f: impl FnMut(&Place, &mut V) -> bool) {
        self.0.retain(f)
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Drops every fact about `prefix` and everything inside it: what an
    /// assignment to `prefix` invalidates.
    pub fn kill(&mut self, prefix: &Place) {
        if prefix.path.iter().any(|p| matches!(p, Proj::Index(_))) {
            self.0.retain(|p, _| !p.is_within(prefix));
            return;
        }
        // Everything inside `prefix` sorts directly after it.
        let doomed: Vec<Place> = self
            .0
            .range(prefix..)
            .take_while(|(p, _)| p.strip_prefix(prefix).is_some())
            .map(|(p, _)| p.clone())
            .collect();
        for p in doomed {
            self.0.remove(&p);
        }
    }

    /// Joins `other` into `self`. `merge` gets what each side knows about a
    /// place (at least one is `Some`) and returns the joined fact, or `None`
    /// to forget it. Returns whether `self` changed.
    ///
    /// A may-analysis keeps facts from one side; a must-analysis returns
    /// `None` unless both sides agree.
    pub fn join_with(
        &mut self,
        other: &Self,
        mut merge: impl FnMut(Option<&V>, Option<&V>) -> Option<V>,
    ) -> bool {
        let mut changed = false;
        self.0.retain(|p, v| match merge(Some(v), other.0.get(p)) {
            Some(new) => {
                if new != *v {
                    *v = new;
                    changed = true;
                }
                true
            }
            None => {
                changed = true;
                false
            }
        });
        for (p, v) in &other.0 {
            if let Entry::Vacant(slot) = self.0.entry(p.clone()) {
                // A fact dropped above also lands here, and merges again to
                // the same answer as long as `merge` is symmetric in absence.
                if let Some(new) = merge(None, Some(v)) {
                    slot.insert(new);
                    changed = true;
                }
            }
        }
        changed
    }
}

#[derive(Debug, Clone, PartialEq)]
enum Referent {
    /// The key holds the same value as this place.
    Value(Place),
    /// The key holds the address of this place.
    Address(Place),
}

impl Referent {
    fn place(&self) -> &Place {
        match self {
            Referent::Value(p) | Referent::Address(p) => p,
        }
    }
}

/// Must-aliases: which places currently hold the same value (`p = q`), or the
/// address of another place (`p = &s`). Part of a dataflow state.
///
/// Two questions matter and they differ:
/// * [`names`](Self::names): where else is this *value* held? Use it when a
///   test or call teaches something about a value (`if (!p)`, `free(p)`).
/// * [`locations`](Self::locations): how else can this *storage* be spelled?
///   Use it when storage is overwritten (`p->f = x` also changes `q->f`, but
///   `p = x` does not change `q`).
///
/// Calls invalidate only what [`Aliases::call`] is told to, so the relation is
/// slightly optimistic about callees that rewrite structures they reach
/// indirectly.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct Aliases(PlaceMap<Referent>);

impl Aliases {
    /// Follows known equalities to a canonical spelling of the value in `p`.
    pub fn canonical(&self, p: &Place) -> Place {
        self.rewrite(p, true)
    }

    /// Follows known pointer equalities to a canonical spelling of the
    /// storage `p` names. Never replaces a variable by one holding a copy.
    pub fn storage(&self, p: &Place) -> Place {
        self.rewrite(p, false)
    }

    fn rewrite(&self, p: &Place, whole: bool) -> Place {
        let mut cur = p.clone();
        'again: for _ in 0..8 {
            for n in (0..=cur.path.len()).rev() {
                let rest = &cur.path[n..];
                let through_pointer = matches!(rest.first(), Some(Proj::Deref | Proj::Index(_)));
                if !whole && !through_pointer {
                    continue;
                }
                let key = Place {
                    root: cur.root.clone(),
                    path: cur.path[..n].to_vec(),
                };
                match self.0.get(&key) {
                    Some(Referent::Value(q)) => {
                        cur = q.extended(rest);
                        continue 'again;
                    }
                    Some(Referent::Address(q)) if rest.first() == Some(&Proj::Deref) => {
                        cur = q.extended(&rest[1..]);
                        continue 'again;
                    }
                    _ => {}
                }
            }
            break;
        }
        cur
    }

    fn spellings(&self, p: &Place, canonical: Place) -> Vec<Place> {
        let mut out = vec![p.clone()];
        for (key, r) in self.0.iter() {
            let Some(rest) = canonical.strip_prefix(r.place()) else {
                continue;
            };
            let spelled = match r {
                Referent::Value(_) => key.extended(rest),
                Referent::Address(_) => key.clone().then(Proj::Deref).extended(rest),
            };
            if !out.contains(&spelled) {
                out.push(spelled);
            }
        }
        if !out.contains(&canonical) {
            out.push(canonical);
        }
        out
    }

    /// Every known place holding the same value as `p`, `p` first.
    pub fn names(&self, p: &Place) -> Vec<Place> {
        self.spellings(p, self.canonical(p))
    }

    /// Every known spelling of the storage `p` names, `p` first.
    pub fn locations(&self, p: &Place) -> Vec<Place> {
        let canonical = self.storage(p);
        let mut out = self.spellings(p, canonical.clone());
        // A plain copy of the value is a different location.
        out.retain(|q| *q == *p || self.storage(q) == canonical);
        out
    }

    /// Records `dst = src`, after invalidating what it overwrites.
    pub fn assign(&mut self, dst: &Place, src: &Expr) {
        let referent = match strip_casts(src) {
            Expr::Addr { e } => Place::of(e).map(|p| Referent::Address(self.storage(&p))),
            e => Place::of(e).map(|p| Referent::Value(self.canonical(&p))),
        };
        self.kill(dst);
        if let Some(r) = referent {
            if dst.is_precise() && r.place().is_precise() && !r.place().is_within(dst) {
                self.0.set(dst.clone(), r);
            }
        }
    }

    /// Forgets everything that depended on the storage `dst`: call this for
    /// writes other than [`assign`](Self::assign), such as call results.
    pub fn kill(&mut self, dst: &Place) {
        for loc in self.locations(dst) {
            self.kill_one(&loc);
        }
    }

    /// Forgets what a call may have changed: the [`clobber`] list, and globals
    /// if `through_pointers` (the callee is project code).
    pub fn call(&mut self, call: &Stmt, through_pointers: bool) {
        for p in clobber(call, through_pointers) {
            self.kill(&p);
        }
        if through_pointers {
            self.forget_all(Place::is_global);
        }
    }

    /// Forgets every fact that involves such a place.
    pub fn forget_all(&mut self, such: impl Fn(&Place) -> bool) {
        self.0.retain(|key, r| !such(key) && !such(r.place()));
    }

    fn kill_one(&mut self, dst: &Place) {
        self.0.kill(dst);
        // Places that held a copy of `dst` still equal each other.
        let mut heir: Option<Place> = None;
        self.0.retain(|key, r| {
            if !r.place().is_within(dst) {
                return true;
            }
            match r {
                Referent::Value(p) if p == dst => match &heir {
                    Some(h) => {
                        *r = Referent::Value(h.clone());
                        true
                    }
                    None => {
                        heir = Some(key.clone());
                        false
                    }
                },
                // Overwriting a variable does not move it.
                Referent::Address(p) => p == dst || !p.is_indirect(),
                _ => false,
            }
        });
    }

    /// Keeps only the equalities both sides agree on.
    pub fn join(&mut self, other: &Self) -> bool {
        self.0
            .join_with(&other.0, |a, b| (a == b).then(|| a.cloned()).flatten())
    }
}

/// Storage a call may overwrite through its arguments, seen from the caller.
/// Kill each returned prefix in a [`PlaceMap`] ([`Aliases::call`] does it for
/// aliases). Project functions may also write globals: drop the places where
/// [`Place::is_global`] holds.
///
/// Families choose when to apply it. Library functions rarely change pointers
/// held in the caller's structures, so only `&x` arguments are worth killing
/// for them (`through_pointers = false`).
pub fn clobber(call: &Stmt, through_pointers: bool) -> Vec<Place> {
    let StmtKind::Call { args, .. } = &call.kind else {
        return vec![];
    };
    args.iter()
        .filter_map(|a| match strip_casts(a) {
            Expr::Addr { e } => Place::of(e),
            e if through_pointers => Some(Place::of(e)?.then(Proj::Deref)),
            _ => None,
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testkit::*;

    fn place(e: Expr) -> Place {
        Place::of(&e).unwrap()
    }

    #[test]
    fn normalises_and_prints() {
        assert_eq!(place(deref(addr(local("x")))), place(local("x")));
        assert_eq!(Place::of(&bin("+", local("p"), int(1))), None);
        let p = place(index(arrow(local("p"), "s", "f"), int(2)));
        assert_eq!(p.to_string(), "p->f[2]");
        assert_eq!(p.field(), Some(("s", "f")));
        assert!(p.is_within(&place(local("p"))));
        assert!(p.is_within(&place(index(arrow(local("p"), "s", "f"), local("i")))));
    }

    #[test]
    fn kill_removes_everything_inside() {
        let mut m = PlaceMap::default();
        for e in [
            local("p"),
            arrow(local("p"), "s", "f"),
            arrow(local("p"), "s", "g"),
            local("p2"),
            index(local("a"), int(1)),
            index(local("a"), int(2)),
        ] {
            m.set(place(e), ());
        }
        m.kill(&place(arrow(local("p"), "s", "f")));
        assert_eq!(m.iter().count(), 5);
        m.kill(&place(local("p")));
        assert_eq!(m.iter().count(), 3);
        m.kill(&place(index(local("a"), int(1))));
        assert_eq!(m.iter().count(), 2);
        m.kill(&place(index(local("a"), local("i"))));
        assert_eq!(m.iter().count(), 1);
    }

    #[test]
    fn copies_share_names_but_not_storage() {
        let mut a = Aliases::default();
        let (p, q) = (place(local("p")), place(local("q")));
        a.assign(&p, &local("q"));
        assert!(a.names(&q).contains(&p) && a.names(&p).contains(&q));
        assert!(!a.locations(&p).contains(&q));
        let (pf, qf) = (
            place(arrow(local("p"), "s", "f")),
            place(arrow(local("q"), "s", "f")),
        );
        assert!(a.locations(&pf).contains(&qf) && a.locations(&qf).contains(&pf));
    }

    #[test]
    fn copies_survive_the_original_changing() {
        let mut a = Aliases::default();
        a.assign(&place(local("p")), &local("q"));
        a.assign(&place(local("r")), &local("q"));
        a.assign(&place(local("q")), &int(0));
        assert!(!a.names(&place(local("p"))).contains(&place(local("q"))));
        assert!(a.names(&place(local("p"))).contains(&place(local("r"))));
        // p = p->next must not claim p == p->next.
        a.assign(&place(local("p")), &arrow(local("p"), "s", "next"));
        assert_eq!(a.names(&place(local("p"))).len(), 1);
    }

    #[test]
    fn address_of_a_local() {
        let mut a = Aliases::default();
        a.assign(&place(local("p")), &addr(local("s")));
        assert_eq!(
            a.storage(&place(arrow(local("p"), "s", "f"))),
            place(field(local("s"), "s", "f"))
        );
        a.assign(&place(local("s")), &local("t"));
        assert_eq!(a.storage(&place(deref(local("p")))), place(local("s")));
    }
}
