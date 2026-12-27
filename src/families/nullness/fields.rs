//! A pointer in an object that starts as NULL, used by a function that does
//! not look.
//!
//! * Guarantee: a function that makes such an object can hand it out with the
//!   field still NULL ([`Effects`](crate::program::effects::Effects)).
//! * Assumption: a function that uses what the field points to, without a test
//!   of it anywhere, takes for granted that somebody has set it since.
//! * Mismatch, if other functions do test it first. They show that NULL is
//!   expected in an object in use, not only in one half made.
//!
//! Which functions test and which do not is all there is to go by: the way an
//! object takes from its maker to its user is not followed.

use super::analysis::{Nulls, Src, State, Use};
use super::known;
use crate::contract::*;
use crate::families::{one_cause, Store};
use crate::ir::*;
use crate::program::effects::{self, look, Tracker};
use crate::program::expr::{short, show, strip_casts};
use crate::program::*;
use std::collections::{BTreeMap, BTreeSet};

/// Record and name.
type Field = (Name, Name);

/// A use without a test.
struct Bare {
    at: Point,
    /// The pointer, as the function names it.
    place: Place,
    shown: String,
    /// The function it is given to, if it is not used on the spot.
    to: Option<String>,
    /// Something else about the object was tested before.
    informed: bool,
    /// Of the call that needs it, if it goes through a pointer.
    certainty: f64,
}

/// What the functions do with each field.
#[derive(Default)]
pub struct Fields {
    /// Functions that use it, after a test and without.
    careful: BTreeMap<Field, BTreeMap<FnIdx, Point>>,
    bare: BTreeMap<(Field, FnIdx), Bare>,
    tested: BTreeSet<(FnIdx, Field)>,
    /// Functions that set it to anything.
    written: BTreeSet<(FnIdx, Field)>,
}

fn field_of(p: &Place) -> Option<Field> {
    match p.path.last() {
        Some(Proj::Field { record, name }) => Some((*record, *name)),
        _ => None,
    }
}

/// For each use: of the calls of its function, how many come after a test of
/// the same pointer, and how many there are.
fn asked_by_callers(nulls: &Nulls, uses: &[(FnIdx, &Bare)]) -> Vec<(u32, u32)> {
    let program = nulls.program;
    let calls = |f| program.calls().callers(&FnRef::Def(f));
    // Many uses share callers, and following one takes long.
    let mut by_caller: BTreeMap<FnIdx, Vec<usize>> = BTreeMap::new();
    for (i, (f, _)) in uses.iter().enumerate() {
        let callers: BTreeSet<FnIdx> = calls(*f).iter().map(|c| c.func).collect();
        for c in callers.into_iter().take(20) {
            by_caller.entry(c).or_default().push(i);
        }
    }
    let mut out = vec![(0, 0); uses.len()];
    for (c, of) in by_caller {
        let flow = Flow::run(program, c, nulls);
        flow.replay(program, c, nulls, |at, _, st| {
            for i in &of {
                let (f, b) = uses[*i];
                if !calls(f).contains(&at) {
                    continue;
                }
                let call = program.call(at).expect("a call");
                let theirs = Tracker::translate(program, f, &call, &st.aliases, &b.place);
                let known = theirs.is_some_and(|p| {
                    let names = st.aliases.names(&p);
                    names
                        .iter()
                        .any(|n| st.vals.get(n).is_some_and(|v| v[..] == [Src::NonNull]))
                });
                let (good, total) = &mut out[*i];
                *good += u32::from(known);
                *total += 1;
            }
        });
    }
    out
}

impl Fields {
    pub(super) fn visit(&mut self, nulls: &Nulls, at: Point, step: Step, st: &State, uses: &[Use]) {
        let program = nulls.program;
        for u in uses {
            let Some(p) = Place::of(strip_casts(u.ptr)) else {
                continue;
            };
            let p = st.aliases.canonical(&p);
            let Some(field) = field_of(&p).filter(|_| p.is_precise()) else {
                continue;
            };
            match nulls.eval(at.func, u.ptr, st)[..] {
                [Src::NonNull] => {
                    let all = self.careful.entry(field).or_default();
                    all.entry(at.func).or_insert(at);
                }
                [Src::Unknown] => {
                    let ty = program.type_of(at.func, u.ptr);
                    if !ty.is_some_and(|t| t.kind == TyKind::Ptr) {
                        continue;
                    }
                    let func = program.func(at.func);
                    let mut object = p.clone();
                    while matches!(object.path.last(), Some(Proj::Field { .. })) {
                        object.path.pop();
                    }
                    if object.path.last() == Some(&Proj::Deref) {
                        object.path.pop();
                    }
                    let mut names = st.aliases.names(&object);
                    names.push(object);
                    let tested = |o: &Place| known::content_of_was_tested(func, o, at.block);
                    let new = Bare {
                        at,
                        shown: show(u.ptr),
                        to: u.callee.map(|(t, _)| program.name(&t.func).to_string()),
                        informed: names.iter().any(tested),
                        certainty: u.callee.map_or(1.0, |(t, _)| t.confidence),
                        place: p,
                    };
                    let better = |old: &Bare| {
                        (!new.informed, new.certainty) > (!old.informed, old.certainty)
                    };
                    let key = (field, at.func);
                    if self.bare.get(&key).is_none_or(better) {
                        self.bare.insert(key, new);
                    }
                }
                _ => {}
            }
        }
        match step {
            Step::Term(_) => {
                for edge in flow::edges(program, at.func, at.block) {
                    let Some((e, set)) = edge.values() else {
                        continue;
                    };
                    let place = Place::of(strip_casts(e)).map(|p| st.aliases.canonical(&p));
                    if set == Ranges::single(0) {
                        let field = place.as_ref().and_then(field_of);
                        self.tested.extend(field.map(|f| (at.func, f)));
                    }
                }
            }
            Step::Stmt(s) => {
                if let StmtKind::Assign { dst, .. } | StmtKind::Call { dst: Some(dst), .. } =
                    &s.kind
                {
                    let field = Place::of(dst).as_ref().and_then(field_of);
                    self.written.extend(field.map(|f| (at.func, f)));
                }
            }
        }
    }

    pub(super) fn report(mut self, nulls: &Nulls, store: &mut Store) {
        let (tested, written) = (&self.tested, &self.written);
        self.careful.retain(|field, all| {
            all.retain(|f, _| tested.contains(&(*f, *field)));
            !all.is_empty()
        });
        let careful = &self.careful;
        // One that tests it elsewhere, or sets it, knows more than we do.
        self.bare.retain(|(field, f), _| {
            let own = (*f, *field);
            careful.contains_key(field) && !tested.contains(&own) && !written.contains(&own)
        });
        if self.bare.is_empty() {
            return;
        }
        let makers = self.makers(nulls.program);
        let mut by_field: BTreeMap<&Field, Vec<(FnIdx, &Bare)>> = BTreeMap::new();
        for ((field, f), b) in &self.bare {
            by_field.entry(field).or_default().push((*f, b));
        }
        by_field.retain(|field, _| makers.contains_key(field));
        let all: Vec<(FnIdx, &Bare)> = by_field.values().flatten().copied().collect();
        let mut asked = asked_by_callers(nulls, &all).into_iter();
        for (field, bare) in &by_field {
            for (f, b) in bare {
                let asked = asked.next().expect("one for each");
                let (holders, makers) = (bare.len(), &makers[field]);
                self.judge(nulls, field, (*f, b, asked), holders, makers, store);
            }
        }
    }

    /// Functions that hand out a new object with one of the fields still NULL.
    fn makers(&self, program: &Program) -> BTreeMap<Field, Vec<(FnIdx, Point)>> {
        let mut out: BTreeMap<Field, Vec<(FnIdx, Point)>> = BTreeMap::new();
        let wanted: BTreeSet<&Field> = self.bare.keys().map(|(f, _)| f).collect();
        let effects = program.effects();
        for (f, func) in program.functions() {
            let callers = program.calls().callers(&FnRef::Def(f));
            for o in &effects.get(f).outs {
                let mut objects = vec![];
                if let Some(e) = func.ret.elem.as_deref() {
                    objects.push((effects::result(), e));
                }
                for p in &func.params {
                    let e = p.ty.elem.as_deref();
                    if let Some(e) = e.and_then(|t| t.elem.as_deref()) {
                        let to = Place::var(Root::Param(p.name));
                        objects.push((to.then(Proj::Deref).then(Proj::Deref), e));
                    }
                }
                for (object, ty) in objects {
                    let mut parts = vec![(object, ty)];
                    let mut depth = 0;
                    while let Some((place, ty)) = parts.pop() {
                        depth += 1;
                        let record = ty.record.as_deref().filter(|_| ty.kind == TyKind::Record);
                        let Some(r) = record.and_then(|r| program.record(r)) else {
                            continue;
                        };
                        for x in &r.fields {
                            let q = place.clone().then(Proj::Field {
                                record: r.name.as_str().into(),
                                name: x.name.as_str().into(),
                            });
                            if x.ty.kind == TyKind::Record && depth < 8 {
                                parts.push((q, &x.ty));
                                continue;
                            }
                            let field = (Name::from(&*r.name), x.name);
                            if !wanted.contains(&field) || x.ty.kind != TyKind::Ptr {
                                continue;
                            }
                            // Whoever calls it sets the field next.
                            let set = |c: &Point| self.written.contains(&(c.func, field));
                            let finished = callers.is_empty() || !callers.iter().all(set);
                            if finished && look(&o.left, &q).ints().any(|v| v == 0) {
                                let all = out.entry(field).or_default();
                                if !all.iter().any(|(g, _)| *g == f) {
                                    all.push((f, o.at));
                                }
                            }
                        }
                    }
                }
            }
        }
        out
    }

    /// Whether the function can be called through a pointer.
    fn is_stored(&self, program: &Program, f: FnIdx) -> bool {
        let by_name = |i: &InitFunc| program.find(&i.func) == Some(f);
        !program.calls().mentions(&FnRef::Def(f)).is_empty()
            || program.globals().flat_map(|g| &g.init_funcs).any(by_name)
    }

    fn judge(
        &self,
        nulls: &Nulls,
        field: &Field,
        (f, b, (known, calls)): (FnIdx, &Bare, (u32, u32)),
        holders: usize,
        makers: &[(FnIdx, Point)],
        store: &mut Store,
    ) {
        let program = nulls.program;
        let name = match field.0.starts_with("anon@") {
            true => format!("(unnamed).{}", field.1),
            false => format!("{}.{}", field.0, field.1),
        };
        let holder = program.func(f).id.as_str();
        let caller = short(holder);
        let loc = program.loc(b.at);
        let subject = Subject::Shared { path: name.clone() };
        let mut a = Assumption::new(
            Family::Nullness,
            holder,
            subject.clone(),
            Predicate::NonNull,
            format!("`{caller}` assumes that `{name}` is not NULL"),
            loc,
        );
        let shown = &b.shown;
        let note = match &b.to {
            Some(g) => format!("passes `{shown}` to `{}` without a check", short(g)),
            None => format!("follows `{shown}` without a check"),
        };
        a.evidence.push(Evidence::new(loc, holder, note));
        a.confidence = 0.8;
        let used = a.evidence.clone();
        let assumption = store.assume(a);

        let (maker, made) = makers[0];
        let maker = program.func(maker).id.as_str();
        let mut g = Guarantee::new(
            Family::Nullness,
            maker,
            subject.clone(),
            Predicate::MayBeNull,
            format!("`{}` can leave `{name}` NULL in a new object", short(maker)),
        );
        let note = format!("hands out a new object in which `{name}` can be NULL");
        g.evidence
            .push(Evidence::new(program.loc(made), maker, note));
        let mut path = g.evidence.clone();
        let from_maker = store.guarantee(g);

        let careful = &self.careful[field];
        let good = careful.len() as u32;
        let total = good + holders as u32;
        if calls > 0 && known == calls {
            return store.settle(&assumption, &[from_maker], Status::Satisfied);
        }
        let (other, tests) = careful.iter().next().expect("not empty");
        let other = program.func(*other).id.as_str();
        let mut g = Guarantee::new(
            Family::Nullness,
            other,
            subject,
            Predicate::Usual {
                what: "tested before use".into(),
                established: good,
                total,
            },
            format!("{good} of {total} functions test `{name}` before they use it"),
        );
        let note = format!("uses `{name}` only after a test");
        g.evidence
            .push(Evidence::new(program.loc(*tests), other, note));
        path.extend(g.evidence.clone());
        let usual = store.guarantee(g);
        path.extend(used);

        let mut finding = Finding::new(
            Family::Nullness,
            &assumption,
            vec![from_maker, usual],
            holder,
            format!("`{caller}` uses `{name}`, which is NULL in a new object, without a check"),
            format!(
                "`{}` can hand out an object in which `{name}` is NULL. {} before use. \
                 `{caller}` does not.",
                short(maker),
                match good {
                    1 => "1 function tests it".into(),
                    _ => format!("{good} functions test it"),
                }
            ),
        );
        finding.cwe = Some(476);
        finding.path = path;
        finding.factor("NULL in a new object", 0.9);
        let share = f64::from(good) / f64::from(total);
        let value = match good {
            1 => 0.5,
            2 => 0.75,
            _ => f64::min(1.0, 0.5 + 0.7 * share),
        };
        finding.factor(
            format!("{good} of {total} functions test it before use"),
            value,
        );
        // An object given to a library from outside can be in any state.
        let given = matches!(b.place.root, Root::Param(_));
        if !given || calls > 0 || program.func(f).internal || self.is_stored(program, f) {
            finding.factor("those who hand it the object may know that it is set", 0.65);
        }
        if b.informed {
            finding.factor("something else about the object was tested before", 0.6);
        }
        if known > 0 {
            finding.factor(format!("{known} of {calls} calls come after a test"), 0.7);
        }
        if b.certainty < 1.0 {
            finding.factor("certainty of the call targets", b.certainty);
        }
        if let Some((name, value)) = one_cause(holders, good, total) {
            finding.factor(name, value);
        }
        // Most objects are only used once they are complete, so the rest is
        // nearly all noise.
        match finding.confidence < 0.3 {
            true => store.settle(&assumption, &finding.guarantees, Status::Unknown),
            false => drop(store.report(finding)),
        }
    }
}
