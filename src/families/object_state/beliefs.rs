//! Rules read off the majority: what most code establishes about an object
//! before it calls a function with it or uses one of its fields.

use super::facts::*;
use crate::ir::*;
use crate::program::*;
use std::cell::{OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

/// Functions that must follow a rule before it is one, and their share.
const MIN_SUPPORT: usize = 4;
const MIN_SHARE: f64 = 0.75;
/// The same where the connection is weaker: reading a plain field, or two
/// functions of which nothing is known.
const MIN_SUPPORT_WEAK: usize = 6;
const MIN_SHARE_WEAK: f64 = 0.85;
/// How far up callers are asked, and how many ranges are compared.
const MAX_DEPTH: u32 = 4;
const MAX_RANGES: usize = 8;

/// What should have been established.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Want {
    Is(Topic, Ranges),
    Called(FnId, u32),
    /// The field was tested in any way.
    Looked(FieldId),
}

/// A use of an object, by what it does and where.
#[derive(Clone, Copy)]
pub struct Use<'a> {
    pub at: Point,
    pub base: Option<&'a Place>,
    /// For arguments: the value passed.
    pub value: Option<&'a Place>,
    pub known: &'a [(u32, bool)],
    /// The function whose callers are asked: an earlier round of the loop
    /// that calls it proves nothing.
    pub within: Option<FnId>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Local {
    Yes,
    No,
    /// Something was done that may amount to it.
    Unclear,
    /// The state was looked at, but only to refuse one that is entered from
    /// anywhere.
    Passed,
}

/// Who established something at a use, and who did not.
#[derive(Debug, Default, Clone)]
pub struct Answer {
    /// The functions that did, and where the use or the call to it is.
    pub yes: BTreeMap<FnIdx, Point>,
    /// Calls that lead to the use without it, outermost first; empty for the
    /// function with the use.
    pub no: Vec<(Vec<Point>, f64)>,
}

/// Fields that work as state machines, with the states that are entered from
/// anywhere, such as an error.
pub type States = BTreeMap<FieldId, BTreeSet<i64>>;

type Asked = (Place, FnIdx, Want);

/// Decides whether something was established before a use.
pub struct Judge<'a> {
    pub program: &'a Program,
    pub names: &'a Names,
    pub summaries: &'a Summaries<Rc<Summary>>,
    pub facts: &'a [Facts],
    /// Calls by target: (caller, number of the call, certainty).
    callers: HashMap<FnIdx, Vec<(FnIdx, usize, f64)>>,
    answers: RefCell<HashMap<Asked, Option<Rc<Answer>>>>,
    /// Known once somebody has looked for them.
    pub states: OnceCell<States>,
}

impl<'a> Judge<'a> {
    pub fn new(
        program: &'a Program,
        names: &'a Names,
        summaries: &'a Summaries<Rc<Summary>>,
        facts: &'a [Facts],
    ) -> Judge<'a> {
        let mut callers: HashMap<FnIdx, Vec<_>> = HashMap::new();
        for (f, _) in program.functions() {
            for (i, c) in facts[f.0 as usize].calls.iter().enumerate() {
                let site = program.calls().site(c.at);
                for t in site.into_iter().flat_map(|s| s.callees()) {
                    if let (Some(g), true) = (t.func.def(), t.via != Via::Signature) {
                        callers.entry(g).or_default().push((f, i, t.confidence));
                    }
                }
            }
        }
        Judge {
            program,
            names,
            summaries,
            facts,
            callers,
            answers: RefCell::default(),
            states: OnceCell::new(),
        }
    }

    pub fn facts(&self, f: FnIdx) -> &'a Facts {
        &self.facts[f.0 as usize]
    }

    /// What a function does with its `i`-th argument, if it is defined here.
    pub fn traits(&self, f: FnId, i: u32) -> Option<&'a Traits> {
        let f = self.names.func_ref(f).def()?;
        self.summaries.get(f).params.get(i as usize)
    }

    /// What `f` itself did before the use.
    fn local(&self, f: FnIdx, u: &Use, want: &Want) -> Local {
        let facts = &self.facts(f).facts;
        let mut now = Ranges::all();
        let (mut near, mut passed) = (false, false);
        // A value from a field is tested as that field.
        let whose = u.value.and_then(|v| self.names.split(v));
        for &(i, must) in u.known {
            let Fact { base, what } = &facts[i as usize];
            let by = match what {
                Known::Called(g, _) | Known::Is(Topic::Result(g, _), _) => Some(*g),
                _ => None,
            };
            if by.is_some() && by == u.within {
                continue;
            }
            let about = u.base.is_some_and(|b| b == base || contains(base, b));
            let of_value = u.value == Some(base);
            // Facts about the other arguments of a call are listed as well.
            if !about && !of_value && !u.base.is_some_and(|b| base.is_within(b)) {
                let from = whose.as_ref().is_some_and(|(b, _)| b == base);
                if !from {
                    continue;
                }
            }
            match (want, what) {
                (Want::Is(Topic::Value, _), Known::Is(topic, r)) => {
                    let same = match topic {
                        Topic::Value => of_value,
                        Topic::Field(x, None) => {
                            whose.as_ref().is_some_and(|(b, y)| b == base && x == y)
                        }
                        _ => false,
                    };
                    if same {
                        near = true;
                        if must {
                            now = now.intersect(r);
                        }
                    }
                }
                (Want::Is(Topic::Value, _), Known::Looked(topic)) => {
                    near |= match topic {
                        Topic::Value => of_value,
                        // Passing the value on is not judging it.
                        _ => false,
                    };
                }
                (Want::Is(Topic::Value, _), Known::Called(g, i)) => {
                    let tested = self.traits(*g, *i).is_none_or(|t| t.tested);
                    near |= of_value && tested;
                }
                (Want::Is(Topic::Value, _), Known::Set(x)) => {
                    near |= whose.as_ref().is_some_and(|(b, y)| b == base && x == y);
                }
                (Want::Is(topic, _), Known::Is(t, r)) if t == topic && about => {
                    near = true;
                    if must {
                        now = now.intersect(r);
                    }
                }
                (Want::Called(h, i), Known::Called(g, j)) if (h, i) == (g, j) && must && about => {
                    return Local::Yes;
                }
                (Want::Looked(x), Known::Is(Topic::Field(y, m), r)) if x == y => {
                    let required = must && single(r).is_some();
                    if m.is_some() || required || !self.only_excludes_exits(*x, r) {
                        return Local::Yes;
                    }
                    passed = true;
                }
                // Asked through a function, and the answer was heeded.
                (Want::Looked(x), Known::Is(Topic::Result(g, i), _))
                    if self.traits(*g, *i).is_some_and(|t| has(&t.tests, *x)) =>
                {
                    return Local::Yes;
                }
                // Another state of the same object may imply this one.
                (Want::Looked(_), Known::Is(Topic::Field(y, None), _))
                    if must && about && self.states.get().is_some_and(|s| s.contains_key(y)) =>
                {
                    near = true;
                }
                (Want::Looked(x), Known::Looked(Topic::Field(y, _))) if x == y => {
                    return Local::Yes;
                }
                _ => near |= self.resembles(want, what),
            }
        }
        match want {
            Want::Is(_, r) if !now.is_all() && now.is_subset(r) => Local::Yes,
            _ if passed => Local::Passed,
            _ if near => Local::Unclear,
            _ => Local::No,
        }
    }

    /// Whether a test only tells a state that is entered from anywhere from
    /// all others. "No error so far" does not say which step comes next.
    fn only_excludes_exits(&self, x: FieldId, r: &Ranges) -> bool {
        let exits = self.states.get().and_then(|s| s.get(&x));
        let one = single(r).or_else(|| single(&r.complement()));
        one.is_some_and(|v| exits.is_some_and(|e| e.contains(&v)))
    }

    /// Whether something done to the object, on any path, may amount to what
    /// is wanted.
    fn resembles(&self, want: &Want, what: &Known) -> bool {
        // Fields that settle the question if somebody touched them.
        let telling = |x: FieldId| match want {
            Want::Is(Topic::Field(y, _), _) | Want::Looked(y) => x == *y,
            Want::Is(Topic::Result(h, i), _) => {
                self.traits(*h, *i).is_some_and(|t| has(&t.tests, x))
            }
            Want::Called(h, i) => self.traits(*h, *i).is_some_and(|t| has(&t.writes, x)),
            Want::Is(Topic::Value, _) => false,
        };
        let same_bits = |m: Option<i64>| match (want, m) {
            (Want::Is(Topic::Field(_, Some(a)), _), Some(b)) => a & b != 0,
            _ => true,
        };
        match what {
            Known::Is(Topic::Field(x, m), _) | Known::Looked(Topic::Field(x, m)) => {
                telling(*x) && same_bits(*m)
            }
            Known::Set(x) => telling(*x),
            Known::Reset => true,
            Known::Is(Topic::Result(g, i), _) | Known::Called(g, i) => {
                let Some(t) = self.traits(*g, *i) else {
                    return matches!(want, Want::Is(Topic::Result(h, _), _) | Want::Called(h, _) if h == g);
                };
                let touched = match want {
                    Want::Is(Topic::Field(y, _), _) | Want::Looked(y) => {
                        has(&t.tests, *y) || has(&t.writes, *y)
                    }
                    _ => t.tests.iter().chain(&t.writes).any(|x| telling(*x)),
                };
                touched
                    || match want {
                        Want::Is(Topic::Result(h, _), _) | Want::Called(h, _) => {
                            h == g || has(&t.calls, *h)
                        }
                        _ => false,
                    }
            }
            _ => false,
        }
    }

    /// Whether `f` knows the object better than others do.
    fn private(&self, f: FnIdx, p: &Place) -> bool {
        let facts = self.facts(f);
        let own = matches!(p.root, Root::Local(_)) && !p.path.is_empty() && !p.is_indirect();
        own || facts.fresh.iter().any(|x| p.is_within(x))
            || facts.freed.iter().any(|x| p.is_within(x) || contains(p, x))
    }

    /// Whether the object comes from outside of the program: `f` is not
    /// called here, and hands on what it was given.
    fn given(&self, f: FnIdx, u: &Use, chain: &[Point]) -> bool {
        let own = |p: &Place| matches!(p.root, Root::Param(_));
        let from_caller = match chain.first() {
            None => u.base.or(u.value).is_some_and(own),
            Some(at) => {
                let call = self.facts(f).calls.iter().find(|c| c.at == *at);
                call.is_some_and(|c| c.args.iter().any(|a| a.object.as_ref().is_some_and(own)))
            }
        };
        from_caller && !self.program.func(f).internal && !self.callers.contains_key(&f)
    }

    /// Who did what is wanted before this use: the function itself, or those
    /// that call it. `None` if nothing can be said.
    pub fn ask(&self, u: &Use, want: &Want) -> Option<Rc<Answer>> {
        self.ask_at(u, want, 0)
    }

    fn ask_at(&self, u: &Use, want: &Want, depth: u32) -> Option<Rc<Answer>> {
        let f = u.at.func;
        match self.local(f, u, want) {
            Local::Yes => {
                return Some(Rc::new(Answer {
                    yes: BTreeMap::from([(f, u.at)]),
                    no: vec![],
                }))
            }
            Local::Unclear => return None,
            // Whoever passes the object on in all other states leaves it to
            // the code behind to know the right one.
            Local::Passed => {
                return Some(Rc::new(Answer {
                    yes: BTreeMap::new(),
                    no: vec![(vec![], 1.0)],
                }))
            }
            Local::No => {}
        }
        let subject = match want {
            Want::Is(Topic::Value, _) => u.value?,
            _ => u.base?,
        };
        // Whatever runs earlier may have prepared what outlives the call:
        // a global, or an object that another one keeps.
        let by_code = matches!(
            want,
            Want::Called(..) | Want::Is(Topic::Value | Topic::Result(..), _)
        );
        // Whether a call here can fail with this value is for the family that
        // looks at results.
        let sentinel = |r: &Ranges| single(&r.complement()).is_some();
        let made_here = matches!(subject.root, Root::Local(_) | Root::Temp(_));
        if made_here
            && subject.path.is_empty()
            && matches!(want, Want::Is(Topic::Value, r) if sentinel(r))
        {
            return None;
        }
        if by_code && subject.is_global() || matches!(want, Want::Called(..)) && is_kept(subject) {
            return None;
        }
        if self.private(f, subject) {
            return None;
        }
        self.callers_say(f, subject, want, depth)
    }

    fn callers_say(
        &self,
        f: FnIdx,
        subject: &Place,
        want: &Want,
        depth: u32,
    ) -> Option<Rc<Answer>> {
        let alone = || {
            Some(Rc::new(Answer {
                yes: BTreeMap::new(),
                no: vec![(vec![], 1.0)],
            }))
        };
        let Root::Param(name) = &subject.root else {
            return alone();
        };
        let i = self.program.param_index(f, name)? as usize;
        let callers = self.callers.get(&f).map_or(&[][..], |c| c);
        if callers.is_empty() {
            return alone();
        }
        if depth >= MAX_DEPTH {
            return None;
        }
        let key = (subject.clone(), f, want.clone());
        if let Some(known) = self.answers.borrow().get(&key) {
            return known.clone();
        }
        // Recursion adds nothing.
        self.answers.borrow_mut().insert(key.clone(), None);
        let mut out = Answer::default();
        let mut unclear = false;
        for &(g, c, certainty) in callers.iter().filter(|c| c.0 != f) {
            let call = &self.facts(g).calls[c];
            let arg = call.args.get(i).cloned().unwrap_or_default();
            let from = |p: Option<&Place>, rest: &[Proj]| {
                let mut p = p?.clone();
                p.path.extend_from_slice(rest);
                Some(p)
            };
            let there = match subject.path.split_first() {
                None => arg.value.clone(),
                Some((Proj::Deref, rest)) => from(arg.object.as_ref(), rest),
                Some(_) => from(arg.value.as_ref(), &subject.path),
            };
            let Some(there) = there else {
                unclear = true;
                continue;
            };
            let by_value = matches!(want, Want::Is(Topic::Value, _));
            let u = Use {
                at: call.at,
                base: (!by_value).then_some(&there),
                value: by_value.then_some(&there),
                known: &call.known,
                within: Some(self.names.func(&FnRef::Def(f))),
            };
            match self.ask_at(&u, want, depth + 1) {
                None => unclear = true,
                Some(a) => {
                    for f in a.yes.keys() {
                        out.yes.entry(*f).or_insert(a.yes[f]);
                    }
                    for (chain, p) in &a.no {
                        let mut chain = chain.clone();
                        chain.push(call.at);
                        out.no.push((chain, p * certainty));
                    }
                }
            }
        }
        let out = if !out.yes.is_empty() {
            Some(Rc::new(out))
        } else if out.no.is_empty() || unclear {
            None
        } else {
            // Nobody does: the code itself is where it is missing.
            alone()
        };
        self.answers.borrow_mut().insert(key, out.clone());
        out
    }
}

/// Whether an object is reached through a pointer in another one.
fn is_kept(p: &Place) -> bool {
    let field = p.path.iter().position(|x| matches!(x, Proj::Field { .. }));
    field.is_some_and(|n| p.path[n..].contains(&Proj::Deref))
}

/// A use without what the others establish.
pub struct Miss {
    pub at: Point,
    /// Calls from the function to blame to the use, outermost first.
    pub chain: Vec<Point>,
    pub certainty: f64,
    /// Nothing here calls the function, and it was given the object: its
    /// callers are elsewhere, and may have done it.
    pub open: bool,
}

impl Miss {
    pub fn blamed(&self) -> FnIdx {
        self.chain.first().map_or(self.at.func, |c| c.func)
    }

    /// The function with the use, if one that calls it is blamed.
    pub fn helper(&self) -> Option<FnIdx> {
        (!self.chain.is_empty()).then_some(self.at.func)
    }
}

pub struct Rule {
    pub key: Key,
    pub want: Want,
    /// Functions that follow it, with an example each.
    pub held: BTreeMap<FnIdx, Point>,
    /// One for each function that does not.
    pub misses: BTreeMap<FnIdx, Miss>,
    /// How closely the two are connected.
    pub relevance: (&'static str, f64),
}

impl Rule {
    pub fn total(&self) -> usize {
        self.held.len() + self.misses.len()
    }
}

/// Puts one rule to every use.
pub fn poll<'u>(
    judge: &Judge,
    key: Key,
    uses: impl Iterator<Item = &'u Use<'u>>,
    want: &Want,
) -> (BTreeMap<FnIdx, Point>, BTreeMap<FnIdx, Miss>) {
    let mut held = BTreeMap::new();
    let mut misses: BTreeMap<FnIdx, Miss> = BTreeMap::new();
    for u in uses {
        // Whether a pointer can be NULL is the nullness family's question,
        // unless it was kept in a field: then only habits can tell.
        let by_value = matches!(want, Want::Is(Topic::Value, _));
        // Code that computes with a length, say, takes it into account.
        if let (Key::Follow(x), Want::Is(Topic::Field(y, _), _)) = (key, want) {
            let events = &judge.facts(u.at.func).events;
            if x != *y && events.iter().any(|e| e.key == Key::Read(*y)) {
                continue;
            }
        }
        if by_value && u.base.is_some() && !u.value.is_some_and(|v| judge.names.split(v).is_some())
        {
            continue;
        }
        let Some(a) = judge.ask(u, want) else {
            continue;
        };
        for (f, at) in &a.yes {
            held.entry(*f).or_insert(*at);
        }
        for (chain, certainty) in &a.no {
            let m = Miss {
                at: u.at,
                chain: chain.clone(),
                certainty: *certainty,
                open: judge.given(chain.first().map_or(u.at.func, |c| c.func), u, chain),
            };
            let slot = misses.entry(m.blamed());
            slot.or_insert(m);
        }
        // No rule will come of this.
        if misses.len() > 10 && misses.len() > held.len() {
            break;
        }
    }
    // Done once, forgotten once: count the function as one that forgot.
    held.retain(|f, _| !misses.contains_key(f));
    (held, misses)
}

/// Every use of every object, by what is done.
pub fn uses<'a>(judge: &Judge<'a>) -> BTreeMap<Key, Vec<Use<'a>>> {
    let mut out: BTreeMap<Key, Vec<Use<'a>>> = BTreeMap::new();
    for (f, _) in judge.program.functions() {
        let facts = judge.facts(f);
        for e in &facts.events {
            out.entry(e.key).or_default().push(Use {
                at: e.at,
                base: Some(&e.base),
                value: None,
                known: &e.known,
                within: None,
            });
        }
        for c in &facts.calls {
            let site = judge.program.calls().site(c.at);
            for t in site.into_iter().flat_map(|s| s.callees()) {
                // What the library needs is in its models.
                if t.via == Via::Signature || judge.program.model(&t.func).is_some() {
                    continue;
                }
                let g = judge.names.func(&t.func);
                for (a, i) in c.args.iter().zip(0..) {
                    if a.value.is_some() || a.object.is_some() {
                        out.entry(Key::Call(g, i)).or_default().push(Use {
                            at: c.at,
                            base: a.object.as_ref(),
                            value: a.value.as_ref(),
                            known: &c.known,
                            within: None,
                        });
                    }
                }
            }
        }
    }
    out
}

/// Functions with one of these uses.
fn functions(uses: &[Use]) -> usize {
    let mut n = 0;
    let mut last = None;
    // Uses come function by function.
    for u in uses {
        if last != Some(u.at.func) {
            last = Some(u.at.func);
            n += 1;
        }
    }
    n
}

/// Every rule most users of an object follow.
pub fn rules(judge: &Judge, all: &BTreeMap<Key, Vec<Use>>) -> Vec<Rule> {
    let mut out = vec![];
    for (key, uses) in all {
        if matches!(key, Key::Write(..)) || functions(uses) < MIN_SUPPORT {
            continue;
        }
        for want in candidates(judge, *key, uses) {
            let Some(relevance) = relevance(judge, *key, &want) else {
                continue;
            };
            let (held, misses) = poll(judge, *key, uses.iter(), &want);
            let rule = Rule {
                key: *key,
                want,
                held,
                misses,
                relevance,
            };
            let weak = matches!(key, Key::Read(_)) || relevance.1 <= 0.75;
            let (support, share) = match weak {
                true => (MIN_SUPPORT_WEAK, MIN_SHARE_WEAK),
                false => (MIN_SUPPORT, MIN_SHARE),
            };
            let held = rule.held.len();
            if held >= support && held as f64 >= share * rule.total() as f64 {
                out.push(rule);
            }
        }
    }
    out
}

/// What enough functions establish themselves before the use.
fn candidates(judge: &Judge, key: Key, uses: &[Use]) -> Vec<Want> {
    let mut called: BTreeMap<(FnId, u32), BTreeSet<FnIdx>> = BTreeMap::new();
    let mut tested: BTreeMap<Topic, BTreeMap<Ranges, BTreeSet<FnIdx>>> = BTreeMap::new();
    for u in uses {
        let f = u.at.func;
        let facts = &judge.facts(f).facts;
        let whose = u.value.and_then(|v| judge.names.split(v));
        for (i, _) in u.known.iter().filter(|k| k.1) {
            let Fact { base, what } = &facts[*i as usize];
            let about = u.base.is_some_and(|b| b == base || contains(base, b));
            let mut test = |t: Topic, r: &Ranges| {
                tested
                    .entry(t)
                    .or_default()
                    .entry(r.clone())
                    .or_default()
                    .insert(f);
            };
            match what {
                Known::Is(Topic::Value, r) if u.value == Some(base) && u.base.is_none() => {
                    test(Topic::Value, r)
                }
                Known::Is(t @ (Topic::Field(..) | Topic::Result(..)), r) => {
                    if about {
                        test(*t, r);
                    }
                    let same =
                        |(b, x): &(Place, FieldId)| b == base && *t == Topic::Field(*x, None);
                    if whose.as_ref().is_some_and(same) {
                        test(Topic::Value, r);
                    }
                }
                Known::Called(g, i) if about => {
                    called.entry((*g, *i)).or_default().insert(f);
                }
                _ => {}
            }
        }
    }
    let mut out = vec![];
    for ((h, i), by) in called {
        if by.len() >= MIN_SUPPORT && key != Key::Call(h, i) {
            out.push(Want::Called(h, i));
        }
    }
    for (topic, ranges) in tested {
        let who: BTreeSet<FnIdx> = ranges.values().flatten().copied().collect();
        if who.len() < MIN_SUPPORT {
            continue;
        }
        let support = |r: &Ranges| {
            let within = ranges.iter().filter(|(x, _)| x.is_subset(r));
            within.flat_map(|(_, f)| f).collect::<BTreeSet<_>>().len()
        };
        let mut common: Vec<(&Ranges, usize)> = ranges.keys().map(|r| (r, support(r))).collect();
        common.sort_by_key(|x| std::cmp::Reverse(x.1));
        common.truncate(MAX_RANGES);
        let most = common[0].1;
        // The narrowest of the equally common.
        let best = common
            .iter()
            .filter(|x| x.1 == most)
            .map(|x| x.0)
            .reduce(|a, b| if b.is_subset(a) { b } else { a });
        if let (Some(r), true) = (best, most >= MIN_SUPPORT) {
            out.push(Want::Is(topic, r.clone()));
        }
    }
    out
}

/// Whether a rule makes sense, and how much what is established has to do
/// with the use. Code that tests something itself does not rely on others.
fn relevance(judge: &Judge, key: Key, want: &Want) -> Option<(&'static str, f64)> {
    let connected = |what| Some((what, 1.0));
    match key {
        Key::Write(..) => None,
        Key::Read(x) => match want {
            // Only a tag, such as the kind of a union, says much about reading
            // something else. Other tests meet by chance.
            Want::Is(Topic::Field(y, _), r) if *y != x => {
                let ty = field_type(judge.program, judge.names, x);
                let plain = ty.is_some_and(|t| matches!(t.kind, TyKind::Int | TyKind::Float));
                (plain && single(r).is_some()).then_some(("only a field is read", 0.75))
            }
            _ => None,
        },
        Key::Follow(x) => match want {
            Want::Is(Topic::Field(y, _), r) if *y == x => {
                (!r.contains(0)).then_some(("the pointer itself is tested", 1.0))
            }
            Want::Is(Topic::Field(..), _) => Some(("another field of the object is tested", 0.9)),
            Want::Is(Topic::Result(h, i), _) => {
                let t = judge.traits(*h, *i)?;
                has(&t.tests, x).then_some(("the function called tests the pointer", 1.0))
            }
            Want::Called(h, i) => {
                let t = judge.traits(*h, *i)?;
                has(&t.writes, x).then_some(("the function called sets the field", 1.0))
            }
            _ => None,
        },
        Key::Call(g, i) => {
            let Some(t) = judge.traits(g, i) else {
                // One of a varying number of arguments, such as a string to
                // print: the function is known, but not what it is for.
                let varying = |f: FnId| judge.names.func_ref(f).def().is_some();
                if varying(g) || matches!(want, Want::Called(h, _) if varying(*h)) {
                    return None;
                }
                // Two functions nobody described: only their order is known.
                return match want {
                    Want::Called(h, j) if judge.traits(*h, *j).is_none() => {
                        let unknown = judge.program.model(&judge.names.func_ref(*h)).is_none();
                        unknown.then_some(("neither function is known", 0.75))
                    }
                    Want::Is(Topic::Result(h, _), _) if *h != g => {
                        Some(("neither function is known", 0.75))
                    }
                    _ => None,
                };
            };
            match want {
                Want::Is(Topic::Value, r) => {
                    // A pointer that is only passed on, to be copied or freed:
                    // whether it may be NULL is not a habit.
                    let pointer = param_kind(judge, g, i) == Some(TyKind::Ptr);
                    let used = !t.reads.is_empty() || !t.writes.is_empty();
                    let null = single(&r.complement()) == Some(0);
                    (!t.tested && !(pointer && null && !used))
                        .then_some(("the argument is tested", 1.0))
                }
                Want::Is(Topic::Field(x, _), _) if has(&t.tests, *x) => None,
                Want::Is(Topic::Field(x, _), _) if has(&t.reads, *x) => {
                    connected("the function called uses the tested field")
                }
                Want::Is(Topic::Field(..), _) => {
                    // Without any effect on the object it hardly matters.
                    (!t.writes.is_empty() || !t.reads.is_empty() || t.frees)
                        .then_some(("the function called does not use the tested field", 0.8))
                }
                Want::Is(Topic::Result(h, j), _) => {
                    if *h == g || has(&t.calls, *h) {
                        return None;
                    }
                    let tests = &judge.traits(*h, *j)?.tests;
                    // Finding something by way of the object says that the
                    // thing exists, not what state the object is in.
                    let looks_up = returns_pointer(judge, *h) && !meet(tests, &t.reads);
                    (!meet(tests, &t.tests) && !tests.is_empty() && !looks_up)
                        .then_some(("the test is made by a function", 0.9))
                }
                Want::Called(h, j) => {
                    if *h == g || has(&t.calls, *h) {
                        return None;
                    }
                    let sets = &judge.traits(*h, *j)?.writes;
                    // A number is always there to be read, so a function that
                    // reads one needs nobody to set it first. A pointer that is
                    // followed must have been set.
                    let untested = |x: &&u32| has(&t.follows, **x) && !has(&t.tests, **x);
                    sets.iter().find(untested)?;
                    // A test of a length may well cover the pointer.
                    Some(match meet(sets, &t.tests) {
                        false => ("one function sets what the other follows", 1.0),
                        true => ("the function called tests other things that are set", 0.8),
                    })
                }
                Want::Looked(_) => None,
            }
        }
    }
}

fn param_kind(judge: &Judge, f: FnId, i: u32) -> Option<TyKind> {
    let f = judge.names.func_ref(f).def()?;
    Some(judge.program.func(f).params.get(i as usize)?.ty.kind)
}

fn returns_pointer(judge: &Judge, f: FnId) -> bool {
    let f = judge.names.func_ref(f).def();
    f.is_some_and(|f| judge.program.func(f).ret.kind == TyKind::Ptr)
}

/// The one value in a range.
pub fn single(r: &Ranges) -> Option<i64> {
    match r.as_slice() {
        [(a, b)] if a == b => Some(*a),
        _ => None,
    }
}

/// Type of a field, if known.
pub fn field_type<'a>(program: &'a Program, names: &Names, x: FieldId) -> Option<&'a Ty> {
    let (record, name) = names.field_name(x);
    let r = program.record(&record)?;
    Some(&r.fields.iter().find(|f| f.name == *name)?.ty)
}
