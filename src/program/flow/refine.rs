//! A second look at functions with loops, for analyses whose states lose much
//! when they are widened.
//!
//! [`Flow::run`] adds whatever reaches a block to one state for as long as it
//! runs. What was true only while a loop was not understood yet, or what
//! widening made up, stays in there. Here each loop starts over with what
//! really enters it, inner ones again for each round of the outer ones.

use super::*;

/// Times a loop is followed exactly.
const ROUNDS: u32 = 4;
/// Times more with widening, but only where the loop starts.
const WIDER: u32 = 6;
/// Visits per block on average, after which the first run has to do.
const VISITS: usize = 25;

struct Refiner<'a, A: Analysis> {
    program: &'a Program,
    f: FnIdx,
    analysis: &'a A,
    order: Vec<u32>,
    vars: Liveness,
    first: &'a Flow<A::State>,
    /// By the first block of each loop: the others, in order.
    loops: HashMap<u32, Vec<u32>>,
    /// What each block got from where, and what it made of it.
    given: Vec<Vec<(u32, A::State)>>,
    at_entry: Vec<Option<A::State>>,
    visits: usize,
}

impl<S: Domain> Flow<S> {
    /// The same fixpoint, but closer. States of the first run are kept where
    /// loops do not settle quickly.
    pub fn refined<A: Analysis<State = S>>(
        self,
        program: &Program,
        f: FnIdx,
        analysis: &A,
    ) -> Flow<S> {
        let func = program.func(f);
        if !self.converged || func.blocks.is_empty() {
            return self;
        }
        let order = reverse_postorder(func);
        let mut blocks: Vec<u32> = (0..func.blocks.len() as u32).collect();
        blocks.retain(|b| self.at_entry[*b as usize].is_some());
        blocks.sort_by_key(|b| order[*b as usize]);
        let mut r = Refiner {
            program,
            f,
            analysis,
            loops: loops(func, &blocks, &order),
            order,
            vars: Liveness::new(func),
            first: &self,
            given: vec![vec![]; func.blocks.len()],
            at_entry: vec![None; func.blocks.len()],
            visits: 0,
        };
        r.follow(&blocks);
        Flow {
            at_entry: r.at_entry,
            ..self
        }
    }
}

/// The blocks from which each loop comes back to its first block.
fn loops(func: &Function, blocks: &[u32], order: &[u32]) -> HashMap<u32, Vec<u32>> {
    let place = |b: u32| order[b as usize];
    let mut before: HashMap<u32, Vec<u32>> = HashMap::new();
    for &b in blocks {
        for to in successors(&func.blocks[b as usize].term.kind) {
            before.entry(to).or_default().push(b);
        }
    }
    let mut out = HashMap::new();
    for &head in blocks {
        let inside = |b: &&u32| place(**b) > place(head);
        let sources = &before.get(&head).map_or(&[][..], |x| x);
        if !sources.iter().any(|b| place(*b) >= place(head)) {
            continue;
        }
        let mut todo: Vec<u32> = sources.iter().filter(inside).copied().collect();
        let mut seen: HashSet<u32> = todo.iter().copied().collect();
        while let Some(b) = todo.pop() {
            for p in before.get(&b).into_iter().flatten().filter(inside) {
                if seen.insert(*p) {
                    todo.push(*p);
                }
            }
        }
        let mut body: Vec<u32> = seen.into_iter().collect();
        body.sort_by_key(|b| place(*b));
        out.insert(head, body);
    }
    out
}

/// All of these states in one.
fn joined<'s, S: Domain + 's>(all: impl Iterator<Item = &'s S>) -> Option<S> {
    let mut out: Option<S> = None;
    for state in all {
        match &mut out {
            Some(out) => {
                out.join(state);
            }
            None => out = Some(state.clone()),
        }
    }
    out
}

impl<A: Analysis> Refiner<'_, A> {
    /// Follows blocks, which are in order, and the loops among them.
    fn follow(&mut self, blocks: &[u32]) {
        let mut done: HashSet<u32> = HashSet::new();
        for &b in blocks {
            if done.contains(&b) {
                continue;
            }
            match self.loops.get(&b).cloned() {
                None => {
                    let start = self.entering(b);
                    self.visit(b, start);
                }
                Some(body) => {
                    self.follow_loop(b, &body);
                    done.extend(body);
                }
            }
        }
    }

    fn follow_loop(&mut self, head: u32, body: &[u32]) {
        self.forget_rounds(head);
        let outside = self.entering(head);
        let mut start = outside.clone();
        // What came back, once it is widened. What enters the loop is kept out
        // of that: it is all there is to know about the first round.
        let mut wide: Option<A::State> = None;
        for round in 0..ROUNDS + WIDER {
            if self.visits > VISITS * self.order.len() {
                break;
            }
            self.visit(head, start.clone());
            self.follow(body);
            let settled = if round < ROUNDS {
                match (&mut start, self.entering(head)) {
                    (Some(start), Some(back)) => !start.join(&back),
                    (_, back) => back.is_none(),
                }
            } else {
                let same = match (&mut wide, self.coming_back(head)) {
                    (Some(wide), Some(back)) => !wide.widen(&back),
                    (_, None) => true,
                    (wide, back) => {
                        *wide = back;
                        false
                    }
                };
                if !same {
                    start = joined(outside.iter().chain(&wide));
                }
                same
            };
            if settled {
                return;
            }
        }
        self.forget_rounds(head);
        // What the first run says comes back covers all rounds.
        for &b in body.iter().chain([&head]) {
            let start = self.first.at_entry[b as usize].clone();
            let back = self.leaving(b, start).into_iter();
            let back = back.filter(|(to, _)| *to == head);
            self.given[head as usize].extend(back.map(|(_, state)| (b, state)));
        }
        // The second time round without what the first shows to be impossible.
        for _ in 0..2 {
            let start = self.entering(head);
            self.visit(head, start);
            self.follow(body);
        }
    }

    /// Drops what a loop brought back to its first block.
    fn forget_rounds(&mut self, head: u32) {
        let order = &self.order;
        let before = |b: u32| order[b as usize] < order[head as usize];
        self.given[head as usize].retain(|(from, _)| before(*from));
    }

    /// All that reaches a block, as far as it was followed.
    fn entering(&self, b: u32) -> Option<A::State> {
        let is_entry = b == self.program.func(self.f).entry;
        let first = is_entry.then(|| self.analysis.entry(self.f));
        joined(
            first
                .iter()
                .chain(self.given[b as usize].iter().map(|x| &x.1)),
        )
    }

    /// What a loop brought back to its first block.
    fn coming_back(&self, head: u32) -> Option<A::State> {
        let inside = |b: u32| self.order[b as usize] >= self.order[head as usize];
        let given = self.given[head as usize].iter();
        joined(given.filter(|(from, _)| inside(*from)).map(|x| &x.1))
    }

    /// The states at the ends of a block, by where they go.
    fn leaving(&mut self, b: u32, start: Option<A::State>) -> Vec<(u32, A::State)> {
        let Some(mut state) = start else {
            return vec![];
        };
        self.visits += 1;
        let ignore = &mut |_: Point, _: Step, _: &A::State| {};
        if !through_block(self.program, self.f, b, self.analysis, &mut state, ignore) {
            return vec![];
        }
        self.analysis.leave(&mut state);
        let mut out = vec![];
        for edge in edges(self.program, self.f, b) {
            let mut state = state.clone();
            if !self.analysis.edge(&edge, &mut state) {
                continue;
            }
            for t in self.vars.dying(b, edge.to) {
                state.forget(t);
            }
            out.push((edge.to, state));
        }
        out
    }

    fn visit(&mut self, b: u32, start: Option<A::State>) {
        for to in successors(&self.program.func(self.f).blocks[b as usize].term.kind) {
            self.given[to as usize].retain(|(from, _)| *from != b);
        }
        self.at_entry[b as usize].clone_from(&start);
        for (to, state) in self.leaving(b, start) {
            self.given[to as usize].push((b, state));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::Models;
    use crate::testkit::*;

    /// The constants assigned so far; more than a few become "anything".
    #[derive(Clone, Debug, PartialEq)]
    struct Seen(BTreeSet<i64>);

    const ANYTHING: i64 = -1;

    impl Domain for Seen {
        fn join(&mut self, other: &Self) -> bool {
            let before = self.0.len();
            self.0.extend(&other.0);
            self.0.len() != before
        }

        fn widen(&mut self, other: &Self) -> bool {
            let changed = self.join(other);
            changed && self.0.insert(ANYTHING) || changed
        }
    }

    /// Follows `x`; a call to `next` turns n into n + 1, up to 20.
    struct Last;

    impl Analysis for Last {
        type State = Seen;

        fn entry(&self, _: FnIdx) -> Seen {
            Seen(BTreeSet::from([0]))
        }

        fn stmt(&self, _: Point, s: &Stmt, st: &mut Seen) {
            match &s.kind {
                StmtKind::Assign { src, .. } => {
                    st.0 = const_int(src).into_iter().collect();
                }
                StmtKind::Call { .. } => {
                    let next = |n: &i64| if *n == ANYTHING { *n } else { (n + 1).min(20) };
                    st.0 = st.0.iter().map(next).collect();
                }
                _ => {}
            }
        }
    }

    /// The states of the last block, first run and refined.
    fn at_end(body: Vec<S>) -> (Seen, Seen) {
        let u = unit("/p/a.c").with(func("f", int_ty()).param("x", int_ty()).body(body));
        let p = Program::new([u], Models::default());
        let f = FnIdx(0);
        let last = |flow: &Flow<Seen>| {
            let mut out = None;
            flow.replay(&p, f, &Last, |_, step, st| {
                if let Step::Term(Term {
                    kind: TermKind::Return { .. },
                    ..
                }) = step
                {
                    out = Some(st.clone());
                }
            });
            out.unwrap()
        };
        let first = Flow::run(&p, f, &Last);
        let before = last(&first);
        (before, last(&first.refined(&p, f, &Last)))
    }

    fn seen(all: &[i64]) -> Seen {
        Seen(all.iter().copied().collect())
    }

    #[test]
    fn inner_loops_are_followed_again_for_each_round() {
        let inner = while_(local("d"), vec![set(param("x"), int(7))]);
        let body = vec![inner, call(None, "next", vec![])];
        let reset = vec![if_(local("e"), vec![set(param("x"), int(5))], vec![])];
        let (_, after) = at_end(vec![
            while_(local("c"), reset),
            if_(local("c"), body, vec![]),
        ]);
        assert_eq!(after, seen(&[0, 1, 5, 6, 8]));
    }

    #[test]
    fn long_loops_are_only_widened_where_they_start() {
        // The first run also widens after the `if`, inside the loop.
        let reset = if_(local("d"), vec![set(param("x"), int(30))], vec![]);
        let (before, after) = at_end(vec![while_(
            local("c"),
            vec![call(None, "next", vec![]), reset, set(param("x"), int(7))],
        )]);
        assert_eq!(after, seen(&[0, 7]));
        assert!(before.0.is_superset(&after.0));
    }

    #[test]
    fn loops_that_do_not_settle_keep_what_the_first_run_found() {
        let (before, after) = at_end(vec![while_(local("c"), vec![call(None, "next", vec![])])]);
        assert!(before.0.contains(&ANYTHING));
        assert!(after.0.contains(&ANYTHING) && after.0.contains(&0));
    }
}
