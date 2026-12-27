# Writing a family

Which files a new family touches is in [architecture.md](architecture.md#adding-a-family). This page is about the analysis itself. It starts as one file in `src/families/`, with a directory of the same name once it grows. `nullness` is the example to copy from:

- `nullness.rs`: what the family looks for, and `run`.
- `nullness/analysis.rs`: steps 2 and 3 below. Where each pointer may come from, as an `Analysis`, and the summary made of it.
- `nullness/summary.rs`: what callers get to know about a function.
- `nullness/matching.rs`: steps 4 and 5. Assumptions, guarantees and findings.
- `nullness/known.rs` and `fields.rs`: reasons for doubt, and a second kind of mismatch. A new family needs neither.

## Steps

1. Implement `FamilyAnalysis`: `family()` and `run(&Program, &mut Store)`.
2. Learn what each function guarantees with `summarize`, which visits callees first and repeats inside recursion. Library functions have no summary: use `program.model(&target.func)`.
3. Find assumptions. For path-sensitive facts, write an `Analysis` and a `Domain`, call `Flow::run`, then `Flow::replay` to see the state before each statement.
4. Record both sides (ADR 0002). `store.assume` and `store.guarantee` return ids. Record satisfied assumptions too, and set them with `store.settle`.
5. For a mismatch, build `Finding::new`, add each reason for doubt with `finding.factor(name, value)`, fill `path` and `cwe`, and call `store.report`.
6. Add [fixtures](#fixtures).

## Which tool answers which question

| Question | Use |
| --- | --- |
| What may this call run? | `program.calls().site(at)`; `callees()` excludes callbacks, whose arguments differ |
| Who calls it? | `program.calls().callers(&fn_ref)` |
| What runs in a signal handler or thread? | `calls().registrations(ContextKind::Signal)`, then `calls().reach(f, ..)` and `path_to`; `calls().mentions` says where the handler was named |
| What storage is this expression? | `Place::of(expr)` |
| Where else is this value held, or this storage named? | `Aliases::names`, `Aliases::locations` |
| What does this branch prove? | `edge.values()` gives an expression and its possible values, for `if` and `switch`; `Edge::kind` has the full `Test` |
| Which pointers does this really dereference? | `expr::dereferenced` |
| What type is it? | `program.type_of(f, expr)` |
| Can control come back or skip this block? | `program.call_returns(at)` for one call (it also knows fatal signals), `program.may_return`, `program.avoidable` |
| Which library calls open, need or close a handle? | `FnModel::handles`, with `allocates` and `frees` |
| Is this storage of the function's own, or behind a pointer? | `program.is_variable(f, expr)` |
| Does this call run one function, named there? | `program.only_target(at)` |
| Which programs is this function part of? | `program.programs(f)`; `Target::programs` for a call |
| Which integers can this expression be? | `consts::eval` and `consts::edge`; `program.call_results(at)` for a call |

## Things to know

- Multiply `Target::confidence` into findings that depend on an indirect call. `Via::Signature` is a guess.
- One scan can cover several programs. Along a chain of calls, intersect `Target::programs`: if nothing is left, no program contains the whole chain.
- `Test` removes casts that keep the value. A remaining cast can change it (`(size_t)n` with a signed `n`), so the test then speaks about the cast, while `Place::of` ignores casts. Check for `Expr::Cast` where the sign matters.
- An ignored result still has a `dst`: a temporary nobody reads.
- What a test teaches about a value holds under all its names: `PlaceMap::learn`.
- After a call, decide what it may have overwritten: `place::clobber` and `Aliases::call`.
- States are cloned at every edge. Store only what the family needs, and implement `Domain::forget`.
- `flow.converged` is false if a lattice kept growing. Implement `Domain::widen` for long chains.
- Library facts go in `models/*.toml` (schema: `FnModel`). Never name a function in engine code.
- Unit tests can build FIR with `src/testkit.rs`.

## Fixtures

Put C files in `tests/fixtures/<family>/`, or a directory of files that form one program. Mark the line of each assumption that must be reported with `// EXPECT: <family>`. Any other report fails the test, so put safe look-alikes in the same files. Only the directory's family runs.

```
FRACTURE_FIXTURES=nullness/wrappers cargo test --test fixtures
```
