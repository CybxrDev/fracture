# Architecture

Words such as Assumption, Guarantee and Unit are defined in the [glossary](../GLOSSARY.md). The reasons behind the design are in the [decisions](adr).

```
C files + compiler flags
   |  fracture-clang (C++, frontend/clang)        one process per batch of files
   v
FIR, one JSON file per Unit (.fracture/fir)
   |  Linker (src/program)                        one Program: calls, places, models
   v
seven Families (src/families)                     Assumptions, Guarantees, Findings
   v
Store -> .fracture/scan.json -> report, graph, verify, assist
```

## Frontend

`frontend/clang` is a Clang tool that turns each C file, under its real flags, into **FIR**: functions as blocks of simple statements, with types, globals and source locations. It decides nothing about security. [fir.md](fir.md) has the rules, and `src/ir/mod.rs` is the schema.

`src/frontend.rs` finds the files (a compile database, or all C files of a directory), runs the frontend in batches, and reports files that failed. A crash costs one file. FIR is kept in `.fracture/fir` and made again only if something it was made from has changed. `src/capture.rs` records a build's compile commands, and `src/link.rs` which objects form which program.

## Engine

`src/program` links the Units into one `Program` and holds what Families share:

- `callgraph.rs`: who calls whom. Calls through function pointers are resolved through the functions stored in the same field or variable, or else guessed from the arguments, with a lower confidence. It also knows which functions run in a signal handler or thread.
- `programs.rs`: a project often builds several programs. A chain of calls counts only if one program contains all of it.
- `flow.rs`, `place.rs`, `consts.rs`: what is known at each point of a function, about which storage, and what a branch proves.
- `summary.rs`: one Summary per function, callees first, reused at every call.
- `models.rs`: what library functions do.

The engine never names a function of an analysed project ([ADR 0004](adr/0004-library-knowledge-is-data.md)).

## Assumptions, Guarantees and Findings

The types are in `src/contract.rs`. Each Family records what code relies on and what other code does, also where both fit, and derives a Finding only where they do not ([ADR 0002](adr/0002-families-discover-both-sides.md)). An Assumption about which nothing is known stays `unknown` and never becomes a Finding.

`Store` in `src/families/mod.rs` collects the records and gives them ids. An id hashes the Family, the functions and the Subject, not line numbers, so it survives unrelated edits. `src/scan.rs` runs the Families and saves the result. [json.md](json.md) describes every field.

## Confidence

The confidence of a Finding is the product of named factors, all of them shown in the report, for example `0.82 untrusted: file or network x 1.00 no bound at all`. The factors were set by hand and adjusted on tuned projects. **The product orders Findings; it is not a probability.** The README says [how many strong Findings were real](../README.md#how-good-it-is).

| Classification | When |
| --- | --- |
| potential issue | confidence below 0.7 |
| strong candidate | 0.7 or more |
| verified vulnerability | only after a [Verification](verify.md): static analysis alone never gives it |

The name of the last one says more than it means: a sanitizer saw the mistake happen. Whether an attacker can use it is for a person to judge.

## Models

`models/*.toml` say what library functions do: whether they return NULL, which values mean failure, what they free, whether a signal handler may call them, where input comes from. They are built into the binary. `FnModel` in `src/program/models.rs` lists and explains every field.

For functions of your own that Fracture misjudges or cannot see, write a file and give it with `--model FILE`. What it says replaces the shipped model field by field, and an empty list or `false` switches a shipped fact off. An unknown field is an error.

```toml
[[fn]]
names = ["my_lookup"]
returns_null = "ordinary"     # NULL on ordinary paths, not only when memory runs out
```

A model is not needed for simple wrappers in the project itself: what they do is worked out from their code.

## Adding a Family

1. `src/contract.rs`: add it to `Family`, `Family::ALL` and `name()`. If no `Predicate` fits, add one, and its name to `predicate_kind` in `src/families/mod.rs`.
2. `src/families/<name>.rs`: implement `FamilyAnalysis`. [families.md](families.md) explains how, and which tool answers which question.
3. `src/families/mod.rs`: add the `mod` line and an entry in `all()`.
4. `models/*.toml` and `FnModel`: add library facts it needs. A new file must also be listed in `SHIPPED` in `src/program/models.rs`.
5. `tests/fixtures/<name>/`: a mismatch that is reported, and a near-identical safe version that is not. `tests/<name>.rs`: what fixtures cannot say, such as the order of confidences.
6. `examples/noted`: plant one mismatch and add it to `expected.txt`. `tests/example.rs` fails until every Family has one.
7. `src/verify/matching.rs`: say which sanitizer report supports a Finding, or refuse like `return-domain`.
8. Update [json.md](json.md), [verify.md](verify.md), [limitations.md](limitations.md) and the table in the README.

## Adding a frontend

A frontend is any program that writes FIR. The one for C is in `frontend/clang`.

1. Write a program that lowers each source file to one `Unit` in a `*.fir.json` file, by the rules in [fir.md](fir.md). `FIR_VERSION` must match.
2. Check its output with the reader in `tests/frontend/roundtrip`, which uses the engine's own types. `tests/frontend` shows the kinds of tests worth having: one for each rule, and one that runs FIR and the native program on the same input and compares.
3. Scan the files directly: `fracture scan DIR` takes `.fir.json` files if the directory has no C files and no compile database. The engine needs no change for this.
4. To have `fracture scan` run the frontend itself, change `src/frontend.rs`. It now looks for `.c` files only, and knows one frontend (`locate`). The new program must take the same arguments and print the same lines.
5. Add models for the language's own library.

Expect more work for a language that is far from C. The engine reads `language` but does not use it, and the Families think in C: NULL, integer error codes, explicit freeing, POSIX signals and locks. If FIR itself must change, change `src/ir/mod.rs`, `docs/fir.md` and the Clang frontend together.

## Tests

`scripts/test` runs everything below. It needs a built frontend and no code of other projects.

| What | Where |
| --- | --- |
| Each Family on small C files, both ways | `tests/fixtures`, run by `tests/fixtures.rs` |
| Strength, order and evidence of Findings | `tests/<family>.rs` |
| One mismatch of every Family across files, and nothing else | `tests/example.rs` |
| Commands, filters, exit codes, `--model` | `tests/cli.rs`, `tests/report.rs` |
| The JSON fields | `tests/report.rs` |
| The graph and `--trace` | `tests/graph.rs` |
| `capture`, compile databases, failed files, several programs | `tests/capture.rs` |
| Reuse of FIR, same result with any number of threads | `tests/rescan.rs` |
| `verify`, with real sanitizers, on macOS only | `tests/verify.rs` |
| `assist`, with stand-in commands | `tests/assist.rs` |
| The frontend's rules, its files, and FIR that behaves like the native program | `tests/frontend` |
| The sandbox | `scripts/test-sandbox`, run by hand |

Fixtures only show that a rule works on code written for it. How Fracture does on real projects is measured apart, with old releases of real programs: `bench/run` scans and scores them, `bench/compare` compares two engines. Both need downloaded sources, and everything of theirs that runs goes through `scripts/sandboxed` ([ADR 0005](adr/0005-target-code-runs-sandboxed.md)). Results are in [benchmarks.md](benchmarks.md).
