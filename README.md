# Fracture

Fracture reads the source of a C program and looks for places where one part relies on a rule that another part does not keep.

Many security mistakes are like this. Each function looks right by itself: one frees a buffer when it fails, the other cleans up after a failure. Together they free the buffer twice. Fracture writes down what each function relies on (an **Assumption**) and what the others really do (a **Guarantee**), compares them, and reports the **Findings** where they do not fit, with the source lines on both sides.

It does not run your program and does not change your code. A Finding is a lead for a person to check, not a proven bug: see [how good it is](#how-good-it-is).

## An example

[`examples/noted`](examples/noted) is a small daemon with one deliberate mistake for each kind that Fracture looks for. `queue_push`, in one file, frees the note when the queue is full. `session_store`, in another file, frees it again:

```
$ target/release/fracture scan examples/noted --family lifetime
fracture: saved to ./.fracture/scan.json
1. `session_store` frees `n` again after `queue_push` freed it
   Finding:           Fb1325e0742abf7b6 [lifetime] strong candidate
   Assumption:        `session_store` assumes `n` was not freed
   Relied on by:      `session_store` at examples/noted/session.c:42
           40 |     if (queue_push(n) != 0) {
           41 |         /* MISMATCH lifetime: queue_push has freed the note already. */
      >    42 |         free(n);
           43 |         return -1;
           44 |     }
   Not guaranteed by: `queue_push`
   What is known:     `queue_push` frees `n` when it returns -1
   Why it matters:    `queue_push` frees `n` when it returns -1, but `session_store` relies on it being alive. Freeing memory twice corrupts the allocator, which an attacker may turn into control of the program. (CWE-415)
   Confidence:        0.95 = 0.95 used after it was freed
   Verification:      none, found by static analysis only
   Path:              3 steps
      1. examples/noted/queue.c:14 in queue_push: `free(n)` frees it
      >    14 |         free(n);
      2. examples/noted/session.c:40 in session_store: calls `queue_push`, which frees `n`
      >    40 |     if (queue_push(n) != 0) {
      3. examples/noted/session.c:42 in session_store: passes `n` to `free` again
      >    42 |         free(n);

Only these families ran: lifetime
1 finding in 1 group; 19 functions in 9 files; 1 assumption (0 satisfied, 1 mismatched, 0 unknown)
```

## What it looks for

Each kind is called a Family. The fixtures in [`tests/fixtures`](tests/fixtures) show, for each one, code that is reported and similar safe code that is not.

| Family | Mistake |
| --- | --- |
| `nullness` | A pointer that may be NULL is used without a check |
| `return-domain` | A caller's check misses some of the values that mean failure, so an error passes for success |
| `signal-context` | A signal handler reaches a function that is not safe to call there |
| `lifetime` | Memory is used, or freed again, after another function freed it |
| `trust-boundary` | A value from a file, the network or the command line becomes a size or index without a sufficient limit |
| `shared-state` | Data that other code uses under a lock is used without it |
| `object-state` | An object is used in the wrong state: closed, not set up, or a step skipped |

## Build

You need LLVM and Clang 18 or newer with their development files, CMake 3.20, Ninja and Rust 1.82 or newer.

**macOS.** `brew install llvm cmake ninja rust`

```sh
scripts/build                  # the Clang frontend, then a debug build of the engine
cargo build --release -j2      # the engine to use: target/release/fracture
```

**Linux** (Debian or Ubuntu). If their Clang is older than 18, install the packages with the version in the name, such as `clang-18 llvm-18-dev libclang-18-dev`:

```sh
sudo apt install clang llvm-dev libclang-dev cmake ninja-build bubblewrap
# Rust from https://rustup.rs if the packaged one is older than 1.82
scripts/build
cargo build --release -j2
```

`LLVM_PREFIX` picks an LLVM installation. `scripts/test` runs the tests and needs Python 3. The engine finds the frontend in `build/frontend`; if you move the binaries, set `FRACTURE_CLANG` to the path of `fracture-clang`.

## Use

`fracture` below stands for `target/release/fracture`. It needs the compiler flags of your project, from a `compile_commands.json`. CMake writes one with `-DCMAKE_EXPORT_COMPILE_COMMANDS=ON`. For a `make` build, let Fracture record it, starting from a clean tree:

```sh
fracture capture -- make -j2   # runs your build, writes .fracture/compile_commands.json
fracture scan .
```

Without that file, `scan` takes all C files in the directory. Flags can follow `--`: `fracture scan src -- -Iinclude`.

```sh
fracture scan . --focus session.c --min-confidence 0.7   # a function, file or directory; strong Findings only
fracture report --finding ID                             # one Finding again, with all others of the same cause
fracture graph --trace ID                                # both sides of it, step by step
fracture scan . --json --fail-on strong                  # for scripts: exit code 1 if there is a strong Finding
fracture verify ID -- ./prog input                       # run your reproduction under a sanitizer and compare
fracture assist --show-prompt                            # what an AI model would be asked, sending nothing
```

Results are kept in `.fracture/` in the current directory. Text output shows 20 groups of Findings, `--limit 0` shows all. Start at the top and read both ends of a Finding before you believe it.

## How good it is

**On projects it had never seen, Fracture found 10 of 38 known vulnerabilities (CVEs).** These are old releases of real projects that it was not tuned on, in four sets, scanned once each and without hints. Every hit was then read against the source, and counts only if it is about the known flaw.

| Set | CVEs found | Strong Findings judged real | Report |
| --- | --- | --- | --- |
| 1 | 1 of 6 | 5 of 30 | [set 1](docs/benchmarks.md#set-1-1-of-6) |
| 2 | 0 of 8 | 10 of 30 | [set 2](docs/benchmarks.md#set-2-0-of-8) |
| 3 | 3 of 12 | 1 of 30 | [set 3](docs/benchmarks.md#set-3-3-of-12) |
| 4 | 6 of 12 | 11 of 30 | [set 4](docs/benchmarks.md#set-4-6-of-12) |

A hit can still be far down the list: they range from place 1 to place 427. In 5 of the 38, the flaw was in the top ten and no longer reported once it was fixed.

**On the projects it was tuned on, it reports 21 of 35 known CVEs**, OpenSSH's regreSSHion (CVE-2024-6387) as the fifth Finding of its scan ([table](docs/benchmarks.md#tuned-projects)). Of 30 strong Findings there, 10 were judged real ([precision](docs/benchmarks.md#precision)).

"Strong" means a confidence of 0.7 or more. "Judged real" means that reading the source confirmed the mistake and a path to it.

## Read on

- [Verifying a Finding](docs/verify.md) and [AI assistance](docs/assist.md)
- [JSON output, exit codes and the graph](docs/json.md)
- [Architecture](docs/architecture.md): how it works, adding a Family or a frontend, describing your own library in a model
- [Glossary](GLOSSARY.md), [decisions](docs/adr), [benchmarks](docs/benchmarks.md)

## License

[MIT](LICENSE)
