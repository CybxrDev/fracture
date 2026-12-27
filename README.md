<p align="center">
  <img src="docs/images/banner.png" alt="Fracture: finds security bugs in C code that hide between functions. queue.c frees a note when the queue is full, and session.c frees it again.">
</p>

<p align="center">
  <img src="https://img.shields.io/badge/analyses-C-555555" alt="Analyses C">
  <img src="https://img.shields.io/badge/rust-1.82%2B-b7410e" alt="Rust 1.82+">
  <img src="https://img.shields.io/badge/clang%2Fllvm-18%2B-262d3a" alt="Clang and LLVM 18+">
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-MIT-green" alt="MIT license"></a>
</p>

<p align="center">
  <a href="#install">Install</a> ·
  <a href="#use">Use</a> ·
  <a href="#how-good-it-is">Results</a> ·
  <a href="docs/architecture.md">Architecture</a>
</p>

Fracture is a static analyser for C that looks for security bugs living *between* functions.

One function frees a buffer when it fails. Its caller cleans up after a failure. Both look fine in
review, and together they free the buffer twice. Fracture writes down what each function relies on
and what the others really do, compares the two, and shows you both ends when they do not fit.

It found **10 of 38 known CVEs** in projects it had never seen. Every hit and miss is in the
[benchmarks](docs/benchmarks.md).

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/images/finding-dark.png">
  <img src="docs/images/finding-light.png" alt="Fracture reporting that session_store frees n again after queue_push freed it, with the source lines on both sides and the path between them">
</picture>

That is a real scan of [`examples/noted`](examples/noted), a small daemon with one planted mistake of
each kind.

## What it looks for

| Family | Mistake |
|---|---|
| **`nullness`** | A pointer that may be NULL is used without a check |
| **`return-domain`** | A caller's check misses some of the values that mean failure, so an error passes for success |
| **`signal-context`** | A signal handler reaches a function that is not safe to call there |
| **`lifetime`** | Memory is used, or freed again, after another function freed it |
| **`trust-boundary`** | A value from a file, the network or the command line becomes a size or index without a sufficient limit |
| **`shared-state`** | Data that other code uses under a lock is used without it |
| **`object-state`** | An object is used in the wrong state: closed, not set up, or a step skipped |

For each one, [`tests/fixtures`](tests/fixtures) has code that is reported next to similar safe code
that is not.

## Highlights

| | |
|---|---|
| **Both sides, with evidence** | Every Finding names the function that relies on a rule, the one that breaks it, and the source lines that connect them. |
| **Follows whole programs** | Across files, through function pointers, wrappers, signal handlers and threads. |
| **Uses your real build** | Reads `compile_commands.json`, or records one from a `make` build. |
| **Confidence you can argue with** | Each score is a product of named reasons, all of them printed. |
| **Can check itself** | `fracture verify` runs your reproduction under a sanitizer, in a sandbox, and accepts only a report that matches the Finding. |
| **AI is optional** | `fracture assist` can ask a model to explain a Finding. It cannot add or change one. |

## How it works

```mermaid
flowchart LR
    C["C files<br>+ compiler flags"] --> F["Clang frontend<br>(C++)"]
    F --> I["FIR<br>(JSON)"]
    I --> E["Engine<br>(Rust)"]
    E --> A["Assumptions<br>what code relies on"]
    E --> G["Guarantees<br>what code really does"]
    A --> M{"fit?"}
    G --> M
    M -- no --> R["Finding"]
```

Assumptions that hold are recorded too, so you can explore the contracts of a codebase and not only
its problems. More in [architecture](docs/architecture.md) and the [glossary](GLOSSARY.md).

## Install

Needs LLVM and Clang 18+ with development files, CMake 3.20+, Ninja and Rust 1.82+.

```sh
brew install llvm cmake ninja rust

git clone https://github.com/CybxrDev/fracture.git
cd fracture
scripts/build                  # the Clang frontend, then a debug build of the engine
cargo build --release -j2      # the engine to use: target/release/fracture
```

Try it on the example:

```sh
target/release/fracture scan examples/noted
```

<details>
<summary><b>Linux</b></summary>

<br>

On Debian or Ubuntu. If the packaged Clang is older than 18, install the packages
with the version in the name, such as `clang-18 llvm-18-dev libclang-18-dev`.

```sh
sudo apt install clang llvm-dev libclang-dev cmake ninja-build bubblewrap
# Rust from https://rustup.rs if the packaged one is older than 1.82
scripts/build
cargo build --release -j2
```

</details>

`LLVM_PREFIX` picks an LLVM installation. The engine finds the frontend in `build/frontend`; if you
move the binaries, set `FRACTURE_CLANG` to the path of `fracture-clang`.

## Use

`fracture` below stands for `target/release/fracture`. For a `make` project, start from a clean tree:

```sh
fracture capture -- make -j2   # runs your build and records the compiler flags
fracture scan .
```

With CMake, configure with `-DCMAKE_EXPORT_COMPILE_COMMANDS=ON` and scan. With neither, `scan` takes
every C file in the directory, and flags can follow `--`: `fracture scan src -- -Iinclude`.

| Command | What it does |
|---|---|
| `fracture scan . --min-confidence 0.7` | Only strong Findings |
| `fracture scan . --focus session.c` | Only one function, file or directory |
| `fracture report --finding ID` | One Finding again, with all others of the same cause |
| `fracture graph --trace ID` | Both sides of it, step by step |
| `fracture verify ID -- ./prog input` | Run your reproduction and compare the sanitizer's report |
| `fracture scan . --json --fail-on strong` | For scripts: exit code 1 if there is a strong Finding |
| `fracture assist --show-prompt` | What an AI model would be asked, sending nothing |

Results are kept in `.fracture/` in the current directory. Text output shows the top 20 groups;
`--limit 0` shows all. **A Finding is a lead, not a proven bug.** Read both ends before you believe it.

## How good it is

Old releases of real projects, each with a known CVE, that Fracture was not tuned on. Four sets,
scanned once each, without hints. Every hit was read against the source and counts only if it is
about the known flaw.

| Blind set | CVEs found | Strong Findings judged real |
|---|---|---|
| [1](docs/benchmarks.md#set-1-1-of-6) | 1 of 6 | 5 of 30 |
| [2](docs/benchmarks.md#set-2-0-of-8) | 0 of 8 | 10 of 30 |
| [3](docs/benchmarks.md#set-3-3-of-12) | 3 of 12 | 1 of 30 |
| [4](docs/benchmarks.md#set-4-6-of-12) | 6 of 12 | 11 of 30 |
| **Total** | **10 of 38** | **27 of 120** |

- **Five of the ten** ranked in the top ten Findings and were gone once the flaw was fixed. The full
  range is place 1 to 427.
- **On projects it was tuned on, it reports 21 of 35**, with OpenSSH's regreSSHion (CVE-2024-6387) in
  fifth place.
- **"Strong"** means a confidence of 0.7 or more. **"Judged real"** means that reading the source
  confirmed the mistake and a path to it. The method is in [precision](docs/benchmarks.md#precision).

Full tables, misses and timings are in [benchmarks](docs/benchmarks.md).

## Repository layout

| path | contents |
|---|---|
| `frontend/clang` | C++ tool that lowers C to FIR, Fracture's intermediate representation |
| `src/program` | linking, call graph, dataflow, library models |
| `src/families` | the seven analyses |
| `src/verify`, `src/assist.rs` | sandboxed reproduction, optional AI help |
| `models/` | what library functions do, as data; [add your own](docs/architecture.md#models) |
| `examples/noted` | small daemon with one planted mistake per family |
| `bench/` | the CVE benchmark: targets, checksums and scoring |

Docs: [architecture](docs/architecture.md), [writing a family](docs/families.md),
[FIR](docs/fir.md), [JSON output](docs/json.md), [verifying](docs/verify.md),
[AI assistance](docs/assist.md), [decisions](docs/adr).

## Development

```sh
scripts/test                   # engine and frontend tests; needs Python 3
scripts/test-sandbox           # checks that the sandbox blocks what it should
```

## License

[MIT](LICENSE)
