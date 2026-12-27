# Verifying a finding

```
fracture verify ID -- CMD
```

runs a command that you give, such as `./prog input`, and marks the finding verified if a sanitizer reports the same kind of problem in the same place. `ID` is a finding of the last `fracture scan` in this directory. Fracture never runs a program of the project by itself: without `CMD` nothing runs.

Build the program with `-g` and a sanitizer first. On macOS, keep the `.o` files or the `.dSYM`: line numbers come from there.

| Family | Build with | A report matches if |
| --- | --- | --- |
| `lifetime` | `-fsanitize=address` | It is a double free (for findings with CWE 415) or a use after free, return or scope (for others), at the finding's line or in something called there, and the memory was freed by the function and at a line the finding names |
| `nullness` | `-fsanitize=address` or `undefined` | A NULL pointer is used at the finding's line |
| `trust-boundary` | `-fsanitize=address,undefined` | A buffer overflow, negative size, excessive allocation or index out of bounds at the finding's line |
| `shared-state` | `-fsanitize=thread` | A data race between the finding's line and another line it names |
| `signal-context` | any, or none | See below |
| `return-domain`, `object-state` | | Never: no sanitizer reports these mismatches as such. `verify` says so and runs nothing |

"At the line" means function, file name and line number. Above it on the stack there may only be library functions and places the finding names. If the finding blames a caller, that function must be on the stack too. A report without line numbers never matches.

A crash without a report, an exit code, or a report about anything else does not verify. `verify` then lists what was reported and why it does not match.

| Exit code | Meaning |
| --- | --- |
| 0 | Verified |
| 1 | The command ran, and the finding is not verified |
| 2 | Nothing was run, or the check could not be made |

A run is stopped after 60 seconds, or `--timeout SECONDS`. That is not a failure: reports made before still count.

## Failing allocations

`--fail-alloc` is for code that breaks when memory runs out. It repeats the command, up to 1000 times. In run *n*, the *n*th allocation that the program's own code makes in each process fails (`malloc`, `calloc`, `realloc`, `strdup`, `strndup`). It stops at the first match, or when no allocation is left. The command gets no standard input. macOS only.

## Signal handlers

For a `signal-context` finding, Fracture watches the unsafe function the finding names. The finding is verified if that function is called at the finding's line while the finding's handler is running. This shows that the handler makes the call, not that it interrupted something at a bad moment. macOS on Apple silicon only.

Both checks load a small library (`src/verify/shim.c`, built with `cc`) into the program. macOS does not load it into its own programs or what they start, so `CMD` must name your program itself, not `sh` or `make`. Fortified builds may call the unsafe function under another name, such as `__snprintf_chk`, which is not seen.

## Sandbox

The command runs under the rules of `scripts/sandboxed`, which is built into `fracture`. It can write only to `.fracture/verify` in the working directory (`HOME` and `TMPDIR` point into it), has no network but loopback, cannot read your home directory except the working directory, and cannot signal other programs. If the sandbox does not start, nothing runs. `--no-sandbox` runs the command with all your rights. On macOS it cannot reach system services such as the clipboard, the keychain or the one that starts apps. Of your environment it gets only the usual variables of a build (`keep` in `scripts/sandboxed`); give others in front of the command, `fracture verify ID -- NAME=VALUE ./prog`.

Linux uses `bubblewrap` instead of `sandbox-exec`.

## How long it lasts

Verifications are kept in `.fracture/verified.json`, and `scan` and `report` apply them. One holds as long as the finding's id and the code of the functions the finding names stay the same. Comments, layout and moved lines do not matter. Changes to other functions, types or build flags are noticed only if they change the code of those functions.

## How far to trust it

Reports are read from files that only the sanitizer is told to write, one for each process, and each must name that process. Text the program prints never counts. But the sanitizer is part of the program, so a program that sets out to deceive can write such a file. Do not take a verification of hostile code as proof. The same holds for a `.fracture` directory that came with someone else's code.

A wrong match remains possible:

- Two problems of the same kind on one line cannot be told apart.
- For `nullness`, the report does not say which function returned the NULL. For `trust-boundary`, it does not say where the size came from.
- For `lifetime`, the use may be in something called at the finding's line and concern another object freed at the same place.
- The program is assumed to be built from the source as scanned. `verify` refuses if the finding's files changed after the scan, but cannot see an old build.

A real reproduction can be refused:

- The compiler gives another line of a statement that spans several, or optimisation removes a function from the stack. Build with `-O0` or `-O1 -fno-omit-frame-pointer`.
- The error happens in a function called from the finding's line that the finding does not name. Only `lifetime` allows that.
- An out-of-bounds access lands so far away that the report is a plain `SEGV`.
- The program handles `SIGSEGV` itself, or writes its files somewhere the sandbox forbids.
