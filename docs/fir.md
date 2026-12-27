# FIR: Fracture intermediate representation

The Rust types in `src/ir/mod.rs` are the exact schema (serde names are the JSON names). This page gives the lowering rules a frontend must follow.

## Files

A frontend writes one JSON object (`Unit`) per compiled source file. The Clang frontend is run as:

```
fracture-clang --out DIR -p BUILD_DIR FILE...      # flags from compile_commands.json
fracture-clang --out DIR FILE... -- CLANG_FLAGS    # explicit flags
```

It writes `DIR/<file name>.<hash of path and command>.fir.json` for each, prints one `path<TAB>output` line per unit, and exits non-zero only if no unit could be produced. Compiler errors go in `diagnostics`; everything that still parsed is emitted.

With `--reuse`, a file already in `DIR` is kept if everything it was made from is unchanged, and is printed like a new one. Next to it, `<output>.inputs` has a key on its first line, which covers the frontend program, the Clang version, the final compiler arguments and the environment variables Clang reads. Each further line is a hash of the content read from a path, or `present` or `missing` for a path that was only looked for. `fracture scan` always uses this. The values of `__DATE__` and `__TIME__` are those of the run that made the file.

## Rules

1. **Control flow is explicit.** Lower from `clang::CFG`. `&&`, `||` and `?:` become branches. When their value is used, a `temp` is assigned on each side and read after the join.
2. **Every call is a statement**, in evaluation order. Its result goes to a fresh temp (`%1`, `%2`, ...), unless the call is directly the whole right side of an assignment or initialiser, in which case it goes to that lvalue. A call in a branch condition is thus a `call` then a `branch` on the temp.
3. **Expressions have no side effects.** `x++`, `x += y` and nested assignments become `assign` statements; the value used is a temp or the lvalue, whichever preserves C semantics.
4. **Conditions stay as written.** `if (p)` branches on `p`, `if (!p)` on `!p`, `if (r == -1)` on `r == -1`. Negative literals fold to `int`. Enum constants, character literals and integer constant expressions fold to `int`. A null pointer constant in pointer context is `null`.
5. **Pointer forms.** `p->f` is `field(deref(p), f)`, `a[i]` is `index(a, i)` (also for pointers), `*p` is `deref(p)`. Array-to-pointer and function-to-pointer decay are omitted.
6. **Initialisers.** A record or array initialiser on a local becomes one `assign` per explicitly initialised element. String initialisers assign `str`.
7. **Calls that never return** (`noreturn` attribute, or known to Clang's CFG) end their block with `unreachable`.
8. **Functions in headers** (`static inline`) are emitted in each unit that uses them, with an id based on the header path, so duplicates across units are identical.
9. **System headers.** Function bodies defined in system headers are not emitted. Declarations actually referenced go in `decls`.
10. **Locations** are expansion locations with absolute, normalised paths. `macro` is the outermost macro name.
11. **Macros that expand to builtins** (e.g. `__builtin___memcpy_chk`) are lowered as the plain library function (`memcpy`) with the original arguments, so models match on every platform.
12. **Output is deterministic**: same input, same bytes.

## Clarifications

How the Clang frontend reads the rules above where they leave room.

- **Integers** are the low 64 bits as `i64`, so `SIZE_MAX` is `-1`. A plain `sizeof` stays `sizeof`; inside a larger constant expression it folds.
- **Casts** include implicit ones that change width, signedness or kind, so `c == 'a'` for a `char` is `cast(int, c) == 97`. Conversion to `_Bool` is `e != 0` (or `!= null`). `(void *)-1` is `cast(ptr, -1)`, which is how `MAP_FAILED` and `SIG_ERR` appear.
- **Rule 2, "directly"**: a call whose result is converted by such a cast goes to a temp first, then `dst = cast(ty, %n)`. Every non-void call has a `dst`, even when the source ignores the result.
- **Conditions** drop wrappers that do not change truth: `__builtin_expect` (`likely`, `unlikely`), `!!` and widening casts. Branches on constants become `goto`, and blocks that become unreachable are not emitted.
- **Merged values that are only tested** (`if (unlikely(a || b))`) are branched on directly, without a temp.
- **Anonymous struct and union members** belong to the nearest named record: `s->x`, with `x` listed in that record's `fields`.
- **Record names** are the tag without `struct`, else the typedef name, else `anon@file:line:col`.
- **Bit-field** `bits` is the declared width. `_Bool` has 1 bit.
- **Implicit zeros** of an initialiser are not emitted, and `= {0}` on a record assigns only its first field. A `const` function-scope `static` is assigned at its declaration; other static locals are not, since their initialiser does not run there.
- **Compound literals** become a local named `compound#n`. Unnamed parameters are named `arg`.
- **Globals** are listed if the unit defines them, or refers to them in a function or in the initialiser of another global. Those it only declares have `"extern": true`.
- **`__attribute__((cleanup(f)))`** is a call `f(&x)` at every exit of the scope, after the return value is computed.
- **Computed `goto` and `asm goto`** are a `switch` on an `opaque` value over all possible labels. Inline assembly is an `opaque` statement plus an `opaque` assignment to each output.
- **`va_arg`** assigns `opaque` to a temp. `__builtin_va_start` and friends are calls to `va_start`, `va_end`, `va_copy`.
- **Deep expressions** (over 40 levels), long chains of `->`, `*` and `[]` included, are split through temps to stay inside JSON parsers' nesting limits. Where a place is split, the temp holds its address.
- **Blocks**: a function has at least one, `id` is its index in `blocks`, and `entry` and every target name one of them. The engine leaves out a file that breaks this, or that it cannot read, and reports it as failed.
