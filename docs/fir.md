# FIR: Fracture intermediate representation

The Rust types in `src/ir/mod.rs` are the exact schema (serde names are the JSON names). This page gives the lowering rules a frontend must follow.

## Files

A frontend writes one JSON object (`Unit`) per compiled source file. The Clang frontend is run as:

```
fracture-clang --out DIR -p BUILD_DIR FILE...      # flags from compile_commands.json
fracture-clang --out DIR FILE... -- CLANG_FLAGS    # explicit flags
```

It writes `DIR/<file name>.<hash of path and command>.fir.json` for each, prints one `path<TAB>output` line per unit, and exits non-zero only if no unit could be produced. Compiler errors go in `diagnostics`; everything that still parsed is emitted.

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
