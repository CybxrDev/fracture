# Limitations

What Fracture's analysis cannot see, and what its mistakes look like.

## Scope

- It analyses C. In a mixed project it takes the `.c` files and leaves out C++.
- It sees one configuration: the code that your flags and `#if`s select.
- It finds the seven kinds of mismatch in the [README](../README.md#what-it-looks-for), and no others.
- A function whose source is not in the project is unknown, unless a [model](architecture.md#models) describes it.
- Calls through function pointers are resolved through the field or variable that holds them. Where that fails, the target is guessed from the argument types, at a lower confidence.
- Time grows with the size of the call graph, above all with large groups of mutually recursive functions. Projects of several hundred files take minutes. `--jobs 1` lowers peak memory.
- `verify` cannot confirm `return-domain` and `object-state` Findings, because no sanitizer reports them.

## False alarms

- **The check is there in another form**: inside `?:` or a macro, on a value calculated from the checked one, or in a condition that must be combined with an earlier one.
- **A limit that depends on two values**: a row's length and the rows left, or the room that the caller reserved.
- **What is freed is not what is used**: a list element that was unlinked first, an element taken for its container, or a free on a branch that this caller cannot take.
- **The value cannot occur here**: a lookup of a key that came from the same table, an error code that is overwritten before the return, or -1 as an ordinary answer such as "less than".
- **The reader ends the string itself**, and the raw read inside it is blamed.
- **One file built into two programs**, a threaded library and a server without threads: the lock rule learned from one is applied to both.
- **Another protection than the inferred lock**: a second lock, work done by one task at a time, a lock that the project built from atomics, or a field set once before the threads start.
- **The signal is blocked** where the harm would be, or the timer behind it is never set.
- **A true statement without harm**: the next step notices the ignored error, the unused value is only read, or nothing calls the function.

Findings about the same Subject are put into one Group. Findings that share only a wrong reason are not.

## Misses

- **A library function that nothing describes**, above all one with three results (yes, no, error) that is tested as if it had two.
- **A pointer that goes stale without a visible free**: into a buffer that a call may move, or lent without a copy to somebody who outlives the owner.
- **A lock that is missing everywhere.** The rule is learned from most uses, so a rule that no code follows is not seen.
- **State of the whole process**, such as `umask` changed for a moment.
- **A `va_list` used twice.**
- **`a <= b - len` where the subtraction wraps.** The check is not recognised, so the reasons given are wrong.
- **A field left unset on one path** if only the allocator decides whether that matters.
