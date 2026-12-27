# JSON output

`fracture scan --json` and `fracture report --json` print one object. `.fracture/scan.json` holds the same object without `groups`, `hidden` and `skipped`, and always with every finding of the families that ran. Fields may be added while `version` stays 1.

## The result

| Field | Meaning |
| --- | --- |
| `version` | Schema version, 1 |
| `root` | Directory that file names inside function ids are relative to |
| `families` | Families that ran: `nullness`, `return-domain`, `signal-context`, `lifetime`, `trust-boundary`, `shared-state`, `object-state` |
| `units` | Analysed files: `file`, `functions` (ids of the functions in it; one from a header is listed with the first file that has it) and `diagnostics`, the compiler errors. With errors, results for the file are partial |
| `failed` | Files not analysed at all: `file` and `reason` |
| `skipped` | How many of them are C++ files, found in the directory or compile database. Fracture reads only C |
| `functions` | Number of functions analysed |
| `assumptions` | Every assumption of the families that ran, whether or not it holds. Filters do not change this list, except that `scan --family` runs only the families it names |
| `guarantees` | Every guarantee, in the same way |
| `findings` | The selected findings, best first: verified ones, then by confidence |
| `groups` | The same findings by cause, best group first. Every selected finding is in exactly one group |
| `hidden` | How many findings were left out |

A group has `about`, what its findings have in common, and `members`, their ids with the best first. Findings share a group if they are of one family and rest on the same kind of assumption about the same subject (for a lock: the same lock). Findings about different objects of one function are joined if the same providers are involved and the lines are at most 5 apart.

`hidden` has `by_filter` (findings not selected by `--focus`, `--family` or `--min-confidence`, or outside the group of `--finding`), `by_limit` (findings in groups beyond `--limit`) and `groups_by_limit` (the number of those groups).

## Finding

| Field | Meaning |
| --- | --- |
| `id` | Hash of family, functions and subject, so it survives unrelated edits |
| `family`, `title` | Kind of contract, and one line of text |
| `assumption` | Id of the assumption that is not met |
| `guarantees` | Ids of what is guaranteed instead |
| `violator` | Function that breaks the assumption or fails to guarantee it |
| `why` | Why it matters |
| `cwe` | CWE number or null |
| `path` | Evidence, in order, that joins both sides |
| `factors` | Named multipliers, `name` and `value`, whose product is the confidence |
| `confidence` | 0 to 1 |
| `classification` | `potential_issue`, `strong_candidate` (confidence 0.7 or more) or `verified_vulnerability` |
| `code` | Hash of the code of the functions involved. A verification holds as long as it is the same |
| `verification` | Null, or the run that supports it (`docs/verify.md`): `tool`, `command`, `report` (the tool's summary line) and `matched` (what agrees with the finding) |

## Assumption and guarantee

| Field | Meaning |
| --- | --- |
| `id`, `family`, `confidence` | As for a finding |
| `holder` | Assumption only: function that relies on it |
| `provider` | Guarantee only: function or library that determines it |
| `subject` | What it is about, below |
| `predicate` | What is assumed or guaranteed, below |
| `statement` | The same as one sentence |
| `loc` | Assumption only: where it is relied on |
| `evidence` | Source locations that support it |
| `guarantees` | Assumption only: ids of guarantees about the same subject |
| `status` | Assumption only: `satisfied`, `mismatched` or `unknown` |

Evidence has `loc`, `func` and `note`. Text calls a temporary of the frontend by what the source has there: `next(...)` is what a call returned, `(...)` something longer. A `loc` has `file`, `line`, `col` and, inside a macro expansion, `macro`.

A function id is its name, or `file::name` if it is private to a file or several files define it. A file that is compiled to different code, such as a header under other macros, has a version of the function for each: `file#1::name`, `file#2::name`.

A subject has a `kind`:

| `kind` | Other fields |
| --- | --- |
| `return` | `func` |
| `param` | `func`, `index` (from 0), `name` |
| `object` | `func`, `path` (variable or access path) |
| `shared` | `path` (global, static or record field) |
| `context` | `func` |

A predicate says what `is` the case:

| `is` | Other fields |
| --- | --- |
| `non_null`, `may_be_null` | |
| `values` | `ranges`: pairs of first and last value that mean failure |
| `async_signal_safe` | |
| `not_async_signal_safe` | `calls` |
| `live` | |
| `freed` | `by` |
| `bounded` | `by`, or null |
| `untrusted` | `source` |
| `held_lock` | `lock` |
| `no_lock` | |
| `in_state` | `state` |
| `usual` | `what`, done at `established` of `total` places |

## Exit codes

| Code | Meaning |
| --- | --- |
| 0 | The command worked, with or without findings |
| 1 | `--fail-on potential`, `strong` or `verified` was given and a selected finding is at least that strong, also if `--limit` hides it. For `verify`: the finding was not verified |
| 2 | The command failed, or its arguments are wrong. Also if a `--focus` name is no function, file or directory of the scan |

Files that could not be analysed do not change the exit code. They are in `failed`.

## The graph

`fracture graph` prints the assumption graph of the last scan in the directory, as JSON or with `--format dot` for Graphviz. A whole project is too large to look at: `--around NAME` keeps what is within `--depth` steps (default 2) of a function, a file, or the id of a finding, assumption or guarantee. `--trace ID` prints text instead: an assumption, what is guaranteed about it, and the steps of its findings.

`nodes` have `id`, `kind`, `label` and, where they apply, `family`, `status`, `confidence` and `loc`. `edges` have `from`, `to` and `kind`.

| Node | What it is |
| --- | --- |
| `component` | A source file, or `libraries` for functions only known from a model |
| `function` | A function that holds, provides or takes part in something |
| `object` | What an assumption or guarantee is about |
| `assumption`, `guarantee`, `finding` | As above, with the same id |

| Edge | From, to |
| --- | --- |
| `contains` | Component to function, function to object |
| `assumes`, `provides` | Function to its assumption or guarantee |
| `about` | Assumption or guarantee to object |
| `satisfies` | Guarantee to an assumption that holds |
| `informs` | Guarantee to an assumption that is mismatched or unknown |
| `violates`, `blames` | Finding to the assumption, and to the function that breaks it |
| `depends_on` | Function to function, component to component: relies on what the other guarantees. Not every call |
| `flows_to` | Function to function: consecutive steps on the path of a finding |
