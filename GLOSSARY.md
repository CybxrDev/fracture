# Fracture

Fracture discovers the implicit rules that parts of a program rely on, connects them across components, and finds where a rule is relied on but not guaranteed.

## Language

### Contracts

**Assumption**:
A rule some code relies on being true without establishing it itself, located at the code that relies on it.
_Avoid_: precondition, invariant, expectation

**Guarantee**:
What code actually establishes about a **Subject**, including a partial or absent one ("may return NULL").
_Avoid_: postcondition, promise

**Subject**:
The thing an **Assumption** or **Guarantee** is about: a return value, a parameter, an object, a piece of shared state, or an execution context.
_Avoid_: target, entity

**Holder**:
The function whose code makes an **Assumption**.

**Provider**:
The function or library whose behaviour determines a **Guarantee**.

**Family**:
A kind of contract with its own discovery and matching logic, such as nullness, return-domain, lifetime or signal-context.
_Avoid_: rule, checker, detector, pass

**Evidence**:
A source location plus its role in supporting a conclusion. Evidence always points at real code.

### Results

**Mismatch**:
An **Assumption** whose **Subject** has no sufficient **Guarantee**.
_Avoid_: bug, violation, defect

**Finding**:
A reported **Mismatch**, with the path connecting both sides, a reason it matters, a confidence and a **Classification**.
_Avoid_: alert, warning, issue

**Group**:
**Findings** with one cause, reported as one entry: the best is shown and the others are counted.
_Avoid_: cluster, duplicate

**Classification**:
One of potential issue, strong candidate, or verified vulnerability. Static analysis alone can never reach verified.

**Verification**:
Independent runtime support for a **Finding**, such as a sanitizer report whose stack matches it.
_Avoid_: confirmation, validation

**Assumption graph**:
The graph joining components, functions, objects, **Assumptions**, **Guarantees** and **Findings**.

### Analysis

**Frontend**:
A program that translates one source language into **FIR**.

**FIR**:
Fracture's language-neutral intermediate representation of functions, control flow and data access.
_Avoid_: AST, bitcode

**Unit**:
The **FIR** for one compiled source file under its real compiler flags.

**Model**:
Data describing library functions whose source is not in the project.
_Avoid_: stub, annotation

**Summary**:
What the engine has inferred about one function, reused at its call sites.

**Focus**:
An optional narrowing of a scan to a component, function or **Family**. It changes what is reported, never what is concluded.
_Avoid_: hint, target

**Suggestion**:
An unproven contract or explanation offered by an AI model. It is never a **Finding**.
