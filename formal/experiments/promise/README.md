<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->
<!-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell -->
# A flexible `let` and a strict `let!` in one judgment

`let` may drop its value. `let!` must not lose its value without saying so.
This experiment gives one judgment with both, and proves that a program it
accepts cannot lose a `let!` value silently.

Theory, ungraded. The statements exist twice, in [Promise.agda](Promise.agda)
and [Promise.v](../../Promise.v). They were matched by hand using the table
below. No machine compares the two. No decision on D2 or D13 follows from this.
The Rust checker does not implement this judgment. A test compares the two on
small programs, see below.

## The rule

A context entry is (type, used, promised). A judgment also says where in its
result a promise may sit.

| Binding | At the end of its scope |
| --- | --- |
| `let` | used, or not promised |
| `let!` | used |
| A function argument or a `case` arm | used, or not promised and not of a linear type |

An arrow has two marks: the promises its argument may carry, and the promises
its result may carry. Without them a call hides a loss.

The judgment works for any notion of promise that can answer one question:
may there be a promise at this place in the value? Two are given.

| Notion | Meaning |
| --- | --- |
| Simple | Yes or no, for the whole value |
| Finer | One answer for each part of a pair or a sum |

## What is proved

Each `let!` puts a fresh number on its value. The run records the numbers it
meets at an explicit use: drop, length, successor, concatenation, an `if`
test, a call of the value, or taking the value apart.

| Rocq | Agda | Statement |
| --- | --- | --- |
| `no_silent_loss` | `no-silent-loss` | In a finished run of a closed program, every number was met or is still on the result. |
| `all_promises_met` | `all-promises-met` | If the result cannot carry a promise, every number was met. |
| `rename_untypable` | `rename-untypable` | `let! s = v in let t = s in 0` has no type, for any `v`. |
| `forget_untypable` | `forget-untypable` | `let! x = 5 in (fn y -> 0)(x)` has no type. |
| `returned_untypable` | `returned-untypable` | `let t = (fn n -> let! s = new in s)(1) in 0` has no type. |
| `other_part_untypable` | `other-part-untypable` | `let! x = 5 in fst((1, x))` has no type. |
| `unpromised_let_drops` | `unpromised-let-drops` | `let s = new in 0` has a type. |
| `rename_then_drop` | `rename-then-drop` | `let! s = new in let t = s in drop(t)` has a type. |
| `rename_loses`, `forget_loses` | `rename-loses`, `forget-loses` | The control: running the first two rejected programs does lose a number. |
| `simple_in_finer` | `simple-in-finer` | What the simple notion accepts, the finer one accepts. |
| `finer_accepts_kept_part`, `simple_rejects_kept_part` | `finer-accepts-kept-part`, `simple-rejects-kept-part` | The finer notion accepts strictly more. |

[PromiseOld.v](../../PromiseOld.v) relates this to `T_Let` and `T_LetLin` of
`Typing.v`. It is in Rocq only, because `Typing.v` has no Agda source.

| Name | Statement |
| --- | --- |
| `old_in_new` | On unit, booleans, numbers, strings, variables, both bindings, `if`, concatenation and drop, with a context of unit, boolean, i32 and string entries, every old derivation is a new one. |
| `new_not_old_unit`, `new_not_old_drop` | The new judgment accepts `let x = () in ()` and `let s = new in 0`. The old one rejects both. |
| `old_not_new` | The old judgment accepts using a pair that holds a string twice. The new one rejects it. |

## What is not covered

- Regions, borrows, effects, recursion, lists and echoes are not in the language.
- Nothing is said about a run that gets stuck or does not finish. There is no
  progress or preservation theorem here.
- A plain `let` may drop a string. Losing an unpromised value is allowed, and
  whether its memory is freed is not addressed.
- The Rust checker is compared by testing, not by proof.

## The Rust checker, compared

[PromiseCheck.v](../../PromiseCheck.v) turns the finer judgment into a program
and proves what its answers mean. It is in Rocq only.

| Verdict | Meaning | Proved by |
| --- | --- | --- |
| `Typed` | The finer judgment accepts the program. | `verdict_typed` |
| `Loses` | A run loses a `let!` value, so no notion of promise gives it a type. | `verdict_loses` |
| `Refused` | Neither was shown. The checker is not proved complete. | nothing |

[verdicts.txt](verdicts.txt) holds the verdict on every closed program of up to
6 nodes that gives a number or unit: 5701 programs with pairs, sums, functions
as values, `if`, `case`, strings and `copy`.

- `bash verdicts.sh --check` recomputes the verdicts from the proofs. It needs
  the compiled `.vo` files.
- `cargo test -p ephapax-typing --test promise_differential` lists the same
  programs again, runs the Rust checker on each, and compares.

The differences known today are in
[rust-disagreements.txt](../../../src/ephapax-typing/tests/rust-disagreements.txt).
The list has to match exactly. A new difference fails the test, and so does a
fix that leaves its entry behind.

| Difference | Up to 6 nodes | Up to 7 nodes (run once, not in CI) |
| --- | --- | --- |
| Rust accepts a program that loses a `let!` value | 0 of 5701 | 0 of 43222 |
| Rust accepts, verdict `Refused` | 0 | 0 |
| Rust rejects, verdict `Typed` | 7 | 108 |

The 7 are all one choice: Rust takes a string parameter for a promise, so a
function has to use it even when the caller made no promise.

What the test cannot see: borrows, regions, effects, recursion, lists, and
anything that needs a larger program. Number negation in Rust
stands for the successor here, since both use up one number.

To rebuild `verdicts.txt` after the list of programs or the judgment changes,
run this from the repository root:

```bash
PROGRAMS=/tmp/programs.txt cargo test -p ephapax-typing --test promise_differential -- --ignored write_programs
```

```bash
bash formal/experiments/promise/verdicts.sh < /tmp/programs.txt > /tmp/verdicts.txt && mv /tmp/verdicts.txt formal/experiments/promise/verdicts.txt
```

## The type Secret

[SECRET.md](SECRET.md) has the same kind of proof for the type `Secret`.

## Running it

Run `bash check.sh` here. It checks both Agda profiles on fresh copies. Each
must accept a `let!` value that is used and reject one that is not.

Agda's `UnsupportedIndexedMatch` warning is turned off. It says that some
functions here may not compute when applied to a cubical transport. That
limits evaluation, not what is proved. All other warnings are errors.
