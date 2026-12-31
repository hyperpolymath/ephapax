<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->
<!-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell -->
# Four proofs about the type Secret

`Secret` is the type for keys, passwords and tokens. Its rules are in
[the proposal](../../../docs/specs/SECRET-TYPE-PROPOSAL.adoc). This experiment
proves four things about a small language with those rules: no secret is lost
silently, a program cannot make one, a secret is erased exactly once and not used
after that, and only an answer of the host or of `Secret.eq` can tell two
secrets apart.

Theory, ungraded. The statements exist twice, in [Secret.agda](Secret.agda)
(the source) and [Secret.v](../../Secret.v), in
[ExactlyOnce.agda](ExactlyOnce.agda) (the source) and
[ExactlyOnce.v](../../ExactlyOnce.v), and in
[Noninterference.agda](Noninterference.agda) (the source) and
[Noninterference.v](../../Noninterference.v). They were matched by hand using the
table below. No machine compares the two. **The Rust compiler is not proved to
follow this model.** Tests connect them, see below.

## The model

The host gives each secret a fresh number. A run records the numbers it erases.
A value holds the numbers of the secrets it owns.

| Rule | In the model |
| --- | --- |
| Only the host gives a secret | `Host` is the only term that makes one |
| Bind it with `let!` | `let` refuses a type that can own a secret |
| Erase it or hand it on, on every path | `let!`, a parameter, a `case` arm and the parts of a pair end used. Branches agree |
| The host only borrows it | `Lend`, on a variable that was not used yet |
| A program can only compare it | `Eq`, on two such variables |
| A function cannot use a secret from outside | Its body sees each outer variable as used |

The answers of the host and of `Secret.eq` are arbitrary. So what is proved
holds for each answer.

## What is proved

| Rocq | Agda | Statement |
| --- | --- | --- |
| `no_secret_lost` | `no-secret-lost` | In a finished run of an accepted closed program, each secret was erased or is still in the result. |
| `all_secrets_erased` | `all-secrets-erased` | If the type of the result cannot own a secret, as for `main`, each secret was erased. |
| `argument_not_lost` | `argument-not-lost` | The same for the secrets in the argument of a function that the host calls. |
| `cannot_make_secret` | `cannot-make-secret` | An accepted closed program that never asks the host for a secret does not have the type `Secret`. |
| `secrets_were_there`, `no_secret_appears` | `secrets-were-there`, `no-secret-appears` | When such a program runs, each secret in its result, also inside a function, was there at the start. A closed one has none. This needs no types. |

Refused, whatever the context: `flexible_refused`, `forgotten_refused`,
`passed_refused`, `other_part_refused`, `one_branch_refused`,
`late_lend_refused`, `captured_refused`, `twice_refused`, `no_conversion`,
`no_reading` and `no_copy`. Accepted: `signs_accepted` and `compares_accepted`.
The Agda names have `-` for `_`.

Two controls, `forgotten_loses` and `passed_loses`, run a refused program and
show that the account does see the loss.

## Erased exactly once, and not used after

This uses the language, the rules and the runs of `Secret.agda`, unchanged. The
main lemma counts. For each secret, what was erased, what the result owns and
what the variables still hold is together what the variables held and what the
host gave.

A careful run is a run with one more demand: a secret that is erased, lent or
compared was not erased before.

| Rocq | Agda | Statement |
| --- | --- | --- |
| `exactly_once` | `exactly-once` | In a finished run of an accepted closed program, each secret was erased once and is not in the result, or was not erased and is in the result once. Nothing else was erased. |
| `erased_exactly_once` | `erased-exactly-once` | If the type of the result cannot own a secret, as for `main`, each secret was erased exactly once. |
| `argument_exactly_once` | `argument-exactly-once` | The same for a function that the host calls with a secret. |
| `never_after` | `never-after` | Each finished run of an accepted closed program is a careful run. |
| `careful_is_run` | `careful-is-run` | A careful run is a run. |
| `balanced` | `balanced` | The main lemma. |

The controls `twice_runs` and `late_runs` run a refused program that erases twice,
or lends after the erase. `twice_not_careful` and `late_not_careful` show that
those programs have no careful run.

## Only an answer can tell two secrets apart

This proof uses the same language and the same rules, but runs with bytes. In
such a run a secret and a string are the same kind of buffer, and `len` reads
the length of any buffer. So only the rules keep a program from reading a
secret.

A trace lists what can be seen from outside, in order: the host gave a secret,
the host answered a number, `Secret.eq` answered, something was erased. Take two
finished runs of one accepted program, where the host may give other bytes.

| Rocq | Agda | Statement |
| --- | --- | --- |
| `noninterference` | `noninterference` | Both runs have the same trace and the same plain result, or the first difference between the traces is an answer of the host or of `Secret.eq`. |
| `same_answers_same_result` | `same-answers-same-result` | With the same trace, the plain result is the same. |
| `no_answer_no_leak` | `no-answer-no-leak` | If one trace has no answer in it, the other trace and the plain result are the same. |
| `secret_argument` | `secret-argument` | `noninterference` for a function that gets a secret with any bytes. |
| `agreement` | `agreement` | The main lemma, for any type. Results are then the same but for the bytes of the secrets in them. |

A plain result has no secret and no function in it.

Two controls. `len_leaks_short` and `len_leaks_long`: the refused program
`len(key())` has the same trace in two runs and gives different results.
`two_keys` and `eq_tells`: an accepted program does tell secrets apart, by the
answer of `Secret.eq`.

## What is not proved

- Time. A trace has no clock, so nothing is said about how long `Secret.eq` or
  the host takes.
- How much an answer tells. Many answers of `Secret.eq` can add up.
- That one run finishes and the other does not. The theorem is about two
  finished runs. The language has no recursion.
- That the runs with bytes and the runs that count secrets are the same runs.
  They share the language and the rules, and no proof connects them.
- That the bytes in memory are zero after an erase. In the model an erase is a
  record, not a write.
- Regions, borrows as values (`let b = &k`), lists, `data`, effects, recursion
  and generic functions are not in the language.
- Nothing is said about a run that stops with a trap or does not finish.
- That the Rust compiler follows the model. It is tested, see below.

## The Rust compiler

`src/ephapax-cli/tests/secret_type.rs` gives the compiler the programs above,
in its own syntax, and more. It gives the same answers.

`src/ephapax-cli/tests/secret_model.rs` compares the two on every small program
of a fixed shape. This is a test. **It does not prove that the compiler follows the
model.**

[SecretCheck.v](../../SecretCheck.v) turns the rules into a program. It is in
Rocq only.

| Statement | Meaning |
| --- | --- |
| `check_exact` | The checker accepts a closed program exactly if the program follows the rules. The program names the types that a checker cannot guess: of a parameter, and of the other side of `inl` and `inr`. |
| `verdict_refused` | The verdict `Refused` means that the program has no type, so it breaks a rule. |
| `verdict_gives` | Any other verdict in the file means that the program follows the rules, and that a run of `Noninterference.v` gives this result and this trace. |

[secret-verdicts.txt](secret-verdicts.txt) holds the verdict on 8734 programs: all
of up to 4 nodes, all bodies of up to 5 nodes after `let! k = key()`, and all of
up to 3 nodes after `let (a, b) = (key(), key())`. They have pairs, sums,
functions, `if`, `case`, strings, `copy`, `drop` and all the operations on secrets.
The list treats `String` and `Secret` as one type. So it also has the programs
that read a secret, or erase a string, and both sides must refuse those.

The test writes each program as Ephapax text and gives it to the whole compiler. A
refusal counts only if it is a type error. What is accepted runs as wasm with
a host that has two different keys. The test compares the result, and the
calls of the host in their order, with the key that each call got. Then,
before the region ends, the host looks for the keys in the memory. None may be
left.

| | In the test | Larger, run once on 2026-12-31, not in CI |
| --- | --- | --- |
| Programs | 8734 | 87281 |
| Both refuse | 8393 | 85576 |
| Both accept, and the runs agree | 300 | 1508 |
| Both accept, and the runs differ | 0 | 0 |
| Only the compiler accepts | 4 | 10 |
| Only the model accepts | 37 | 187 |

The differences are in
[secret-differences.txt](../../../src/ephapax-cli/tests/secret-differences.txt), and
that list has to match exactly.

- *Only the compiler accepts.* All are one case: a function that borrows a secret
  from outside, `fn(x: I32) -> sign(&k)`. The model has no such functions. The
  compiler tracks the loan and refuses a call after the erase, which
  `secret_type.rs` tests. **No proof covers these functions.**
- *Only the model accepts.* These have nothing to do with secrets. The model lets a
  program use a string any number of times, and has no promises for other values.
  The compiler is stricter: no `copy` of a string, no `fst` that throws a string
  away, a string parameter has to be used, and `let!` on a number is a promise too.

What the test cannot see: larger programs, borrows as values, lists, `data`,
effects, recursion, generic functions, the interpreter, and when an erase happens
within a run.

`bash verdicts.sh --check secret` recomputes the verdicts from the proofs. To
rebuild the files after a change, run this from the repository root:

```bash
PROGRAMS=/tmp/programs.txt cargo test -p ephapax-cli --test secret_model -- --ignored write_programs
```

```bash
bash formal/experiments/promise/verdicts.sh secret < /tmp/programs.txt > /tmp/verdicts.txt && mv /tmp/verdicts.txt formal/experiments/promise/secret-verdicts.txt
```

```bash
UPDATE_DIFFERENCES=1 cargo test -p ephapax-cli --test secret_model
```

On 2026-12-31 each of these faults was put into the compiler, one at a time. The
test failed each time. This is not in CI.

| Fault | What the test reports first |
| --- | --- |
| A `let!` value can be used twice | only the compiler accepts |
| A function can use up a secret from outside | only the compiler accepts, and a key is left |
| `let` can bind a secret | only the compiler accepts |
| `fst` can throw a secret away | only the compiler accepts, and a key is left |
| `copy` takes a secret | only the compiler accepts |
| A secret can be lent after its use | only the compiler accepts |
| An erase writes nothing | a key is left |
| `drop` of a pair skips the second part | a key is left |
## Each rule, taken away

On 2026-12-30 each of these changes was made to `Secret.v`, one at a time, to
see that the proofs depend on the rules. This is not in CI.

| Change | The first proof that fails |
| --- | --- |
| `let` can bind a secret | `conservation` |
| `let!` can end unused | `conservation` |
| A parameter can end unused | `bound` |
| Branches can differ | `took_join` |
| `fst` can drop a secret | `conservation` |
| Text has the type `Secret` | `conservation` |
| An erase is not recorded | `conservation` |
| A function can use a secret from outside | `captured_refused`, an example |
| `copy` takes a secret | `no_copy`, an example |
| A secret can be lent after its use | `late_lend_refused`, an example |
| A secret can be used many times | `twice_refused`, an example |

The last four of these protect against a second use, not against a loss. So in
`Secret.v` only an example fails. In `ExactlyOnce.v` a proof fails for each of
the changes, but for the one about text, which was not tried there. The last four
fail in `live_seal`, `balanced`, `run_is_careful` and `balanced`, in that order.

The same for `Noninterference.v`. Each time `agreement` fails.

| Change |
| --- |
| `len` takes a secret |
| The host gives a secret with the type `String` |
| The answer of `Secret.eq` is not in the trace |
| The answer of the host is not in the trace |
| A different answer of the host does not count as a difference |

## Running it

`bash check.sh` checks the Agda files in both profiles. Each must also accept a
program that erases its secret and reject one that does not.
