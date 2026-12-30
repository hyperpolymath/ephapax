<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->
<!-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell -->
# No secret is lost silently, and a program cannot make one

`Secret` is the type for keys, passwords and tokens. Its rules are in
[the proposal](../../../docs/specs/SECRET-TYPE-PROPOSAL.adoc). This experiment
proves two things about a small language with those rules.

Theory, ungraded. The statements exist twice, in [Secret.agda](Secret.agda)
(the source) and [Secret.v](../../Secret.v). They were matched by hand using the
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

## What is not proved

- **At most once.** The theorems say that a secret is not lost. They do not say
  that it is erased only once, or that it is not used after its erase. The rules
  refuse the examples `twice_refused` and `late_lend_refused`, but there is no
  theorem for all programs.
- That nothing but the answers of `Secret.eq` and of the host depends on the
  bytes (noninterference).
- That the bytes in memory are zero after an erase. In the model an erase is a
  record, not a write.
- Regions, borrows as values (`let b = &k`), lists, `data`, effects, recursion
  and generic functions are not in the language.
- Nothing is said about a run that stops with a trap or does not finish.
- The Rust compiler follows the model.

## The Rust compiler

`src/ephapax-cli/tests/secret_type.rs` gives the compiler the programs above,
in its own syntax, and more. It gives the same answers. That is a test of
examples, not a comparison of all small programs as for `let` and `let!`.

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

The last four protect against a second use, not against a loss. So only an
example fails, which is the first gap in the list above.

## Running it

`bash check.sh` checks the Agda files in both profiles. Each must also accept a
program that erases its secret and reject one that does not.
