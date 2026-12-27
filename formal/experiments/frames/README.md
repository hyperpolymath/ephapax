<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->
<!-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell -->
# X3 · Fresh frames after a reachable collision

This is a v2 prototype for M0.04b. It tests a design choice in isolation.
No historical rule changes and no decision on D2 or D13 follow from this run.

## What the old rules allow

See [ReachableExit.v](../../regress/ReachableExit.v). The two closed
Affine core terms differ only in the name bound inside the callback.

```text
(λf. region rv {
  drop (concat (new rv a) (fst (new rv b, f ())))
}) (λ_. region name { 0 })
```

This is schematic core syntax. The Coq term uses de Bruijn indices.
The callback type mentions neither region. It is formed outside the caller,
so its binder is fresh at definition. After substitution the same spelling
can occur under the caller's live region. Both inputs have type unit.

| Step | name = rv | name = other |
| --- | --- | --- |
| Enter caller, allocate twice and invoke callback | Slots 0 and 1 are readable | Same |
| Reduce the callback region | Exits immediately using the caller's name, freeing both slots | Enters and exits its own region |
| Resume caller | Re-entry restores the name alone | Both strings remain live |
| Project and concatenate | Cannot read either operand. No step applies | Concatenates, drops the result and exits with unit |

The failed run reaches the exact M0.04a subterm under a region and drop.
It does not reach the bare configuration at top level. The input heap,
region environment and variable context are empty. Strings are arbitrary.
The theorems are existential about executions because legacy step also
permits echo emission. They do not assert a Linear source example,
surface acceptance, or a compiler or runtime defect.

## The replacement experiment

[FreshFrames.agda](FreshFrames.agda) keeps just the operations needed to
test the region boundary. The outer frame is already active. The example
appends two strings, runs a nested scope, then observes the first two
restored slots. A continuation stores the fresh serial assigned on entry.
Leaving requires that exact serial. Parent serials strictly decrease down
the stack. Allocation appends to the current segment alone.

| Question | Checked statement |
| --- | --- |
| Can a safe state get stuck? | `progress` gives a final state or a successor with step evidence. |
| Does a run retain the frame invariant? | `preserve` and `safety` cover one step and any finite trace. |
| Can another step change the result? | `deterministic` makes the successor unique. |
| Does a finite body return? | `execute` constructs a trace to its local return point. |
| What survives a nested call? | `restore` recovers the exact caller segment, older frames, remaining code and tickets, for any body and name. The supply can advance. |
| Can the two reads fail? | `siblings` constructs a terminating trace with the expected concatenation for any two strings, binder and body. |
| Does the owner matter? | `wrong-ticket` and `wrong-ticket-unsafe` rule out an actual malformed raw state. `no-early-pop` excludes skipping entry. |

Run `bash check.sh` here. Each profile checks a fresh copy and must reject
a deliberately mismatched exit. To replay the historical witness, use
the [M0 instructions](../../regress/M0-P2-CONTRACT.adoc).

The observer reads the final segment. It does not model the destructive
concat, drop, or outer exit. Only unit can return across a boundary in
this fragment. No general escape test, higher-order typing, modality
judgment or cross-prover simulation is implied. The next bridge needs
a typed translation of the callback and a relation between the flat
store and segmented addresses, including the destructive continuation.
