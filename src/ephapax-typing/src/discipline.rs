// SPDX-License-Identifier: MPL-2.0
// Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

//! Dyadic Discipline Rules Reference
//!
//! This module documents the complete set of rules that differ between
//! the affine (`let`) and linear (`let!`) disciplines. It is a human-readable
//! reference, not executable dispatch logic. The rules are enforced inline
//! at each decision point in the type checker via `CtxEntry::demands_consumption()`.
//!
//! When the decision points grow (effects, contracts, generics), this module
//! should be promoted to executable code. Until then, it serves as the single
//! source of truth for "what does each discipline mean?"
//!
//! # The Dyadic Contract
//!
//! Both disciplines coexist per-binding in the same program. The binding form
//! (`let` vs `let!`) selects the discipline. There is no global mode.
//!
//! # Decision Points
//!
//! ## 1. Scope Exit (binding goes out of scope)
//!
//! | Discipline | Rule | Enforced at |
//! |------------|------|-------------|
//! | **Affine** (`let`) | Unconsumed is OK (implicit drop), unless the value carries a promise (§1b) | `check_let` — `PromiseLost` (lib.rs) |
//! | **Linear** (`let!`) | Must be consumed — error if not | `check_let_lin` — `!entry.used` → error (lib.rs) |
//! | **Param** | Follows type: linear types must be consumed | `check_lambda`, `check_case` — `demands_consumption()` (lib.rs) |
//!
//! Note: `let!` enforces consumption for ALL types, not just linear types.
//! Writing `let! x: I32 = 42 in ()` is an error. The programmer opted into
//! exactly-once by choosing `let!`.
//!
//! ## 1b. The promise follows the value
//!
//! `let!` promises that its *value* is used exactly once. A move into a
//! `let` uses up the old name, not the value, so the promise moves too:
//! `let! s = v in let t = s in 0` is `PromiseLost`. A linear parameter
//! makes the same promise.
//!
//! `TypeChecker::carried` lists the must-use bindings whose value can be in
//! the value of the current expression, each with its place there
//! (`Promise::path`). A binding takes them over (`CtxEntry::promises`). A
//! projection or a pattern passes on the promises of the parts it keeps;
//! to leave out a part that has one is `PromiseDiscarded`, also when the
//! type of the part is not linear: `let! n = 5 in (n, 1).1`.
//!
//! The list is cut back when the value has a new owner, or when the result cannot
//! hold it: a type that is not linear, unless the form only passes a value
//! on (`passes_value_on`). A discarded statement or a borrowed temporary
//! that carries a promise is `PromiseDiscarded`.
//!
//! `copy` of a value with a promise is `PromiseCopied`. An index into a list
//! with a promised element is rejected, as the index is not known.
//!
//! ## 1c. The promise goes through a call
//!
//! `Marks` says what a function does with promises: for each place in each
//! parameter, if the body always uses the value there exactly once, and
//! where in the result the value can then be; and which promises the body
//! puts in the result itself. The checker finds the marks from the body, by
//! a check of the body with a promise on the parameter (`promises_kept`,
//! `find_marks`). They stand for the marks on the arrow in
//! `formal/Promise.v`; `Ty::Fun` does not have them.
//!
//! | The function | A promised argument |
//! |--------------|---------------------|
//! | A name of this module or of an import, a lambda, a `let` of one | As its marks say, or `PromiseNotKept` |
//! | Known by its type only (a parameter, a part of a pair, the result of an `if`) | Only a linear argument with the promise on the whole value, or `PromiseToUnknown` |
//! | `extern` | Accepted: the foreign code takes it over |
//!
//! A function with a promise of its own in the result cannot go where only
//! its type is known (`PromiseHidden`). A function with some of its
//! arguments holds their promises. In a recursive type, `Step::Inside`
//! stands for every place from the second level on.
//!
//! `formal/Promise.v` proves the rule for a core language, and
//! `tests/promise_differential.rs` compares this checker with it. Nothing
//! proves this code itself. Several parameters, recursion, type parameters,
//! `extern` and imports are tested, not proved
//! (`ephapax-cli/tests/promise_through_calls.rs`).
//!
//! ## 2. Branch Agreement (if/case arms)
//!
//! | Discipline | Rule | Enforced at |
//! |------------|------|-------------|
//! | **Affine** (`let`) | Branches may disagree — unconsuming branch implicitly drops | `check_branch_agreement` — skips if `!demands_consumption()` (lib.rs) |
//! | **Linear** (`let!`) | Branches MUST agree on consumption | `check_branch_agreement` — error if `used` differs (lib.rs) |
//!
//! ## 3. Region Exit (region scope closes)
//!
//! | Discipline | Rule | Enforced at |
//! |------------|------|-------------|
//! | **Affine** (`let`) | Implicitly dropped — arena frees memory | `check_region` — skips if `!demands_consumption()` (lib.rs) |
//! | **Linear** (`let!`) | Must consume before exit — error if not | `check_region` — `RegionLinearNotConsumed` error (lib.rs) |
//!
//! For non-memory resources (file handles, locks), affine implicit drop
//! may be a resource leak. The `ephapax-linear` `AffineChecker` emits
//! `ImplicitDropWarning` for these cases.
//!
//! ## 4. Pattern Wildcards (match arm discards a value)
//!
//! | Discipline | Rule | Enforced at |
//! |------------|------|-------------|
//! | **Affine** (scrutinee was `let`) | Wildcard over an unrestricted component = implicit drop (OK); over a linear component = error | `check_pattern` — `LinearPatternDiscard` (v2 plan E0) |
//! | **Linear** (scrutinee was `let!`) | Wildcard on linear component = error | `check_pattern` — `LinearPatternDiscard`; case vars use `Param`, so linear types demand consumption via `demands_consumption()` |
//!
//! A duplicate binder in one pattern is rejected (`DuplicatePatternBinder`),
//! and so is a projection (`t.i`, `xs[i]`, `fst`, `snd`) whose unselected
//! components are linear (`LinearProjectionDiscard`): such containers must
//! be destructured.
//!
//! Note: The desugarer generates case variables with `BindingForm::Param`.
//! The discipline check depends on the component TYPE, not the scrutinee's
//! binding form. This is correct: `let` lets you drop the container, but
//! destructured linear components still follow their type's discipline.
//!
//! ## 4b. Reuse, closures and borrows (v2 plan E0)
//!
//! | Rule | Enforced at |
//! |------|-------------|
//! | A second use is an error when `demands_consumption()` holds (any `let!`) or the type is linear (an affine `let` of a linear value is at most once) | `Context::mark_used` via `CtxEntry::forbids_reuse` |
//! | A closure body may not consume a restricted binding it captures (function types are unrestricted, so the closure could run twice) | `check_lambda` — `LinearCaptureConsumed` |
//! | Dereferencing a borrow (or an unrestricted ref) of a linear value is an error | `check_deref` — `CannotMoveOutOfBorrow` |
//! | A borrow cannot be used after its owner is used up, nor the owner used up while the same expression still needs the borrow | `use_loans` and `check_var` — `BorrowOutlivesOwner` |
//! | Products, sums, tuples and lists are linear when any component is (conservative join; D5 may relax it) | `Ty::is_linear` |
//!
//! `TypeChecker::lent` lists the linear bindings that a borrow in the value
//! of the current expression can borrow from, and a binding takes them over
//! (`CtxEntry::loans`). `drop` erases a string, so without this rule a
//! borrow would read a cleared one. The list is conservative: a call, or a
//! closure, that can hold a borrow is taken to hold each one it was given.
//! No mechanised proof covers this rule either.
//!
//! ## 4c. Scoping and shadowing (W0 follow-up)
//!
//! Every binder (`let`, `let!`, lambda parameter, `case` binder, pattern
//! binder, handler-clause parameter) is scoped: `Context::bind_scoped`
//! saves the binding it shadows and `Context::end_scope` removes the inner
//! binding and reinstates the outer one. A shadowed `let!` therefore keeps
//! its consumption obligation, and each scope-exit check (`check_let_lin`,
//! `check_lambda`, `check_case`, `check_match`) inspects its own binding
//! rather than whatever entry now has the same name. Two parameters of one
//! function may not share a name (`DuplicateParameter`).
//!
//! Because a `let!` scope always closes before the enclosing region does,
//! an unconsumed `let!` in a region is reported at its own scope exit as
//! `LinearVariableNotConsumed`; the region-exit check (§3) is a backstop.
//!
//! ## 5. Effect Resume (future — not yet implemented)
//!
//! | Discipline | Rule | Planned enforcement |
//! |------------|------|---------------------|
//! | **Affine** | No restriction on resume mode | Effect handler checks |
//! | **Linear** | One-shot only (`resume(once)`) when continuation captures linear values | Effect handler checks — `resume(multi)` is type error if linear captures |
//!
//! If a handler doesn't call `resume` (discards continuation), the `finally`
//! clause must consume any captured linear values.
//!
//! # The `demands_consumption()` Method
//!
//! All five decision points route through `CtxEntry::demands_consumption()`:
//!
//! ```text
//! BindingForm::LetBang → true   (always — this is the linear contract)
//! BindingForm::Let     → only when the value carries a promise (§1b)
//! BindingForm::Param   → ty.is_linear()  (follows the type)
//! ```
//!
//! This is the single point of truth in the executable code. Everything
//! else in the type checker calls this method and branches on the result.
//!
//! # Correspondence with Formal Artefacts
//!
//! | Rule | EBNF grammar | Coq proof | ephapax-linear checker |
//! |------|-------------|-----------|----------------------|
//! | Scope exit | `grammar/linear.ebnf` §Linear Expressions | `formal/Typing.v` (T_Let, T_LetLin) | `LinearChecker::walk_expr` / `AffineChecker::walk_expr` |
//! | Branch agreement | `grammar/linear.ebnf` §case_expr, §if_expr | `formal/Typing.v` (T_Case) | `check_branch_agreement` in both checkers |
//! | Region exit | `grammar/linear.ebnf` §region_expr | `formal/RegionLinear.idr` (AllLinearsConsumed) | `LinearChecker` region check / `AffineChecker` ImplicitDropWarning |
//! | Wildcards | `grammar/affine.ebnf` §aff_expr (drop permitted) | — | `AffineChecker` allows, `LinearChecker` forbids |
//! | Effect resume | `spec/ephapax-v2-grammar.ebnf` §resume_mode | — (future) | — (future) |
