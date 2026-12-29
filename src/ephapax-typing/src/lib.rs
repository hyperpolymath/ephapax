#![forbid(unsafe_code)]
// SPDX-License-Identifier: MPL-2.0
// Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
// SPDX-FileCopyrightText: 2025-2026 Jonathan D.A. Jewell

//! Ephapax Type Checker (Dyadic Design)
//!
//! Implements the dyadic type system where BOTH qualifiers coexist per-program:
//! - **`let` (affine)**: Values used ≤1 time (can be dropped implicitly)
//! - **`let!` (linear)**: Values used exactly 1 time (must be consumed)
//!
//! The dyadic property is per-binding, not a global mode. `let!` always means
//! exactly-once — there is no flag to weaken it. This matches the formal
//! semantics in Typing.v and the Orthogonality Lemma in RegionLinear.idr.
//!
//! Based on formal/Typing.v
//!
//! See [`discipline`] module for the complete rules reference.

pub mod discipline;
mod mono;

pub use mono::monomorphise;

use ephapax_syntax::{
    BaseTy, BinOp, Decl, Expr, ExprId, ExprKind, ExternItem, Literal, MatchArm, Module, Pattern,
    RegionName, Span, Ty, UnaryOp, Var, Visibility,
};
use smol_str::SmolStr;
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use thiserror::Error;

/// Type checking errors
#[derive(Error, Debug, Clone, PartialEq)]
pub enum TypeError {
    #[error("Linear variable `{0}` used more than once")]
    LinearVariableReused(Var),

    #[error("Linear variable `{0}` not consumed")]
    LinearVariableNotConsumed(Var),

    #[error("Variable `{0}` not found in scope")]
    UnboundVariable(Var),

    #[error("Region `{0}` not active")]
    InactiveRegion(RegionName),

    #[error("Type mismatch: expected {expected:?}, found {found:?}")]
    TypeMismatch { expected: Ty, found: Ty },

    #[error("`==` and `!=` are not defined on type {0:?}: only the scalar types and String have equality")]
    EqualityNotSupported(Ty),

    #[error("Cannot copy linear type {0:?}")]
    CannotCopyLinear(Ty),

    #[error("Cannot drop unrestricted value (not needed)")]
    UnnecessaryDrop,

    #[error("Branch linearity mismatch: both branches must consume same linear variables")]
    BranchLinearityMismatch,

    #[error("Branch linearity mismatch: variable `{var}` is {then_status} in then-branch but {else_status} in else-branch")]
    BranchLinearityMismatchDetailed {
        var: Var,
        then_status: &'static str,
        else_status: &'static str,
    },

    #[error("Value of type {ty:?} escapes region `{region}`")]
    RegionEscape { region: RegionName, ty: Ty },

    #[error("Linear variable `{var}` in region `{region}` not consumed before region exit")]
    RegionLinearNotConsumed { var: Var, region: RegionName },

    #[error("String literal must be allocated with String.new@region(\"...\")")]
    UnallocatedStringLiteral,

    #[error("Type annotation mismatch: declared {declared:?}, but value has type {actual:?}")]
    AnnotationMismatch { declared: Ty, actual: Ty },

    /// The arguments of a constructor do not give the type that the
    /// declaration of its `data` type gives.
    #[error(
        "constructor `{ctor}`: the declaration gives {declared:?}, but the arguments give {actual:?}"
    )]
    ConstructorMismatch {
        ctor: String,
        declared: Ty,
        actual: Ty,
    },

    #[error("Not yet supported in the core type checker: {0}. Use the surface (parse_surface_module → desugar) path instead.")]
    NotYetSupportedInCore(&'static str),

    #[error("Unknown constructor `{0}`")]
    UnknownConstructor(Var),

    #[error("Constructor `{ctor}` expects {expected} field(s), pattern has {got}")]
    ConstructorArityMismatch {
        ctor: Var,
        expected: usize,
        got: usize,
    },

    #[error("Duplicate constructor `{0}` in module")]
    DuplicateConstructor(Var),

    #[error("Non-exhaustive match: missing pattern for `{missing}`")]
    NonExhaustiveMatch { missing: SmolStr },

    #[error("Match expression must have at least one arm")]
    EmptyMatch,

    /// A closure body consumes a linear value captured from the
    /// enclosing scope. Function types are unrestricted, so calling the
    /// closure twice would consume the capture twice (probe `lamcap`).
    #[error("Closure consumes captured linear variable `{0}`; a closure may be called more than once, so it may only borrow a captured linear value")]
    LinearCaptureConsumed(Var),

    /// A call with some of the arguments makes a function value that holds
    /// them. Its type is unrestricted, so two calls would use a linear
    /// argument twice.
    #[error("This call leaves out an argument, so its result is a function that holds a value of type {0:?}. Such a value can be used only once, but the function could be called again. Give all the arguments in one call, or bind the value with `let!` first: the function can then be called only once")]
    LinearArgumentHeld(Ty),

    /// Dereferencing a borrow of a linear value would yield an owned
    /// copy of it while the owner keeps it too.
    #[error("Cannot move a linear value of type {0:?} out of a borrow")]
    CannotMoveOutOfBorrow(Ty),

    /// A pattern wildcard would discard a linear component.
    #[error("Pattern wildcard discards a linear value of type {0:?}; bind it and consume it")]
    LinearPatternDiscard(Ty),

    /// The same name is bound twice by one pattern; the second binding
    /// would shadow (and silently discard) the first.
    #[error("Variable `{0}` is bound more than once in the same pattern")]
    DuplicatePatternBinder(Var),

    /// Two parameters of one function share a name; the second would
    /// shadow the first, hiding its consumption obligation.
    #[error("Parameter `{0}` is declared more than once in the same function")]
    DuplicateParameter(Var),

    /// A call of a generic function leaves one of its type parameters
    /// with no type (nothing in the call fixes it).
    #[error("Cannot infer a type argument of the generic function `{0}` at this call")]
    CannotInferTypeArgument(Var),

    /// A generic function reaches itself with other type arguments than
    /// its own type parameters. Each generic function becomes one copy
    /// for each set of type arguments, and this needs copies without end.
    #[error(
        "Polymorphic recursion: the generic function `{0}` reaches itself with \
         type arguments that are not its own type parameters"
    )]
    PolymorphicRecursion(Var),

    /// The guard of a match arm consumes a binding that can be used one
    /// time. A false guard gives the value to the next arm, so the
    /// binding would be used 2 times.
    #[error("The guard of a match arm consumes `{0}`, which can be used one time. A guard can read or borrow it: a false guard gives the value to the next arm")]
    GuardConsumesLinear(Var),

    /// Type arguments on a name that is not a generic function.
    #[error("`{0}` is not a generic function and cannot take type arguments")]
    NotGeneric(Var),

    /// A constant is used each time its name is used, so its value
    /// cannot have a type that is used 1 time.
    #[error("The constant `{0}` has the linear type {1:?}: a constant can be used many times")]
    LinearConstant(Var, Ty),

    /// 2 declarations of a module give the same name to a function or to
    /// a constant. Each backend finds such a declaration by its name.
    #[error("`{0}` is declared 2 times in the module, as a function or as a constant")]
    DuplicateDefinition(Var),

    /// The value of a constant does not fix its type (`let K = None`).
    #[error("The type of the constant `{0}` is not known from its value: give it a type, as in `let {0}: T = ...`")]
    ConstantTypeUnknown(Var),

    /// `fold` to a type, or `unfold` of a value of a type, that is not a
    /// recursive type (v2 plan rung E9).
    #[error("`fold` and `unfold` need a recursive type, found {0:?}")]
    NotRecursive(Ty),

    /// The number of explicit type arguments is not the number of type
    /// parameters.
    #[error("The generic function `{callee}` has {expected} type parameter(s), but the call gives {got} type argument(s)")]
    TypeArgumentCount {
        callee: Var,
        expected: usize,
        got: usize,
    },

    /// `main` is the entry point: no call gives it type arguments, so no
    /// monomorphic copy of it would exist.
    #[error("`main` is the entry point of a program and cannot have type parameters")]
    GenericMain,

    /// A projection (`t.i` or `xs[i]`) would consume the container and
    /// return one component, discarding unselected linear components.
    #[error(
        "Projection from {0:?} would discard its other linear components; destructure it instead"
    )]
    LinearProjectionDiscard(Ty),

    /// An affine `let` holds a value that came out of a must-use binding
    /// (`let!`, or a linear parameter), and never uses it. The promise
    /// follows the value into its new name.
    #[error("`{binding}` is never used, but it holds the value of `{origin}`, which must be used exactly once. Moving a value into `let` does not cancel that promise, so the value would be silently lost here. Use `{binding}`, or, if you mean to throw the value away, write `drop({binding})` when it is a linear value such as a String")]
    PromiseLost { binding: Var, origin: Var },

    /// A value that must be used exactly once is discarded without being
    /// given a name: as a statement of a block, as a borrowed temporary, or
    /// as the part of a value that a projection or a pattern leaves out.
    #[error("The value of `{origin}` must be used exactly once, but this expression throws it away, so it would be silently lost. Pass it on (to keep every part of a pair or a tuple, take it apart with `let (a, b) = ...`), or, if you mean to throw it away, `drop` it (when it is a linear value such as a String)")]
    PromiseDiscarded { origin: Var },

    /// `copy` of a value that must be used exactly once: there would be two
    /// of it, so one could be lost while the other is used.
    #[error("The value of `{origin}` must be used exactly once, so `copy` cannot make a second one: either copy could then be silently lost. Copy the value before you bind it with `let!`, or use `{origin}` directly")]
    PromiseCopied { origin: Var },

    /// A value that must be used exactly once goes to a parameter that the
    /// function does not always use exactly once.
    #[error("The value of `{origin}` must be used exactly once, but this function does not always use its parameter `{param}`, or every part of it, exactly once, so the value could be silently lost inside the call. Change the function so that it always uses all of `{param}` exactly once, or bind `{origin}` with `let` if it does not have to be used")]
    PromiseNotKept { origin: Var, param: Var },

    /// A value that must be used exactly once goes to a function that is
    /// known by its type only: a function type does not say what the
    /// function does with its argument.
    #[error("The value of `{origin}` must be used exactly once, but this call goes to a function that is known only by its type, and the type does not say whether the function uses its argument. The value could be silently lost inside the call. Call a function by its name, or one that you bound with `let`, so that the compiler can look at its body")]
    PromiseToUnknown { origin: Var },

    /// A function whose result must be used exactly once goes to a place
    /// where only its type is known.
    #[error("The result of this function holds the value of `{origin}`, which must be used exactly once, but a function type cannot say so. Where the function goes from here, its result could be silently lost. Call the function by its name, or bind it with `let`, instead of passing it on")]
    PromiseHidden { origin: Var },

    /// A borrow is used after its owner was used up, or the owner is used
    /// up while the same expression still needs the borrow.
    #[error("`{owner}` is dropped or moved away while something still needs a borrow of it (`&{owner}`), so the borrow would read memory that is gone. Finish with the borrow before you use up `{owner}`")]
    BorrowOutlivesOwner { owner: Var },

    /// Raw variadic `__ffi("sym", ...)` has no formal-core
    /// representation and no sound wasm lowering (v2 plan E1); typed
    /// `extern "abi" { fn ... }` declarations are the only FFI path.
    #[error("Raw `__ffi(\"{0}\", ...)` is not supported: declare the function in a typed `extern \"abi\" {{ fn ... }}` block and call it by name")]
    RawFfiNotSupported(SmolStr),

    // ===== Secrets (docs/specs/SECRET-TYPE-PROPOSAL.adoc) =====
    /// A plain `let` holds a secret.
    #[error("`{0}` is or holds a secret, so bind it with `let!`, not `let`. Then the compiler checks that every path erases it. Try `let! {0} = ...`")]
    SecretNeedsLetBang(Var),

    /// `let! k = ...`, or a parameter, whose secret is not used up.
    #[error("`{0}` is or holds a secret, and it is still there at the end of its scope. Erase it with `Secret.erase({0})` (or `drop({0})`, if it only holds a secret), or hand it on")]
    SecretNotErased(Var),

    /// `(key(); 1)`, or `let _ = key()`.
    #[error("This value is or holds a secret, and it is thrown away here, so nothing shows that it is erased. Bind it with `let! k = ...`, and end with `Secret.erase(k)`")]
    SecretThrownAway,

    /// `f(&key())`
    #[error("This lends a secret that has no name, so nothing can erase it afterwards. Bind it first: `let! k = ...`, then use `&k`, and end with `Secret.erase(k)`")]
    SecretLentUnnamed,

    /// A `String` where a secret is needed.
    #[error("A `String` cannot be used as a `Secret`. A secret comes only from an `extern` function, so that it is never written in the source code")]
    SecretFromString,

    /// A secret where a `String` is needed.
    #[error("A program has no way to read a `Secret` as text. Pass `&k` to an `extern` function that needs the bytes, or compare it with `Secret.eq(&a, &b)`")]
    SecretAsText,

    /// A secret where a borrow of one is needed.
    #[error("Only lend the secret here: write `&k`, not `k`. You still own it afterwards, and erase it yourself")]
    SecretNotLent,

    /// `==` or `!=` on secrets.
    #[error("Compare secrets with `Secret.eq(&a, &b)`, not with `==` or `!=`: it always reads every byte, so its time does not show where two secrets differ")]
    SecretEquality,

    /// `copy` of a secret.
    #[error("A secret cannot be copied: there would be a second one to erase. Lend it with `&k` instead")]
    SecretCopied,

    /// `Secret.erase` of something else.
    #[error("`Secret.erase` needs a secret that you own, but this has type {0:?}. For a list, a pair or a `data` value that holds secrets, use `drop(x)`")]
    SecretEraseOther(Ty),

    /// `Secret.eq` of something else.
    #[error(
        "`Secret.eq` compares two borrowed secrets, `Secret.eq(&a, &b)`, but this has type {0:?}"
    )]
    SecretEqOther(Ty),

    /// A secret, or a borrow of one, goes to an effect handler or comes from
    /// one. Nothing compares the types on the two sides of an effect, so a
    /// handler could take `&k` for a `&String`.
    #[error("A secret cannot go through an effect, and neither can a borrow of one: nothing checks what the other side does with it. Pass it to a function instead")]
    SecretInEffect,

    /// An `extern` function with a parameter that takes a secret.
    #[error("`{function}` is an `extern` function, so it can only borrow a secret: the program must erase it. Declare the parameter as `{param}: &Secret@r`")]
    SecretToExtern { function: Var, param: Var },

    /// An `extern` function with a secret inside its result.
    #[error("The `extern` function `{0}` can give a secret only as its whole result: `fn {0}(...): Secret@r`")]
    SecretInExternResult(Var),

    /// `main` with a secret in its type.
    #[error("`main` cannot take or return a secret: the program must erase it itself")]
    SecretInMain,

    /// An error in the copy of a generic function for some type arguments.
    #[error("The generic function `{copy}` is used with a secret here, but its body does not allow that. {error}")]
    InCopy { copy: Var, error: Box<TypeError> },
}

impl TypeError {
    /// The error that says more, if this one is about a secret.
    fn about_secret(self) -> Self {
        let better = match &self {
            TypeError::TypeMismatch {
                expected: want,
                found: got,
            }
            | TypeError::AnnotationMismatch {
                declared: want,
                actual: got,
            }
            | TypeError::ConstructorMismatch {
                declared: want,
                actual: got,
                ..
            } => secret_clash(want, got),
            TypeError::LinearPatternDiscard(ty) if ty.owns_secret() => {
                Some(TypeError::SecretThrownAway)
            }
            TypeError::CannotCopyLinear(ty) if ty.owns_secret() => Some(TypeError::SecretCopied),
            _ => None,
        };
        better.unwrap_or(self)
    }

    /// The error for the binding `name` of type `ty` that is not used up.
    fn not_consumed(name: &Var, ty: &Ty) -> Self {
        if ty.owns_secret() {
            TypeError::SecretNotErased(name.clone())
        } else {
            TypeError::LinearVariableNotConsumed(name.clone())
        }
    }
}

/// `(where, type, test, error)`: an error if the test holds for the type,
/// which can be known only at the end of the body.
type SecretObligation = (Span, Ty, fn(&Ty) -> bool, TypeError);

/// If the value of a `let` is a name such as `__some`, which the desugarer
/// gives to the fields of a constructor. The `let` is then the variable of
/// a pattern (`| Some(k) => ...`), and not one that the program can write
/// as `let!`. The name has the promise to use the fields once, and the
/// variable takes it over.
fn of_pattern(value: &Expr) -> bool {
    matches!(&value.kind, ExprKind::Var(name) if name.starts_with("__"))
}

/// Where the type `want` and the type `got` differ, if a secret is on one
/// side there.
fn secret_clash(want: &Ty, got: &Ty) -> Option<TypeError> {
    match (want, got) {
        (Ty::Secret(_), Ty::String(_)) => Some(TypeError::SecretFromString),
        (Ty::String(_), Ty::Secret(_)) => Some(TypeError::SecretAsText),
        (Ty::Borrow { inner, .. }, Ty::Secret(_)) => match **inner {
            Ty::Secret(_) => Some(TypeError::SecretNotLent),
            Ty::String(_) => Some(TypeError::SecretAsText),
            _ => None,
        },
        (Ty::Borrow { inner: a, .. }, Ty::Borrow { inner: b, .. }) | (Ty::List(a), Ty::List(b)) => {
            secret_clash(a, b)
        }
        (Ty::Prod { left: a, right: b }, Ty::Prod { left: c, right: d })
        | (Ty::Sum { left: a, right: b }, Ty::Sum { left: c, right: d }) => {
            secret_clash(a, c).or_else(|| secret_clash(b, d))
        }
        _ => None,
    }
}

/// A type error with source location.
///
/// Wraps a [`TypeError`] with the [`Span`] of the expression that caused it,
/// so the LSP and CLI can report the precise location.
#[derive(Debug, Clone, PartialEq)]
pub struct SpannedTypeError {
    /// The underlying type error.
    pub error: TypeError,
    /// Source location of the expression that caused the error.
    pub span: Span,
}

impl fmt::Display for SpannedTypeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.error)
    }
}

impl std::error::Error for SpannedTypeError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.error)
    }
}

/// How a binding was introduced — determines the substructural discipline.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BindingForm {
    /// `let x = ...` — affine discipline: use at most once, implicit drop
    /// OK, unless the value carries a promise ([`CtxEntry::promise`]).
    Let,
    /// `let! x = ...` — linear discipline: use exactly once, no implicit drop.
    LetBang,
    /// Function parameter — linear discipline if type is linear, affine otherwise.
    Param,
}

/// One step from a value to a part of it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Step {
    /// The component of a pair or a tuple with this index.
    Part(usize),
    /// The payload of `inl` (0) or `inr` (1).
    Side(usize),
    /// Some element of a list.
    Element,
    /// Some place inside the value, not known which: a value of a recursive
    /// type has no end of places. It is not a unit value, which is what a
    /// constructor without fields has inside, unless a second `Inside`
    /// follows. No other step follows.
    Inside,
}

/// A must-use binding (`let!`, linear parameter) whose value is in some
/// other value, at `path` from the outside in. An empty path is the value
/// itself. The place matters because a projection keeps one part and
/// discards the others. `fold` and `unfold` add no step.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Promise {
    origin: Var,
    path: Vec<Step>,
    /// For the promise of a function parameter: its [`CtxEntry::id`], and
    /// the place in the argument that the promise was on.
    from: Option<(u64, Vec<Step>)>,
    /// The value is known to be linear, so it can only be where there is
    /// room for a linear value, see [`has_room`].
    linear: bool,
}

impl Promise {
    /// The promise on the same value, now at `path`.
    fn moved(&self, path: Vec<Step>) -> Self {
        Self {
            path,
            ..self.clone()
        }
    }

    /// The promise on the argument `i`, which has type `param`, now held by
    /// the function.
    fn held(&self, i: usize, param: &Ty) -> Self {
        Self {
            linear: self.path.is_empty() && param.is_linear(),
            ..self.moved([&[Step::Part(i)], &self.path[..]].concat())
        }
    }
}

/// A place in an argument where a function keeps a promise: it uses what
/// is there exactly once.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Kept {
    place: Vec<Step>,
    /// The type there is a type variable, so the function can only move
    /// the value as a whole, with every promise inside it.
    whole: bool,
    /// Where in the result the value can be. Empty if the function uses it
    /// for good.
    out: Vec<Vec<Step>>,
}

/// What a function does with promises: the marks on the arrow of its type
/// in `formal/Promise.v`. The checker finds them from the body, because
/// [`Ty::Fun`] has no place for them. A function without marks is known by
/// its type only, see [`Marks::hidden`].
#[derive(Debug, Clone, PartialEq, Eq)]
struct Marks {
    /// The parameters that are still to come are those from `given` on.
    given: usize,
    params: Vec<(Var, Vec<Kept>)>,
    /// The promises in the result that do not come from an argument.
    gives: Vec<Promise>,
    /// The marks of the result, if it is a function.
    result: Option<Arc<Marks>>,
    /// There is no body to look at. An `extern` function takes over what
    /// it gets.
    no_body: bool,
}

impl Marks {
    fn no_body() -> Self {
        Self {
            given: 0,
            params: Vec::new(),
            gives: Vec::new(),
            result: None,
            no_body: true,
        }
    }

    /// Where a promise at `path` in argument `i` can be in the result, or
    /// `None` if the function does not keep that promise.
    fn out(&self, i: usize, path: &[Step]) -> Option<Vec<Vec<Step>>> {
        let kept = &self.params.get(i)?.1;
        if let Some(k) = kept.iter().find(|k| k.place == path) {
            return Some(k.out.clone());
        }
        let k = kept
            .iter()
            .find(|k| k.whole && path.starts_with(&k.place))?;
        let rest = &path[k.place.len()..];
        Some(k.out.iter().map(|o| [o, rest].concat()).collect())
    }

    /// A promise in the result that a caller who knows only the type of the
    /// function would not know about.
    fn hidden(&self) -> Option<&Promise> {
        let inner = || self.result.as_ref().and_then(|m| m.hidden());
        self.gives.first().or_else(inner)
    }
}

/// The result of the check of a function body.
struct Body {
    ty: Ty,
    /// The promises in the value.
    promises: Vec<Promise>,
    marks: Option<Arc<Marks>>,
    /// The [`CtxEntry::id`] of each parameter.
    params: Vec<u64>,
}

impl Body {
    /// Where the promise on `place` of parameter `i` is in the value.
    fn out(&self, i: usize, place: &[Step]) -> Vec<Vec<Step>> {
        let from = (self.params[i], place.to_vec());
        let mut out: Vec<Vec<Step>> = Vec::new();
        for p in &self.promises {
            if p.from.as_ref() == Some(&from) && !out.contains(&p.path) {
                out.push(p.path.clone());
            }
        }
        // Marks are the same when they have the same places, or a function
        // that calls itself and swaps two of them never ends `find_marks`.
        out.sort();
        out
    }

    /// The marks of a function with this body. `kept` has what was found
    /// out about the parts of each parameter.
    fn into_marks(self, params: &[(Var, Ty)], kept: Vec<Vec<Kept>>) -> Marks {
        let kept = kept.into_iter().enumerate().map(|(i, mut kept)| {
            let (name, ty) = &params[i];
            // The rule for a linear parameter: used exactly once.
            if ty.is_linear() && !kept.iter().any(|k| k.place.is_empty()) {
                kept.push(Kept {
                    place: Vec::new(),
                    whole: false,
                    out: self.out(i, &[]),
                });
            }
            (name.clone(), kept)
        });
        let kept = kept.collect();
        // One with a `from` belongs to a parameter, or to a name that a
        // pattern binds. Both are strict in this body only.
        // The id of a binding in the body is another one at each check, and
        // `find_marks` ends when the marks are the same as before.
        let mut gives: Vec<Promise> = Vec::new();
        for p in self.promises.iter().filter(|p| p.from.is_none()) {
            if !gives.contains(p) {
                gives.push(p.clone());
            }
        }
        gives.sort_by(|p, q| (&p.origin, &p.path).cmp(&(&q.origin, &q.path)));
        Marks {
            given: 0,
            params: kept,
            gives,
            result: self.marks,
            no_body: false,
        }
    }
}

/// The binding that a borrow borrows from: its name, and its
/// [`CtxEntry::id`].
type Loan = (Var, u64);

/// Typing context entry
#[derive(Debug, Clone)]
struct CtxEntry {
    ty: Ty,
    used: bool,
    /// How this binding was introduced — `let` (affine) vs `let!` (linear).
    binding_form: BindingForm,
    /// The must-use bindings (`let!`, linear parameter) whose values are in
    /// the value of this binding. The promise to use a value exactly once
    /// belongs to the value, so it follows the value into this binding.
    promises: Vec<Promise>,
    /// The linear bindings that a borrow in the value of this binding can
    /// borrow from.
    loans: Vec<Loan>,
    /// If the value of this binding is a function that is known by more
    /// than its type.
    marks: Option<Arc<Marks>>,
    /// Which region this variable was bound in (None = top-level / no region).
    region: Option<RegionName>,
    /// Identity of this binding occurrence, so a later binding of the
    /// same name (shadowing) is not mistaken for this one.
    id: u64,
}

impl CtxEntry {
    /// Whether this binding demands exactly-once consumption.
    fn demands_consumption(&self) -> bool {
        match self.binding_form {
            BindingForm::LetBang => true,
            BindingForm::Let => !self.promises.is_empty(),
            BindingForm::Param => self.ty.is_linear() || !self.promises.is_empty(),
        }
    }

    /// Whether a second use of this binding is an error.
    ///
    /// Routes through [`CtxEntry::demands_consumption`] (a `let!` of any
    /// type is exactly-once, probes `dup2`/`dup4`), and additionally
    /// forbids reuse of any linear-typed binding: an affine `let` of a
    /// linear value is *at most* once, so it may be dropped but never
    /// duplicated.
    fn forbids_reuse(&self) -> bool {
        self.demands_consumption() || self.ty.is_linear()
    }
}

/// Typing context: tracks variables and their usage
#[derive(Debug, Clone, Default)]
pub struct Context {
    /// Variable bindings: name -> (type, used)
    vars: HashMap<Var, CtxEntry>,
    /// Active regions
    regions: Vec<RegionName>,
    /// Counter for [`CtxEntry::id`]. Every copy of the context shares it, so
    /// that to go back to an earlier copy (as the check of a second branch
    /// does) never gives the id of one binding to another.
    next_id: Arc<AtomicU64>,
    /// The linear bindings that are used up, by [`CtxEntry::id`]: also
    /// those that are shadowed or out of scope.
    used_up: HashSet<u64>,
}

impl Context {
    pub fn new() -> Self {
        Self::default()
    }

    /// Extend context with new binding, tagged with the current region and binding form.
    pub fn extend(&mut self, name: Var, ty: Ty, binding_form: BindingForm) {
        let region = self.regions.last().cloned();
        let id = self.next_id.fetch_add(1, Ordering::Relaxed);
        self.vars.insert(
            name,
            CtxEntry {
                ty,
                used: false,
                binding_form,
                promises: Vec::new(),
                loans: Vec::new(),
                marks: None,
                region,
                id,
            },
        );
    }

    /// Bind `name` for a lexical scope that the caller closes with
    /// [`Context::end_scope`]. Returns the binding it shadows, if any,
    /// which must be handed back to `end_scope` so the outer binding —
    /// and its consumption obligation — is restored when the inner
    /// scope ends. Without this, a shadowed `let!` would be checked
    /// against the inner binding's entry and could leak.
    fn bind_scoped(&mut self, name: Var, ty: Ty, binding_form: BindingForm) -> Option<CtxEntry> {
        let shadowed = self.vars.get(&name).cloned();
        self.extend(name, ty, binding_form);
        shadowed
    }

    /// Record the must-use bindings whose values are in the value of the
    /// binding `name` ([`CtxEntry::promises`]).
    fn set_promises(&mut self, name: &Var, promises: Vec<Promise>) {
        if let Some(entry) = self.vars.get_mut(name) {
            entry.promises = promises;
        }
    }

    /// Record what the function `name` does with promises.
    fn set_marks(&mut self, name: &Var, marks: Option<Arc<Marks>>) {
        if let Some(entry) = self.vars.get_mut(name) {
            entry.marks = marks;
        }
    }

    /// Record what the borrows in the value of the binding `name` can
    /// borrow from ([`CtxEntry::loans`]).
    fn set_loans(&mut self, name: &Var, loans: Vec<Loan>) {
        if let Some(entry) = self.vars.get_mut(name) {
            entry.loans = loans;
        }
    }

    /// Close the scope opened by [`Context::bind_scoped`]: remove the
    /// inner binding of `name` (returned, so its own consumption can be
    /// checked) and reinstate the binding it shadowed. The outer binding
    /// could not be named inside the inner scope, so it is restored
    /// exactly as it was when it was shadowed.
    fn end_scope(&mut self, name: &Var, shadowed: Option<CtxEntry>) -> Option<CtxEntry> {
        let inner = self.vars.remove(name);
        if let Some(outer) = shadowed {
            self.vars.insert(name.clone(), outer);
        }
        inner
    }

    /// Bindings that forbid reuse and are still unused, keyed by name,
    /// with the identity of the binding occurrence.
    fn unused_restricted(&self) -> Vec<(Var, u64)> {
        self.vars
            .iter()
            .filter(|(_, e)| e.forbids_reuse() && !e.used)
            .map(|(n, e)| (n.clone(), e.id))
            .collect()
    }

    /// Look up variable type
    pub fn lookup(&self, name: &Var) -> Option<&Ty> {
        self.vars.get(name).map(|e| &e.ty)
    }

    /// Record a use of the current binding of `name`.
    ///
    /// Returns [`TypeError::UnboundVariable`] if the name is absent, or
    /// [`TypeError::LinearVariableReused`] on a second use of a linear-typed
    /// binding or any binding that demands consumption (including `let!`).
    /// Unrestricted bindings may be used repeatedly.
    pub fn mark_used(&mut self, name: &Var) -> Result<(), TypeError> {
        if let Some(entry) = self.vars.get_mut(name) {
            if entry.forbids_reuse() && entry.used {
                return Err(TypeError::LinearVariableReused(name.clone()));
            }
            entry.used = true;
            if entry.ty.is_linear() {
                self.used_up.insert(entry.id);
            }
            Ok(())
        } else {
            Err(TypeError::UnboundVariable(name.clone()))
        }
    }

    /// Check all bindings that demand consumption have been consumed.
    pub fn check_all_consumed(&self) -> Result<(), TypeError> {
        for (name, entry) in &self.vars {
            if entry.demands_consumption() && !entry.used {
                return Err(TypeError::LinearVariableNotConsumed(name.clone()));
            }
        }
        Ok(())
    }

    /// Enter a new region
    pub fn enter_region(&mut self, name: RegionName) {
        self.regions.push(name);
    }

    /// Exit region
    pub fn exit_region(&mut self) {
        self.regions.pop();
    }

    /// Check if region is active
    pub fn region_active(&self, name: &RegionName) -> bool {
        self.regions.contains(name)
    }

    /// Create a snapshot of the current context for branch checking.
    pub fn snapshot(&self) -> Self {
        self.clone()
    }

    /// A binding that can be used one time, and that is used here but
    /// was not used in `before` (the first one by name, if there are 2).
    fn consumed_since(&self, before: &Context) -> Option<Var> {
        let unused_before = |name: &Var, entry: &CtxEntry| {
            before
                .vars
                .get(name)
                .is_some_and(|old| old.id == entry.id && !old.used)
        };
        self.vars
            .iter()
            .filter(|(name, entry)| {
                entry.forbids_reuse() && entry.used && unused_before(name, entry)
            })
            .map(|(name, _)| name.clone())
            .min()
    }

    /// Check that two contexts agree on linear variable usage.
    pub fn check_branch_agreement(&self, other: &Context) -> Result<(), TypeError> {
        for (name, entry) in &self.vars {
            if !entry.demands_consumption() {
                continue;
            }

            match other.vars.get(name) {
                Some(other_entry) => {
                    if entry.used != other_entry.used {
                        return Err(TypeError::BranchLinearityMismatchDetailed {
                            var: name.clone(),
                            then_status: if entry.used {
                                "consumed"
                            } else {
                                "not consumed"
                            },
                            else_status: if other_entry.used {
                                "consumed"
                            } else {
                                "not consumed"
                            },
                        });
                    }
                }
                None => {
                    return Err(TypeError::BranchLinearityMismatch);
                }
            }
        }

        for (name, entry) in &other.vars {
            if !entry.ty.is_linear() {
                continue;
            }
            if !self.vars.contains_key(name) {
                return Err(TypeError::BranchLinearityMismatch);
            }
        }

        Ok(())
    }

    /// Merge two contexts after branch checking.
    pub fn merge_branches(&mut self, other: &Context) {
        self.used_up.extend(&other.used_up);
        for (name, entry) in &mut self.vars {
            if let Some(other_entry) = other.vars.get(name) {
                entry.used |= other_entry.used;
            }
        }
    }
}

/// Information about a single constructor in a `data` declaration.
///
/// Constructed by [`DataCtorRegistry::populate_from_module`] from each
/// `Decl::Data`. Used by [`TypeChecker::check_pattern`] to resolve
/// `Pattern::Constructor` and build the binary-sum encoding that mirrors
/// `ephapax_desugar::build_sum_type`.
#[derive(Debug, Clone)]
pub struct CtorInfo {
    /// Name of the parent data type (e.g. `"Option"` for `Some`/`None`).
    pub parent: SmolStr,
    /// Type parameters of the parent data type (in declaration order).
    pub type_params: Vec<SmolStr>,
    /// 0-based position of this constructor in the parent's declaration.
    /// Defines the inl/inr nesting depth used by the binary-sum encoding.
    pub position: usize,
    /// Total number of constructors in the parent data type.
    pub total: usize,
    /// Field types in declaration order. Type parameters appear as
    /// `Ty::Var(name)` and are substituted with fresh unifs per use site.
    pub fields: Vec<Ty>,
}

/// Information about a `data` declaration.
#[derive(Debug, Clone)]
pub struct DataInfo {
    /// Name of the data type.
    pub name: SmolStr,
    /// Type parameters (e.g. `[a]` for `Option(a)`).
    pub type_params: Vec<SmolStr>,
    /// Constructor names in declaration order. Defines positions and
    /// the exhaustiveness coverage set.
    pub ctor_names: Vec<SmolStr>,
}

/// Registry mapping constructor → parent and data type → constructors.
///
/// Populated from `Decl::Data` declarations in the module pre-pass
/// before any function body is checked. Used by `check_match` to resolve
/// `Pattern::Constructor` to the right-nested binary-sum encoding that
/// `ephapax-desugar` would produce for surface code.
#[derive(Debug, Clone, Default)]
pub struct DataCtorRegistry {
    ctors: HashMap<SmolStr, CtorInfo>,
    types: HashMap<SmolStr, DataInfo>,
}

impl DataCtorRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn get_ctor(&self, name: &str) -> Option<&CtorInfo> {
        self.ctors.get(name)
    }

    pub fn get_type(&self, name: &str) -> Option<&DataInfo> {
        self.types.get(name)
    }

    /// Register every `Decl::Data` in `module`. Duplicate constructor
    /// names across the module are rejected.
    pub fn populate_from_module(&mut self, module: &Module) -> Result<(), TypeError> {
        for decl in &module.decls {
            if let Decl::Data {
                name,
                type_params,
                constructors,
            } = decl
            {
                let parent: SmolStr = name.as_str().into();
                let total = constructors.len();
                let mut ctor_names = Vec::with_capacity(total);
                for (position, ctor) in constructors.iter().enumerate() {
                    let ctor_name: SmolStr = ctor.name.as_str().into();
                    if self.ctors.contains_key(&ctor_name) {
                        return Err(TypeError::DuplicateConstructor(ctor_name));
                    }
                    self.ctors.insert(
                        ctor_name.clone(),
                        CtorInfo {
                            parent: parent.clone(),
                            type_params: type_params.clone(),
                            position,
                            total,
                            fields: ctor.fields.clone(),
                        },
                    );
                    ctor_names.push(ctor_name);
                }
                self.types.insert(
                    parent.clone(),
                    DataInfo {
                        name: parent,
                        type_params: type_params.clone(),
                        ctor_names,
                    },
                );
            }
        }
        Ok(())
    }
}

/// Substitute multiple type variables at once. Equivalent to chaining
/// `Ty::subst_var` over the substitution map but avoids the O(N·|ty|)
/// repeated traversal — useful when payload types reference several
/// type parameters of the parent data type at once.
fn subst_tys(ty: &Ty, subst: &HashMap<SmolStr, Ty>) -> Ty {
    match ty {
        Ty::Var(v) => subst.get(v).cloned().unwrap_or_else(|| ty.clone()),
        Ty::Base(_) | Ty::Unif(_) => ty.clone(),
        Ty::String(_) | Ty::Secret(_) => ty.clone(),
        Ty::Ref { linearity, inner } => Ty::Ref {
            linearity: *linearity,
            inner: Box::new(subst_tys(inner, subst)),
        },
        Ty::Fun { param, ret } => Ty::Fun {
            param: Box::new(subst_tys(param, subst)),
            ret: Box::new(subst_tys(ret, subst)),
        },
        Ty::Prod { left, right } => Ty::Prod {
            left: Box::new(subst_tys(left, subst)),
            right: Box::new(subst_tys(right, subst)),
        },
        Ty::Sum { left, right } => Ty::Sum {
            left: Box::new(subst_tys(left, subst)),
            right: Box::new(subst_tys(right, subst)),
        },
        Ty::Region { name, inner } => Ty::Region {
            name: name.clone(),
            inner: Box::new(subst_tys(inner, subst)),
        },
        Ty::Borrow { inner, mutable } => Ty::Borrow {
            inner: Box::new(subst_tys(inner, subst)),
            mutable: *mutable,
        },
        Ty::ForAll { var, body } => {
            if subst.contains_key(var) {
                ty.clone() // shadowed by binder
            } else {
                Ty::ForAll {
                    var: var.clone(),
                    body: Box::new(subst_tys(body, subst)),
                }
            }
        }
        // The variable of a recursive type is not a name of the program,
        // so no substitution has it.
        Ty::Mu { var, body } => Ty::Mu {
            var: var.clone(),
            body: Box::new(subst_tys(body, subst)),
        },
        Ty::Effectful {
            param,
            ret,
            effects,
        } => Ty::Effectful {
            param: Box::new(subst_tys(param, subst)),
            ret: Box::new(subst_tys(ret, subst)),
            effects: effects.clone(),
        },
        Ty::List(inner) => Ty::List(Box::new(subst_tys(inner, subst))),
        Ty::Tuple(elems) => Ty::Tuple(elems.iter().map(|t| subst_tys(t, subst)).collect()),
    }
}

/// Build the payload type for a constructor's fields under a substitution.
/// Mirrors `ephapax_desugar::build_payload_type`:
/// - 0 fields → `Unit`
/// - 1 field  → the field's substituted type
/// - N fields → right-nested `Prod`
fn build_payload_ty(fields: &[Ty], subst: &HashMap<SmolStr, Ty>) -> Ty {
    match fields.len() {
        0 => Ty::Base(BaseTy::Unit),
        1 => subst_tys(&fields[0], subst),
        _ => Ty::Prod {
            left: Box::new(subst_tys(&fields[0], subst)),
            right: Box::new(build_payload_ty(&fields[1..], subst)),
        },
    }
}

/// Build the right-nested binary sum of payloads. Mirrors
/// `ephapax_desugar::build_sum_type`: a single-constructor data type
/// has no `Sum` wrapper (its encoding is just the payload).
fn right_nested_sum(payloads: &[Ty]) -> Ty {
    debug_assert!(
        !payloads.is_empty(),
        "data type must have at least one constructor"
    );
    if payloads.len() == 1 {
        payloads[0].clone()
    } else {
        Ty::Sum {
            left: Box::new(payloads[0].clone()),
            right: Box::new(right_nested_sum(&payloads[1..])),
        }
    }
}

// ---------------------------------------------------------------------------
// Maranget-style usefulness for `check_exhaustiveness`.
//
// We model each match as a 1-column pattern matrix and ask: is the row `[_]`
// useful with respect to the matrix? A "yes" witness is a missing case
// (non-exhaustive); a "no" answer means every value is covered.
//
// Specialization grows the column count (one constructor with N args yields
// N sub-columns); default reduction shrinks it. We recover the column's
// nominal data type from the first non-wildcard pattern actually used in
// that column, since `Ty` itself carries no nominal info in this codebase.
// ---------------------------------------------------------------------------

/// Constructor identifier for the usefulness algorithm.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Tag {
    Bool(bool),
    Unit,
    Pair,
    Tuple(usize),
    Data(SmolStr),
    LitI32(i32),
    LitI64(i64),
    /// Float literals compared by bit pattern (NaN matches itself by bits).
    LitF32(u32),
    LitF64(u64),
}

/// A reconstructed pattern showing a missing case.
#[derive(Clone, Debug)]
enum Witness {
    Wildcard,
    Unit,
    Bool(bool),
    Pair(Box<Witness>, Box<Witness>),
    Tuple(Vec<Witness>),
    Ctor { name: SmolStr, args: Vec<Witness> },
    LitI32(i32),
    LitI64(i64),
    LitF32(f32),
    LitF64(f64),
}

fn pretty_witness(w: &Witness) -> String {
    match w {
        Witness::Wildcard => "_".to_string(),
        Witness::Unit => "()".to_string(),
        Witness::Bool(b) => b.to_string(),
        Witness::Pair(a, b) => format!("({}, {})", pretty_witness(a), pretty_witness(b)),
        Witness::Tuple(parts) => {
            let inner: Vec<String> = parts.iter().map(pretty_witness).collect();
            format!("({})", inner.join(", "))
        }
        Witness::Ctor { name, args } => {
            if args.is_empty() {
                name.to_string()
            } else {
                let inner: Vec<String> = args.iter().map(pretty_witness).collect();
                format!("{}({})", name, inner.join(", "))
            }
        }
        Witness::LitI32(n) => n.to_string(),
        Witness::LitI64(n) => n.to_string(),
        Witness::LitF32(f) => f.to_string(),
        Witness::LitF64(f) => f.to_string(),
    }
}

fn reconstruct_witness(tag: &Tag, args: Vec<Witness>) -> Witness {
    match tag {
        Tag::Bool(b) => Witness::Bool(*b),
        Tag::Unit => Witness::Unit,
        Tag::Pair => Witness::Pair(Box::new(args[0].clone()), Box::new(args[1].clone())),
        Tag::Tuple(_) => Witness::Tuple(args),
        Tag::Data(name) => Witness::Ctor {
            name: name.clone(),
            args,
        },
        Tag::LitI32(n) => Witness::LitI32(*n),
        Tag::LitI64(n) => Witness::LitI64(*n),
        Tag::LitF32(bits) => Witness::LitF32(f32::from_bits(*bits)),
        Tag::LitF64(bits) => Witness::LitF64(f64::from_bits(*bits)),
    }
}

fn tag_of_pattern(p: &Pattern) -> Option<Tag> {
    match p {
        Pattern::Wildcard | Pattern::Var(_) => None,
        Pattern::Unit => Some(Tag::Unit),
        Pattern::Pair(_, _) => Some(Tag::Pair),
        Pattern::Tuple(parts) => Some(Tag::Tuple(parts.len())),
        Pattern::Constructor { ctor, .. } => Some(Tag::Data(ctor.clone())),
        Pattern::Literal(Literal::Unit) => Some(Tag::Unit),
        Pattern::Literal(Literal::Bool(b)) => Some(Tag::Bool(*b)),
        Pattern::Literal(Literal::I32(n)) => Some(Tag::LitI32(*n)),
        Pattern::Literal(Literal::I64(n)) => Some(Tag::LitI64(*n)),
        Pattern::Literal(Literal::F32(f)) => Some(Tag::LitF32(f.to_bits())),
        Pattern::Literal(Literal::F64(f)) => Some(Tag::LitF64(f.to_bits())),
        // Unallocated string literals are rejected earlier; treat as no tag.
        Pattern::Literal(Literal::String(_)) => None,
    }
}

fn pattern_matches_tag(p: &Pattern, tag: &Tag) -> bool {
    match (p, tag) {
        (Pattern::Wildcard | Pattern::Var(_), _) => true,
        (Pattern::Unit | Pattern::Literal(Literal::Unit), Tag::Unit) => true,
        (Pattern::Literal(Literal::Bool(a)), Tag::Bool(b)) => a == b,
        (Pattern::Literal(Literal::I32(a)), Tag::LitI32(b)) => a == b,
        (Pattern::Literal(Literal::I64(a)), Tag::LitI64(b)) => a == b,
        (Pattern::Literal(Literal::F32(a)), Tag::LitF32(b)) => a.to_bits() == *b,
        (Pattern::Literal(Literal::F64(a)), Tag::LitF64(b)) => a.to_bits() == *b,
        (Pattern::Pair(_, _), Tag::Pair) => true,
        (Pattern::Tuple(parts), Tag::Tuple(n)) => parts.len() == *n,
        (Pattern::Constructor { ctor, .. }, Tag::Data(name)) => ctor == name,
        _ => false,
    }
}

/// Sub-patterns exposed when a row's head matches `tag`. Wildcard/Var
/// expand to `arity` wildcards; concrete patterns return their args.
fn sub_patterns_for(p: &Pattern, arity: usize) -> Vec<Pattern> {
    match p {
        Pattern::Wildcard | Pattern::Var(_) => vec![Pattern::Wildcard; arity],
        Pattern::Pair(a, b) => vec![(**a).clone(), (**b).clone()],
        Pattern::Tuple(parts) => parts.clone(),
        Pattern::Constructor { args, .. } => args.clone(),
        _ => Vec::new(),
    }
}

/// Specialize the matrix on `tag` with the given constructor arity.
/// Keeps rows whose head matches the tag and any row whose head is a
/// wildcard/var (expanded into `arity` wildcards).
fn specialize_matrix(matrix: &[Vec<Pattern>], tag: &Tag, arity: usize) -> Vec<Vec<Pattern>> {
    let mut out = Vec::with_capacity(matrix.len());
    for row in matrix {
        let head = &row[0];
        if !pattern_matches_tag(head, tag) {
            continue;
        }
        let mut new_row = sub_patterns_for(head, arity);
        new_row.extend(row[1..].iter().cloned());
        out.push(new_row);
    }
    out
}

/// Default matrix: rows whose head pattern is a wildcard/var, with the
/// head column dropped. Concrete-headed rows are discarded.
fn default_matrix(matrix: &[Vec<Pattern>]) -> Vec<Vec<Pattern>> {
    let mut out = Vec::new();
    for row in matrix {
        if matches!(&row[0], Pattern::Wildcard | Pattern::Var(_)) {
            out.push(row[1..].to_vec());
        }
    }
    out
}

/// Recovered nominal/structural type of column 0.
#[derive(Clone, Debug)]
enum ColTy {
    Bool,
    Unit,
    Pair,
    Tuple(usize),
    /// Any constructor name — we look up its parent in the registry to
    /// enumerate the data type's full constructor list.
    Data(SmolStr),
    Other,
}

fn column_type(matrix: &[Vec<Pattern>]) -> ColTy {
    for row in matrix {
        match &row[0] {
            Pattern::Wildcard | Pattern::Var(_) => continue,
            Pattern::Unit => return ColTy::Unit,
            Pattern::Literal(Literal::Unit) => return ColTy::Unit,
            Pattern::Literal(Literal::Bool(_)) => return ColTy::Bool,
            Pattern::Pair(_, _) => return ColTy::Pair,
            Pattern::Tuple(parts) => return ColTy::Tuple(parts.len()),
            Pattern::Constructor { ctor, .. } => return ColTy::Data(ctor.clone()),
            Pattern::Literal(_) => return ColTy::Other,
        }
    }
    ColTy::Other
}

/// If `col` has a finite signature, return `(Tag, arity)` for each
/// constructor in declaration order. Returns `None` for infinite
/// domains (integers, floats, opaque types).
fn complete_signature(col: &ColTy, registry: &DataCtorRegistry) -> Option<Vec<(Tag, usize)>> {
    match col {
        ColTy::Bool => Some(vec![(Tag::Bool(false), 0), (Tag::Bool(true), 0)]),
        ColTy::Unit => Some(vec![(Tag::Unit, 0)]),
        ColTy::Pair => Some(vec![(Tag::Pair, 2)]),
        ColTy::Tuple(n) => Some(vec![(Tag::Tuple(*n), *n)]),
        ColTy::Data(any_ctor) => {
            let ci = registry.get_ctor(any_ctor.as_str())?;
            let di = registry.get_type(ci.parent.as_str())?;
            let mut sigs = Vec::with_capacity(di.ctor_names.len());
            for cname in &di.ctor_names {
                let arity = registry.get_ctor(cname.as_str())?.fields.len();
                sigs.push((Tag::Data(cname.clone()), arity));
            }
            Some(sigs)
        }
        ColTy::Other => None,
    }
}

/// Compute whether the row `[_; num_cols]` is useful with respect to
/// `matrix`. Returns a witness pattern (as a Vec of `num_cols`
/// `Witness` values) when useful, `None` when the matrix already
/// covers every value.
fn is_useful(
    matrix: &[Vec<Pattern>],
    num_cols: usize,
    registry: &DataCtorRegistry,
) -> Option<Vec<Witness>> {
    if num_cols == 0 {
        return if matrix.is_empty() {
            Some(Vec::new())
        } else {
            None
        };
    }

    let col = column_type(matrix);
    let mut used_tags: HashSet<Tag> = HashSet::new();
    for row in matrix {
        if let Some(tag) = tag_of_pattern(&row[0]) {
            used_tags.insert(tag);
        }
    }

    if let Some(sig) = complete_signature(&col, registry) {
        let all_present = sig.iter().all(|(t, _)| used_tags.contains(t));
        if all_present {
            for (tag, arity) in &sig {
                let sub_matrix = specialize_matrix(matrix, tag, *arity);
                let sub_cols = arity + (num_cols - 1);
                if let Some(witness) = is_useful(&sub_matrix, sub_cols, registry) {
                    let head_args = witness[..*arity].to_vec();
                    let tail = witness[*arity..].to_vec();
                    let mut out = Vec::with_capacity(num_cols);
                    out.push(reconstruct_witness(tag, head_args));
                    out.extend(tail);
                    return Some(out);
                }
            }
            None
        } else {
            let (missing_tag, missing_arity) = sig
                .iter()
                .find(|(t, _)| !used_tags.contains(t))
                .expect("not all_present implies a missing tag");
            let default = default_matrix(matrix);
            if let Some(tail_witness) = is_useful(&default, num_cols - 1, registry) {
                let head =
                    reconstruct_witness(missing_tag, vec![Witness::Wildcard; *missing_arity]);
                let mut out = Vec::with_capacity(num_cols);
                out.push(head);
                out.extend(tail_witness);
                return Some(out);
            }
            None
        }
    } else {
        let default = default_matrix(matrix);
        if let Some(tail_witness) = is_useful(&default, num_cols - 1, registry) {
            let mut out = Vec::with_capacity(num_cols);
            out.push(Witness::Wildcard);
            out.extend(tail_witness);
            return Some(out);
        }
        None
    }
}

/// Type checker state
/// The type of every expression the checker visited, by [`ExprId`], with
/// unification variables resolved. Codegen reads it to choose typed
/// instructions and layouts (v2 plan rung E5).
pub type ExprTypes = HashMap<ExprId, Ty>;

/// For each use of a generic function (the [`ExprId`] of the variable
/// node), its type arguments in the order of the type parameters. Inside
/// a generic function they can name its own type parameters.
pub type TypeArgs = HashMap<ExprId, Vec<Ty>>;

/// A use of a generic function in the function body being checked.
#[derive(Clone)]
struct Instantiation {
    id: ExprId,
    span: Span,
    callee: Var,
    /// Fresh unification variables until the body is checked.
    args: Vec<Ty>,
}

#[derive(Clone)]
pub struct TypeChecker {
    ctx: Context,
    /// Type of each checked expression; see [`TypeChecker::expr_types`].
    expr_types: ExprTypes,
    /// The expressions of the function body being checked. Their types
    /// are resolved when the body is checked ([`check_fn`]).
    checked_in_body: Vec<ExprId>,
    /// Uses of generic functions in the body being checked.
    instantiations: Vec<Instantiation>,
    /// The resolved type arguments of every use; see [`TypeArgs`].
    type_args: TypeArgs,
    /// (generic caller, generic callee, type arguments, span of the call):
    /// the input of the polymorphic-recursion check.
    generic_calls: Vec<(Var, Var, Vec<Ty>, Span)>,
    /// Next fresh unification variable ID.
    next_unif: u32,
    wildcard_obligations: Vec<(Span, Ty)>,
    /// What [`TypeChecker::secrets_kept`] looks at.
    secret_obligations: Vec<SecretObligation>,
    /// The must-use bindings whose values can be in the value of the
    /// expression being checked, and where, in the order of their uses. Each form
    /// that gives the value a new owner, or ends its life, cuts the list
    /// back to where it was; see [`TypeChecker::check`].
    carried: Vec<Promise>,
    /// The marks of the function that is the value of the expression just
    /// checked with [`TypeChecker::check_function`].
    marks: Option<Arc<Marks>>,
    /// The next expression to check is the function of a call.
    applied: bool,
    /// The value of the last call is a function that holds an argument of
    /// this linear type, and no promise makes that function a value to use
    /// once.
    holds: Option<Ty>,
    /// The bindings whose marks the check has looked at.
    asked: HashSet<Var>,
    /// For each lambda in the body being checked, the type of its
    /// parameter and the promises that it keeps.
    lambdas: HashMap<ExprId, (Ty, Vec<Kept>)>,
    /// The bindings that a borrow in the value of the expression being
    /// checked can borrow from. Cut back as `carried` is.
    lent: Vec<Loan>,
    /// Every loan that a lambda body being checked has used.
    loans_used: Vec<Loan>,
    /// How many calls of [`TypeChecker::check`] are open.
    depth: usize,
    /// Solved unification variables: id -> type.
    unif_solutions: HashMap<u32, Ty>,
    /// Data declarations visible to the current module.
    /// Populated by `type_check_module_inner` from `Decl::Data` decls
    /// before any function body is checked.
    data_registry: DataCtorRegistry,
}

impl TypeChecker {
    /// Create a new type checker.
    pub fn new() -> Self {
        Self {
            ctx: Context::new(),
            expr_types: ExprTypes::new(),
            checked_in_body: Vec::new(),
            instantiations: Vec::new(),
            type_args: TypeArgs::new(),
            generic_calls: Vec::new(),
            next_unif: 0,
            wildcard_obligations: Vec::new(),
            secret_obligations: Vec::new(),
            carried: Vec::new(),
            marks: None,
            applied: false,
            holds: None,
            asked: HashSet::new(),
            lambdas: HashMap::new(),
            lent: Vec::new(),
            loans_used: Vec::new(),
            depth: 0,
            unif_solutions: HashMap::new(),
            data_registry: DataCtorRegistry::new(),
        }
    }

    /// Access the data-constructor registry — useful for tests and
    /// downstream tooling that wants to inspect resolved constructor
    /// positions without re-walking `Decl::Data`.
    pub fn data_registry(&self) -> &DataCtorRegistry {
        &self.data_registry
    }

    /// Construct a SpannedTypeError at the given span.
    fn at(&self, span: Span, error: TypeError) -> SpannedTypeError {
        let error = error.about_secret();
        SpannedTypeError { error, span }
    }

    /// Generate a fresh unification variable.
    fn fresh_unif(&mut self) -> Ty {
        let id = self.next_unif;
        self.next_unif += 1;
        Ty::Unif(id)
    }

    /// Instantiate a ForAll type by replacing bound variables with fresh
    /// unification variables, which are also returned, outermost first.
    /// Non-ForAll types pass through unchanged.
    fn instantiate(&mut self, mut ty: Ty) -> (Ty, Vec<Ty>) {
        let mut args = Vec::new();
        while let Ty::ForAll { var, body } = ty {
            let fresh = self.fresh_unif();
            ty = body.subst_var(&var, &fresh);
            args.push(fresh);
        }
        (ty, args)
    }

    /// Resolve a type by chasing unification variable solutions.
    fn resolve(&self, ty: &Ty) -> Ty {
        ty.resolve(&self.unif_solutions)
    }

    fn validate_wildcards(&self) -> Result<(), SpannedTypeError> {
        for (span, ty) in &self.wildcard_obligations {
            let resolved = self.resolve(ty);
            if resolved.is_linear() {
                return Err(self.at(*span, TypeError::LinearPatternDiscard(resolved)));
            }
        }
        Ok(())
    }

    /// Unify two types. On success, updates unification solutions.
    /// On failure, returns a TypeMismatch error at the given span.
    fn unify(&mut self, s: Span, a: &Ty, b: &Ty) -> Result<(), SpannedTypeError> {
        let a = self.resolve(a);
        let b = self.resolve(b);

        match (&a, &b) {
            // Same structure — trivially equal
            _ if a == b => Ok(()),

            // Unification variable cases
            (Ty::Unif(id), _) => {
                if b.contains_unif(*id) {
                    return Err(self.at(
                        s,
                        TypeError::TypeMismatch {
                            expected: a,
                            found: b,
                        },
                    ));
                }
                self.unif_solutions.insert(*id, b);
                self.validate_wildcards()
            }
            (_, Ty::Unif(id)) => {
                if a.contains_unif(*id) {
                    return Err(self.at(
                        s,
                        TypeError::TypeMismatch {
                            expected: a,
                            found: b,
                        },
                    ));
                }
                self.unif_solutions.insert(*id, a);
                self.validate_wildcards()
            }

            // Structural cases
            (Ty::Fun { param: p1, ret: r1 }, Ty::Fun { param: p2, ret: r2 }) => {
                self.unify(s, p1, p2)?;
                self.unify(s, r1, r2)
            }
            (
                Ty::Prod {
                    left: l1,
                    right: r1,
                },
                Ty::Prod {
                    left: l2,
                    right: r2,
                },
            ) => {
                self.unify(s, l1, l2)?;
                self.unify(s, r1, r2)
            }
            (
                Ty::Sum {
                    left: l1,
                    right: r1,
                },
                Ty::Sum {
                    left: l2,
                    right: r2,
                },
            ) => {
                self.unify(s, l1, l2)?;
                self.unify(s, r1, r2)
            }
            (
                Ty::Ref {
                    linearity: l1,
                    inner: i1,
                },
                Ty::Ref {
                    linearity: l2,
                    inner: i2,
                },
            ) if l1 == l2 => self.unify(s, i1, i2),
            (
                Ty::Region {
                    name: n1,
                    inner: i1,
                },
                Ty::Region {
                    name: n2,
                    inner: i2,
                },
            ) if n1 == n2 => self.unify(s, i1, i2),
            (
                Ty::Borrow {
                    inner: i1,
                    mutable: m1,
                },
                Ty::Borrow {
                    inner: i2,
                    mutable: m2,
                },
            ) => {
                if m1 != m2 {
                    return Err(self.at(
                        s,
                        TypeError::TypeMismatch {
                            expected: a.clone(),
                            found: b.clone(),
                        },
                    ));
                }
                self.unify(s, i1, i2)
            }
            (Ty::List(i1), Ty::List(i2)) => self.unify(s, i1, i2),
            // 2 recursive types are equal when their bodies are, with one
            // name for the 2 bound variables. A recursive type is not
            // equal to its unfolding (iso-recursive, decision D7).
            (Ty::Mu { var: v1, body: b1 }, Ty::Mu { var: v2, body: b2 }) if v1 == v2 => {
                self.unify(s, b1, b2)
            }
            // The one name is a new one: a body can have a recursive type
            // in it that binds the name of the other variable.
            (Ty::Mu { var: v1, body: b1 }, Ty::Mu { var: v2, body: b2 }) => {
                let fresh = Ty::Var(format!("#{}", self.next_unif).into());
                self.next_unif += 1;
                self.unify(s, &b1.subst_var(v1, &fresh), &b2.subst_var(v2, &fresh))
            }
            (Ty::Tuple(e1), Ty::Tuple(e2)) if e1.len() == e2.len() => {
                for (t1, t2) in e1.iter().zip(e2.iter()) {
                    self.unify(s, t1, t2)?;
                }
                Ok(())
            }

            // Mismatch
            _ => Err(self.at(
                s,
                TypeError::TypeMismatch {
                    expected: a,
                    found: b,
                },
            )),
        }
    }

    /// Type check an expression.
    ///
    /// Errors from sub-expression checks carry the sub-expression's span
    /// (most precise). Errors originating at THIS level carry this
    /// expression's span.
    pub fn check(&mut self, expr: &Expr) -> Result<Ty, SpannedTypeError> {
        let ty = self.check_function(expr)?;
        if self.depth == 0 {
            self.secrets_kept()?;
        }
        // From here on a function is known by its type only.
        if self.depth > 0 {
            if let Some(promise) = self.marks.take().as_ref().and_then(|m| m.hidden()) {
                let origin = promise.origin.clone();
                return Err(self.at(expr.span, TypeError::PromiseHidden { origin }));
            }
        }
        Ok(ty)
    }

    /// [`TypeChecker::check`] for a caller that looks at
    /// [`TypeChecker::marks`], or whose own value is this value.
    fn check_function(&mut self, expr: &Expr) -> Result<Ty, SpannedTypeError> {
        self.marks = None;
        self.holds = None;
        let applied = std::mem::take(&mut self.applied);
        self.depth += 1;
        let mut result = self.check_value(expr);
        self.depth -= 1;
        if !applied && result.is_ok() {
            if let Some(held) = self.holds.take() {
                result = Err(self.at(expr.span, TypeError::LinearArgumentHeld(held)));
            }
        }
        if self.depth == 0 {
            // Nothing is left that could need a borrow in this value.
            self.lent.clear();
        }
        result
    }

    fn check_value(&mut self, expr: &Expr) -> Result<Ty, SpannedTypeError> {
        let mark = self.carried.len();
        let lent_mark = self.lent.len();
        let ty = self.check_kind(expr)?;
        // The result cannot hold a must-use value: whatever this
        // expression consumed, it consumed for good. (A type that is not
        // known yet is taken to hold one.)
        let known = self.resolve(&ty);
        if !may_hold_borrow(&known) {
            self.lent.truncate(lent_mark);
        }
        if !passes_value_on(&expr.kind) {
            if !known.is_linear() && !has_unif(&known) {
                self.carried.truncate(mark);
            }
            // It can hold one, but nothing says where.
            for promise in &mut self.carried[mark..] {
                promise.path.clear();
            }
        }
        self.expr_types.insert(expr.id, ty.clone());
        self.checked_in_body.push(expr.id);
        Ok(ty)
    }

    /// An error if the expression checked since `mark` has a value that
    /// must be used exactly once: the caller discards that value.
    fn no_promise_discarded(&self, s: Span, mark: usize) -> Result<(), SpannedTypeError> {
        match self.carried.get(mark) {
            Some(promise) => Err(self.at(
                s,
                TypeError::PromiseDiscarded {
                    origin: promise.origin.clone(),
                },
            )),
            None => Ok(()),
        }
    }

    /// The value checked since `mark` became a part of a larger value, at
    /// `step`.
    fn put_inside(&mut self, mark: usize, step: Step) {
        for promise in &mut self.carried[mark..] {
            promise.path.insert(0, step);
        }
    }

    /// Of the value checked since `mark`, only the part at `step` is kept,
    /// and `result` is its type. An error if another part has a promise.
    /// A promise on the whole value is met by taking it apart, unless the
    /// part is itself must-use.
    fn keep_part(
        &mut self,
        s: Span,
        mark: usize,
        step: Step,
        result: &Ty,
    ) -> Result<(), SpannedTypeError> {
        let result = self.resolve(result);
        let holds = result.is_linear() || has_unif(&result);
        for mut promise in self.carried.split_off(mark) {
            match promise.path.first() {
                None if !holds => continue,
                None => {}
                // Which element an index selects is not known here.
                Some(first) if *first == step && step != Step::Element => {
                    promise.path.remove(0);
                }
                Some(_) => {
                    let origin = promise.origin;
                    return Err(self.at(s, TypeError::PromiseDiscarded { origin }));
                }
            }
            self.carried.push(promise);
        }
        Ok(())
    }

    /// The error for a binding that ends its scope unused with `promises`
    /// in it. A name that the compiler made is not shown.
    fn promise_lost(
        &self,
        s: Span,
        binding: &Var,
        promises: Vec<Promise>,
    ) -> Option<SpannedTypeError> {
        let origin = promises.into_iter().next()?.origin;
        Some(if binding.starts_with('_') {
            self.at(s, TypeError::PromiseDiscarded { origin })
        } else {
            let binding = binding.clone();
            self.at(s, TypeError::PromiseLost { binding, origin })
        })
    }

    /// The error for a binder of a pattern or of a `case` arm that ends its
    /// scope unused, if it must be used.
    fn binder_unused(&self, s: Span, name: &Var, entry: &CtxEntry) -> Option<SpannedTypeError> {
        if entry.used || !entry.demands_consumption() {
            None
        } else if entry.ty.is_linear() {
            Some(self.at(s, TypeError::not_consumed(name, &self.resolve(&entry.ty))))
        } else {
            self.promise_lost(s, name, entry.promises.clone())
        }
    }

    /// A borrow from each of `loans` is needed here.
    fn use_loans(&mut self, s: Span, loans: &[Loan]) -> Result<(), SpannedTypeError> {
        if let Some((owner, _)) = loans.iter().find(|(_, id)| self.ctx.used_up.contains(id)) {
            let owner = owner.clone();
            return Err(self.at(s, TypeError::BorrowOutlivesOwner { owner }));
        }
        self.lent.extend_from_slice(loans);
        self.loans_used.extend_from_slice(loans);
        Ok(())
    }

    /// Give the binders of `pattern`, which are in the context, the
    /// `promises` of the value that it takes apart.
    fn share_out(
        &mut self,
        s: Span,
        pattern: &Pattern,
        promises: &[Promise],
    ) -> Result<(), SpannedTypeError> {
        for promise in promises {
            for reached in reach(&self.data_registry, pattern, &promise.path) {
                match reached {
                    Reached::Binder(name, rest) => {
                        if let Some(entry) = self.ctx.vars.get_mut(name) {
                            entry.promises.push(promise.moved(rest.to_vec()));
                        }
                    }
                    Reached::Wildcard => {
                        let origin = promise.origin.clone();
                        return Err(self.at(s, TypeError::PromiseDiscarded { origin }));
                    }
                    Reached::Inspected => {}
                }
            }
        }
        Ok(())
    }

    /// The type of every expression checked so far, with unification
    /// variables resolved.
    pub fn expr_types(&self) -> ExprTypes {
        self.expr_types
            .iter()
            .map(|(id, ty)| (*id, self.resolve(ty)))
            .collect()
    }

    /// The type of `expr`, by the form of the expression.
    fn check_kind(&mut self, expr: &Expr) -> Result<Ty, SpannedTypeError> {
        let s = expr.span;
        match &expr.kind {
            ExprKind::Lit(lit) => self.check_lit(s, lit),
            ExprKind::Var(name) => self.check_var(s, expr.id, name),
            ExprKind::TypeApp { name, type_args } => {
                self.check_type_app(s, expr.id, name, type_args)
            }
            ExprKind::StringNew { region, .. } => self.check_string_new(s, region),
            ExprKind::StringConcat { left, right } => self.check_string_concat(s, left, right),
            ExprKind::Let {
                name,
                ty,
                value,
                body,
            } => self.check_let(s, name, ty.as_ref(), value, body),
            ExprKind::Lambda {
                param,
                param_ty,
                body,
            } => self.check_lambda(s, expr.id, param, param_ty, body),
            ExprKind::App { func, arg } => self.check_app(s, func, arg),
            ExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => self.check_if(s, cond, then_branch, else_branch),
            ExprKind::Region { name, body } => self.check_region(s, name, body),
            ExprKind::Borrow { inner, mutable } => self.check_borrow(s, inner, *mutable),
            ExprKind::Drop(inner) => self.check_drop(s, inner),
            ExprKind::Copy(inner) => self.check_copy(s, inner),
            ExprKind::StringLen(inner) => self.check_string_len(s, inner),
            ExprKind::SecretEq { left, right } => self.check_secret_eq(left, right),
            ExprKind::SecretErase(inner) => self.check_secret_erase(s, inner),
            ExprKind::LetLin {
                name,
                ty,
                value,
                body,
            } => self.check_let_lin(s, name, ty.as_ref(), value, body),
            ExprKind::Pair { left, right } => self.check_pair(left, right),
            ExprKind::Fst(inner) => self.check_fst(s, inner),
            ExprKind::Snd(inner) => self.check_snd(s, inner),
            ExprKind::Inl { ty, value } => self.check_inl(s, ty, value),
            ExprKind::Inr { ty, value } => self.check_inr(s, ty, value),
            ExprKind::Case {
                scrutinee,
                left_var,
                left_body,
                right_var,
                right_body,
            } => self.check_case(s, scrutinee, left_var, left_body, right_var, right_body),
            ExprKind::Deref(inner) => self.check_deref(s, inner),
            ExprKind::Block(exprs) => self.check_block(s, exprs),
            ExprKind::BinOp { op, left, right } => self.check_binop(s, *op, left, right),
            ExprKind::UnaryOp { op, operand } => self.check_unaryop(s, *op, operand),
            ExprKind::ListLit(elements) => self.check_list_lit(s, elements),
            ExprKind::ListIndex { list, index } => self.check_list_index(s, list, index),
            ExprKind::TupleLit(elements) => self.check_tuple_lit(s, elements),
            ExprKind::TupleIndex { tuple, index } => self.check_tuple_index(s, tuple, *index),
            ExprKind::FFI { symbol, .. } => self.check_ffi(s, symbol),
            ExprKind::Perform { op, args } => self.check_perform(s, op, args),
            ExprKind::Handle { body, clauses } => self.check_handle(s, body, clauses),
            ExprKind::Match { scrutinee, arms } => self.check_match(s, scrutinee, arms),
            ExprKind::Fold { ty, value } => self.check_fold(s, ty, value),
            ExprKind::Unfold(inner) => self.check_unfold(s, inner),
        }
    }

    /// `fold[ty](value)`: `ty` is a recursive type `mu X. T`, `value` has
    /// the type `T[X := ty]`, and the result has the type `ty`. A type
    /// parameter that the annotation binds (`forall a. mu X. T`) gets the
    /// type that `value` gives it.
    fn check_fold(&mut self, s: Span, ty: &Ty, value: &Expr) -> Result<Ty, SpannedTypeError> {
        let (ty, _) = self.instantiate(ty.clone());
        let Some(unfolded) = ty.unfolded() else {
            return Err(self.at(s, TypeError::NotRecursive(ty)));
        };
        let value_ty = self.check(value)?;
        self.unify(value.span, &unfolded, &value_ty)?;
        Ok(self.resolve(&ty))
    }

    /// `unfold(inner)`: `inner` has a recursive type `mu X. T`, and the
    /// result has the type `T[X := mu X. T]`.
    fn check_unfold(&mut self, s: Span, inner: &Expr) -> Result<Ty, SpannedTypeError> {
        let inner_ty = self.check(inner)?;
        let inner_ty = self.resolve(&inner_ty);
        inner_ty
            .unfolded()
            .ok_or_else(|| self.at(s, TypeError::NotRecursive(inner_ty)))
    }

    fn check_lit(&self, s: Span, lit: &Literal) -> Result<Ty, SpannedTypeError> {
        Ok(match lit {
            Literal::Unit => Ty::Base(BaseTy::Unit),
            Literal::Bool(_) => Ty::Base(BaseTy::Bool),
            Literal::I32(_) => Ty::Base(BaseTy::I32),
            Literal::I64(_) => Ty::Base(BaseTy::I64),
            Literal::F32(_) => Ty::Base(BaseTy::F32),
            Literal::F64(_) => Ty::Base(BaseTy::F64),
            Literal::String(_) => {
                return Err(self.at(s, TypeError::UnallocatedStringLiteral));
            }
        })
    }

    /// The type of the variable `name`, which this marks as used. A generic
    /// function gets fresh type arguments, recorded for the node `id`.
    fn check_var(&mut self, s: Span, id: ExprId, name: &Var) -> Result<Ty, SpannedTypeError> {
        // Also when it has no marks, or is not there: a constant can get
        // them, or its type, in a later round.
        self.asked.insert(name.clone());
        let ty = self
            .ctx
            .lookup(name)
            .ok_or_else(|| self.at(s, TypeError::UnboundVariable(name.clone())))?
            .clone();

        self.ctx.mark_used(name).map_err(|e| self.at(s, e))?;
        if let Some(entry) = self.ctx.vars.get(name) {
            let (id, loans) = (entry.id, entry.loans.clone());
            if entry.ty.is_linear() && self.lent.iter().any(|(_, lender)| *lender == id) {
                let owner = name.clone();
                return Err(self.at(s, TypeError::BorrowOutlivesOwner { owner }));
            }
            if entry.demands_consumption() {
                // A `let` only passes promises on; the others make one.
                let makes_one = match entry.binding_form {
                    BindingForm::LetBang => true,
                    BindingForm::Let => false,
                    BindingForm::Param => entry.ty.is_linear(),
                };
                if makes_one {
                    let is_param = entry.binding_form == BindingForm::Param;
                    self.carried.push(Promise {
                        origin: name.clone(),
                        path: Vec::new(),
                        from: is_param.then(|| (id, Vec::new())),
                        linear: false,
                    });
                }
                self.carried.extend(entry.promises.iter().cloned());
            }
            self.marks = entry.marks.clone();
            if may_hold_borrow(&self.resolve(&ty)) {
                self.use_loans(s, &loans)?;
            }
        }

        // Instantiate ForAll types with fresh unification variables.
        // E.g. `identity : forall T. T -> T` becomes `?0 -> ?0`.
        let (ty, args) = self.instantiate(ty);
        if !args.is_empty() {
            self.instantiations.push(Instantiation {
                id,
                span: s,
                callee: name.clone(),
                args,
            });
        }
        Ok(ty)
    }

    /// `name[type_args]`: the generic function `name` at the type
    /// arguments that the program gives.
    fn check_type_app(
        &mut self,
        s: Span,
        id: ExprId,
        name: &Var,
        type_args: &[Ty],
    ) -> Result<Ty, SpannedTypeError> {
        let ty = self.check_var(s, id, name)?;
        // `check_var` recorded the use if `name` is a generic function.
        let params = match self.instantiations.last() {
            Some(use_) if use_.id == id => use_.args.clone(),
            _ => return Err(self.at(s, TypeError::NotGeneric(name.clone()))),
        };
        if params.len() != type_args.len() {
            return Err(self.at(
                s,
                TypeError::TypeArgumentCount {
                    callee: name.clone(),
                    expected: params.len(),
                    got: type_args.len(),
                },
            ));
        }
        for (param, arg) in params.iter().zip(type_args) {
            self.unify(s, arg, param)?;
        }
        Ok(ty)
    }

    fn check_string_new(&self, s: Span, region: &RegionName) -> Result<Ty, SpannedTypeError> {
        // The wildcard region name `_` is implicitly active everywhere —
        // it stands for the global / data-section pool that holds bare
        // string literals lowered by desugar. Other named regions still
        // require a surrounding `region r { ... }` block.
        if region.as_str() != "_" && !self.ctx.region_active(region) {
            return Err(self.at(s, TypeError::InactiveRegion(region.clone())));
        }
        Ok(Ty::String(region.clone()))
    }

    fn check_string_concat(
        &mut self,
        s: Span,
        left: &Expr,
        right: &Expr,
    ) -> Result<Ty, SpannedTypeError> {
        let left_ty = self.check(left)?;
        let right_ty = self.check(right)?;

        match (&left_ty, &right_ty) {
            (Ty::String(r1), Ty::String(r2)) if r1 == r2 => Ok(Ty::String(r1.clone())),
            (Ty::Secret(_), _) | (_, Ty::Secret(_)) => Err(self.at(s, TypeError::SecretAsText)),
            _ => Err(self.at(
                s,
                TypeError::TypeMismatch {
                    expected: left_ty,
                    found: right_ty,
                },
            )),
        }
    }

    fn check_let(
        &mut self,
        s: Span,
        name: &Var,
        ty_ann: Option<&Ty>,
        value: &Expr,
        body: &Expr,
    ) -> Result<Ty, SpannedTypeError> {
        let mark = self.carried.len();
        let lent_mark = self.lent.len();
        let value_ty = self.check_function(value)?;
        let marks = self.marks.take();
        let loans = self.lent.split_off(lent_mark);
        // The new binding takes over the promises of the value.
        let promises = self.carried.split_off(mark);

        if let Some(declared) = ty_ann {
            // The desugarer gives a constructor the binder `#<name>` and
            // the declared type of its `data` type, which binds the type
            // parameters. A written annotation binds none.
            let declared = &self.instantiate(declared.clone()).0;
            self.unify(s, declared, &value_ty).map_err(|error| {
                if matches!(
                    error.error,
                    TypeError::LinearPatternDiscard(_) | TypeError::SecretThrownAway
                ) {
                    return error;
                }
                let actual = self.resolve(&value_ty);
                let error = match name.strip_prefix('#') {
                    Some(ctor) => TypeError::ConstructorMismatch {
                        ctor: ctor.into(),
                        declared: self.resolve(declared),
                        actual,
                    },
                    None => TypeError::AnnotationMismatch {
                        declared: declared.clone(),
                        actual,
                    },
                };
                self.at(s, error)
            })?;
        }

        let resolved_ty = if ty_ann.is_some() {
            self.resolve(&value_ty)
        } else {
            value_ty
        };

        if name == "_" {
            // `a; b` too.
            self.no_secret(value.span, &resolved_ty, TypeError::SecretThrownAway);
        } else if !name.starts_with('#') && !of_pattern(value) {
            // The name `#<constructor>` is the whole body of its `let`.
            let error = TypeError::SecretNeedsLetBang(name.clone());
            self.no_secret(s, &resolved_ty, error);
        }
        let shadowed = self
            .ctx
            .bind_scoped(name.clone(), resolved_ty, BindingForm::Let);
        self.ctx.set_promises(name, promises);
        self.ctx.set_loans(name, loans);
        self.ctx.set_marks(name, marks);
        let body_ty = self.check_function(body);
        let entry = self.ctx.end_scope(name, shadowed);
        let body_ty = body_ty?;

        // `let` is AFFINE — unconsumed bindings are allowed (implicit
        // drop), but not when that would lose a value that was promised
        // to be used exactly once.
        if let Some(entry) = entry.filter(|e| !e.used) {
            // `a; b` is `let _ = a in b`: the program names no binding.
            let at = if name == "_" { value.span } else { s };
            if let Some(error) = self.promise_lost(at, name, entry.promises) {
                return Err(error);
            }
        }
        Ok(body_ty)
    }

    fn check_lambda(
        &mut self,
        s: Span,
        id: ExprId,
        param: &Var,
        param_ty: &Ty,
        body: &Expr,
    ) -> Result<Ty, SpannedTypeError> {
        let known = self.resolve(param_ty);
        let kept = match self.lambdas.get(&id) {
            Some((ty, kept)) if *ty == known => kept.clone(),
            _ => {
                // First without a promise, which fills `lambdas` for the
                // lambdas in the body. The search below then goes through
                // each of them once, also when their bodies refuse it.
                self.attempt(|tc| tc.lambda_body(s, param, param_ty, body, &[]).map(drop))?;
                self.promises_kept(&known, 0, |tc, on| {
                    tc.lambda_body(s, param, param_ty, body, on)
                })
            }
        };
        let body = self.lambda_body(s, param, param_ty, body, &[])?;
        // Only when the body is right: the search for `kept` takes any
        // error in it for a promise that is not kept.
        self.lambdas.insert(id, (known.clone(), kept.clone()));
        let ret = Box::new(body.ty.clone());
        self.marks = Some(Arc::new(
            body.into_marks(&[(param.clone(), known)], vec![kept]),
        ));
        Ok(Ty::Fun {
            param: Box::new(param_ty.clone()),
            ret,
        })
    }

    /// The places in parameter `i`, which has type `ty`, where a function
    /// keeps a promise. `body` checks the function body with a promise on
    /// each of the given places of that parameter. The place `[]` of a
    /// linear parameter always has one, and is not in the result if the
    /// function has nothing more to look at.
    fn promises_kept(
        &mut self,
        ty: &Ty,
        i: usize,
        mut body: impl FnMut(&mut Self, &[Vec<Step>]) -> Result<Body, SpannedTypeError>,
    ) -> Vec<Kept> {
        let mut all = places(ty);
        if ty.is_linear() {
            all.retain(|(place, _)| !place.is_empty());
        }
        let mut look = |tc: &mut Self, at: &[(Vec<Step>, bool)]| -> Option<Vec<Kept>> {
            let on: Vec<_> = at.iter().map(|(place, _)| place.clone()).collect();
            let body = tc.attempt(|tc| body(tc, &on)).ok()?;
            let kept = |(place, whole): &(Vec<Step>, bool)| Kept {
                place: place.clone(),
                whole: *whole,
                out: body.out(i, place),
            };
            Some(at.iter().map(kept).collect())
        };
        if all.is_empty() {
            return Vec::new();
        }
        // A promise is kept or not, whatever other promises there are.
        match look(self, &all) {
            Some(kept) => kept,
            None if all.len() == 1 => Vec::new(),
            None => all
                .iter()
                .filter_map(|one| look(self, std::slice::from_ref(one)))
                .flatten()
                .collect(),
        }
    }

    /// Run `check`, then forget everything about it but its result.
    fn attempt<T>(&mut self, check: impl FnOnce(&mut Self) -> T) -> T {
        let ctx = self.ctx.clone();
        let carried = self.carried.clone();
        let lent = self.lent.clone();
        let loans_used = self.loans_used.clone();
        let unif_solutions = self.unif_solutions.clone();
        let wildcard_obligations = self.wildcard_obligations.clone();
        let next_unif = self.next_unif;
        let checked_in_body = self.checked_in_body.len();
        let secret_obligations = self.secret_obligations.clone();
        let instantiations = self.instantiations.clone();
        let result = check(self);
        self.ctx = ctx;
        self.carried = carried;
        self.lent = lent;
        self.loans_used = loans_used;
        self.unif_solutions = unif_solutions;
        self.wildcard_obligations = wildcard_obligations;
        self.next_unif = next_unif;
        self.checked_in_body.truncate(checked_in_body);
        self.secret_obligations = secret_obligations;
        self.instantiations = instantiations;
        self.marks = None;
        result
    }

    /// Put a promise on each place of `on` in the parameter `name`.
    /// Returns the [`CtxEntry::id`] of the parameter.
    fn promise_param(&mut self, name: &Var, on: &[Vec<Step>]) -> u64 {
        let id = self.ctx.vars[name].id;
        let promise = |place: &Vec<Step>| Promise {
            origin: name.clone(),
            path: place.clone(),
            from: Some((id, place.clone())),
            linear: false,
        };
        self.ctx
            .set_promises(name, on.iter().map(promise).collect());
        id
    }

    /// Check the body of a lambda with a promise on each place of `on` in
    /// its parameter.
    fn lambda_body(
        &mut self,
        s: Span,
        param: &Var,
        param_ty: &Ty,
        body: &Expr,
        on: &[Vec<Step>],
    ) -> Result<Body, SpannedTypeError> {
        // Restricted (linear / `let!`) outer bindings not yet consumed.
        // A function type is unrestricted, so the closure body must not
        // consume any of them: each call would consume it again.
        let captured_before = self.ctx.unused_restricted();

        let shadowed = self
            .ctx
            .bind_scoped(param.clone(), param_ty.clone(), BindingForm::Param);
        let (used_mark, lent_mark) = (self.loans_used.len(), self.lent.len());
        let first_local = self.ctx.next_id.load(Ordering::Relaxed) - 1;
        let id = self.promise_param(param, on);
        let mark = self.carried.len();
        let body_ty = self.check_function(body)?;
        let marks = self.marks.take();
        let promises = self.carried.split_off(mark);
        // The closure needs, at each call, every borrow of a captured
        // binding that its body uses. The parameter and the bindings in the
        // body are new at each call.
        self.lent.truncate(lent_mark);
        let captured = self.loans_used.drain(used_mark..);
        let captured: Vec<Loan> = captured.filter(|(_, id)| *id < first_local).collect();
        self.lent.extend_from_slice(&captured);
        self.loans_used.extend(captured);

        if let Some(entry) = self.ctx.end_scope(param, shadowed) {
            if entry.demands_consumption() && !entry.used {
                return Err(self.at(s, TypeError::not_consumed(param, &self.resolve(&entry.ty))));
            }
        }

        // Inner bindings of the body have been scoped out, so every
        // captured name now resolves to its outer binding again — a
        // capture consumed and then shadowed inside the body is caught.
        for (name, id) in &captured_before {
            if name == param {
                continue;
            }
            if let Some(entry) = self.ctx.vars.get(name) {
                if entry.id == *id && entry.used {
                    return Err(self.at(s, TypeError::LinearCaptureConsumed(name.clone())));
                }
            }
        }

        Ok(Body {
            promises: at_known_places(&self.resolve(&body_ty), &promises),
            ty: body_ty,
            marks,
            params: vec![id],
        })
    }

    fn check_app(&mut self, s: Span, func: &Expr, arg: &Expr) -> Result<Ty, SpannedTypeError> {
        let mark = self.carried.len();
        self.applied = true;
        let func_ty = self.check_function(func)?;
        let holds = self.holds.take();
        let marks = self.marks.take();
        // A function with some of its arguments holds their promises: the
        // promises of argument `i` are at `Part(i)`. The call meets a
        // promise on the function itself.
        let mut held = self.carried.split_off(mark);
        held.retain(|p| !p.path.is_empty());
        let arg_ty = self.check(arg)?;
        let given = self.carried.split_off(mark);

        // Resolve func_ty in case it's a unification variable
        let func_ty = self.resolve(&func_ty);

        let Ty::Fun { param, ret } = func_ty else {
            return Err(self.at(
                s,
                TypeError::TypeMismatch {
                    expected: Ty::Fun {
                        param: Box::new(arg_ty.clone()),
                        ret: Box::new(Ty::Base(BaseTy::Unit)),
                    },
                    found: func_ty,
                },
            ));
        };
        self.unify(s, &param, &arg_ty)?;
        let ret = self.resolve(&ret);
        let param = self.resolve(&param);
        let given = at_known_places(&param, &given);
        let mark = self.carried.len();
        let partial = match &marks {
            Some(marks) if !marks.no_body => marks.given + 1 < marks.params.len(),
            _ => matches!(ret, Ty::Fun { .. }),
        };
        match marks {
            Some(marks) if !marks.no_body => {
                self.pass_promises(s, func, &self.resolve(&param), marks, held, given)?
            }
            marks => self.pass_unseen(s, &param, &ret, marks, held, given)?,
        }
        let result = self.carried.split_off(mark);
        if partial && result.is_empty() {
            self.holds = holds.or_else(|| param.is_linear().then_some(param));
        }
        self.carried.extend(at_known_places(&ret, &result));
        Ok(ret)
    }

    /// The promises of a call of the function `func` with `marks`: `given`
    /// are those on its next argument, `held` those on the arguments that
    /// it already has.
    fn pass_promises(
        &mut self,
        s: Span,
        func: &Expr,
        param: &Ty,
        marks: Arc<Marks>,
        mut held: Vec<Promise>,
        given: Vec<Promise>,
    ) -> Result<(), SpannedTypeError> {
        let i = marks.given;
        for promise in given {
            if marks.out(i, &promise.path).is_none() {
                let origin = promise.origin;
                let error = match marks.params.get(i) {
                    Some((param, _)) => {
                        let param = param.clone();
                        TypeError::PromiseNotKept { origin, param }
                    }
                    None => TypeError::PromiseToUnknown { origin },
                };
                return Err(self.at(s, error));
            }
            held.push(promise.held(i, param));
        }
        if i + 1 < marks.params.len() {
            self.carried.extend(held);
            self.marks = Some(Arc::new(Marks {
                given: i + 1,
                ..(*marks).clone()
            }));
            return Ok(());
        }
        for promise in held {
            if let Some((Step::Part(i), rest)) = promise.path.split_first() {
                for path in marks.out(*i, rest).unwrap_or_default() {
                    self.carried.push(promise.moved(path));
                }
            }
        }
        // The names in the body of a function mean nothing to its caller.
        let name = called(func).map(|name| Var::from(format!("{name}()")));
        for promise in &marks.gives {
            let origin = name.clone().unwrap_or_else(|| promise.origin.clone());
            self.carried.push(Promise {
                origin,
                path: promise.path.clone(),
                from: None,
                linear: false,
            });
        }
        self.marks = marks.result.clone();
        Ok(())
    }

    /// [`TypeChecker::pass_promises`] for a function whose body is not
    /// known. Such a function uses a linear argument exactly once, but it
    /// can lose a part of it, and any argument that is not linear.
    fn pass_unseen(
        &mut self,
        s: Span,
        param: &Ty,
        ret: &Ty,
        marks: Option<Arc<Marks>>,
        held: Vec<Promise>,
        given: Vec<Promise>,
    ) -> Result<(), SpannedTypeError> {
        let param = self.resolve(param);
        let linear = param.is_linear();
        if marks.is_none() {
            if let Some(promise) = given.iter().find(|p| !linear || !p.path.is_empty()) {
                let origin = promise.origin.clone();
                return Err(self.at(s, TypeError::PromiseToUnknown { origin }));
            }
        }
        if matches!(ret, Ty::Fun { .. }) {
            // The call goes on: the function holds this argument too.
            self.carried.extend(held);
            self.carried.extend(given.iter().map(|p| p.held(0, &param)));
        } else if marks.is_none() || ret.is_linear() || has_unif(ret) {
            // Each value can be in the result, at any place that has room:
            // nothing says which argument the function gives back. (An
            // `extern` function keeps them, unless its result is linear.)
            let given: Vec<_> = given.iter().map(|p| p.held(0, &param)).collect();
            for promise in given.iter().chain(&held) {
                let room = if promise.linear {
                    has_room
                } else {
                    |_: &Ty| true
                };
                for (path, _) in places_for(ret, room) {
                    self.carried.push(promise.moved(path));
                }
            }
        }
        // What is known of an `extern` function holds for all of its
        // arguments.
        self.marks = marks.filter(|_| matches!(ret, Ty::Fun { .. }));
        Ok(())
    }

    fn check_if(
        &mut self,
        s: Span,
        cond: &Expr,
        then_branch: &Expr,
        else_branch: &Expr,
    ) -> Result<Ty, SpannedTypeError> {
        let mark = self.carried.len();
        let cond_ty = self.check(cond)?;
        self.carried.truncate(mark);

        if cond_ty != Ty::Base(BaseTy::Bool) {
            return Err(self.at(
                s,
                TypeError::TypeMismatch {
                    expected: Ty::Base(BaseTy::Bool),
                    found: cond_ty,
                },
            ));
        }

        let ctx_after_cond = self.ctx.snapshot();

        // Only one branch runs, so a borrow in the value of one is not
        // needed while the other runs.
        let lent_mark = self.lent.len();
        let then_ty = self.check(then_branch)?;
        let then_loans = self.lent.split_off(lent_mark);
        let ctx_after_then = self.ctx.snapshot();

        self.ctx = ctx_after_cond;

        let else_ty = self.check(else_branch)?;
        self.lent.extend(then_loans);
        let ctx_after_else = self.ctx.snapshot();

        self.unify(s, &then_ty, &else_ty)?;

        ctx_after_then
            .check_branch_agreement(&ctx_after_else)
            .map_err(|e| self.at(s, e))?;

        self.ctx = ctx_after_then;
        self.ctx.merge_branches(&ctx_after_else);

        Ok(self.resolve(&then_ty))
    }

    /// Type check a region block: `region r: { body }`
    ///
    /// Implements the region-linear fusion rules:
    /// 1. **NoRegionInType**: Return type must NOT reference region `r`.
    /// 2. **AllLinearsConsumed**: Linear variables bound in `r` must be consumed.
    /// 3. **Region Safety**: After exit, region is no longer active.
    fn check_region(
        &mut self,
        s: Span,
        name: &RegionName,
        body: &Expr,
    ) -> Result<Ty, SpannedTypeError> {
        self.ctx.enter_region(name.clone());

        let body_ty = self.check(body)?;

        // Rule 1: NoRegionInType
        if body_ty.references_region(name) {
            self.ctx.exit_region();
            return Err(self.at(
                s,
                TypeError::RegionEscape {
                    region: name.clone(),
                    ty: body_ty,
                },
            ));
        }

        // Rule 2: AllLinearsConsumed
        for (var_name, entry) in &self.ctx.vars {
            if entry.region.as_ref() != Some(name) {
                continue;
            }
            if entry.demands_consumption() && !entry.used {
                let var = var_name.clone();
                let region = name.clone();
                self.ctx.exit_region();
                return Err(self.at(s, TypeError::RegionLinearNotConsumed { var, region }));
            }
        }

        // Rule 3: Region Safety
        self.ctx.exit_region();

        Ok(body_ty)
    }

    fn check_borrow(
        &mut self,
        s: Span,
        inner: &Expr,
        mutable: bool,
    ) -> Result<Ty, SpannedTypeError> {
        match &inner.kind {
            ExprKind::Var(name) => {
                self.asked.insert(name.clone());
                let ty = self
                    .ctx
                    .lookup(name)
                    .ok_or_else(|| self.at(s, TypeError::UnboundVariable(name.clone())))?
                    .clone();
                if let Some(entry) = self.ctx.vars.get(name) {
                    let mut loans = entry.loans.clone();
                    if self.resolve(&ty).is_linear() {
                        loans.push((name.clone(), entry.id));
                    }
                    self.use_loans(s, &loans)?;
                }
                Ok(Ty::Borrow {
                    inner: Box::new(ty),
                    mutable,
                })
            }
            _ => {
                // The owner of a borrowed temporary has no name, so
                // nothing can use the value after the borrow.
                let mark = self.carried.len();
                let inner_ty = self.check(inner)?;
                self.no_promise_discarded(inner.span, mark)?;
                self.no_secret(inner.span, &inner_ty, TypeError::SecretLentUnnamed);
                Ok(Ty::Borrow {
                    inner: Box::new(inner_ty),
                    mutable,
                })
            }
        }
    }

    fn check_drop(&mut self, s: Span, inner: &Expr) -> Result<Ty, SpannedTypeError> {
        let inner_ty = self.check(inner)?;

        if !inner_ty.is_linear() {
            return Err(self.at(s, TypeError::UnnecessaryDrop));
        }

        Ok(Ty::Base(BaseTy::Unit))
    }

    fn check_copy(&mut self, s: Span, inner: &Expr) -> Result<Ty, SpannedTypeError> {
        let mark = self.carried.len();
        let inner_ty = self.check(inner)?;

        if inner_ty.is_linear() {
            return Err(self.at(s, TypeError::CannotCopyLinear(inner_ty)));
        }
        if let Some(promise) = self.carried.get(mark) {
            let origin = promise.origin.clone();
            return Err(self.at(s, TypeError::PromiseCopied { origin }));
        }

        Ok(Ty::Prod {
            left: Box::new(inner_ty.clone()),
            right: Box::new(inner_ty),
        })
    }

    /// An error if `ty` owns a secret, when the types of this body are
    /// known: see [`TypeChecker::secrets_kept`].
    fn no_secret(&mut self, s: Span, ty: &Ty, error: TypeError) {
        self.secret_obligations
            .push((s, ty.clone(), Ty::owns_secret, error));
    }

    /// An error if `ty`, the type of a value that goes through an effect,
    /// has a secret anywhere, also in a borrow or a function.
    fn no_secret_in_effect(&mut self, s: Span, ty: &Ty) {
        self.secret_obligations.push((
            s,
            ty.clone(),
            Ty::mentions_secret,
            TypeError::SecretInEffect,
        ));
    }

    /// The end of a body: the first of [`TypeChecker::no_secret`] that does
    /// not hold.
    fn secrets_kept(&mut self) -> Result<(), SpannedTypeError> {
        for (span, ty, test, error) in std::mem::take(&mut self.secret_obligations) {
            if test(&self.resolve(&ty)) {
                return Err(self.at(span, error));
            }
        }
        Ok(())
    }

    /// `Secret.eq(&a, &b)`. The two secrets can be of different regions.
    fn check_secret_eq(&mut self, left: &Expr, right: &Expr) -> Result<Ty, SpannedTypeError> {
        for side in [left, right] {
            let ty = self.check(side)?;
            let ty = self.resolve(&ty);
            match &ty {
                Ty::Borrow { inner, .. } if matches!(**inner, Ty::Secret(_)) => {}
                Ty::Secret(_) => return Err(self.at(side.span, TypeError::SecretNotLent)),
                _ => return Err(self.at(side.span, TypeError::SecretEqOther(ty))),
            }
        }
        Ok(Ty::Base(BaseTy::Bool))
    }

    /// `Secret.erase(a)`
    fn check_secret_erase(&mut self, s: Span, inner: &Expr) -> Result<Ty, SpannedTypeError> {
        let ty = self.check(inner)?;
        match self.resolve(&ty) {
            Ty::Secret(_) => Ok(Ty::Base(BaseTy::Unit)),
            other => Err(self.at(s, TypeError::SecretEraseOther(other))),
        }
    }

    fn check_string_len(&mut self, s: Span, inner: &Expr) -> Result<Ty, SpannedTypeError> {
        let inner_ty = self.check(inner)?;

        let read = match &inner_ty {
            Ty::Borrow { inner, .. } => inner,
            other => other,
        };
        if let Ty::Secret(_) = read {
            return Err(self.at(s, TypeError::SecretAsText));
        }
        match inner_ty {
            Ty::String(_) => Ok(Ty::Base(BaseTy::I32)),
            Ty::Borrow {
                inner: ref boxed, ..
            } => match boxed.as_ref() {
                Ty::String(_) => Ok(Ty::Base(BaseTy::I32)),
                _ => Err(self.at(
                    s,
                    TypeError::TypeMismatch {
                        expected: Ty::String("_".into()),
                        found: inner_ty,
                    },
                )),
            },
            _ => Err(self.at(
                s,
                TypeError::TypeMismatch {
                    expected: Ty::String("_".into()),
                    found: inner_ty,
                },
            )),
        }
    }

    fn check_let_lin(
        &mut self,
        s: Span,
        name: &Var,
        ty_ann: Option<&Ty>,
        value: &Expr,
        body: &Expr,
    ) -> Result<Ty, SpannedTypeError> {
        let mark = self.carried.len();
        let lent_mark = self.lent.len();
        let value_ty = self.check_function(value)?;
        let marks = self.marks.take();
        let loans = self.lent.split_off(lent_mark);
        // `let!` makes the promise anew, under its own name. The promises
        // on parts of the value stay: `let!` can be met by a projection.
        let mut promises = self.carried.split_off(mark);
        promises.retain(|p| !p.path.is_empty());

        if let Some(declared) = ty_ann {
            if *declared != value_ty {
                return Err(self.at(
                    s,
                    TypeError::AnnotationMismatch {
                        declared: declared.clone(),
                        actual: value_ty,
                    },
                ));
            }
        }

        let shadowed = self
            .ctx
            .bind_scoped(name.clone(), value_ty.clone(), BindingForm::LetBang);
        self.ctx.set_promises(name, promises);
        self.ctx.set_loans(name, loans);
        self.ctx.set_marks(name, marks);
        let body_ty = self.check_function(body)?;

        // let! bindings MUST be consumed — regardless of type. The entry
        // checked is this binding's own (closing the scope also restores
        // any binding it shadowed, whose obligation is checked at the end
        // of that binding's own scope).
        if let Some(entry) = self.ctx.end_scope(name, shadowed) {
            if !entry.used {
                return Err(self.at(s, TypeError::not_consumed(name, &self.resolve(&entry.ty))));
            }
        }

        Ok(body_ty)
    }

    fn check_pair(&mut self, left: &Expr, right: &Expr) -> Result<Ty, SpannedTypeError> {
        let mark = self.carried.len();
        let left_ty = self.check(left)?;
        self.put_inside(mark, Step::Part(0));
        let mark = self.carried.len();
        let right_ty = self.check(right)?;
        self.put_inside(mark, Step::Part(1));

        Ok(Ty::Prod {
            left: Box::new(left_ty),
            right: Box::new(right_ty),
        })
    }

    fn check_fst(&mut self, s: Span, inner: &Expr) -> Result<Ty, SpannedTypeError> {
        let mark = self.carried.len();
        let inner_ty = self.check(inner)?;

        match inner_ty {
            Ty::Prod { left, right } => {
                if right.is_linear() {
                    return Err(self.at(
                        s,
                        TypeError::LinearProjectionDiscard(Ty::Prod { left, right }),
                    ));
                }
                self.keep_part(s, mark, Step::Part(0), &left)?;
                Ok(*left)
            }
            _ => Err(self.at(
                s,
                TypeError::TypeMismatch {
                    expected: Ty::Prod {
                        left: Box::new(Ty::Base(BaseTy::Unit)),
                        right: Box::new(Ty::Base(BaseTy::Unit)),
                    },
                    found: inner_ty,
                },
            )),
        }
    }

    fn check_snd(&mut self, s: Span, inner: &Expr) -> Result<Ty, SpannedTypeError> {
        let mark = self.carried.len();
        let inner_ty = self.check(inner)?;

        match inner_ty {
            Ty::Prod { left, right } => {
                if left.is_linear() {
                    return Err(self.at(
                        s,
                        TypeError::LinearProjectionDiscard(Ty::Prod { left, right }),
                    ));
                }
                self.keep_part(s, mark, Step::Part(1), &right)?;
                Ok(*right)
            }
            _ => Err(self.at(
                s,
                TypeError::TypeMismatch {
                    expected: Ty::Prod {
                        left: Box::new(Ty::Base(BaseTy::Unit)),
                        right: Box::new(Ty::Base(BaseTy::Unit)),
                    },
                    found: inner_ty,
                },
            )),
        }
    }

    /// `inl[ty](value)`: `ty` is the type of the other side of the sum. A
    /// type parameter that the annotation binds (`forall a. T`, from a
    /// constructor of a `data` type with type parameters) gets a type
    /// from the use of the value. Each annotation gets its own: an
    /// injection has each type on its other side. The `fold` of a
    /// recursive type makes the annotations under it agree.
    fn check_inl(&mut self, _s: Span, ty: &Ty, value: &Expr) -> Result<Ty, SpannedTypeError> {
        let mark = self.carried.len();
        let value_ty = self.check(value)?;
        self.put_inside(mark, Step::Side(0));
        let (ty, _) = self.instantiate(ty.clone());

        Ok(Ty::Sum {
            left: Box::new(value_ty),
            right: Box::new(ty),
        })
    }

    /// `inr[ty](value)`: as [`Self::check_inl`], for the other side.
    fn check_inr(&mut self, _s: Span, ty: &Ty, value: &Expr) -> Result<Ty, SpannedTypeError> {
        let mark = self.carried.len();
        let value_ty = self.check(value)?;
        self.put_inside(mark, Step::Side(1));
        let (ty, _) = self.instantiate(ty.clone());

        Ok(Ty::Sum {
            left: Box::new(ty),
            right: Box::new(value_ty),
        })
    }

    fn check_case(
        &mut self,
        s: Span,
        scrutinee: &Expr,
        left_var: &Var,
        left_body: &Expr,
        right_var: &Var,
        right_body: &Expr,
    ) -> Result<Ty, SpannedTypeError> {
        let mark = self.carried.len();
        let lent_mark = self.lent.len();
        let scrutinee_ty = self.check(scrutinee)?;
        let loans = self.lent.split_off(lent_mark);
        // The binders of the arms are must-use when they are linear, and
        // take over the promises on the payload.
        let promises = self.carried.split_off(mark);
        let payload = |side: usize, ty: &Ty| -> Vec<Promise> {
            let unit = *ty == Ty::Base(BaseTy::Unit);
            let taken_out = |p: &Promise| match p.path.split_first() {
                Some((Step::Side(on), rest)) if *on == side => Some(p.moved(rest.to_vec())),
                Some((Step::Inside, [])) if unit => None,
                Some((Step::Inside, _)) => Some(p.clone()),
                _ => None,
            };
            promises.iter().filter_map(taken_out).collect()
        };

        match scrutinee_ty {
            Ty::Sum { left, right } => {
                let ctx_after_scrutinee = self.ctx.snapshot();

                // Check left branch. The case binder is scoped to its arm:
                // closing it restores any outer binding of the same name
                // (rather than deleting it), so a shadowed linear outer
                // binding keeps its consumption obligation.
                let shadowed =
                    self.ctx
                        .bind_scoped(left_var.clone(), *left.clone(), BindingForm::Param);
                self.ctx.set_promises(left_var, payload(0, &left));
                self.ctx.set_loans(left_var, loans.clone());
                let left_result_ty = self.check(left_body)?;
                let left_loans = self.lent.split_off(lent_mark);

                if let Some(entry) = self.ctx.end_scope(left_var, shadowed) {
                    if let Some(error) = self.binder_unused(s, left_var, &entry) {
                        return Err(error);
                    }
                }

                let ctx_after_left = self.ctx.snapshot();

                // Check right branch
                self.ctx = ctx_after_scrutinee;

                let shadowed =
                    self.ctx
                        .bind_scoped(right_var.clone(), *right.clone(), BindingForm::Param);
                self.ctx.set_promises(right_var, payload(1, &right));
                self.ctx.set_loans(right_var, loans.clone());
                let right_result_ty = self.check(right_body)?;
                self.lent.extend(left_loans);

                if let Some(entry) = self.ctx.end_scope(right_var, shadowed) {
                    if let Some(error) = self.binder_unused(s, right_var, &entry) {
                        return Err(error);
                    }
                }

                let ctx_after_right = self.ctx.snapshot();

                self.unify(s, &left_result_ty, &right_result_ty)?;

                ctx_after_left
                    .check_branch_agreement(&ctx_after_right)
                    .map_err(|e| self.at(s, e))?;

                self.ctx = ctx_after_left;
                self.ctx.merge_branches(&ctx_after_right);

                Ok(self.resolve(&left_result_ty))
            }
            _ => Err(self.at(
                s,
                TypeError::TypeMismatch {
                    expected: Ty::Sum {
                        left: Box::new(Ty::Base(BaseTy::Unit)),
                        right: Box::new(Ty::Base(BaseTy::Unit)),
                    },
                    found: scrutinee_ty,
                },
            )),
        }
    }

    /// Type check a core `ExprKind::Match`.
    ///
    /// Each arm is checked against a snapshot of the post-scrutinee
    /// context. Arm body types are unified pairwise so the whole
    /// expression has a single type. Pattern-bound variables are
    /// removed from the post-arm snapshot before branch agreement so
    /// arms that bind different names still agree on the rest of the
    /// linear environment (matching `check_case`'s convention).
    /// Exhaustiveness is checked after all arms pass.
    fn check_match(
        &mut self,
        s: Span,
        scrutinee: &Expr,
        arms: &[MatchArm],
    ) -> Result<Ty, SpannedTypeError> {
        if arms.is_empty() {
            return Err(self.at(s, TypeError::EmptyMatch));
        }

        let mark = self.carried.len();
        let lent_mark = self.lent.len();
        let scrutinee_ty = self.check(scrutinee)?;
        let loans = self.lent.split_off(lent_mark);
        // The binders of the arms are must-use when they are linear, and
        // take over the promises on what they bind. A pattern that looks
        // at a value uses it, for the other arms too: `| 0 => a | _ => b`.
        let mut promises = self.carried.split_off(mark);
        let ctors = &self.data_registry;
        promises.retain(|p| {
            !arms.iter().any(|arm| {
                let reached = reach(ctors, &arm.pattern, &p.path);
                matches!(reached[..], [Reached::Inspected])
            })
        });
        let ctx_after_scrutinee = self.ctx.snapshot();

        let mut arm_result_ty: Option<Ty> = None;
        let mut first_post_ctx: Option<Context> = None;
        // Only one arm runs, as in `check_if`.
        let mut arm_loans: Vec<Loan> = Vec::new();

        for arm in arms {
            self.ctx = ctx_after_scrutinee.clone();

            let bound = self.check_pattern(s, &arm.pattern, &scrutinee_ty)?;
            let mut seen: HashSet<&Var> = HashSet::new();
            for name in &bound {
                if !seen.insert(name) {
                    return Err(self.at(s, TypeError::DuplicatePatternBinder(name.clone())));
                }
            }
            self.share_out(s, &arm.pattern, &promises)?;
            for name in &bound {
                self.ctx.set_loans(name, loans.clone());
            }

            if let Some(guard) = &arm.guard {
                // A false guard gives the value to the next arm, and that
                // arm is checked from the state after the scrutinee. So
                // the guard must leave each use-once binding as it found
                // it: it can read or borrow one, not consume it.
                let before = self.ctx.snapshot();
                let mark = self.carried.len();
                let guard_ty = self.check(guard)?;
                // The guard's value picks the arm: that is its use.
                self.carried.truncate(mark);
                self.unify(guard.span, &Ty::Base(BaseTy::Bool), &guard_ty)?;
                if let Some(name) = self.ctx.consumed_since(&before) {
                    return Err(self.at(guard.span, TypeError::GuardConsumesLinear(name)));
                }
            }

            let body_ty = self.check(&arm.body)?;
            arm_loans.extend(self.lent.split_off(lent_mark));

            for name in &bound {
                if let Some(entry) = self.ctx.vars.get(name) {
                    if let Some(error) = self.binder_unused(s, name, entry) {
                        return Err(error);
                    }
                }
            }

            // Scope the pattern binders out of the arm. A binder that
            // shadowed an outer binding gives the outer one back (as it
            // was after the scrutinee: it could not be named in the arm),
            // so its consumption obligation is not lost.
            let mut ctx_after_arm = self.ctx.snapshot();
            for name in &bound {
                ctx_after_arm.end_scope(name, ctx_after_scrutinee.vars.get(name).cloned());
            }

            if let Some(prev_ty) = &arm_result_ty {
                self.unify(arm.body.span, prev_ty, &body_ty)?;
            }
            arm_result_ty = Some(body_ty);

            match &mut first_post_ctx {
                Some(first) => {
                    first
                        .check_branch_agreement(&ctx_after_arm)
                        .map_err(|e| self.at(s, e))?;
                    first.merge_branches(&ctx_after_arm);
                }
                None => first_post_ctx = Some(ctx_after_arm),
            }
        }

        self.ctx = first_post_ctx.expect("at least one arm processed");
        self.lent.extend(arm_loans);

        self.check_exhaustiveness(s, arms, &scrutinee_ty)?;

        Ok(self.resolve(&arm_result_ty.expect("at least one arm produced a type")))
    }

    /// Type check a `Pattern` against an `expected_ty` and bind its
    /// variables in the current context. Returns the names bound by
    /// this pattern so `check_match` can scope them out for branch
    /// agreement and verify linear consumption.
    fn check_pattern(
        &mut self,
        s: Span,
        pattern: &Pattern,
        expected_ty: &Ty,
    ) -> Result<Vec<Var>, SpannedTypeError> {
        let expected = self.resolve(expected_ty);
        match pattern {
            // A wildcard binds nothing, so it would silently discard a
            // linear component. Inferred types are rechecked after unification.
            Pattern::Wildcard => {
                if expected.is_linear() {
                    return Err(self.at(s, TypeError::LinearPatternDiscard(expected)));
                }
                self.wildcard_obligations.push((s, expected));
                Ok(Vec::new())
            }
            Pattern::Var(name) => {
                self.ctx.extend(name.clone(), expected, BindingForm::Param);
                Ok(vec![name.clone()])
            }
            Pattern::Literal(lit) => {
                let lit_ty = match lit {
                    Literal::Unit => Ty::Base(BaseTy::Unit),
                    Literal::Bool(_) => Ty::Base(BaseTy::Bool),
                    Literal::I32(_) => Ty::Base(BaseTy::I32),
                    Literal::I64(_) => Ty::Base(BaseTy::I64),
                    Literal::F32(_) => Ty::Base(BaseTy::F32),
                    Literal::F64(_) => Ty::Base(BaseTy::F64),
                    Literal::String(_) => {
                        return Err(self.at(s, TypeError::UnallocatedStringLiteral));
                    }
                };
                self.unify(s, &lit_ty, &expected)?;
                Ok(Vec::new())
            }
            Pattern::Unit => {
                self.unify(s, &Ty::Base(BaseTy::Unit), &expected)?;
                Ok(Vec::new())
            }
            Pattern::Pair(left, right) => {
                let lu = self.fresh_unif();
                let ru = self.fresh_unif();
                self.unify(
                    s,
                    &Ty::Prod {
                        left: Box::new(lu.clone()),
                        right: Box::new(ru.clone()),
                    },
                    &expected,
                )?;
                let mut bound = self.check_pattern(s, left, &lu)?;
                bound.extend(self.check_pattern(s, right, &ru)?);
                Ok(bound)
            }
            Pattern::Tuple(parts) => {
                let unifs: Vec<Ty> = (0..parts.len()).map(|_| self.fresh_unif()).collect();
                self.unify(s, &Ty::Tuple(unifs.clone()), &expected)?;
                let mut bound = Vec::new();
                for (p, u) in parts.iter().zip(unifs.iter()) {
                    bound.extend(self.check_pattern(s, p, u)?);
                }
                Ok(bound)
            }
            Pattern::Constructor { ctor, args } => {
                let ctor_info = self
                    .data_registry
                    .get_ctor(ctor.as_str())
                    .ok_or_else(|| self.at(s, TypeError::UnknownConstructor(ctor.clone())))?
                    .clone();

                if args.len() != ctor_info.fields.len() {
                    return Err(self.at(
                        s,
                        TypeError::ConstructorArityMismatch {
                            ctor: ctor.clone(),
                            expected: ctor_info.fields.len(),
                            got: args.len(),
                        },
                    ));
                }

                let data_info = self
                    .data_registry
                    .get_type(&ctor_info.parent)
                    .expect("ctor's parent must be registered")
                    .clone();

                let mut subst: HashMap<SmolStr, Ty> = HashMap::new();
                for tp in &data_info.type_params {
                    subst.insert(tp.clone(), self.fresh_unif());
                }

                let mut payloads: Vec<Ty> = Vec::with_capacity(data_info.ctor_names.len());
                for cname in &data_info.ctor_names {
                    let ci = self
                        .data_registry
                        .get_ctor(cname.as_str())
                        .expect("parent's ctor must be registered");
                    payloads.push(build_payload_ty(&ci.fields, &subst));
                }
                let parent_ty = right_nested_sum(&payloads);

                self.unify(s, &parent_ty, &expected)?;

                let field_tys: Vec<Ty> = ctor_info
                    .fields
                    .iter()
                    .map(|f| subst_tys(f, &subst))
                    .collect();

                let mut bound = Vec::new();
                for (arg, field_ty) in args.iter().zip(field_tys.iter()) {
                    bound.extend(self.check_pattern(s, arg, field_ty)?);
                }
                Ok(bound)
            }
        }
    }

    /// Check exhaustiveness of a match's arm patterns using a
    /// Maranget-style specialize/default usefulness algorithm.
    ///
    /// Builds a single-column pattern matrix from the arms and asks
    /// whether the wildcard row `[_]` is useful with respect to that
    /// matrix. A useful witness is a pretty-printed missing case;
    /// "not useful" means every value is covered.
    ///
    /// Handles bool full coverage without a wildcard, nested
    /// constructor patterns (recursive column specialization), and
    /// mixed literal-plus-constructor columns. Infinite domains (Int,
    /// Float, opaque types) require a wildcard / `Var` arm to be
    /// exhaustive.
    fn check_exhaustiveness(
        &self,
        s: Span,
        arms: &[MatchArm],
        _scrutinee_ty: &Ty,
    ) -> Result<(), SpannedTypeError> {
        // Guarded arms can refute at runtime — they don't contribute
        // to coverage. Standard treatment: build the exhaustiveness
        // matrix from arms whose `guard.is_none()`.
        let matrix: Vec<Vec<Pattern>> = arms
            .iter()
            .filter(|a| a.guard.is_none())
            .map(|a| vec![a.pattern.clone()])
            .collect();
        if let Some(witness) = is_useful(&matrix, 1, &self.data_registry) {
            let pretty = pretty_witness(&witness[0]);
            return Err(self.at(
                s,
                TypeError::NonExhaustiveMatch {
                    missing: SmolStr::new(&pretty),
                },
            ));
        }
        Ok(())
    }

    fn check_deref(&mut self, s: Span, inner: &Expr) -> Result<Ty, SpannedTypeError> {
        let inner_ty = self.check(inner)?;

        match inner_ty {
            // A borrow does not own its referent: dereferencing it may
            // only copy an unrestricted value out. Borrows are not
            // loan-tracked, so yielding an owned linear value here would
            // let both the borrow and the owner consume it.
            Ty::Borrow { inner: boxed, .. } => {
                if boxed.is_linear() {
                    return Err(self.at(s, TypeError::CannotMoveOutOfBorrow(*boxed)));
                }
                Ok(*boxed)
            }
            // An unrestricted reference may be dereferenced any number of
            // times, so the same rule applies to it. A linear reference is
            // itself consumed by the dereference, so it may yield its
            // linear contents.
            Ty::Ref {
                linearity: ephapax_syntax::Linearity::Unrestricted,
                inner,
            } if inner.is_linear() => Err(self.at(s, TypeError::CannotMoveOutOfBorrow(*inner))),
            Ty::Ref { inner, .. } => Ok(*inner),
            _ => Err(self.at(
                s,
                TypeError::TypeMismatch {
                    expected: Ty::Borrow {
                        inner: Box::new(Ty::Base(BaseTy::Unit)),
                        mutable: false,
                    },
                    found: inner_ty,
                },
            )),
        }
    }

    fn check_block(&mut self, _s: Span, exprs: &[Expr]) -> Result<Ty, SpannedTypeError> {
        if exprs.is_empty() {
            return Ok(Ty::Base(BaseTy::Unit));
        }

        let mut result_ty = Ty::Base(BaseTy::Unit);
        for (i, expr) in exprs.iter().enumerate() {
            let mark = self.carried.len();
            let lent_mark = self.lent.len();
            result_ty = self.check_function(expr)?;
            // The value of each statement but the last one is discarded.
            if i + 1 < exprs.len() {
                self.no_promise_discarded(expr.span, mark)?;
                self.no_secret(expr.span, &result_ty, TypeError::SecretThrownAway);
                self.lent.truncate(lent_mark);
            }
        }
        Ok(result_ty)
    }

    fn check_binop(
        &mut self,
        s: Span,
        op: BinOp,
        left: &Expr,
        right: &Expr,
    ) -> Result<Ty, SpannedTypeError> {
        let left_ty = self.check(left)?;
        let right_ty = self.check(right)?;

        if matches!(op, BinOp::Eq | BinOp::Ne) {
            let secret = |ty: &Ty| self.resolve(ty).mentions_secret();
            if secret(&left_ty) || secret(&right_ty) {
                return Err(self.at(s, TypeError::SecretEquality));
            }
        }
        self.unify(s, &left_ty, &right_ty)?;
        let left_ty = self.resolve(&left_ty);

        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => match &left_ty {
                Ty::Base(BaseTy::I32)
                | Ty::Base(BaseTy::I64)
                | Ty::Base(BaseTy::F32)
                | Ty::Base(BaseTy::F64) => Ok(left_ty),
                _ => Err(self.at(
                    s,
                    TypeError::TypeMismatch {
                        expected: Ty::Base(BaseTy::I32),
                        found: left_ty,
                    },
                )),
            },
            // Ordering is defined on the numeric types only. (It used to
            // accept any two operands of one type; the interpreter then
            // failed at run time and the wasm compared handles.)
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => match &left_ty {
                Ty::Base(BaseTy::I32)
                | Ty::Base(BaseTy::I64)
                | Ty::Base(BaseTy::F32)
                | Ty::Base(BaseTy::F64) => Ok(Ty::Base(BaseTy::Bool)),
                _ => Err(self.at(
                    s,
                    TypeError::TypeMismatch {
                        expected: Ty::Base(BaseTy::I32),
                        found: left_ty,
                    },
                )),
            },
            // Equality is defined on the scalar types and on strings (by
            // content). A pair, sum, list or function has no equality.
            BinOp::Eq | BinOp::Ne => match &left_ty {
                Ty::Base(_) | Ty::String(_) => Ok(Ty::Base(BaseTy::Bool)),
                _ => Err(self.at(s, TypeError::EqualityNotSupported(left_ty))),
            },
            BinOp::And | BinOp::Or => {
                if left_ty != Ty::Base(BaseTy::Bool) {
                    return Err(self.at(
                        s,
                        TypeError::TypeMismatch {
                            expected: Ty::Base(BaseTy::Bool),
                            found: left_ty,
                        },
                    ));
                }
                Ok(Ty::Base(BaseTy::Bool))
            }
        }
    }

    fn check_unaryop(
        &mut self,
        s: Span,
        op: UnaryOp,
        operand: &Expr,
    ) -> Result<Ty, SpannedTypeError> {
        let operand_ty = self.check(operand)?;

        match op {
            UnaryOp::Not => {
                if operand_ty != Ty::Base(BaseTy::Bool) {
                    return Err(self.at(
                        s,
                        TypeError::TypeMismatch {
                            expected: Ty::Base(BaseTy::Bool),
                            found: operand_ty,
                        },
                    ));
                }
                Ok(Ty::Base(BaseTy::Bool))
            }
            UnaryOp::Neg => match &operand_ty {
                Ty::Base(BaseTy::I32)
                | Ty::Base(BaseTy::I64)
                | Ty::Base(BaseTy::F32)
                | Ty::Base(BaseTy::F64) => Ok(operand_ty),
                _ => Err(self.at(
                    s,
                    TypeError::TypeMismatch {
                        expected: Ty::Base(BaseTy::I32),
                        found: operand_ty,
                    },
                )),
            },
        }
    }

    fn check_list_lit(&mut self, s: Span, elements: &[Expr]) -> Result<Ty, SpannedTypeError> {
        if elements.is_empty() {
            return Ok(Ty::List(Box::new(Ty::Base(BaseTy::I32))));
        }

        let mark = self.carried.len();
        let elem_ty = self.check(&elements[0])?;

        for elem in &elements[1..] {
            let ty = self.check(elem)?;
            if ty != elem_ty {
                return Err(self.at(
                    s,
                    TypeError::TypeMismatch {
                        expected: elem_ty.clone(),
                        found: ty,
                    },
                ));
            }
        }

        self.put_inside(mark, Step::Element);
        Ok(Ty::List(Box::new(elem_ty)))
    }

    fn check_list_index(
        &mut self,
        s: Span,
        list: &Expr,
        index: &Expr,
    ) -> Result<Ty, SpannedTypeError> {
        let mark = self.carried.len();
        let list_ty = self.check(list)?;
        // The index is used, not kept.
        let after_list = self.carried.len();
        let index_ty = self.check(index)?;
        self.carried.truncate(after_list);

        if index_ty != Ty::Base(BaseTy::I32) {
            return Err(self.at(
                s,
                TypeError::TypeMismatch {
                    expected: Ty::Base(BaseTy::I32),
                    found: index_ty,
                },
            ));
        }

        match list_ty {
            // Indexing consumes the list and returns one element; every
            // other element would be lost. A list of linear elements must
            // be destructured instead (as `check_fst`/`check_snd` do for
            // pairs).
            Ty::List(elem_ty) => {
                if elem_ty.is_linear() {
                    return Err(self.at(s, TypeError::LinearProjectionDiscard(Ty::List(elem_ty))));
                }
                self.keep_part(s, mark, Step::Element, &elem_ty)?;
                Ok(*elem_ty)
            }
            _ => Err(self.at(
                s,
                TypeError::TypeMismatch {
                    expected: Ty::List(Box::new(Ty::Base(BaseTy::I32))),
                    found: list_ty,
                },
            )),
        }
    }

    fn check_tuple_lit(&mut self, _s: Span, elements: &[Expr]) -> Result<Ty, SpannedTypeError> {
        if elements.is_empty() {
            return Ok(Ty::Base(BaseTy::Unit));
        }

        if elements.len() == 1 {
            return self.check(&elements[0]);
        }

        if elements.len() == 2 {
            let left_ty = self.check(&elements[0])?;
            let right_ty = self.check(&elements[1])?;
            return Ok(Ty::Prod {
                left: Box::new(left_ty),
                right: Box::new(right_ty),
            });
        }

        let mut elem_types = Vec::new();
        for (i, elem) in elements.iter().enumerate() {
            let mark = self.carried.len();
            elem_types.push(self.check(elem)?);
            self.put_inside(mark, Step::Part(i));
        }
        Ok(Ty::Tuple(elem_types))
    }

    fn check_tuple_index(
        &mut self,
        s: Span,
        tuple: &Expr,
        index: usize,
    ) -> Result<Ty, SpannedTypeError> {
        let mark = self.carried.len();
        let tuple_ty = self.check(tuple)?;

        // Projection consumes the container and returns one component;
        // reject it when an unselected component is linear (it would be
        // lost), as `check_fst` / `check_snd` already do for pairs.
        let unselected_linear = match &tuple_ty {
            Ty::Prod { left, right } => match index {
                0 => right.is_linear(),
                1 => left.is_linear(),
                _ => false,
            },
            Ty::Tuple(elems) if index < elems.len() => elems
                .iter()
                .enumerate()
                .any(|(i, t)| i != index && t.is_linear()),
            _ => false,
        };
        if unselected_linear {
            return Err(self.at(s, TypeError::LinearProjectionDiscard(tuple_ty)));
        }
        let selected = match &tuple_ty {
            Ty::Prod { left, .. } if index == 0 => Some(&**left),
            Ty::Prod { right, .. } if index == 1 => Some(&**right),
            Ty::Tuple(elems) => elems.get(index),
            _ => None,
        };
        if let Some(selected) = selected {
            self.keep_part(s, mark, Step::Part(index), selected)?;
        }

        match &tuple_ty {
            Ty::Prod { left, right } => {
                if index == 0 {
                    Ok((**left).clone())
                } else if index == 1 {
                    Ok((**right).clone())
                } else {
                    Err(self.at(
                        s,
                        TypeError::TypeMismatch {
                            expected: Ty::Base(BaseTy::Unit),
                            found: tuple_ty,
                        },
                    ))
                }
            }
            Ty::Tuple(elem_types) => {
                if index < elem_types.len() {
                    Ok(elem_types[index].clone())
                } else {
                    Err(self.at(
                        s,
                        TypeError::TypeMismatch {
                            expected: Ty::Base(BaseTy::Unit),
                            found: Ty::Tuple(elem_types.clone()),
                        },
                    ))
                }
            }
            _ => Err(self.at(
                s,
                TypeError::TypeMismatch {
                    expected: Ty::Tuple(vec![]),
                    found: tuple_ty.clone(),
                },
            )),
        }
    }

    /// Reject a raw variadic FFI call.
    ///
    /// `__ffi("sym", args...)` has no declared signature: every argument
    /// and the result were assumed to be `I64`, it has no formal-core
    /// representation, and codegen indexed its import outside the import
    /// section (probe g5 produced an invalid module). Typed
    /// `extern "abi" { fn ... }` declarations are the only FFI path
    /// (v2 plan rung E1).
    fn check_ffi(&mut self, s: Span, symbol: &str) -> Result<Ty, SpannedTypeError> {
        Err(self.at(s, TypeError::RawFfiNotSupported(SmolStr::new(symbol))))
    }

    /// Type check a perform expression: `perform op(args...)`.
    ///
    /// Performs an effect operation. All arguments are type-checked.
    /// The return type is a fresh unification variable — it will be
    /// constrained by the enclosing handler's return clause or by
    /// the context where the result is used.
    ///
    /// Linear variables passed as arguments are consumed.
    fn check_perform(&mut self, s: Span, _op: &Var, args: &[Expr]) -> Result<Ty, SpannedTypeError> {
        // Type check all arguments (consumes linear resources)
        for arg in args {
            let arg_ty = self.check(arg)?;
            self.no_secret_in_effect(arg.span, &arg_ty);
        }
        // Return type determined by handler — use fresh unification variable
        let result = self.fresh_unif();
        self.no_secret_in_effect(s, &result);
        Ok(result)
    }

    /// Type check a handle expression: `handle body with clauses end`.
    ///
    /// The body is type-checked. Each handler clause is checked:
    /// - **Return clause** (op = ""): binds the body's result type, produces
    ///   the handle expression's overall return type.
    /// - **Operation clause**: binds operation parameters, optionally a resume
    ///   continuation. The clause body must produce the same type as the
    ///   return clause.
    ///
    /// If `resume(multi)` is used and the continuation captures linear values,
    /// this is a type error (linear values would be duplicated).
    fn check_handle(
        &mut self,
        s: Span,
        body: &Expr,
        clauses: &[ephapax_syntax::HandlerClause],
    ) -> Result<Ty, SpannedTypeError> {
        // Type check the body — its type is what the return clause receives
        let mark = self.carried.len();
        let lent_mark = self.lent.len();
        let body_ty = self.check(body)?;
        let promises = self.carried[mark..].to_vec();
        let loans = self.lent[lent_mark..].to_vec();
        if clauses.iter().any(|c| c.op.is_empty()) {
            // The return clause takes the value over.
            self.carried.truncate(mark);
            self.lent.truncate(lent_mark);
        }

        // Find the return clause to determine the overall type
        let mut result_ty: Option<Ty> = None;

        for clause in clauses {
            if clause.op.is_empty() {
                // Return clause: return(x) => body
                // x has the body's type
                self.no_secret_in_effect(body.span, &body_ty);
                let scoped = clause.params.first().map(|param| {
                    let shadowed =
                        self.ctx
                            .bind_scoped(param.clone(), body_ty.clone(), BindingForm::Let);
                    self.ctx.set_promises(param, promises.clone());
                    self.ctx.set_loans(param, loans.clone());
                    (param, shadowed)
                });
                let clause_ty = self.check(&clause.body)?;
                if let Some((param, shadowed)) = scoped {
                    let entry = self.ctx.end_scope(param, shadowed);
                    if let Some(entry) = entry.filter(|e| !e.used) {
                        if let Some(error) = self.promise_lost(s, param, entry.promises) {
                            return Err(error);
                        }
                    }
                }
                result_ty = Some(clause_ty);
            } else {
                // Operation clause: op(params..., resume?) => body
                // Parameters get fresh unification variables
                let mut scoped = Vec::with_capacity(clause.params.len());
                for param in &clause.params {
                    let param_ty = self.fresh_unif();
                    self.no_secret_in_effect(clause.body.span, &param_ty);
                    let shadowed = self
                        .ctx
                        .bind_scoped(param.clone(), param_ty, BindingForm::Let);
                    scoped.push((param, shadowed));
                }

                // If resume mode is specified, add a resume callback to scope
                if let Some(mode) = clause.resume_mode {
                    // resume : answer_ty -> result_ty
                    // For resume(multi), check no linear captures exist
                    if mode == ephapax_syntax::ResumeMode::Multi {
                        // Check context for linear variables — multi-shot with
                        // linear captures is a type error
                        for (name, entry) in &self.ctx.vars {
                            if entry.demands_consumption() && !entry.used {
                                return Err(
                                    self.at(s, TypeError::LinearVariableNotConsumed(name.clone()))
                                );
                            }
                        }
                    }
                }

                let clause_ty = self.check(&clause.body)?;
                // Close the parameter scopes innermost-first, so a repeated
                // parameter name restores the outer binding last.
                for (param, shadowed) in scoped.into_iter().rev() {
                    self.ctx.end_scope(param, shadowed);
                }

                // All clauses must produce the same type
                if let Some(ref rt) = result_ty {
                    self.unify(s, rt, &clause_ty)?;
                } else {
                    result_ty = Some(clause_ty);
                }
            }
        }

        Ok(result_ty.unwrap_or(self.resolve(&body_ty)))
    }
}

impl Default for TypeChecker {
    fn default() -> Self {
        Self::new()
    }
}

// Re-export for backward compatibility during migration.
/// Deprecated: The dyadic property is per-binding, not a global mode.
#[deprecated(
    note = "Mode removed: dyadic property is per-binding (let vs let!), not a global switch"
)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    /// Linear (the only real mode — kept for migration)
    Linear,
}

/// Deprecated: Use `type_check_module` directly.
#[deprecated(note = "Use type_check_module() — Mode parameter removed")]
#[allow(deprecated)]
pub fn type_check_module_with_mode(module: &Module, _mode: Mode) -> Result<(), SpannedTypeError> {
    type_check_module(module)
}

/// Deprecated: Use `type_check_expr` directly.
#[deprecated(note = "Use type_check_expr() — Mode parameter removed")]
#[allow(deprecated)]
pub fn type_check_expr_with_mode(expr: &Expr, _mode: Mode) -> Result<Ty, SpannedTypeError> {
    type_check_expr(expr)
}

/// Type check an entire module (standalone, no imports).
///
/// The dyadic property is per-binding: `let` is affine, `let!` is linear.
pub fn type_check_module(module: &Module) -> Result<(), SpannedTypeError> {
    let mut tc = TypeChecker::new();
    type_check_module_inner(&mut tc, module)
}

/// Registry of type-checked modules for cross-module resolution.
///
/// After a module is type-checked, its public declarations are registered
/// here so that dependent modules can import them.
#[derive(Debug, Default)]
pub struct ModuleRegistry {
    /// Module name -> list of (decl_name, type, visibility).
    modules: HashMap<Var, Vec<(Var, Ty, Visibility)>>,
    /// Module name and function name -> what it does with promises.
    marks: HashMap<(Var, Var), Arc<Marks>>,
}

/// `Foo.Bar` and `Foo/Bar` name the same module (`qualified_name` in
/// ephapax.pest), so an import may spell it either way.
fn module_key(name: &Var) -> Var {
    name.replace('.', "/").into()
}

impl ModuleRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    /// Register a module's declarations after type checking.
    pub fn register(&mut self, module: &Module) {
        let mut entries = Vec::new();
        for decl in &module.decls {
            match decl {
                Decl::Fn {
                    name,
                    visibility,
                    type_params,
                    params,
                    ret_ty,
                    ..
                } => {
                    // Nullary fn `fn foo(): T = ...` has type `() -> T`,
                    // not `T`. Without this wrap, `foo()` at a call site
                    // fails to unify `T` applied to `()`.
                    let fn_ty = if params.is_empty() {
                        Ty::Fun {
                            param: Box::new(Ty::Base(BaseTy::Unit)),
                            ret: Box::new(ret_ty.clone()),
                        }
                    } else {
                        params
                            .iter()
                            .rev()
                            .fold(ret_ty.clone(), |acc, (_, param_ty)| Ty::Fun {
                                param: Box::new(param_ty.clone()),
                                ret: Box::new(acc),
                            })
                    };
                    let poly_ty = type_params.iter().rev().fold(fn_ty, |acc, tv| Ty::ForAll {
                        var: tv.clone(),
                        body: Box::new(acc),
                    });
                    entries.push((name.clone(), poly_ty, *visibility));
                }
                Decl::Type {
                    name,
                    visibility,
                    ty,
                } => {
                    entries.push((name.clone(), ty.clone(), *visibility));
                }
                Decl::Const { name, ty, value: _ } => {
                    // Constants are module-level values; add with inferred or annotated type
                    let const_ty = ty.clone().unwrap_or(Ty::Base(BaseTy::Unit));
                    entries.push((name.clone(), const_ty, Visibility::Private));
                }
                // Cross-module export of extern fn signatures. Extern
                // type items are nominal — they exist in the type
                // namespace, not the value namespace, so they have no
                // entry here. Extern fns are exposed publicly so a
                // dependent module that imports this one sees the same
                // signatures the local code sees. Wired in phase 2B-i
                // alongside the local type-environment registration in
                // `type_check_module_inner`.
                Decl::Extern { items, .. } => {
                    for item in items {
                        if let ExternItem::Fn {
                            name,
                            params,
                            ret_ty,
                        } = item
                        {
                            let fn_ty = if params.is_empty() {
                                Ty::Fun {
                                    param: Box::new(Ty::Base(BaseTy::Unit)),
                                    ret: Box::new(ret_ty.clone()),
                                }
                            } else {
                                params
                                    .iter()
                                    .rev()
                                    .fold(ret_ty.clone(), |acc, (_, param_ty)| Ty::Fun {
                                        param: Box::new(param_ty.clone()),
                                        ret: Box::new(acc),
                                    })
                            };
                            entries.push((name.clone(), fn_ty, Visibility::Public));
                        }
                    }
                }
                // Data decls live in the type namespace, not the value
                // namespace, so they contribute no module-registry entry.
                // Runtime semantics flow through the desugar registry.
                Decl::Data { .. } => {}
            }
        }
        self.modules.insert(module_key(&module.name), entries);
    }

    fn marks_of(&self, module_name: &Var, decl_name: &Var) -> Option<Arc<Marks>> {
        let key = (module_key(module_name), decl_name.clone());
        self.marks.get(&key).cloned()
    }

    /// Look up a public name from a registered module.
    pub fn lookup(&self, module_name: &Var, decl_name: &Var) -> Option<&Ty> {
        self.modules
            .get(&module_key(module_name))
            .and_then(|entries| {
                entries.iter().find_map(|(name, ty, vis)| {
                    if name == decl_name && *vis == Visibility::Public {
                        Some(ty)
                    } else {
                        None
                    }
                })
            })
    }

    /// Get all public names from a module.
    pub fn public_names(&self, module_name: &Var) -> Vec<(Var, Ty)> {
        self.modules
            .get(&module_key(module_name))
            .map(|entries| {
                entries
                    .iter()
                    .filter(|(_, _, vis)| *vis == Visibility::Public)
                    .map(|(name, ty, _)| (name.clone(), ty.clone()))
                    .collect()
            })
            .unwrap_or_default()
    }
}

/// Type check a module with access to a registry of previously checked modules.
///
/// Imports are resolved against the registry. After successful checking,
/// the module is automatically registered.
pub fn type_check_module_with_registry(
    module: &Module,
    registry: &mut ModuleRegistry,
) -> Result<(), SpannedTypeError> {
    module_expr_types(module, registry).map(|_| ())
}

/// [`type_check_module_with_registry`], also returning the type of every
/// expression in the module.
pub fn module_expr_types(
    module: &Module,
    registry: &mut ModuleRegistry,
) -> Result<ExprTypes, SpannedTypeError> {
    module_types_and_args(module, registry).map(|(types, _)| types)
}

/// [`module_expr_types`], and the type arguments of every use of a
/// generic function ([`TypeArgs`]).
pub fn module_types_and_args(
    module: &Module,
    registry: &mut ModuleRegistry,
) -> Result<(ExprTypes, TypeArgs), SpannedTypeError> {
    let mut tc = TypeChecker::new();

    // Resolve imports: bring imported names into scope
    for import in &module.imports {
        if import.names.is_empty() {
            // Import all public names
            for (name, ty) in registry.public_names(&import.module) {
                let marks = registry.marks_of(&import.module, &name);
                tc.ctx.extend(name.clone(), ty, BindingForm::Let);
                tc.ctx.set_marks(&name, marks);
            }
        } else {
            // Import specific names
            for name in &import.names {
                if let Some(ty) = registry.lookup(&import.module, name) {
                    tc.ctx.extend(name.clone(), ty.clone(), BindingForm::Let);
                    let marks = registry.marks_of(&import.module, name);
                    tc.ctx.set_marks(name, marks);
                } else {
                    // Import resolution error — use dummy span since Import has no span
                    return Err(SpannedTypeError {
                        error: TypeError::UnboundVariable(Var::from(format!(
                            "{}::{}",
                            import.module, name
                        ))),
                        span: Span::dummy(),
                    });
                }
            }
        }
    }

    // Delegate to regular module checking (which handles signatures + bodies)
    type_check_module_inner(&mut tc, module)?;

    // Register this module's declarations for dependents
    registry.register(module);
    for (name, ..) in registry.modules[&module_key(&module.name)].clone() {
        if let Some(marks) = tc.ctx.vars.get(&name).and_then(|e| e.marks.clone()) {
            let key = (module_key(&module.name), name);
            registry.marks.insert(key, marks);
        }
    }

    Ok((tc.expr_types(), tc.type_args))
}

/// Internal module checking logic shared by single-module and registry paths.
fn type_check_module_inner(tc: &mut TypeChecker, module: &Module) -> Result<(), SpannedTypeError> {
    // Pre-pass: register all `Decl::Data` declarations so constructor
    // patterns inside function bodies can resolve via the registry.
    tc.data_registry
        .populate_from_module(module)
        .map_err(|e| SpannedTypeError {
            error: e,
            span: Span::dummy(),
        })?;

    // A function and a constant are found by their name: a module has
    // each name 1 time. (2 functions of one name gave a wasm module that
    // was not valid.)
    let mut declared: HashSet<&Var> = HashSet::new();
    for decl in &module.decls {
        if let Decl::Fn { name, body, .. }
        | Decl::Const {
            name, value: body, ..
        } = decl
        {
            if !declared.insert(name) {
                let error = TypeError::DuplicateDefinition(name.clone());
                let span = body.span;
                return Err(SpannedTypeError { error, span });
            }
        }
    }

    // First pass: collect all function signatures (regular + extern)
    for decl in &module.decls {
        match decl {
            Decl::Fn {
                name,
                params,
                ret_ty,
                type_params,
                ..
            } => {
                // Nullary fn `fn foo(): T = ...` has type `() -> T`.
                let fn_ty = if params.is_empty() {
                    Ty::Fun {
                        param: Box::new(Ty::Base(BaseTy::Unit)),
                        ret: Box::new(ret_ty.clone()),
                    }
                } else {
                    params
                        .iter()
                        .rev()
                        .fold(ret_ty.clone(), |acc, (_, param_ty)| Ty::Fun {
                            param: Box::new(param_ty.clone()),
                            ret: Box::new(acc),
                        })
                };
                let poly_ty = type_params.iter().rev().fold(fn_ty, |acc, tv| Ty::ForAll {
                    var: tv.clone(),
                    body: Box::new(acc),
                });
                tc.ctx.extend(name.clone(), poly_ty, BindingForm::Let);
            }
            // Extern fn items are registered as ambient bindings with
            // their declared signatures so regular fn bodies that call
            // them type-check. Extern type items are nominal (resolved
            // by the desugar pass to `Ty::Var`) and need no binding
            // entry here — they exist in the type namespace, not the
            // value namespace.
            //
            // Phase 2B-ii will wire wasm codegen to emit `(import …)`
            // directives for each extern fn item and route call sites
            // to the import index. Until then the binding type-checks
            // but the generated wasm has no actual import — the
            // declaration is observed but not yet honoured by codegen.
            Decl::Extern { items, .. } => {
                for item in items {
                    if let ExternItem::Fn {
                        name,
                        params,
                        ret_ty,
                    } = item
                    {
                        extern_secrets(name, params, ret_ty).map_err(|error| SpannedTypeError {
                            error,
                            span: Span::dummy(),
                        })?;
                        let fn_ty = if params.is_empty() {
                            Ty::Fun {
                                param: Box::new(Ty::Base(BaseTy::Unit)),
                                ret: Box::new(ret_ty.clone()),
                            }
                        } else {
                            params
                                .iter()
                                .rev()
                                .fold(ret_ty.clone(), |acc, (_, param_ty)| Ty::Fun {
                                    param: Box::new(param_ty.clone()),
                                    ret: Box::new(acc),
                                })
                        };
                        tc.ctx.extend(name.clone(), fn_ty, BindingForm::Let);
                        let marks = Some(Arc::new(Marks::no_body()));
                        tc.ctx.set_marks(name, marks);
                    }
                }
            }
            _ => {}
        }
    }

    // The constants, in the order of their declarations, and what each
    // function does with promises.
    find_marks(tc, module)?;

    // Second pass: type check each function body
    for decl in &module.decls {
        let Decl::Fn {
            name,
            type_params,
            params,
            ret_ty,
            body,
            ..
        } = decl
        else {
            // A constant is checked above. An extern signature is
            // registered in the first pass, and an extern type is opaque.
            // Data constructors go through `DataCtorRegistry`. None of
            // them has a body to check here.
            continue;
        };
        check_fn(tc, name, type_params, params, ret_ty, body)?;
        if type_params.is_empty() {
            continue;
        }
        // A type parameter can stand for a linear type. The check above
        // took each type parameter as an opaque type, so the body uses
        // such a value only in ways that every type allows. Check the
        // body one more time with each type parameter as a linear type:
        // now only the linear discipline can fail (a value used two times,
        // or not consumed). Until grades exist (E13), an unconstrained
        // type parameter is linear (v2 plan E7).
        let linear = type_params
            .iter()
            .map(|p| (p.clone(), Ty::String("_".into())))
            .collect();
        let mut copy = decl.clone();
        mono::substitute_fn(&mut copy, &linear);
        if let Decl::Fn {
            params,
            ret_ty,
            body,
            ..
        } = &copy
        {
            // On a scratch checker: this check records nothing.
            check_fn(&mut tc.clone(), name, &[], params, ret_ty, body)?;
        }
    }
    check_polymorphic_recursion(tc, module)
}

/// Check the value of the constant `name`, as the body of a function
/// with no parameter, and give the constant its type in the context: the
/// type `ty` that its declaration gives, or else the type of its value.
/// A constant is used each time its name is used, so its type cannot be
/// linear.
fn check_const(
    tc: &mut TypeChecker,
    name: &Var,
    ty: Option<&Ty>,
    value: &Expr,
) -> Result<(), SpannedTypeError> {
    let declared = ty.cloned().unwrap_or_else(|| tc.fresh_unif());
    let ty = check_fn(tc, name, &[], &[], &declared, value)?;
    let marks = tc.marks.take();
    let refused = if has_unif(&ty) {
        Some(TypeError::ConstantTypeUnknown(name.clone()))
    } else if ty.is_linear() {
        Some(TypeError::LinearConstant(name.clone(), ty.clone()))
    } else {
        None
    };
    if let Some(error) = refused {
        let span = value.span;
        return Err(SpannedTypeError { error, span });
    }
    tc.ctx.extend(name.clone(), ty, BindingForm::Let);
    tc.ctx.set_marks(name, marks);
    Ok(())
}

/// The host can lend a secret from the program, and give one to it. It
/// never owns one of the program.
fn extern_secrets(name: &Var, params: &[(Var, Ty)], ret_ty: &Ty) -> Result<(), TypeError> {
    for (param, ty) in params {
        let lent = matches!(ty, Ty::Borrow { inner, mutable: false }
            if matches!(**inner, Ty::Secret(_)));
        if ty.mentions_secret() && !lent {
            let (function, param) = (name.clone(), param.clone());
            return Err(TypeError::SecretToExtern { function, param });
        }
    }
    if ret_ty.mentions_secret() && !matches!(ret_ty, Ty::Secret(_)) {
        return Err(TypeError::SecretInExternResult(name.clone()));
    }
    Ok(())
}

/// Bind the parameters and check the body of a function, with a promise on
/// the given places of one parameter.
fn fn_body(
    tc: &mut TypeChecker,
    params: &[(Var, Ty)],
    ret_ty: &Ty,
    body: &Expr,
    promised: Option<(usize, &[Vec<Step>])>,
) -> Result<Body, SpannedTypeError> {
    // These are about the last body.
    tc.carried.clear();
    tc.lent.clear();
    tc.loans_used.clear();
    tc.lambdas.clear();
    tc.secret_obligations.clear();

    // A repeated parameter name would shadow the earlier
    // parameter for the whole body, so a linear earlier
    // parameter could never be consumed or checked.
    let mut seen_params: HashSet<&Var> = HashSet::new();
    for (param_name, _) in params {
        if !seen_params.insert(param_name) {
            return Err(SpannedTypeError {
                error: TypeError::DuplicateParameter(param_name.clone()),
                span: body.span,
            });
        }
    }

    for (param_name, param_ty) in params {
        tc.ctx
            .extend(param_name.clone(), param_ty.clone(), BindingForm::Param);
    }

    let mut ids = Vec::new();
    for (i, (param_name, _)) in params.iter().enumerate() {
        let on = promised.filter(|(at, _)| *at == i);
        ids.push(tc.promise_param(param_name, on.map_or(&[], |(_, on)| on)));
    }

    let body_ty = tc.check_function(body)?;
    let marks = tc.marks.take();

    tc.unify(body.span, ret_ty, &body_ty)?;

    for (param_name, _param_ty) in params {
        if let Some(entry) = tc.ctx.vars.get(param_name) {
            if entry.demands_consumption() && !entry.used {
                return Err(SpannedTypeError {
                    error: TypeError::not_consumed(param_name, &tc.resolve(&entry.ty)),
                    span: body.span,
                });
            }
        }
    }

    let promises = std::mem::take(&mut tc.carried);
    Ok(Body {
        promises: at_known_places(&tc.resolve(ret_ty), &promises),
        ty: body_ty,
        marks,
        params: ids,
    })
}

/// The marks of a function of this module, with the marks that the context
/// has for the functions that it calls. `None` if its body has an error.
fn fn_marks(tc: &mut TypeChecker, params: &[(Var, Ty)], ret_ty: &Ty, body: &Expr) -> Option<Marks> {
    let plain = tc
        .attempt(|tc| fn_body(tc, params, ret_ty, body, None))
        .ok()?;
    let kept = params.iter().enumerate().map(|(i, (_, ty))| {
        tc.promises_kept(ty, i, |tc, on| {
            fn_body(tc, params, ret_ty, body, Some((i, on)))
        })
    });
    let kept = kept.collect();
    let mut marks = plain.into_marks(params, kept);
    if params.is_empty() {
        // `fn f()` takes a unit value.
        marks.params.push(("()".into(), Vec::new()));
    }
    Some(marks)
}

/// The marks of a function that uses every place in its parameters exactly
/// once: where [`find_marks`] starts.
fn all_kept(params: &[(Var, Ty)]) -> Marks {
    let all = |ty: &Ty| {
        let kept = |(place, whole)| Kept {
            place,
            whole,
            out: Vec::new(),
        };
        places(ty).into_iter().map(kept).collect::<Vec<_>>()
    };
    let mut params: Vec<_> = params.iter().map(|(n, ty)| (n.clone(), all(ty))).collect();
    if params.is_empty() {
        params.push(("()".into(), Vec::new()));
    }
    Marks {
        params,
        no_body: false,
        ..Marks::no_body()
    }
}

/// What [`find_marks`] knows about the rounds until now.
#[derive(Default)]
struct Rounds {
    /// The names whose marks each declaration looked at, at its last check.
    asked: HashMap<Var, HashSet<Var>>,
    /// The names with new marks in the last round.
    changed: HashSet<Var>,
    /// The names with new marks in this round.
    new: HashSet<Var>,
    /// The constants with an error at their last check. It can come from
    /// marks that are not right yet.
    failed: HashMap<Var, SpannedTypeError>,
}

impl Rounds {
    /// If the marks of `name` can be out of date.
    fn stale(&self, name: &Var) -> bool {
        self.asked
            .get(name)
            .is_none_or(|names| !names.is_disjoint(&self.changed) || !names.is_disjoint(&self.new))
    }

    /// Check a constant again.
    fn constant(
        &mut self,
        tc: &mut TypeChecker,
        name: &Var,
        ty: Option<&Ty>,
        value: &Expr,
    ) -> Result<(), SpannedTypeError> {
        let old = tc.ctx.vars.get(name).and_then(|e| e.marks.clone());
        tc.asked.clear();
        let error = tc.attempt(|tc| check_const(tc, name, ty, value)).err();
        self.asked
            .insert(name.clone(), std::mem::take(&mut tc.asked));
        if let Some(error) = error {
            self.failed.insert(name.clone(), error);
            return Ok(());
        }
        check_const(tc, name, ty, value)?;
        let failed = self.failed.remove(name).is_some();
        if failed || tc.ctx.vars[name].marks != old {
            self.new.insert(name.clone());
        }
        Ok(())
    }

    /// Find the marks of a function again. The check of the bodies reports
    /// an error in one.
    fn function(
        &mut self,
        tc: &mut TypeChecker,
        name: &Var,
        params: &[(Var, Ty)],
        ret_ty: &Ty,
        body: &Expr,
    ) {
        tc.asked.clear();
        let marks = fn_marks(tc, params, ret_ty, body);
        self.asked
            .insert(name.clone(), std::mem::take(&mut tc.asked));
        if let Some(marks) = marks {
            if tc.ctx.vars[name].marks.as_deref() != Some(&marks) {
                self.new.insert(name.clone());
                tc.ctx.set_marks(name, Some(Arc::new(marks)));
            }
        }
    }
}

/// Check the constants, and find the marks of each function of the module.
///
/// The functions can call each other, so this starts from the marks that
/// lose nothing, and takes away what a body does not do until nothing
/// changes. It looks at a body again only when the marks of a name in it
/// changed. A function that calls itself with its argument and never ends
/// so keeps a promise: it does not lose the value, but it does not use it
/// either.
fn find_marks(tc: &mut TypeChecker, module: &Module) -> Result<(), SpannedTypeError> {
    let mut decls: Vec<&Decl> = Vec::new();
    for decl in &module.decls {
        if let Decl::Fn { name, params, .. } = decl {
            tc.ctx.set_marks(name, Some(Arc::new(all_kept(params))));
            decls.push(decl);
        }
    }
    let mut rounds = Rounds::default();
    let mut first = true;
    loop {
        // The value of a constant sees the functions and the constants
        // before it, and each function body sees each constant.
        for decl in &module.decls {
            if let Decl::Const { name, ty, value } = decl {
                if rounds.stale(name) {
                    rounds.constant(tc, name, ty.as_ref(), value)?;
                }
            }
        }
        for decl in &decls {
            if let Decl::Fn {
                name,
                params,
                ret_ty,
                body,
                ..
            } = decl
            {
                if rounds.stale(name) {
                    rounds.function(tc, name, params, ret_ty, body);
                }
            }
        }
        if rounds.new.is_empty() {
            // The first one: a constant after it can fail because of it.
            let failed = module.decls.iter().find_map(|decl| match decl {
                Decl::Const { name, .. } => rounds.failed.remove(name),
                _ => None,
            });
            return failed.map_or(Ok(()), Err);
        }
        rounds.changed = std::mem::take(&mut rounds.new);
        // A function often comes after those that it calls: the first round
        // then finds the marks of a chain of calls. The other order is for
        // a function that comes before them.
        if std::mem::take(&mut first) {
            decls.reverse();
        }
    }
}

/// Check the body of one function against its signature. Returns the
/// result type, which the body can fix (the value of a constant with no
/// type in its declaration).
fn check_fn(
    tc: &mut TypeChecker,
    name: &Var,
    type_params: &[SmolStr],
    params: &[(Var, Ty)],
    ret_ty: &Ty,
    body: &Expr,
) -> Result<Ty, SpannedTypeError> {
    let saved_ctx = tc.ctx.clone();
    let saved_unif = tc.next_unif;
    let checked = fn_body(tc, params, ret_ty, body, None)?;
    tc.secrets_kept().map_err(|mut e| {
        // `mono::ty_name` makes the name of a copy.
        if name.contains('<') {
            e.error = TypeError::InCopy {
                copy: name.clone(),
                error: Box::new(e.error),
            };
        }
        e
    })?;

    // The body is checked, so the type arguments of each use of a generic
    // function in it are known. Inside a generic function they can name
    // its type parameters.
    for use_ in std::mem::take(&mut tc.instantiations) {
        let args: Vec<Ty> = use_.args.iter().map(|t| tc.resolve(t)).collect();
        if args.iter().any(has_unif) {
            return Err(SpannedTypeError {
                error: TypeError::CannotInferTypeArgument(use_.callee),
                span: use_.span,
            });
        }
        if !type_params.is_empty() {
            tc.generic_calls
                .push((name.clone(), use_.callee, args.clone(), use_.span));
        }
        tc.type_args.insert(use_.id, args);
    }

    // The solutions of this body end here, and the next body uses the
    // same numbers for its variables: resolve the types of this body now.
    // (A type that the body fixed after the expression was checked stayed
    // a variable in the table: `let o = None in match o of ... Some(n) =>
    // n` with an I64 result gave a module that was not valid.)
    for id in std::mem::take(&mut tc.checked_in_body) {
        if let Some(ty) = tc.expr_types.get_mut(&id) {
            *ty = ty.resolve(&tc.unif_solutions);
        }
    }

    let ret_ty = tc.resolve(ret_ty);
    tc.marks = checked.marks;
    tc.ctx = saved_ctx;
    tc.next_unif = saved_unif;
    tc.unif_solutions.clear();
    tc.wildcard_obligations.clear();
    Ok(ret_ty)
}

/// What a pattern does with the part of a value at some path.
enum Reached<'a> {
    /// A binder takes it, or a value that has it at the rest of the path.
    Binder(&'a Var, &'a [Step]),
    /// A wildcard discards it.
    Wildcard,
    /// The pattern looks at it: a literal, or a pattern with parts.
    Inspected,
}

/// The rest of `path` inside the payload of `ctor`, if the path goes there.
/// Follows the encoding of [`right_nested_sum`].
fn payload_path<'a>(
    ctors: &DataCtorRegistry,
    ctor: &SmolStr,
    mut path: &'a [Step],
) -> Option<&'a [Step]> {
    let names = &ctors.get_type(&ctors.get_ctor(ctor)?.parent)?.ctor_names;
    let index = names.iter().position(|name| name == ctor)?;
    for _ in 0..index {
        if path.first() == Some(&Step::Inside) {
            return Some(path);
        }
        path = path.strip_prefix(&[Step::Side(1)])?;
    }
    if index + 1 < names.len() && path.first() != Some(&Step::Inside) {
        path = path.strip_prefix(&[Step::Side(0)])?;
    }
    Some(path)
}

/// The field patterns that `path` goes to in a payload, and the rest of the
/// path. Follows the encoding of [`build_payload_ty`]. A path that ends at
/// the payload as a whole goes to no field.
fn field_paths<'a>(args: &'a [Pattern], mut path: &'a [Step]) -> Vec<(&'a Pattern, &'a [Step])> {
    let Some((last, init)) = args.split_last() else {
        return Vec::new();
    };
    for (i, arg) in init.iter().enumerate() {
        match path {
            [Step::Part(0), rest @ ..] => return vec![(arg, rest)],
            [Step::Part(1), rest @ ..] => path = rest,
            [Step::Inside, ..] => return args[i..].iter().map(|arg| (arg, path)).collect(),
            _ => return Vec::new(),
        }
    }
    vec![(last, path)]
}

/// What `pattern` does with the part of a value at `path`: nothing if the
/// pattern does not match a value that has this part. More than one thing
/// if it is not known which part it is.
fn reach<'a>(ctors: &DataCtorRegistry, pattern: &'a Pattern, path: &'a [Step]) -> Vec<Reached<'a>> {
    let fields: Vec<(&Pattern, &[Step])> = match (pattern, path) {
        (Pattern::Var(name), _) => return vec![Reached::Binder(name, path)],
        (Pattern::Wildcard, _) => return vec![Reached::Wildcard],
        (_, []) => return vec![Reached::Inspected],
        (Pattern::Pair(left, right), [Step::Inside, ..]) => vec![(left, path), (right, path)],
        (Pattern::Pair(left, _), [Step::Part(0), rest @ ..]) => vec![(left, rest)],
        (Pattern::Pair(_, right), [Step::Part(1), rest @ ..]) => vec![(right, rest)],
        (Pattern::Tuple(parts), [Step::Inside, ..]) => parts.iter().map(|p| (p, path)).collect(),
        (Pattern::Tuple(parts), [Step::Part(i), rest @ ..]) if *i < parts.len() => {
            vec![(&parts[*i], rest)]
        }
        (Pattern::Constructor { args, .. }, [Step::Inside, ..]) => {
            args.iter().map(|arg| (arg, path)).collect()
        }
        (Pattern::Constructor { ctor, args }, _) => match payload_path(ctors, ctor, path) {
            Some(rest) => field_paths(args, rest),
            None => Vec::new(),
        },
        _ => Vec::new(),
    };
    fields
        .into_iter()
        .flat_map(|(field, rest)| reach(ctors, field, rest))
        .collect()
}

/// The value of an expression of this form is the value of one of its
/// parts, or holds it. For a value of a type that is not linear, these are
/// the forms that pass on the promise of a `let!`: `let y = x` renames the
/// value, but `let y = x + 1` uses it.
fn passes_value_on(kind: &ExprKind) -> bool {
    matches!(
        kind,
        ExprKind::Var(_)
            // `check_app` works out what is in the result.
            | ExprKind::App { .. }
            | ExprKind::TypeApp { .. }
            | ExprKind::Let { .. }
            | ExprKind::LetLin { .. }
            | ExprKind::Block(_)
            | ExprKind::If { .. }
            | ExprKind::Region { .. }
            | ExprKind::Match { .. }
            | ExprKind::Case { .. }
            | ExprKind::Pair { .. }
            | ExprKind::Fst(_)
            | ExprKind::Snd(_)
            | ExprKind::TupleIndex { .. }
            | ExprKind::ListIndex { .. }
            | ExprKind::TupleLit(_)
            | ExprKind::ListLit(_)
            | ExprKind::Inl { .. }
            | ExprKind::Inr { .. }
            | ExprKind::Fold { .. }
            | ExprKind::Unfold(_)
    )
}

/// The name of the function that an application calls.
fn called(func: &Expr) -> Option<&Var> {
    match &func.kind {
        ExprKind::Var(name) | ExprKind::TypeApp { name, .. } => Some(name),
        ExprKind::App { func, .. } => called(func),
        _ => None,
    }
}

/// The parts of a value of type `ty`, and their types.
fn parts_of(ty: &Ty) -> Vec<(Step, &Ty)> {
    match ty {
        Ty::Prod { left, right } => vec![(Step::Part(0), left), (Step::Part(1), right)],
        Ty::Sum { left, right } => vec![(Step::Side(0), left), (Step::Side(1), right)],
        Ty::Tuple(parts) => parts
            .iter()
            .enumerate()
            .map(|(i, ty)| (Step::Part(i), ty))
            .collect(),
        Ty::List(element) => vec![(Step::Element, element)],
        Ty::Mu { .. }
        | Ty::ForAll { .. }
        | Ty::Region { .. }
        | Ty::Base(_)
        | Ty::String(_)
        | Ty::Secret(_)
        | Ty::Ref { .. }
        | Ty::Fun { .. }
        | Ty::Effectful { .. }
        | Ty::Borrow { .. }
        | Ty::Var(_)
        | Ty::Unif(_) => Vec::new(),
    }
}

/// Every place in a value of type `ty` that can have a promise, and if the
/// type there is a type variable. A unit value that is all there is in one side
/// of a sum is not one: `| Nil => ...` could not say that it uses it. The places in a recursive type are those
/// up to the first value of the same type in it.
fn places(ty: &Ty) -> Vec<(Vec<Step>, bool)> {
    places_for(ty, |_| true)
}

/// Those of [`places`] where the type is `wanted`. If a part of a type is,
/// the type itself must be too.
fn places_for(ty: &Ty, wanted: fn(&Ty) -> bool) -> Vec<(Vec<Step>, bool)> {
    type Bound = Vec<SmolStr>;
    type Out = Vec<(Vec<Step>, bool)>;
    fn walk(ty: &Ty, wanted: fn(&Ty) -> bool, at: &[Step], bound: &mut Bound, out: &mut Out) {
        if !wanted(ty) {
            return;
        }
        let inside = || ([at, &[Step::Inside]].concat(), false);
        match ty {
            // `fold` adds no step.
            Ty::Mu { var, body } => {
                out.push(inside());
                bound.push(var.clone());
                walk(body, wanted, at, bound, out);
                bound.pop();
                return;
            }
            Ty::ForAll { body: inner, .. } | Ty::Region { inner, .. } => {
                return walk(inner, wanted, at, bound, out);
            }
            _ => {}
        }
        let again = matches!(ty, Ty::Var(name) if bound.contains(name));
        if again {
            out.push(inside());
        }
        let variable = !again && matches!(ty, Ty::Var(_) | Ty::Unif(_));
        let nothing = *ty == Ty::Base(BaseTy::Unit) && matches!(at.last(), Some(Step::Side(_)));
        if !nothing {
            out.push((at.to_vec(), variable));
        }
        for (step, ty) in parts_of(ty) {
            walk(ty, wanted, &[at, &[step]].concat(), bound, out);
        }
    }
    let mut out = Vec::new();
    walk(ty, wanted, &[], &mut Vec::new(), &mut out);
    out
}

/// The recursive types around a type: the name and the body of each.
type Around<'a> = Vec<(&'a SmolStr, &'a Ty)>;

/// If there is a unit value at `path` in a value of type `ty`.
fn unit_at<'a>(ty: &'a Ty, path: &[Step], around: &mut Around<'a>) -> bool {
    match (ty, path) {
        (Ty::Mu { var, body }, _) => {
            around.push((var, body));
            unit_at(body, path, around)
        }
        (Ty::ForAll { body: inner, .. } | Ty::Region { inner, .. }, _) => {
            unit_at(inner, path, around)
        }
        (_, []) => *ty == Ty::Base(BaseTy::Unit),
        (_, [Step::Inside, rest @ ..]) => !rest.is_empty(),
        (Ty::Var(name), _) => match around.iter().rposition(|(var, _)| *var == name) {
            Some(i) => {
                let body = around[i].1;
                around.truncate(i + 1);
                unit_at(body, path, around)
            }
            None => false,
        },
        (_, [first, rest @ ..]) => parts_of(ty)
            .into_iter()
            .find(|(step, _)| step == first)
            .is_some_and(|(_, ty)| unit_at(ty, rest, around)),
    }
}

/// The places from [`places`] of `ty` that stand for the place at `path`. A
/// path below a type variable stays as it is.
fn known_places(ty: &Ty, path: &[Step]) -> Vec<Vec<Step>> {
    fn walk<'a>(
        ty: &'a Ty,
        at: &[Step],
        path: &[Step],
        around: &mut Around<'a>,
        out: &mut Vec<Vec<Step>>,
    ) {
        match (ty, path) {
            (_, []) => out.push(at.to_vec()),
            (Ty::Mu { .. }, [Step::Inside, ..]) => out.push([at, path].concat()),
            (Ty::Mu { var, body }, _) => {
                around.push((var, body));
                walk(body, at, path, around, out);
                around.pop();
            }
            (Ty::ForAll { body: inner, .. } | Ty::Region { inner, .. }, _) => {
                walk(inner, at, path, around, out);
            }
            (Ty::Var(name), _) if around.iter().any(|(var, _)| *var == name) => {
                let mut place = [at, &[Step::Inside]].concat();
                if unit_at(ty, path, &mut around.clone()) {
                    place.push(Step::Inside);
                }
                out.push(place);
            }
            // The value itself is all there is.
            (Ty::Base(_) | Ty::String(_) | Ty::Secret(_), _) => out.push(at.to_vec()),
            (_, [first, rest @ ..]) => {
                let known = out.len();
                for (step, ty) in parts_of(ty) {
                    let at = [at, &[step]].concat();
                    if *first == Step::Inside {
                        let unit = *ty == Ty::Base(BaseTy::Unit);
                        if !unit || !rest.is_empty() {
                            walk(ty, &at, path, around, out);
                        }
                    } else if *first == step {
                        walk(ty, &at, rest, around, out);
                    }
                }
                if out.len() == known {
                    out.push([at, path].concat());
                }
            }
        }
    }
    let mut out = Vec::new();
    walk(ty, &[], path, &mut Vec::new(), &mut out);
    out
}

/// `promises` of a value of type `ty`, each at the places that stand for
/// its place, and each one time.
fn at_known_places(ty: &Ty, promises: &[Promise]) -> Vec<Promise> {
    let mut out: Vec<Promise> = Vec::new();
    for promise in promises {
        for path in known_places(ty, &promise.path) {
            let promise = promise.moved(path);
            if !out.contains(&promise) {
                out.push(promise);
            }
        }
    }
    out
}

/// If a value of type `ty` can have a borrow in it. The type of a closure
/// does not say what it captured, and a type variable can stand for a
/// borrow.
pub fn may_hold_borrow(ty: &Ty) -> bool {
    match ty {
        Ty::Borrow { .. } | Ty::Fun { .. } | Ty::Effectful { .. } | Ty::Var(_) | Ty::Unif(_) => {
            true
        }
        Ty::Base(_) | Ty::String(_) | Ty::Secret(_) => false,
        Ty::Ref { inner, .. }
        | Ty::Region { inner, .. }
        | Ty::ForAll { body: inner, .. }
        | Ty::Mu { body: inner, .. }
        | Ty::List(inner) => may_hold_borrow(inner),
        Ty::Prod { left, right } | Ty::Sum { left, right } => {
            may_hold_borrow(left) || may_hold_borrow(right)
        }
        Ty::Tuple(elems) => elems.iter().any(may_hold_borrow),
    }
}

/// If a value of type `ty` can have a linear value in it. The type of a
/// function does not say what it holds, and a type variable can stand for
/// any type.
fn has_room(ty: &Ty) -> bool {
    match ty {
        Ty::Fun { .. } | Ty::Effectful { .. } | Ty::Var(_) | Ty::Unif(_) => true,
        Ty::Base(_) | Ty::Borrow { .. } => false,
        Ty::String(_) | Ty::Secret(_) => true,
        Ty::Ref { inner, .. }
        | Ty::Region { inner, .. }
        | Ty::ForAll { body: inner, .. }
        | Ty::Mu { body: inner, .. }
        | Ty::List(inner) => ty.is_linear() || has_room(inner),
        Ty::Prod { left, right } | Ty::Sum { left, right } => has_room(left) || has_room(right),
        Ty::Tuple(elems) => elems.iter().any(has_room),
    }
}

/// True when `ty` has a unification variable with no solution.
fn has_unif(ty: &Ty) -> bool {
    match ty {
        Ty::Unif(_) => true,
        Ty::Base(_) | Ty::String(_) | Ty::Secret(_) | Ty::Var(_) => false,
        Ty::Ref { inner, .. }
        | Ty::Region { inner, .. }
        | Ty::Borrow { inner, .. }
        | Ty::ForAll { body: inner, .. }
        | Ty::Mu { body: inner, .. }
        | Ty::List(inner) => has_unif(inner),
        Ty::Fun { param, ret } | Ty::Effectful { param, ret, .. } => {
            has_unif(param) || has_unif(ret)
        }
        Ty::Prod { left, right } | Ty::Sum { left, right } => has_unif(left) || has_unif(right),
        Ty::Tuple(elems) => elems.iter().any(has_unif),
    }
}

/// Reject a generic function that reaches itself, through calls between
/// generic functions of this module, with a type argument that is not one
/// of the type parameters of the caller. Monomorphisation makes one copy
/// of a generic function for each set of type arguments; with this rule
/// every such cycle uses a finite set of types, so the copies end.
/// (A cycle cannot leave the module: imports have no cycle.)
fn check_polymorphic_recursion(tc: &TypeChecker, module: &Module) -> Result<(), SpannedTypeError> {
    let generic: HashMap<&Var, &Vec<SmolStr>> = module
        .decls
        .iter()
        .filter_map(|decl| match decl {
            Decl::Fn {
                name, type_params, ..
            } if !type_params.is_empty() => Some((name, type_params)),
            _ => None,
        })
        .collect();
    let calls: Vec<_> = tc
        .generic_calls
        .iter()
        .filter(|(_, callee, ..)| generic.contains_key(callee))
        .collect();
    let reaches = |from: &Var, to: &Var| {
        let (mut stack, mut seen) = (vec![from], HashSet::new());
        while let Some(f) = stack.pop() {
            if f == to {
                return true;
            }
            if seen.insert(f) {
                stack.extend(calls.iter().filter(|c| &c.0 == f).map(|c| &c.1));
            }
        }
        false
    };
    for (caller, callee, args, span) in &calls {
        let own = |arg: &Ty| matches!(arg, Ty::Var(v) if generic[caller].contains(v));
        if !args.iter().all(own) && reaches(callee, caller) {
            return Err(SpannedTypeError {
                error: TypeError::PolymorphicRecursion(caller.clone()),
                span: *span,
            });
        }
    }
    Ok(())
}

/// Type check a single expression.
pub fn type_check_expr(expr: &Expr) -> Result<Ty, SpannedTypeError> {
    let mut tc = TypeChecker::new();
    tc.check(expr)
}

/// Type check a single expression (alias for type_check_expr).
pub fn type_check(expr: &Expr) -> Result<Ty, SpannedTypeError> {
    type_check_expr(expr)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ephapax_syntax::{Span, Visibility};

    fn dummy_expr(kind: ExprKind) -> Expr {
        Expr::new(kind, Span::dummy())
    }

    /// Helper to match on the inner TypeError, ignoring the span.
    fn err_kind(result: &Result<Ty, SpannedTypeError>) -> Option<&TypeError> {
        match result {
            Err(spanned) => Some(&spanned.error),
            Ok(_) => None,
        }
    }

    #[test]
    fn test_literal_typing() {
        let mut tc = TypeChecker::new();
        let expr = dummy_expr(ExprKind::Lit(Literal::I32(42)));
        assert_eq!(tc.check(&expr).unwrap(), Ty::Base(BaseTy::I32));
    }

    #[test]
    fn test_linear_variable_reuse() {
        let mut tc = TypeChecker::new();
        tc.ctx.enter_region("r".into());
        tc.ctx
            .extend("s".into(), Ty::String("r".into()), BindingForm::LetBang);

        let var = dummy_expr(ExprKind::Var("s".into()));
        assert!(tc.check(&var).is_ok());

        let var2 = dummy_expr(ExprKind::Var("s".into()));
        assert!(matches!(
            err_kind(&tc.check(&var2)),
            Some(TypeError::LinearVariableReused(_))
        ));
    }

    #[test]
    fn test_if_branch_agreement_both_consume() {
        let mut tc = TypeChecker::new();
        tc.ctx.enter_region("r".into());
        tc.ctx
            .extend("s".into(), Ty::String("r".into()), BindingForm::LetBang);

        let expr = dummy_expr(ExprKind::If {
            cond: Box::new(dummy_expr(ExprKind::Lit(Literal::Bool(true)))),
            then_branch: Box::new(dummy_expr(ExprKind::Drop(Box::new(dummy_expr(
                ExprKind::Var("s".into()),
            ))))),
            else_branch: Box::new(dummy_expr(ExprKind::Drop(Box::new(dummy_expr(
                ExprKind::Var("s".into()),
            ))))),
        });

        assert!(tc.check(&expr).is_ok());
    }

    #[test]
    fn test_if_branch_agreement_neither_consume() {
        let mut tc = TypeChecker::new();
        tc.ctx.enter_region("r".into());
        tc.ctx
            .extend("s".into(), Ty::String("r".into()), BindingForm::LetBang);

        let expr = dummy_expr(ExprKind::If {
            cond: Box::new(dummy_expr(ExprKind::Lit(Literal::Bool(true)))),
            then_branch: Box::new(dummy_expr(ExprKind::Lit(Literal::I32(1)))),
            else_branch: Box::new(dummy_expr(ExprKind::Lit(Literal::I32(2)))),
        });

        assert!(tc.check(&expr).is_ok());
    }

    #[test]
    fn test_if_branch_disagreement_then_consumes() {
        let mut tc = TypeChecker::new();
        tc.ctx.enter_region("r".into());
        tc.ctx
            .extend("s".into(), Ty::String("r".into()), BindingForm::LetBang);

        let expr = dummy_expr(ExprKind::If {
            cond: Box::new(dummy_expr(ExprKind::Lit(Literal::Bool(true)))),
            then_branch: Box::new(dummy_expr(ExprKind::Drop(Box::new(dummy_expr(
                ExprKind::Var("s".into()),
            ))))),
            else_branch: Box::new(dummy_expr(ExprKind::Lit(Literal::Unit))),
        });

        let result = tc.check(&expr);
        assert!(
            matches!(
                err_kind(&result),
                Some(TypeError::BranchLinearityMismatchDetailed { .. })
            ),
            "Expected BranchLinearityMismatchDetailed, got {:?}",
            result
        );
    }

    #[test]
    fn test_if_branch_disagreement_else_consumes() {
        let mut tc = TypeChecker::new();
        tc.ctx.enter_region("r".into());
        tc.ctx
            .extend("s".into(), Ty::String("r".into()), BindingForm::LetBang);

        let expr = dummy_expr(ExprKind::If {
            cond: Box::new(dummy_expr(ExprKind::Lit(Literal::Bool(true)))),
            then_branch: Box::new(dummy_expr(ExprKind::Lit(Literal::Unit))),
            else_branch: Box::new(dummy_expr(ExprKind::Drop(Box::new(dummy_expr(
                ExprKind::Var("s".into()),
            ))))),
        });

        let result = tc.check(&expr);
        assert!(
            matches!(
                err_kind(&result),
                Some(TypeError::BranchLinearityMismatchDetailed { .. })
            ),
            "Expected BranchLinearityMismatchDetailed, got {:?}",
            result
        );
    }

    #[test]
    fn test_borrow_does_not_consume() {
        let mut tc = TypeChecker::new();
        tc.ctx.enter_region("r".into());
        tc.ctx
            .extend("s".into(), Ty::String("r".into()), BindingForm::LetBang);

        let borrow_expr = dummy_expr(ExprKind::Borrow {
            inner: Box::new(dummy_expr(ExprKind::Var("s".into()))),
            mutable: false,
        });
        let result = tc.check(&borrow_expr);
        assert!(result.is_ok());

        let var = dummy_expr(ExprKind::Var("s".into()));
        let result2 = tc.check(&var);
        assert!(result2.is_ok(), "Variable should not be consumed by borrow");
    }

    #[test]
    fn a_discarded_borrow_does_not_hold_its_owner() {
        let mut tc = TypeChecker::new();
        tc.ctx.enter_region("r".into());
        tc.ctx
            .extend("s".into(), Ty::String("r".into()), BindingForm::LetBang);
        let var = || Box::new(dummy_expr(ExprKind::Var("s".into())));
        let block = dummy_expr(ExprKind::Block(vec![
            dummy_expr(ExprKind::Borrow {
                inner: var(),
                mutable: false,
            }),
            dummy_expr(ExprKind::Drop(var())),
        ]));
        assert!(tc.check(&block).is_ok());
    }

    #[test]
    fn a_return_clause_takes_over_the_borrow() {
        let var = |name: &str| Box::new(dummy_expr(ExprKind::Var(name.into())));
        let check = |last: Expr| {
            let mut tc = TypeChecker::new();
            tc.ctx.enter_region("r".into());
            tc.ctx
                .extend("s".into(), Ty::String("r".into()), BindingForm::LetBang);
            tc.check(&dummy_expr(ExprKind::Handle {
                body: Box::new(dummy_expr(ExprKind::Borrow {
                    inner: var("s"),
                    mutable: false,
                })),
                clauses: vec![ephapax_syntax::HandlerClause {
                    op: "".into(),
                    params: vec!["x".into()],
                    resume_mode: None,
                    body: dummy_expr(ExprKind::Block(vec![
                        dummy_expr(ExprKind::Drop(var("s"))),
                        last,
                    ])),
                }],
            }))
        };
        assert!(check(dummy_expr(ExprKind::Lit(Literal::I32(0)))).is_ok());
        assert!(matches!(
            err_kind(&check(dummy_expr(ExprKind::StringLen(var("x"))))),
            Some(TypeError::BorrowOutlivesOwner { .. })
        ));
    }

    /// A body with an error leaves its promises behind. [`TypeChecker::attempt`]
    /// takes them away too, so no program shows a difference.
    #[test]
    fn the_check_of_a_body_starts_with_nothing_of_the_last_one() {
        let mut tc = TypeChecker::new();
        let (int, unit) = (Ty::Base(BaseTy::I32), Ty::Base(BaseTy::Unit));
        // let! n = 5 in n, which is not a `()`.
        let wrong = dummy_expr(ExprKind::LetLin {
            name: "n".into(),
            ty: None,
            value: Box::new(dummy_expr(ExprKind::Lit(Literal::I32(5)))),
            body: Box::new(dummy_expr(ExprKind::Var("n".into()))),
        });
        assert!(fn_body(&mut tc, &[], &unit, &wrong, None).is_err());
        assert_eq!(tc.carried.len(), 1, "the first body left its promise");
        let loan: Loan = ("s".into(), 0);
        tc.lent.push(loan.clone());
        tc.loans_used.push(loan);

        let one = dummy_expr(ExprKind::Lit(Literal::I32(1)));
        let body = fn_body(&mut tc, &[], &int, &one, None);
        assert!(body.is_ok_and(|b| b.promises.is_empty()));
        assert!(tc.lent.is_empty() && tc.loans_used.is_empty());
    }

    #[test]
    fn test_borrow_then_consume_ok() {
        let mut tc = TypeChecker::new();
        tc.ctx.enter_region("r".into());
        tc.ctx
            .extend("s".into(), Ty::String("r".into()), BindingForm::LetBang);

        let borrow_expr = dummy_expr(ExprKind::Borrow {
            inner: Box::new(dummy_expr(ExprKind::Var("s".into()))),
            mutable: false,
        });
        assert!(tc.check(&borrow_expr).is_ok());

        let drop_expr = dummy_expr(ExprKind::Drop(Box::new(dummy_expr(ExprKind::Var(
            "s".into(),
        )))));
        assert!(tc.check(&drop_expr).is_ok());

        let var = dummy_expr(ExprKind::Var("s".into()));
        assert!(matches!(
            err_kind(&tc.check(&var)),
            Some(TypeError::LinearVariableReused(_))
        ));
    }

    #[test]
    fn test_string_literal_error() {
        let mut tc = TypeChecker::new();
        let expr = dummy_expr(ExprKind::Lit(Literal::String("hello".to_string())));
        assert!(matches!(
            err_kind(&tc.check(&expr)),
            Some(TypeError::UnallocatedStringLiteral)
        ));
    }

    #[test]
    fn test_let_annotation_match() {
        let mut tc = TypeChecker::new();
        let expr = dummy_expr(ExprKind::Let {
            name: "x".into(),
            ty: Some(Ty::Base(BaseTy::I32)),
            value: Box::new(dummy_expr(ExprKind::Lit(Literal::I32(42)))),
            body: Box::new(dummy_expr(ExprKind::Var("x".into()))),
        });
        assert_eq!(tc.check(&expr).unwrap(), Ty::Base(BaseTy::I32));
    }

    #[test]
    fn test_let_annotation_mismatch() {
        let mut tc = TypeChecker::new();
        let expr = dummy_expr(ExprKind::Let {
            name: "x".into(),
            ty: Some(Ty::Base(BaseTy::Bool)),
            value: Box::new(dummy_expr(ExprKind::Lit(Literal::I32(42)))),
            body: Box::new(dummy_expr(ExprKind::Var("x".into()))),
        });
        assert!(matches!(
            err_kind(&tc.check(&expr)),
            Some(TypeError::AnnotationMismatch { .. })
        ));
    }

    #[test]
    fn test_pair_typing() {
        let mut tc = TypeChecker::new();
        let expr = dummy_expr(ExprKind::Pair {
            left: Box::new(dummy_expr(ExprKind::Lit(Literal::I32(1)))),
            right: Box::new(dummy_expr(ExprKind::Lit(Literal::Bool(true)))),
        });
        assert_eq!(
            tc.check(&expr).unwrap(),
            Ty::Prod {
                left: Box::new(Ty::Base(BaseTy::I32)),
                right: Box::new(Ty::Base(BaseTy::Bool)),
            }
        );
    }

    #[test]
    fn test_fst_unrestricted() {
        let mut tc = TypeChecker::new();
        let expr = dummy_expr(ExprKind::Fst(Box::new(dummy_expr(ExprKind::Pair {
            left: Box::new(dummy_expr(ExprKind::Lit(Literal::I32(1)))),
            right: Box::new(dummy_expr(ExprKind::Lit(Literal::Bool(true)))),
        }))));
        assert_eq!(tc.check(&expr).unwrap(), Ty::Base(BaseTy::I32));
    }

    #[test]
    fn test_fst_linear_snd_rejected() {
        let mut tc = TypeChecker::new();
        tc.ctx.enter_region("r".into());
        tc.ctx
            .extend("s".into(), Ty::String("r".into()), BindingForm::LetBang);

        let expr = dummy_expr(ExprKind::Fst(Box::new(dummy_expr(ExprKind::Pair {
            left: Box::new(dummy_expr(ExprKind::Lit(Literal::I32(1)))),
            right: Box::new(dummy_expr(ExprKind::Var("s".into()))),
        }))));
        assert!(matches!(
            err_kind(&tc.check(&expr)),
            Some(TypeError::LinearProjectionDiscard(_))
        ));
    }

    #[test]
    fn test_inl_typing() {
        let mut tc = TypeChecker::new();
        let expr = dummy_expr(ExprKind::Inl {
            ty: Ty::Base(BaseTy::Bool),
            value: Box::new(dummy_expr(ExprKind::Lit(Literal::I32(42)))),
        });
        assert_eq!(
            tc.check(&expr).unwrap(),
            Ty::Sum {
                left: Box::new(Ty::Base(BaseTy::I32)),
                right: Box::new(Ty::Base(BaseTy::Bool)),
            }
        );
    }

    #[test]
    fn test_case_analysis() {
        let mut tc = TypeChecker::new();
        let expr = dummy_expr(ExprKind::Case {
            scrutinee: Box::new(dummy_expr(ExprKind::Inl {
                ty: Ty::Base(BaseTy::Bool),
                value: Box::new(dummy_expr(ExprKind::Lit(Literal::I32(42)))),
            })),
            left_var: "x".into(),
            left_body: Box::new(dummy_expr(ExprKind::Var("x".into()))),
            right_var: "y".into(),
            right_body: Box::new(dummy_expr(ExprKind::Lit(Literal::I32(0)))),
        });
        assert_eq!(tc.check(&expr).unwrap(), Ty::Base(BaseTy::I32));
    }

    #[test]
    fn test_region_string_allocation() {
        let mut tc = TypeChecker::new();
        let expr = dummy_expr(ExprKind::Region {
            name: "r".into(),
            body: Box::new(dummy_expr(ExprKind::StringNew {
                region: "r".into(),
                value: "hello".to_string(),
            })),
        });
        assert!(matches!(
            err_kind(&tc.check(&expr)),
            Some(TypeError::RegionEscape { .. })
        ));
    }

    #[test]
    fn test_region_non_escaping() {
        let mut tc = TypeChecker::new();
        let expr = dummy_expr(ExprKind::Region {
            name: "r".into(),
            body: Box::new(dummy_expr(ExprKind::Block(vec![
                dummy_expr(ExprKind::LetLin {
                    name: "s".into(),
                    ty: None,
                    value: Box::new(dummy_expr(ExprKind::StringNew {
                        region: "r".into(),
                        value: "hi".to_string(),
                    })),
                    body: Box::new(dummy_expr(ExprKind::Drop(Box::new(dummy_expr(
                        ExprKind::Var("s".into()),
                    ))))),
                }),
                dummy_expr(ExprKind::Lit(Literal::Unit)),
            ]))),
        });
        assert!(tc.check(&expr).is_ok());
    }

    #[test]
    fn test_inactive_region_error() {
        let mut tc = TypeChecker::new();
        let expr = dummy_expr(ExprKind::StringNew {
            region: "r".into(),
            value: "hello".to_string(),
        });
        assert!(matches!(
            err_kind(&tc.check(&expr)),
            Some(TypeError::InactiveRegion(_))
        ));
    }

    #[test]
    fn test_lambda_typing() {
        let mut tc = TypeChecker::new();
        let expr = dummy_expr(ExprKind::Lambda {
            param: "x".into(),
            param_ty: Ty::Base(BaseTy::I32),
            body: Box::new(dummy_expr(ExprKind::Var("x".into()))),
        });
        assert_eq!(
            tc.check(&expr).unwrap(),
            Ty::Fun {
                param: Box::new(Ty::Base(BaseTy::I32)),
                ret: Box::new(Ty::Base(BaseTy::I32)),
            }
        );
    }

    #[test]
    fn test_function_application() {
        let mut tc = TypeChecker::new();
        let expr = dummy_expr(ExprKind::App {
            func: Box::new(dummy_expr(ExprKind::Lambda {
                param: "x".into(),
                param_ty: Ty::Base(BaseTy::I32),
                body: Box::new(dummy_expr(ExprKind::Var("x".into()))),
            })),
            arg: Box::new(dummy_expr(ExprKind::Lit(Literal::I32(42)))),
        });
        assert_eq!(tc.check(&expr).unwrap(), Ty::Base(BaseTy::I32));
    }

    #[test]
    fn test_application_type_mismatch() {
        let mut tc = TypeChecker::new();
        let expr = dummy_expr(ExprKind::App {
            func: Box::new(dummy_expr(ExprKind::Lambda {
                param: "x".into(),
                param_ty: Ty::Base(BaseTy::I32),
                body: Box::new(dummy_expr(ExprKind::Var("x".into()))),
            })),
            arg: Box::new(dummy_expr(ExprKind::Lit(Literal::Bool(true)))),
        });
        assert!(matches!(
            err_kind(&tc.check(&expr)),
            Some(TypeError::TypeMismatch { .. })
        ));
    }

    #[test]
    fn test_copy_unrestricted_ok() {
        let mut tc = TypeChecker::new();
        let expr = dummy_expr(ExprKind::Copy(Box::new(dummy_expr(ExprKind::Lit(
            Literal::I32(42),
        )))));
        assert_eq!(
            tc.check(&expr).unwrap(),
            Ty::Prod {
                left: Box::new(Ty::Base(BaseTy::I32)),
                right: Box::new(Ty::Base(BaseTy::I32)),
            }
        );
    }

    #[test]
    fn test_copy_linear_rejected() {
        let mut tc = TypeChecker::new();
        tc.ctx.enter_region("r".into());
        tc.ctx
            .extend("s".into(), Ty::String("r".into()), BindingForm::LetBang);

        let expr = dummy_expr(ExprKind::Copy(Box::new(dummy_expr(ExprKind::Var(
            "s".into(),
        )))));
        assert!(matches!(
            err_kind(&tc.check(&expr)),
            Some(TypeError::CannotCopyLinear(_))
        ));
    }

    #[test]
    fn test_drop_linear_ok() {
        let mut tc = TypeChecker::new();
        tc.ctx.enter_region("r".into());
        tc.ctx
            .extend("s".into(), Ty::String("r".into()), BindingForm::LetBang);

        let expr = dummy_expr(ExprKind::Drop(Box::new(dummy_expr(ExprKind::Var(
            "s".into(),
        )))));
        assert_eq!(tc.check(&expr).unwrap(), Ty::Base(BaseTy::Unit));
    }

    #[test]
    fn test_drop_unrestricted_rejected() {
        let mut tc = TypeChecker::new();
        let expr = dummy_expr(ExprKind::Drop(Box::new(dummy_expr(ExprKind::Lit(
            Literal::I32(42),
        )))));
        assert!(matches!(
            err_kind(&tc.check(&expr)),
            Some(TypeError::UnnecessaryDrop)
        ));
    }

    #[test]
    fn test_module_basic() {
        let module = Module {
            name: "test".into(),
            imports: vec![],
            decls: vec![Decl::Fn {
                name: "add".into(),
                visibility: Visibility::Private,
                type_params: vec![],
                params: vec![
                    ("a".into(), Ty::Base(BaseTy::I32)),
                    ("b".into(), Ty::Base(BaseTy::I32)),
                ],
                ret_ty: Ty::Base(BaseTy::I32),
                body: dummy_expr(ExprKind::BinOp {
                    op: BinOp::Add,
                    left: Box::new(dummy_expr(ExprKind::Var("a".into()))),
                    right: Box::new(dummy_expr(ExprKind::Var("b".into()))),
                }),
            }],
        };
        assert!(type_check_module(&module).is_ok());
    }

    #[test]
    fn test_module_return_type_mismatch() {
        let module = Module {
            name: "test".into(),
            imports: vec![],
            decls: vec![Decl::Fn {
                name: "bad".into(),
                visibility: Visibility::Private,
                type_params: vec![],
                params: vec![],
                ret_ty: Ty::Base(BaseTy::Bool),
                body: dummy_expr(ExprKind::Lit(Literal::I32(42))),
            }],
        };
        assert!(matches!(
            type_check_module(&module).map_err(|e| e.error),
            Err(TypeError::TypeMismatch { .. })
        ));
    }

    // ===== DYADIC DESIGN: let (affine) vs let! (linear) Tests =====

    #[test]
    fn test_let_bang_rejects_unconsumed() {
        let mut tc = TypeChecker::new();
        tc.ctx.enter_region("r".into());

        let expr = dummy_expr(ExprKind::LetLin {
            name: "s".into(),
            ty: None,
            value: Box::new(dummy_expr(ExprKind::StringNew {
                region: "r".into(),
                value: "hello".to_string(),
            })),
            body: Box::new(dummy_expr(ExprKind::Lit(Literal::Unit))),
        });

        assert!(
            matches!(
                err_kind(&tc.check(&expr)),
                Some(TypeError::LinearVariableNotConsumed(_))
            ),
            "let! unconsumed must be rejected"
        );
    }

    #[test]
    fn test_let_allows_unconsumed_linear() {
        let mut tc = TypeChecker::new();
        tc.ctx.enter_region("r".into());

        let expr = dummy_expr(ExprKind::Let {
            name: "s".into(),
            ty: None,
            value: Box::new(dummy_expr(ExprKind::StringNew {
                region: "r".into(),
                value: "hello".to_string(),
            })),
            body: Box::new(dummy_expr(ExprKind::Lit(Literal::Unit))),
        });

        assert!(
            tc.check(&expr).is_ok(),
            "let (affine) should allow unconsumed linear values"
        );
    }

    #[test]
    fn test_let_bang_rejects_unconsumed_unrestricted() {
        let mut tc = TypeChecker::new();

        let expr = dummy_expr(ExprKind::LetLin {
            name: "x".into(),
            ty: None,
            value: Box::new(dummy_expr(ExprKind::Lit(Literal::I32(42)))),
            body: Box::new(dummy_expr(ExprKind::Lit(Literal::Unit))),
        });

        assert!(
            matches!(
                err_kind(&tc.check(&expr)),
                Some(TypeError::LinearVariableNotConsumed(_))
            ),
            "let! of unrestricted type must still reject unconsumed"
        );
    }

    #[test]
    fn test_linear_rejects_double_use() {
        let mut tc = TypeChecker::new();
        tc.ctx.enter_region("r".into());
        tc.ctx
            .extend("s".into(), Ty::String("r".into()), BindingForm::LetBang);

        let var1 = dummy_expr(ExprKind::Var("s".into()));
        assert!(tc.check(&var1).is_ok());

        let var2 = dummy_expr(ExprKind::Var("s".into()));
        assert!(
            matches!(
                err_kind(&tc.check(&var2)),
                Some(TypeError::LinearVariableReused(_))
            ),
            "Double use of linear variable must be rejected"
        );
    }

    #[test]
    fn test_module_rejects_unconsumed_linear_param() {
        let module = Module {
            name: "test".into(),
            imports: vec![],
            decls: vec![Decl::Fn {
                name: "forget".into(),
                visibility: Visibility::Private,
                type_params: vec![],
                params: vec![("s".into(), Ty::String("r".into()))],
                ret_ty: Ty::Base(BaseTy::Unit),
                body: dummy_expr(ExprKind::Lit(Literal::Unit)),
            }],
        };

        assert!(
            type_check_module(&module).is_err(),
            "Unconsumed linear param must be rejected"
        );
    }

    #[test]
    fn test_if_branches_must_agree_on_linear_consumption() {
        let mut tc = TypeChecker::new();
        tc.ctx.enter_region("r".into());
        tc.ctx
            .extend("s".into(), Ty::String("r".into()), BindingForm::LetBang);

        let expr = dummy_expr(ExprKind::If {
            cond: Box::new(dummy_expr(ExprKind::Lit(Literal::Bool(true)))),
            then_branch: Box::new(dummy_expr(ExprKind::Drop(Box::new(dummy_expr(
                ExprKind::Var("s".into()),
            ))))),
            else_branch: Box::new(dummy_expr(ExprKind::Lit(Literal::Unit))),
        });

        assert!(
            matches!(
                err_kind(&tc.check(&expr)),
                Some(TypeError::BranchLinearityMismatchDetailed { .. })
            ),
            "Branch disagreement on linear consumption must be rejected"
        );
    }

    #[test]
    fn test_arithmetic_typing() {
        let mut tc = TypeChecker::new();
        let expr = dummy_expr(ExprKind::BinOp {
            op: BinOp::Add,
            left: Box::new(dummy_expr(ExprKind::Lit(Literal::I32(1)))),
            right: Box::new(dummy_expr(ExprKind::Lit(Literal::I32(2)))),
        });
        assert_eq!(tc.check(&expr).unwrap(), Ty::Base(BaseTy::I32));
    }

    #[test]
    fn test_comparison_returns_bool() {
        let mut tc = TypeChecker::new();
        let expr = dummy_expr(ExprKind::BinOp {
            op: BinOp::Lt,
            left: Box::new(dummy_expr(ExprKind::Lit(Literal::I32(1)))),
            right: Box::new(dummy_expr(ExprKind::Lit(Literal::I32(2)))),
        });
        assert_eq!(tc.check(&expr).unwrap(), Ty::Base(BaseTy::Bool));
    }

    #[test]
    fn test_negation_typing() {
        let mut tc = TypeChecker::new();
        let expr = dummy_expr(ExprKind::UnaryOp {
            op: UnaryOp::Neg,
            operand: Box::new(dummy_expr(ExprKind::Lit(Literal::I32(42)))),
        });
        assert_eq!(tc.check(&expr).unwrap(), Ty::Base(BaseTy::I32));
    }

    #[test]
    fn test_span_propagation() {
        // Verify that error spans point to the right expression.
        let mut tc = TypeChecker::new();
        let inner = Expr::new(
            ExprKind::Lit(Literal::String("bare".into())),
            Span::new(10, 25),
        );
        let outer = Expr::new(
            ExprKind::Let {
                name: "x".into(),
                ty: None,
                value: Box::new(inner),
                body: Box::new(dummy_expr(ExprKind::Var("x".into()))),
            },
            Span::new(0, 40),
        );
        let result = tc.check(&outer);
        let err = result.unwrap_err();
        // The error should point to the string literal (inner), not the let (outer)
        assert_eq!(err.span, Span::new(10, 25));
        assert!(matches!(err.error, TypeError::UnallocatedStringLiteral));
    }

    // ===== GENERICS / POLYMORPHISM Tests =====

    #[test]
    fn test_generic_identity_function() {
        // fn identity<T>(x: T) : T = x
        let module = Module {
            name: "test".into(),
            imports: vec![],
            decls: vec![Decl::Fn {
                name: "identity".into(),
                visibility: Visibility::Private,
                type_params: vec!["T".into()],
                params: vec![("x".into(), Ty::Var("T".into()))],
                ret_ty: Ty::Var("T".into()),
                body: dummy_expr(ExprKind::Var("x".into())),
            }],
        };
        assert!(type_check_module(&module).is_ok());
    }

    #[test]
    fn test_generic_identity_called_with_i32() {
        // fn identity<T>(x: T) : T = x
        // fn main() : I32 = identity(42)
        let module = Module {
            name: "test".into(),
            imports: vec![],
            decls: vec![
                Decl::Fn {
                    name: "identity".into(),
                    visibility: Visibility::Private,
                    type_params: vec!["T".into()],
                    params: vec![("x".into(), Ty::Var("T".into()))],
                    ret_ty: Ty::Var("T".into()),
                    body: dummy_expr(ExprKind::Var("x".into())),
                },
                Decl::Fn {
                    name: "main".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body: dummy_expr(ExprKind::App {
                        func: Box::new(dummy_expr(ExprKind::Var("identity".into()))),
                        arg: Box::new(dummy_expr(ExprKind::Lit(Literal::I32(42)))),
                    }),
                },
            ],
        };
        assert!(type_check_module(&module).is_ok());
    }

    #[test]
    fn test_generic_identity_called_with_bool() {
        // fn identity<T>(x: T) : T = x
        // fn main() : Bool = identity(true)
        let module = Module {
            name: "test".into(),
            imports: vec![],
            decls: vec![
                Decl::Fn {
                    name: "identity".into(),
                    visibility: Visibility::Private,
                    type_params: vec!["T".into()],
                    params: vec![("x".into(), Ty::Var("T".into()))],
                    ret_ty: Ty::Var("T".into()),
                    body: dummy_expr(ExprKind::Var("x".into())),
                },
                Decl::Fn {
                    name: "main".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Base(BaseTy::Bool),
                    body: dummy_expr(ExprKind::App {
                        func: Box::new(dummy_expr(ExprKind::Var("identity".into()))),
                        arg: Box::new(dummy_expr(ExprKind::Lit(Literal::Bool(true)))),
                    }),
                },
            ],
        };
        assert!(type_check_module(&module).is_ok());
    }

    #[test]
    fn test_generic_identity_wrong_return_type() {
        // fn identity<T>(x: T) : T = x
        // fn main() : Bool = identity(42)  — returns I32, not Bool
        let module = Module {
            name: "test".into(),
            imports: vec![],
            decls: vec![
                Decl::Fn {
                    name: "identity".into(),
                    visibility: Visibility::Private,
                    type_params: vec!["T".into()],
                    params: vec![("x".into(), Ty::Var("T".into()))],
                    ret_ty: Ty::Var("T".into()),
                    body: dummy_expr(ExprKind::Var("x".into())),
                },
                Decl::Fn {
                    name: "main".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Base(BaseTy::Bool),
                    body: dummy_expr(ExprKind::App {
                        func: Box::new(dummy_expr(ExprKind::Var("identity".into()))),
                        arg: Box::new(dummy_expr(ExprKind::Lit(Literal::I32(42)))),
                    }),
                },
            ],
        };
        assert!(type_check_module(&module).is_err());
    }

    #[test]
    fn test_generic_two_params() {
        // fn pair<A, B>(x: A, y: B) : (A, B) = (x, y)
        // fn main() : I32 = fst(pair(42, true))
        let generic = |name: &str, ret_ty: Ty, body: Expr| Decl::Fn {
            name: name.into(),
            visibility: Visibility::Private,
            type_params: vec!["A".into(), "B".into()],
            params: vec![
                ("x".into(), Ty::Var("A".into())),
                ("y".into(), Ty::Var("B".into())),
            ],
            ret_ty,
            body,
        };
        let var = |name: &str| dummy_expr(ExprKind::Var(name.into()));
        // callee(42)(true) — curried application
        let call = |callee: &str| {
            dummy_expr(ExprKind::App {
                func: Box::new(dummy_expr(ExprKind::App {
                    func: Box::new(var(callee)),
                    arg: Box::new(dummy_expr(ExprKind::Lit(Literal::I32(42)))),
                })),
                arg: Box::new(dummy_expr(ExprKind::Lit(Literal::Bool(true)))),
            })
        };
        let main = |body: Expr| Decl::Fn {
            name: "main".into(),
            visibility: Visibility::Private,
            type_params: vec![],
            params: vec![],
            ret_ty: Ty::Base(BaseTy::I32),
            body,
        };
        let module = |decls| Module {
            name: "test".into(),
            imports: vec![],
            decls,
        };

        let pair_ty = Ty::Prod {
            left: Box::new(Ty::Var("A".into())),
            right: Box::new(Ty::Var("B".into())),
        };
        let pair_body = dummy_expr(ExprKind::Pair {
            left: Box::new(var("x")),
            right: Box::new(var("y")),
        });
        let ok = module(vec![
            generic("pair", pair_ty, pair_body),
            main(dummy_expr(ExprKind::Fst(Box::new(call("pair"))))),
        ]);
        assert!(type_check_module(&ok).is_ok());

        // fn const_fn<A, B>(x: A, y: B) : A = x
        // `y` can have a linear type in a use of `const_fn`, so the body
        // must consume it (v2 plan E7: a type parameter is linear).
        let discards = module(vec![
            generic("const_fn", Ty::Var("A".into()), var("x")),
            main(call("const_fn")),
        ]);
        assert!(matches!(
            type_check_module(&discards),
            Err(SpannedTypeError {
                error: TypeError::LinearVariableNotConsumed(name),
                ..
            }) if name == "y"
        ));
    }

    #[test]
    fn test_generic_called_multiple_times_different_types() {
        // fn identity<T>(x: T) : T = x
        // fn main() : I32 =
        //   let a = identity(42) in     -- T = I32
        //   let b = identity(true) in   -- T = Bool (fresh instantiation)
        //   a
        let module = Module {
            name: "test".into(),
            imports: vec![],
            decls: vec![
                Decl::Fn {
                    name: "identity".into(),
                    visibility: Visibility::Private,
                    type_params: vec!["T".into()],
                    params: vec![("x".into(), Ty::Var("T".into()))],
                    ret_ty: Ty::Var("T".into()),
                    body: dummy_expr(ExprKind::Var("x".into())),
                },
                Decl::Fn {
                    name: "main".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body: dummy_expr(ExprKind::Let {
                        name: "a".into(),
                        ty: None,
                        value: Box::new(dummy_expr(ExprKind::App {
                            func: Box::new(dummy_expr(ExprKind::Var("identity".into()))),
                            arg: Box::new(dummy_expr(ExprKind::Lit(Literal::I32(42)))),
                        })),
                        body: Box::new(dummy_expr(ExprKind::Let {
                            name: "b".into(),
                            ty: None,
                            value: Box::new(dummy_expr(ExprKind::App {
                                func: Box::new(dummy_expr(ExprKind::Var("identity".into()))),
                                arg: Box::new(dummy_expr(ExprKind::Lit(Literal::Bool(true)))),
                            })),
                            body: Box::new(dummy_expr(ExprKind::Var("a".into()))),
                        })),
                    }),
                },
            ],
        };
        assert!(type_check_module(&module).is_ok());
    }

    #[test]
    fn test_unification_basic() {
        // Directly test the unification engine
        let mut tc = TypeChecker::new();
        let s = Span::dummy();

        // Unify I32 with I32 — should succeed
        assert!(tc
            .unify(s, &Ty::Base(BaseTy::I32), &Ty::Base(BaseTy::I32))
            .is_ok());

        // Unify I32 with Bool — should fail
        assert!(tc
            .unify(s, &Ty::Base(BaseTy::I32), &Ty::Base(BaseTy::Bool))
            .is_err());

        // Unify ?0 with I32 — should succeed and solve ?0 = I32
        let u = tc.fresh_unif();
        assert!(tc.unify(s, &u, &Ty::Base(BaseTy::I32)).is_ok());
        assert_eq!(tc.resolve(&u), Ty::Base(BaseTy::I32));

        // Unify ?1 with ?2, then ?2 with Bool — should chain
        let u1 = tc.fresh_unif();
        let u2 = tc.fresh_unif();
        assert!(tc.unify(s, &u1, &u2).is_ok());
        assert!(tc.unify(s, &u2, &Ty::Base(BaseTy::Bool)).is_ok());
        assert_eq!(tc.resolve(&u1), Ty::Base(BaseTy::Bool));
    }

    #[test]
    fn test_instantiate_forall() {
        let mut tc = TypeChecker::new();

        // ForAll T. T -> T instantiates to ?0 -> ?0
        let forall_ty = Ty::ForAll {
            var: "T".into(),
            body: Box::new(Ty::Fun {
                param: Box::new(Ty::Var("T".into())),
                ret: Box::new(Ty::Var("T".into())),
            }),
        };
        let (instantiated, _) = tc.instantiate(forall_ty);

        // Should be Fun { param: Unif(0), ret: Unif(0) }
        match &instantiated {
            Ty::Fun { param, ret } => {
                assert!(matches!(param.as_ref(), Ty::Unif(0)));
                assert!(matches!(ret.as_ref(), Ty::Unif(0)));
            }
            other => panic!("Expected Fun, got {:?}", other),
        }
    }

    // ===== MODULE SYSTEM Tests =====

    #[test]
    fn test_cross_module_import() {
        use ephapax_syntax::Import;

        // Module "lib": pub fn double(x: I32) : I32 = x + x
        let lib_module = Module {
            name: "lib".into(),
            imports: vec![],
            decls: vec![Decl::Fn {
                name: "double".into(),
                visibility: Visibility::Public,
                type_params: vec![],
                params: vec![("x".into(), Ty::Base(BaseTy::I32))],
                ret_ty: Ty::Base(BaseTy::I32),
                body: dummy_expr(ExprKind::BinOp {
                    op: BinOp::Add,
                    left: Box::new(dummy_expr(ExprKind::Var("x".into()))),
                    right: Box::new(dummy_expr(ExprKind::Var("x".into()))),
                }),
            }],
        };

        // Module "main": import lib; fn main() : I32 = double(21)
        let main_module = Module {
            name: "main".into(),
            imports: vec![Import {
                module: "lib".into(),
                names: vec![],
            }],
            decls: vec![Decl::Fn {
                name: "main".into(),
                visibility: Visibility::Private,
                type_params: vec![],
                params: vec![],
                ret_ty: Ty::Base(BaseTy::I32),
                body: dummy_expr(ExprKind::App {
                    func: Box::new(dummy_expr(ExprKind::Var("double".into()))),
                    arg: Box::new(dummy_expr(ExprKind::Lit(Literal::I32(21)))),
                }),
            }],
        };

        let mut registry = ModuleRegistry::new();

        // Type check lib first
        type_check_module_with_registry(&lib_module, &mut registry).unwrap();

        // Type check main — imports double from lib
        type_check_module_with_registry(&main_module, &mut registry).unwrap();
    }

    #[test]
    fn test_private_not_importable() {
        use ephapax_syntax::Import;

        // Module "lib": fn secret(x: I32) : I32 = x  (PRIVATE)
        let lib_module = Module {
            name: "lib".into(),
            imports: vec![],
            decls: vec![Decl::Fn {
                name: "secret".into(),
                visibility: Visibility::Private,
                type_params: vec![],
                params: vec![("x".into(), Ty::Base(BaseTy::I32))],
                ret_ty: Ty::Base(BaseTy::I32),
                body: dummy_expr(ExprKind::Var("x".into())),
            }],
        };

        // Module "main": import lib (secret)  — should fail
        let main_module = Module {
            name: "main".into(),
            imports: vec![Import {
                module: "lib".into(),
                names: vec!["secret".into()],
            }],
            decls: vec![Decl::Fn {
                name: "main".into(),
                visibility: Visibility::Private,
                type_params: vec![],
                params: vec![],
                ret_ty: Ty::Base(BaseTy::I32),
                body: dummy_expr(ExprKind::Lit(Literal::I32(0))),
            }],
        };

        let mut registry = ModuleRegistry::new();
        type_check_module_with_registry(&lib_module, &mut registry).unwrap();
        // Should fail — "secret" is private
        assert!(type_check_module_with_registry(&main_module, &mut registry).is_err());
    }

    #[test]
    fn test_import_generic_function() {
        use ephapax_syntax::Import;

        // Module "lib": pub fn identity<T>(x: T) : T = x
        let lib_module = Module {
            name: "lib".into(),
            imports: vec![],
            decls: vec![Decl::Fn {
                name: "identity".into(),
                visibility: Visibility::Public,
                type_params: vec!["T".into()],
                params: vec![("x".into(), Ty::Var("T".into()))],
                ret_ty: Ty::Var("T".into()),
                body: dummy_expr(ExprKind::Var("x".into())),
            }],
        };

        // Module "main": import lib; fn main() : Bool = identity(true)
        let main_module = Module {
            name: "main".into(),
            imports: vec![Import {
                module: "lib".into(),
                names: vec![],
            }],
            decls: vec![Decl::Fn {
                name: "main".into(),
                visibility: Visibility::Private,
                type_params: vec![],
                params: vec![],
                ret_ty: Ty::Base(BaseTy::Bool),
                body: dummy_expr(ExprKind::App {
                    func: Box::new(dummy_expr(ExprKind::Var("identity".into()))),
                    arg: Box::new(dummy_expr(ExprKind::Lit(Literal::Bool(true)))),
                }),
            }],
        };

        let mut registry = ModuleRegistry::new();
        type_check_module_with_registry(&lib_module, &mut registry).unwrap();
        type_check_module_with_registry(&main_module, &mut registry).unwrap();
    }

    // =========================================================================
    // Extern blocks (#43 phase 2B-i)
    // =========================================================================
    //
    // These tests cover the typechecker's handling of `extern "abi" {
    // ... }` declarations: extern types are registered as nominal
    // opaque types (resolved by the desugar pass to `Ty::Var(name)`),
    // and extern fn signatures are added to the type environment so
    // regular fn bodies can call them.

    /// A module with an extern block + a regular fn that calls a nullary
    /// extern fn type-checks successfully. Since #80 Phase J, a nullary
    /// signature `open_handle(): Window` is exposed as `() -> Window`
    /// (not bare `Window`), so the call site must apply it to `()`:
    /// `open_handle()`. This keeps nullary fns callable like every other
    /// fn (required for bridge.eph's `hypatia_init()` etc.).
    #[test]
    fn typecheck_extern_nullary_fn_callable() {
        // extern "gossamer" { fn open_handle(): Window }
        // fn entry(): Window = open_handle()
        let module = Module {
            name: "test".into(),
            imports: vec![],
            decls: vec![
                Decl::Extern {
                    abi: "gossamer".to_string(),
                    items: vec![ExternItem::Fn {
                        name: "open_handle".into(),
                        params: vec![],
                        ret_ty: Ty::Var("Window".into()),
                    }],
                },
                Decl::Fn {
                    name: "entry".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Var("Window".into()),
                    body: Expr::dummy(ExprKind::App {
                        func: Box::new(Expr::dummy(ExprKind::Var("open_handle".into()))),
                        arg: Box::new(Expr::dummy(ExprKind::Lit(Literal::Unit))),
                    }),
                },
            ],
        };

        type_check_module(&module).expect("extern nullary call should type-check");
    }

    /// A unary extern fn called with the correct argument type-checks;
    /// the result flows back through the regular fn's return.
    #[test]
    fn typecheck_extern_unary_fn_applied() {
        // extern "gossamer" { fn open(h: I32): Window }
        // fn entry(): Window = open(7)
        let module = Module {
            name: "test".into(),
            imports: vec![],
            decls: vec![
                Decl::Extern {
                    abi: "gossamer".to_string(),
                    items: vec![ExternItem::Fn {
                        name: "open".into(),
                        params: vec![("h".into(), Ty::Base(BaseTy::I32))],
                        ret_ty: Ty::Var("Window".into()),
                    }],
                },
                Decl::Fn {
                    name: "entry".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Var("Window".into()),
                    body: Expr::dummy(ExprKind::App {
                        func: Box::new(Expr::dummy(ExprKind::Var("open".into()))),
                        arg: Box::new(Expr::dummy(ExprKind::Lit(Literal::I32(7)))),
                    }),
                },
            ],
        };

        type_check_module(&module).expect("unary extern call should type-check");
    }

    /// Calling an extern fn with the wrong argument type is rejected.
    /// Here the extern signature is `(I32) -> Window`, but the call
    /// passes a `Bool` — must surface as a typing error rather than
    /// silently succeed.
    #[test]
    fn typecheck_extern_fn_arg_mismatch_rejected() {
        let module = Module {
            name: "test".into(),
            imports: vec![],
            decls: vec![
                Decl::Extern {
                    abi: "gossamer".to_string(),
                    items: vec![ExternItem::Fn {
                        name: "open".into(),
                        params: vec![("h".into(), Ty::Base(BaseTy::I32))],
                        ret_ty: Ty::Var("Window".into()),
                    }],
                },
                Decl::Fn {
                    name: "entry".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Var("Window".into()),
                    body: Expr::dummy(ExprKind::App {
                        func: Box::new(Expr::dummy(ExprKind::Var("open".into()))),
                        arg: Box::new(Expr::dummy(ExprKind::Lit(Literal::Bool(true)))),
                    }),
                },
            ],
        };

        assert!(
            type_check_module(&module).is_err(),
            "passing Bool to a fn expecting I32 must fail"
        );
    }

    /// Two distinct extern types are nominal — they do not unify with
    /// each other or with base types. `Window` and `IpcChannel` are
    /// both `Ty::Var(name)` rigid types from the type checker's view;
    /// declaring `entry: Window` but returning `IpcChannel` must fail.
    #[test]
    fn typecheck_distinct_extern_types_do_not_unify() {
        let module = Module {
            name: "test".into(),
            imports: vec![],
            decls: vec![
                Decl::Extern {
                    abi: "gossamer".to_string(),
                    items: vec![ExternItem::Fn {
                        name: "open_ipc".into(),
                        params: vec![],
                        ret_ty: Ty::Var("IpcChannel".into()),
                    }],
                },
                Decl::Fn {
                    name: "entry".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Var("Window".into()),
                    body: Expr::dummy(ExprKind::Var("open_ipc".into())),
                },
            ],
        };

        assert!(
            type_check_module(&module).is_err(),
            "Ty::Var(\"IpcChannel\") must not unify with Ty::Var(\"Window\")"
        );
    }

    // =========================================================================
    // ExprKind::Match — typing, exhaustiveness, error paths
    // =========================================================================

    use ephapax_syntax::{ConstructorDef, MatchArm, Pattern as P};

    /// Build a `data Option(a) = None | Some(a)` declaration.
    fn option_data_decl() -> Decl {
        Decl::Data {
            name: "Option".into(),
            type_params: vec!["a".into()],
            constructors: vec![
                ConstructorDef {
                    name: "None".into(),
                    fields: vec![],
                },
                ConstructorDef {
                    name: "Some".into(),
                    fields: vec![Ty::Var("a".into())],
                },
            ],
        }
    }

    /// Build `data Result(a, e) = Ok(a) | Err(e)`.
    fn result_data_decl() -> Decl {
        Decl::Data {
            name: "Result".into(),
            type_params: vec!["a".into(), "e".into()],
            constructors: vec![
                ConstructorDef {
                    name: "Ok".into(),
                    fields: vec![Ty::Var("a".into())],
                },
                ConstructorDef {
                    name: "Err".into(),
                    fields: vec![Ty::Var("e".into())],
                },
            ],
        }
    }

    /// Wrap an expression as a private `fn test_fn(scrut: T): R = expr`.
    fn fn_decl(name: &str, params: Vec<(Var, Ty)>, ret_ty: Ty, body: Expr) -> Decl {
        Decl::Fn {
            name: name.into(),
            visibility: Visibility::Private,
            type_params: vec![],
            params,
            ret_ty,
            body,
        }
    }

    fn lit_i32(n: i32) -> Expr {
        dummy_expr(ExprKind::Lit(Literal::I32(n)))
    }

    #[test]
    fn test_data_registry_populated_from_decl_data() {
        let mut tc = TypeChecker::new();
        let module = Module {
            name: "t".into(),
            imports: vec![],
            decls: vec![option_data_decl()],
        };
        tc.data_registry.populate_from_module(&module).unwrap();

        let none = tc.data_registry.get_ctor("None").unwrap();
        assert_eq!(none.parent, SmolStr::from("Option"));
        assert_eq!(none.position, 0);
        assert_eq!(none.total, 2);
        assert!(none.fields.is_empty());

        let some = tc.data_registry.get_ctor("Some").unwrap();
        assert_eq!(some.position, 1);
        assert_eq!(some.fields, vec![Ty::Var("a".into())]);

        let info = tc.data_registry.get_type("Option").unwrap();
        assert_eq!(
            info.ctor_names,
            vec![SmolStr::from("None"), SmolStr::from("Some")]
        );
    }

    #[test]
    fn test_data_registry_rejects_duplicate_ctor() {
        let mut tc = TypeChecker::new();
        let module = Module {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                Decl::Data {
                    name: "A".into(),
                    type_params: vec![],
                    constructors: vec![ConstructorDef {
                        name: "X".into(),
                        fields: vec![],
                    }],
                },
                Decl::Data {
                    name: "B".into(),
                    type_params: vec![],
                    constructors: vec![ConstructorDef {
                        name: "X".into(),
                        fields: vec![],
                    }],
                },
            ],
        };
        let err = tc.data_registry.populate_from_module(&module);
        assert!(matches!(err, Err(TypeError::DuplicateConstructor(_))));
    }

    /// `match Some(42) of | None => 0 | Some(v) => v end : I32` — full
    /// pattern resolution: literal, constructor with var arg, binary-sum
    /// encoding, arm-body unification, and exhaustiveness all in one.
    #[test]
    fn test_match_option_exhaustive_typecheck() {
        let scrut = dummy_expr(ExprKind::Inr {
            ty: Ty::Base(BaseTy::Unit),
            value: Box::new(lit_i32(42)),
        });
        let arms = vec![
            MatchArm {
                pattern: P::Constructor {
                    ctor: "None".into(),
                    args: vec![],
                },
                guard: None,
                body: lit_i32(0),
            },
            MatchArm {
                pattern: P::Constructor {
                    ctor: "Some".into(),
                    args: vec![P::Var("v".into())],
                },
                guard: None,
                body: dummy_expr(ExprKind::Var("v".into())),
            },
        ];
        let body = dummy_expr(ExprKind::Match {
            scrutinee: Box::new(scrut),
            arms,
        });
        let module = Module {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                option_data_decl(),
                fn_decl("f", vec![], Ty::Base(BaseTy::I32), body),
            ],
        };
        type_check_module(&module).expect("Option match should type-check");
    }

    /// Missing `None` arm → NonExhaustiveMatch with `missing: None`.
    #[test]
    fn test_match_non_exhaustive_missing_ctor() {
        let scrut = dummy_expr(ExprKind::Inr {
            ty: Ty::Base(BaseTy::Unit),
            value: Box::new(lit_i32(42)),
        });
        let arms = vec![MatchArm {
            pattern: P::Constructor {
                ctor: "Some".into(),
                args: vec![P::Var("v".into())],
            },
            guard: None,
            body: dummy_expr(ExprKind::Var("v".into())),
        }];
        let body = dummy_expr(ExprKind::Match {
            scrutinee: Box::new(scrut),
            arms,
        });
        let module = Module {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                option_data_decl(),
                fn_decl("f", vec![], Ty::Base(BaseTy::I32), body),
            ],
        };
        let err = type_check_module(&module).unwrap_err();
        assert!(
            matches!(
                err.error,
                TypeError::NonExhaustiveMatch { ref missing } if missing == &SmolStr::from("None")
            ),
            "expected NonExhaustiveMatch{{missing:\"None\"}}, got {:?}",
            err.error
        );
    }

    /// Wildcard arm covers everything else → exhaustive.
    #[test]
    fn test_match_wildcard_makes_exhaustive() {
        let scrut = dummy_expr(ExprKind::Inr {
            ty: Ty::Base(BaseTy::Unit),
            value: Box::new(lit_i32(42)),
        });
        let arms = vec![
            MatchArm {
                pattern: P::Constructor {
                    ctor: "Some".into(),
                    args: vec![P::Var("v".into())],
                },
                guard: None,
                body: dummy_expr(ExprKind::Var("v".into())),
            },
            MatchArm {
                pattern: P::Wildcard,
                guard: None,
                body: lit_i32(0),
            },
        ];
        let body = dummy_expr(ExprKind::Match {
            scrutinee: Box::new(scrut),
            arms,
        });
        let module = Module {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                option_data_decl(),
                fn_decl("f", vec![], Ty::Base(BaseTy::I32), body),
            ],
        };
        type_check_module(&module).expect("wildcard should make match exhaustive");
    }

    /// Unknown constructor → UnknownConstructor.
    #[test]
    fn test_match_unknown_constructor() {
        let scrut = dummy_expr(ExprKind::Inl {
            ty: Ty::Base(BaseTy::I32),
            value: Box::new(dummy_expr(ExprKind::Lit(Literal::Unit))),
        });
        let arms = vec![MatchArm {
            pattern: P::Constructor {
                ctor: "Ghost".into(),
                args: vec![],
            },
            guard: None,
            body: lit_i32(0),
        }];
        let body = dummy_expr(ExprKind::Match {
            scrutinee: Box::new(scrut),
            arms,
        });
        let module = Module {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                option_data_decl(),
                fn_decl("f", vec![], Ty::Base(BaseTy::I32), body),
            ],
        };
        let err = type_check_module(&module).unwrap_err();
        assert!(
            matches!(err.error, TypeError::UnknownConstructor(ref c) if c == &Var::from("Ghost")),
            "got {:?}",
            err.error
        );
    }

    /// `Some(a, b)` for `Some` of arity 1 → ConstructorArityMismatch.
    #[test]
    fn test_match_constructor_arity_mismatch() {
        let scrut = dummy_expr(ExprKind::Inr {
            ty: Ty::Base(BaseTy::Unit),
            value: Box::new(lit_i32(42)),
        });
        let arms = vec![
            MatchArm {
                pattern: P::Constructor {
                    ctor: "Some".into(),
                    args: vec![P::Var("a".into()), P::Var("b".into())],
                },
                guard: None,
                body: lit_i32(0),
            },
            MatchArm {
                pattern: P::Wildcard,
                guard: None,
                body: lit_i32(0),
            },
        ];
        let body = dummy_expr(ExprKind::Match {
            scrutinee: Box::new(scrut),
            arms,
        });
        let module = Module {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                option_data_decl(),
                fn_decl("f", vec![], Ty::Base(BaseTy::I32), body),
            ],
        };
        let err = type_check_module(&module).unwrap_err();
        assert!(
            matches!(
                err.error,
                TypeError::ConstructorArityMismatch {
                    expected: 1,
                    got: 2,
                    ..
                }
            ),
            "got {:?}",
            err.error
        );
    }

    /// Arms return different types → TypeMismatch from inter-arm unify.
    #[test]
    fn test_match_arm_type_mismatch() {
        let scrut = dummy_expr(ExprKind::Inr {
            ty: Ty::Base(BaseTy::Unit),
            value: Box::new(lit_i32(42)),
        });
        let arms = vec![
            MatchArm {
                pattern: P::Constructor {
                    ctor: "None".into(),
                    args: vec![],
                },
                guard: None,
                body: lit_i32(0),
            },
            MatchArm {
                pattern: P::Constructor {
                    ctor: "Some".into(),
                    args: vec![P::Wildcard],
                },
                guard: None,
                body: dummy_expr(ExprKind::Lit(Literal::Bool(true))),
            },
        ];
        let body = dummy_expr(ExprKind::Match {
            scrutinee: Box::new(scrut),
            arms,
        });
        let module = Module {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                option_data_decl(),
                fn_decl("f", vec![], Ty::Base(BaseTy::I32), body),
            ],
        };
        let err = type_check_module(&module).unwrap_err();
        assert!(
            matches!(err.error, TypeError::TypeMismatch { .. }),
            "got {:?}",
            err.error
        );
    }

    /// Literal patterns over i32 without wildcard → NonExhaustiveMatch.
    #[test]
    fn test_match_literal_non_exhaustive() {
        let arms = vec![
            MatchArm {
                pattern: P::Literal(Literal::I32(0)),
                guard: None,
                body: lit_i32(10),
            },
            MatchArm {
                pattern: P::Literal(Literal::I32(1)),
                guard: None,
                body: lit_i32(20),
            },
        ];
        let body = dummy_expr(ExprKind::Match {
            scrutinee: Box::new(lit_i32(0)),
            arms,
        });
        let module = Module {
            name: "t".into(),
            imports: vec![],
            decls: vec![fn_decl("f", vec![], Ty::Base(BaseTy::I32), body)],
        };
        let err = type_check_module(&module).unwrap_err();
        assert!(
            matches!(err.error, TypeError::NonExhaustiveMatch { .. }),
            "got {:?}",
            err.error
        );
    }

    /// Empty arms list → EmptyMatch.
    #[test]
    fn test_match_empty_arms() {
        let body = dummy_expr(ExprKind::Match {
            scrutinee: Box::new(lit_i32(0)),
            arms: vec![],
        });
        let module = Module {
            name: "t".into(),
            imports: vec![],
            decls: vec![fn_decl("f", vec![], Ty::Base(BaseTy::I32), body)],
        };
        let err = type_check_module(&module).unwrap_err();
        assert!(
            matches!(err.error, TypeError::EmptyMatch),
            "got {:?}",
            err.error
        );
    }

    /// Multi-param data type with substitution: `Result(I32, Bool)`.
    #[test]
    fn test_match_result_multi_type_param() {
        // scrutinee is `Inl(42)` of declared type `Sum { I32, Bool }`
        let scrut = dummy_expr(ExprKind::Inl {
            ty: Ty::Base(BaseTy::Bool),
            value: Box::new(lit_i32(42)),
        });
        let arms = vec![
            MatchArm {
                pattern: P::Constructor {
                    ctor: "Ok".into(),
                    args: vec![P::Var("v".into())],
                },
                guard: None,
                body: dummy_expr(ExprKind::Var("v".into())),
            },
            MatchArm {
                pattern: P::Constructor {
                    ctor: "Err".into(),
                    args: vec![P::Wildcard],
                },
                guard: None,
                body: lit_i32(0),
            },
        ];
        let body = dummy_expr(ExprKind::Match {
            scrutinee: Box::new(scrut),
            arms,
        });
        let module = Module {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                result_data_decl(),
                fn_decl("f", vec![], Ty::Base(BaseTy::I32), body),
            ],
        };
        type_check_module(&module).expect("Result(I32, Bool) match should type-check");
    }

    // ----- Maranget usefulness: nested patterns, bool, mixed columns -----

    /// `match b: Bool { true => ... | false => ... }` is exhaustive
    /// without a wildcard — Maranget should see both Bool constructors.
    #[test]
    fn test_match_bool_full_coverage_no_wildcard() {
        let scrut = dummy_expr(ExprKind::Lit(Literal::Bool(true)));
        let arms = vec![
            MatchArm {
                pattern: P::Literal(Literal::Bool(true)),
                guard: None,
                body: lit_i32(1),
            },
            MatchArm {
                pattern: P::Literal(Literal::Bool(false)),
                guard: None,
                body: lit_i32(0),
            },
        ];
        let body = dummy_expr(ExprKind::Match {
            scrutinee: Box::new(scrut),
            arms,
        });
        let module = Module {
            name: "t".into(),
            imports: vec![],
            decls: vec![fn_decl("f", vec![], Ty::Base(BaseTy::I32), body)],
        };
        type_check_module(&module)
            .expect("bool true/false should be exhaustive without a wildcard");
    }

    /// `match b: Bool { true => ... }` is non-exhaustive; witness is
    /// `false`.
    #[test]
    fn test_match_bool_missing_false() {
        let scrut = dummy_expr(ExprKind::Lit(Literal::Bool(true)));
        let arms = vec![MatchArm {
            pattern: P::Literal(Literal::Bool(true)),
            guard: None,
            body: lit_i32(1),
        }];
        let body = dummy_expr(ExprKind::Match {
            scrutinee: Box::new(scrut),
            arms,
        });
        let module = Module {
            name: "t".into(),
            imports: vec![],
            decls: vec![fn_decl("f", vec![], Ty::Base(BaseTy::I32), body)],
        };
        let err = type_check_module(&module).unwrap_err();
        match err.error {
            TypeError::NonExhaustiveMatch { missing } => {
                assert_eq!(missing, SmolStr::from("false"), "got missing={missing}")
            }
            other => panic!("expected NonExhaustiveMatch, got {other:?}"),
        }
    }

    /// `Option(Option(I32))` covered by `None`, `Some(None)`,
    /// `Some(Some(_))` — exhaustive via specialization.
    #[test]
    fn test_match_nested_option_exhaustive() {
        let inner = dummy_expr(ExprKind::Inr {
            ty: Ty::Base(BaseTy::Unit),
            value: Box::new(lit_i32(42)),
        });
        let outer = dummy_expr(ExprKind::Inr {
            ty: Ty::Base(BaseTy::Unit),
            value: Box::new(inner),
        });
        let arms = vec![
            MatchArm {
                pattern: P::Constructor {
                    ctor: "None".into(),
                    args: vec![],
                },
                guard: None,
                body: lit_i32(0),
            },
            MatchArm {
                pattern: P::Constructor {
                    ctor: "Some".into(),
                    args: vec![P::Constructor {
                        ctor: "None".into(),
                        args: vec![],
                    }],
                },
                guard: None,
                body: lit_i32(1),
            },
            MatchArm {
                pattern: P::Constructor {
                    ctor: "Some".into(),
                    args: vec![P::Constructor {
                        ctor: "Some".into(),
                        args: vec![P::Var("v".into())],
                    }],
                },
                guard: None,
                body: dummy_expr(ExprKind::Var("v".into())),
            },
        ];
        let body = dummy_expr(ExprKind::Match {
            scrutinee: Box::new(outer),
            arms,
        });
        let module = Module {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                option_data_decl(),
                fn_decl("f", vec![], Ty::Base(BaseTy::I32), body),
            ],
        };
        type_check_module(&module).expect("nested Option(Option(_)) should be exhaustive");
    }

    /// `Option(Option(I32))` with `None` + `Some(Some(_))` only —
    /// missing `Some(None)`. Witness must surface that case.
    #[test]
    fn test_match_nested_option_non_exhaustive_witness() {
        let inner = dummy_expr(ExprKind::Inr {
            ty: Ty::Base(BaseTy::Unit),
            value: Box::new(lit_i32(42)),
        });
        let outer = dummy_expr(ExprKind::Inr {
            ty: Ty::Base(BaseTy::Unit),
            value: Box::new(inner),
        });
        let arms = vec![
            MatchArm {
                pattern: P::Constructor {
                    ctor: "None".into(),
                    args: vec![],
                },
                guard: None,
                body: lit_i32(0),
            },
            MatchArm {
                pattern: P::Constructor {
                    ctor: "Some".into(),
                    args: vec![P::Constructor {
                        ctor: "Some".into(),
                        args: vec![P::Var("v".into())],
                    }],
                },
                guard: None,
                body: dummy_expr(ExprKind::Var("v".into())),
            },
        ];
        let body = dummy_expr(ExprKind::Match {
            scrutinee: Box::new(outer),
            arms,
        });
        let module = Module {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                option_data_decl(),
                fn_decl("f", vec![], Ty::Base(BaseTy::I32), body),
            ],
        };
        let err = type_check_module(&module).unwrap_err();
        match err.error {
            TypeError::NonExhaustiveMatch { missing } => {
                assert_eq!(
                    missing,
                    SmolStr::from("Some(None)"),
                    "expected Some(None) witness, got {missing}"
                );
            }
            other => panic!("expected NonExhaustiveMatch, got {other:?}"),
        }
    }

    /// Tuple of `(Option(I32), Bool)` covered by the cross product
    /// `{None,Some(_)} × {true,false}` — exhaustive.
    #[test]
    fn test_match_tuple_option_bool_exhaustive() {
        // scrutinee: `(None, true)` — Pair { Sum{Unit, I32}, Bool }
        let none_val = dummy_expr(ExprKind::Inl {
            ty: Ty::Base(BaseTy::I32),
            value: Box::new(dummy_expr(ExprKind::Lit(Literal::Unit))),
        });
        let bool_val = dummy_expr(ExprKind::Lit(Literal::Bool(true)));
        let scrut = dummy_expr(ExprKind::Pair {
            left: Box::new(none_val),
            right: Box::new(bool_val),
        });
        let arms = vec![
            MatchArm {
                pattern: P::Pair(
                    Box::new(P::Constructor {
                        ctor: "None".into(),
                        args: vec![],
                    }),
                    Box::new(P::Literal(Literal::Bool(true))),
                ),
                guard: None,
                body: lit_i32(1),
            },
            MatchArm {
                pattern: P::Pair(
                    Box::new(P::Constructor {
                        ctor: "None".into(),
                        args: vec![],
                    }),
                    Box::new(P::Literal(Literal::Bool(false))),
                ),
                guard: None,
                body: lit_i32(2),
            },
            MatchArm {
                pattern: P::Pair(
                    Box::new(P::Constructor {
                        ctor: "Some".into(),
                        args: vec![P::Var("v".into())],
                    }),
                    Box::new(P::Literal(Literal::Bool(true))),
                ),
                guard: None,
                body: dummy_expr(ExprKind::Var("v".into())),
            },
            MatchArm {
                pattern: P::Pair(
                    Box::new(P::Constructor {
                        ctor: "Some".into(),
                        args: vec![P::Var("v".into())],
                    }),
                    Box::new(P::Literal(Literal::Bool(false))),
                ),
                guard: None,
                body: dummy_expr(ExprKind::Var("v".into())),
            },
        ];
        let body = dummy_expr(ExprKind::Match {
            scrutinee: Box::new(scrut),
            arms,
        });
        let module = Module {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                option_data_decl(),
                fn_decl("f", vec![], Ty::Base(BaseTy::I32), body),
            ],
        };
        type_check_module(&module)
            .expect("cross product (Option, Bool) of all combinations should be exhaustive");
    }

    /// Tuple of `(Option(I32), Bool)` missing `(Some(_), false)` —
    /// witness should reflect that combination.
    #[test]
    fn test_match_tuple_option_bool_missing_one() {
        let none_val = dummy_expr(ExprKind::Inl {
            ty: Ty::Base(BaseTy::I32),
            value: Box::new(dummy_expr(ExprKind::Lit(Literal::Unit))),
        });
        let bool_val = dummy_expr(ExprKind::Lit(Literal::Bool(true)));
        let scrut = dummy_expr(ExprKind::Pair {
            left: Box::new(none_val),
            right: Box::new(bool_val),
        });
        let arms = vec![
            MatchArm {
                pattern: P::Pair(
                    Box::new(P::Constructor {
                        ctor: "None".into(),
                        args: vec![],
                    }),
                    Box::new(P::Wildcard),
                ),
                guard: None,
                body: lit_i32(0),
            },
            MatchArm {
                pattern: P::Pair(
                    Box::new(P::Constructor {
                        ctor: "Some".into(),
                        args: vec![P::Var("v".into())],
                    }),
                    Box::new(P::Literal(Literal::Bool(true))),
                ),
                guard: None,
                body: dummy_expr(ExprKind::Var("v".into())),
            },
        ];
        let body = dummy_expr(ExprKind::Match {
            scrutinee: Box::new(scrut),
            arms,
        });
        let module = Module {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                option_data_decl(),
                fn_decl("f", vec![], Ty::Base(BaseTy::I32), body),
            ],
        };
        let err = type_check_module(&module).unwrap_err();
        match err.error {
            TypeError::NonExhaustiveMatch { missing } => {
                // Pair witness should include "Some(_)" and "false"
                let s = missing.as_str();
                assert!(
                    s.contains("Some") && s.contains("false"),
                    "expected witness mentioning Some(_) and false, got {s}"
                );
            }
            other => panic!("expected NonExhaustiveMatch, got {other:?}"),
        }
    }

    // ----- Match guards (#67) -----

    /// `match x { Some(v) if v > 0 => 1 | Some(v) => 2 | None => 0 }`
    /// — guard uses bound pattern var; non-guarded `Some(v)` covers
    /// the remaining case, so exhaustiveness holds.
    #[test]
    fn test_match_guard_typechecks_with_pattern_binding() {
        let scrut = dummy_expr(ExprKind::Inr {
            ty: Ty::Base(BaseTy::Unit),
            value: Box::new(lit_i32(5)),
        });
        let arms = vec![
            MatchArm {
                pattern: P::Constructor {
                    ctor: "Some".into(),
                    args: vec![P::Var("v".into())],
                },
                guard: Some(Box::new(dummy_expr(ExprKind::BinOp {
                    op: BinOp::Gt,
                    left: Box::new(dummy_expr(ExprKind::Var("v".into()))),
                    right: Box::new(lit_i32(0)),
                }))),
                body: lit_i32(1),
            },
            MatchArm {
                pattern: P::Constructor {
                    ctor: "Some".into(),
                    args: vec![P::Var("v".into())],
                },
                guard: None,
                body: dummy_expr(ExprKind::Var("v".into())),
            },
            MatchArm {
                pattern: P::Constructor {
                    ctor: "None".into(),
                    args: vec![],
                },
                guard: None,
                body: lit_i32(0),
            },
        ];
        let body = dummy_expr(ExprKind::Match {
            scrutinee: Box::new(scrut),
            arms,
        });
        let module = Module {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                option_data_decl(),
                fn_decl("f", vec![], Ty::Base(BaseTy::I32), body),
            ],
        };
        type_check_module(&module).expect("guard binding to v: I32 should typecheck");
    }

    /// A guard whose expression is not `Bool` is rejected with a
    /// type mismatch.
    #[test]
    fn test_match_guard_non_bool_rejected() {
        let scrut = dummy_expr(ExprKind::Inr {
            ty: Ty::Base(BaseTy::Unit),
            value: Box::new(lit_i32(5)),
        });
        let arms = vec![
            MatchArm {
                pattern: P::Constructor {
                    ctor: "Some".into(),
                    args: vec![P::Var("v".into())],
                },
                guard: Some(Box::new(lit_i32(42))), // I32, not Bool
                body: lit_i32(1),
            },
            MatchArm {
                pattern: P::Wildcard,
                guard: None,
                body: lit_i32(0),
            },
        ];
        let body = dummy_expr(ExprKind::Match {
            scrutinee: Box::new(scrut),
            arms,
        });
        let module = Module {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                option_data_decl(),
                fn_decl("f", vec![], Ty::Base(BaseTy::I32), body),
            ],
        };
        let err = type_check_module(&module).unwrap_err();
        assert!(
            matches!(err.error, TypeError::TypeMismatch { .. }),
            "expected TypeMismatch for non-Bool guard, got {:?}",
            err.error
        );
    }

    /// A guarded arm cannot make the match exhaustive on its own —
    /// its guard could refute at runtime. `Some(v) if v > 0` followed
    /// by `None` is missing the `Some` non-positive case.
    #[test]
    fn test_match_guarded_arm_not_counted_for_exhaustiveness() {
        let scrut = dummy_expr(ExprKind::Inr {
            ty: Ty::Base(BaseTy::Unit),
            value: Box::new(lit_i32(5)),
        });
        let arms = vec![
            MatchArm {
                pattern: P::Constructor {
                    ctor: "Some".into(),
                    args: vec![P::Var("v".into())],
                },
                guard: Some(Box::new(dummy_expr(ExprKind::BinOp {
                    op: BinOp::Gt,
                    left: Box::new(dummy_expr(ExprKind::Var("v".into()))),
                    right: Box::new(lit_i32(0)),
                }))),
                body: lit_i32(1),
            },
            MatchArm {
                pattern: P::Constructor {
                    ctor: "None".into(),
                    args: vec![],
                },
                guard: None,
                body: lit_i32(0),
            },
        ];
        let body = dummy_expr(ExprKind::Match {
            scrutinee: Box::new(scrut),
            arms,
        });
        let module = Module {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                option_data_decl(),
                fn_decl("f", vec![], Ty::Base(BaseTy::I32), body),
            ],
        };
        let err = type_check_module(&module).unwrap_err();
        match err.error {
            TypeError::NonExhaustiveMatch { missing } => {
                assert!(
                    missing.as_str().contains("Some"),
                    "expected witness mentioning Some, got {missing}"
                );
            }
            other => panic!("expected NonExhaustiveMatch, got {other:?}"),
        }
    }
}

#[cfg(test)]
mod review_regressions {
    use super::*;
    fn expr(kind: ExprKind) -> Expr {
        Expr::new(kind, Span::dummy())
    }
    /// Region-exit accounting on its own: the conformance fixture is caught
    /// earlier, at `let!` scope exit, so it cannot detect a regression here.
    #[test]
    fn region_exit_rejects_a_live_unconsumed_linear_binding() {
        let mut tc = TypeChecker::new();
        tc.ctx.enter_region("r".into());
        tc.ctx
            .extend("conn".into(), Ty::String("r".into()), BindingForm::LetBang);
        tc.ctx.exit_region();
        let err = tc
            .check_region(
                Span::dummy(),
                &"r".into(),
                &expr(ExprKind::Lit(Literal::I32(42))),
            )
            .unwrap_err();
        assert!(matches!(
            err.error,
            TypeError::RegionLinearNotConsumed { ref var, .. } if var == "conn"
        ));
    }

    #[test]
    fn failed_let_restores_outer_binding() {
        let mut tc = TypeChecker::new();
        tc.ctx
            .extend("x".into(), Ty::Base(BaseTy::Bool), BindingForm::Let);
        assert!(tc
            .check_let(
                Span::dummy(),
                &"x".into(),
                None,
                &expr(ExprKind::Lit(Literal::I32(1))),
                &expr(ExprKind::Var("missing".into()))
            )
            .is_err());
        assert_eq!(
            tc.check(&expr(ExprKind::Var("x".into()))).unwrap(),
            Ty::Base(BaseTy::Bool)
        );
    }
    #[test]
    fn wildcard_obligation_follows_unification() {
        let mut tc = TypeChecker::new();
        let ty = tc.fresh_unif();
        tc.check_pattern(Span::dummy(), &Pattern::Wildcard, &ty)
            .unwrap();
        assert!(matches!(
            tc.unify(Span::dummy(), &ty, &Ty::String("r".into()))
                .unwrap_err()
                .error,
            TypeError::LinearPatternDiscard(_)
        ));
    }
    #[test]
    fn match_join_reaches_closure_capture_check() {
        let mut tc = TypeChecker::new();
        tc.ctx.extend(
            "x".into(),
            Ty::Prod {
                left: Box::new(Ty::String("r".into())),
                right: Box::new(Ty::Base(BaseTy::Unit)),
            },
            BindingForm::Let,
        );
        let body = expr(ExprKind::Match {
            scrutinee: Box::new(expr(ExprKind::Lit(Literal::I32(0)))),
            arms: vec![
                MatchArm {
                    pattern: Pattern::Literal(Literal::I32(0)),
                    guard: None,
                    body: expr(ExprKind::Lit(Literal::Unit)),
                },
                MatchArm {
                    pattern: Pattern::Literal(Literal::I32(1)),
                    guard: None,
                    body: expr(ExprKind::Drop(Box::new(expr(ExprKind::Var("x".into()))))),
                },
                MatchArm {
                    pattern: Pattern::Wildcard,
                    guard: None,
                    body: expr(ExprKind::Lit(Literal::Unit)),
                },
            ],
        });
        let result = tc.check_lambda(
            Span::dummy(),
            body.id,
            &"arg".into(),
            &Ty::Base(BaseTy::Unit),
            &body,
        );
        assert!(matches!(
            result.unwrap_err().error,
            TypeError::LinearCaptureConsumed(_)
        ));
    }
    #[test]
    fn affine_branch_consumption_is_joined() {
        let mut tc = TypeChecker::new();
        tc.ctx
            .extend("x".into(), Ty::String("r".into()), BindingForm::Let);
        let branch = expr(ExprKind::If {
            cond: Box::new(expr(ExprKind::Lit(Literal::Bool(true)))),
            then_branch: Box::new(expr(ExprKind::Lit(Literal::Unit))),
            else_branch: Box::new(expr(ExprKind::Drop(Box::new(expr(ExprKind::Var(
                "x".into(),
            )))))),
        });
        tc.check(&branch).unwrap();
        assert!(tc.ctx.vars["x"].used);
        assert!(tc.check(&expr(ExprKind::Var("x".into()))).is_err());
    }
}
