#![forbid(unsafe_code)]
// SPDX-License-Identifier: MPL-2.0
// Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
// SPDX-FileCopyrightText: 2025 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

//! Ephapax Abstract Syntax Tree
//!
//! Core syntax definitions aligned with the formal Coq semantics.
//! All types derive `serde::Serialize` for JSON AST dump support.

use serde::Serialize;
use smol_str::SmolStr;

/// Variable identifier
pub type Var = SmolStr;

/// Region name
pub type RegionName = SmolStr;

/// Source location span
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub fn new(start: usize, end: usize) -> Self {
        Self { start, end }
    }

    pub fn dummy() -> Self {
        Self { start: 0, end: 0 }
    }
}

/// Linearity annotation
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Linearity {
    /// Must use exactly once
    Linear,
    /// May use any number of times
    Unrestricted,
}

/// Base (primitive) types
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum BaseTy {
    Unit,
    Bool,
    I32,
    I64,
    F32,
    F64,
}

/// Types with region and linearity annotations
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case")]
pub enum Ty {
    /// Primitive type
    Base(BaseTy),

    /// String allocated in a region
    String(RegionName),

    /// A key, password or token in a region
    /// (docs/specs/SECRET-TYPE-PROPOSAL.adoc). It has the layout of a
    /// `String`, but a program can only compare it, erase it, or pass it on.
    Secret(RegionName),

    /// Reference with linearity
    Ref {
        linearity: Linearity,
        inner: Box<Ty>,
    },

    /// Function type A -> B
    Fun { param: Box<Ty>, ret: Box<Ty> },

    /// Product type A * B
    Prod { left: Box<Ty>, right: Box<Ty> },

    /// Sum type A + B
    Sum { left: Box<Ty>, right: Box<Ty> },

    /// Region-scoped type
    Region { name: RegionName, inner: Box<Ty> },

    /// Second-class borrow `&T` (shared) or `&mut T` (exclusive).
    /// `mutable: true` corresponds to `&mut T`; emitted as `ExclBorrow`
    /// in `typedwasm.ownership` (L7 aliasing enforcement).
    Borrow { inner: Box<Ty>, mutable: bool },

    /// Type variable (for polymorphism)
    Var(SmolStr),

    /// Effectful function type: (param -> ret) with [effects].
    ///
    /// An effectful function carries an effect row — the set of effects
    /// it may perform. `effects` is empty for pure functions.
    /// Effect names are SmolStr (e.g. "IO", "State").
    Effectful {
        param: Box<Ty>,
        ret: Box<Ty>,
        /// Effect row: list of effect names this function may perform.
        effects: Vec<SmolStr>,
    },

    /// Universal quantification: forall a. T
    /// Used for polymorphic function types at the core level.
    ForAll { var: SmolStr, body: Box<Ty> },

    /// Unification variable (internal to type checker, never in user code).
    /// Created during instantiation of ForAll types at use sites.
    Unif(u32),

    /// List type [T]
    List(Box<Ty>),

    /// Tuple type (T, U, ...)
    Tuple(Vec<Ty>),

    /// Iso-recursive type `mu var. body` (v2 plan decision D7, rung E9).
    /// `Var(var)` in `body` stands for the whole type. A value of this
    /// type is made with `fold` and opened with `unfold`; the type is not
    /// equal to its unfolding. The desugarer makes one for a `data` type
    /// that refers to itself, and its `var` is not a name that a program
    /// can write, so a type variable of the program cannot be captured.
    Mu { var: SmolStr, body: Box<Ty> },
}

impl Ty {
    /// Check if type is linear (must be used exactly once)
    /// Check if this type references a specific region.
    ///
    /// Used by the region-linear fusion: a value whose type references
    /// region r cannot escape r (NoRegionInType from the formal proofs).
    /// This is ORTHOGONAL to the qualifier — it applies to both affine
    /// and linear bindings identically.
    pub fn references_region(&self, region: &RegionName) -> bool {
        match self {
            Ty::String(r) | Ty::Secret(r) => r == region,
            Ty::Region { name, inner } => name == region || inner.references_region(region),
            Ty::Ref { inner, .. } => inner.references_region(region),
            Ty::Fun { param, ret } => {
                param.references_region(region) || ret.references_region(region)
            }
            Ty::Prod { left, right } | Ty::Sum { left, right } => {
                left.references_region(region) || right.references_region(region)
            }
            Ty::Borrow { inner, .. } => inner.references_region(region),
            Ty::List(inner) => inner.references_region(region),
            Ty::Tuple(elements) => elements.iter().any(|t| t.references_region(region)),
            Ty::ForAll { body, .. } | Ty::Mu { body, .. } => body.references_region(region),
            Ty::Effectful { param, ret, .. } => {
                param.references_region(region) || ret.references_region(region)
            }
            Ty::Base(_) | Ty::Var(_) | Ty::Unif(_) => false,
        }
    }

    /// Check if type is linear (must be used exactly once).
    ///
    /// Compound data types take the *join* of their components
    /// (v2 plan rung E0): a product, sum, tuple or list is linear as
    /// soon as any component is. This is the conservative choice — it
    /// rejects duplicating a container that holds a linear value
    /// (`pairdup`), and D5 (compound-grade placement, W1) may relax it.
    /// It deliberately diverges from Coq `is_linear_ty` on `TProd` /
    /// `TSum`, which is the refuted F5 shape (`pair_dup_linear_string`);
    /// see `docs/coq-rust-bridge/is_linear_ty.adoc`.
    ///
    /// Function types (`Fun`, `Effectful`) and borrows stay
    /// unrestricted: a closure may not consume a captured linear value
    /// (enforced in the type checker's `check_lambda`), and a borrow
    /// never owns its referent.
    ///
    /// Type variables (`Var`, `Unif`) are conservatively non-linear.
    /// Phase 2 will add linearity bounds (`T: Lin`) for generic linear code.
    ///
    /// A recursive type `mu X. T` is linear when `T` is linear with `X`
    /// not linear. This is the least fixed point that the v2 plan gives
    /// for the grade of a recursive type: the first step of the iteration
    /// reads `X` as not linear, and a second step cannot change a join.
    /// So `mu X. () + (String * X)` is linear, as `String` is.
    pub fn is_linear(&self) -> bool {
        match self {
            Ty::String(_) | Ty::Secret(_) => true,
            Ty::Ref {
                linearity: Linearity::Linear,
                ..
            } => true,
            Ty::Region { inner, .. } => inner.is_linear(),
            Ty::ForAll { body, .. } | Ty::Mu { body, .. } => body.is_linear(),
            Ty::Prod { left, right } | Ty::Sum { left, right } => {
                left.is_linear() || right.is_linear()
            }
            Ty::Tuple(elements) => elements.iter().any(Ty::is_linear),
            Ty::List(inner) => inner.is_linear(),
            _ => false,
        }
    }

    /// If a value of this type owns a [`Ty::Secret`], so that losing the
    /// value loses the secret. A borrow or a function does not own one.
    pub fn owns_secret(&self) -> bool {
        match self {
            Ty::Borrow { .. } | Ty::Fun { .. } | Ty::Effectful { .. } => false,
            _ => self.secret_inside(Ty::owns_secret),
        }
    }

    /// If [`Ty::Secret`] is anywhere in this type.
    pub fn mentions_secret(&self) -> bool {
        self.secret_inside(Ty::mentions_secret)
    }

    /// If this is [`Ty::Secret`], or `inside` holds for a part of it.
    fn secret_inside(&self, inside: fn(&Ty) -> bool) -> bool {
        match self {
            Ty::Secret(_) => true,
            Ty::Base(_) | Ty::String(_) | Ty::Var(_) | Ty::Unif(_) => false,
            Ty::Ref { inner, .. }
            | Ty::Region { inner, .. }
            | Ty::Borrow { inner, .. }
            | Ty::ForAll { body: inner, .. }
            | Ty::Mu { body: inner, .. }
            | Ty::List(inner) => inside(inner),
            Ty::Fun { param: a, ret: b }
            | Ty::Effectful {
                param: a, ret: b, ..
            }
            | Ty::Prod { left: a, right: b }
            | Ty::Sum { left: a, right: b } => inside(a) || inside(b),
            Ty::Tuple(elements) => elements.iter().any(inside),
        }
    }

    /// Substitute a type variable with a concrete type.
    pub fn subst_var(&self, var: &SmolStr, replacement: &Ty) -> Ty {
        match self {
            Ty::Var(v) if v == var => replacement.clone(),
            Ty::Var(_) | Ty::Base(_) | Ty::Unif(_) => self.clone(),
            Ty::ForAll { var: v, .. } | Ty::Mu { var: v, .. } if v == var => self.clone(), // shadowed
            Ty::ForAll { var: v, body } => Ty::ForAll {
                var: v.clone(),
                body: Box::new(body.subst_var(var, replacement)),
            },
            Ty::Mu { var: v, body } => Ty::Mu {
                var: v.clone(),
                body: Box::new(body.subst_var(var, replacement)),
            },
            Ty::Fun { param, ret } => Ty::Fun {
                param: Box::new(param.subst_var(var, replacement)),
                ret: Box::new(ret.subst_var(var, replacement)),
            },
            Ty::Prod { left, right } => Ty::Prod {
                left: Box::new(left.subst_var(var, replacement)),
                right: Box::new(right.subst_var(var, replacement)),
            },
            Ty::Sum { left, right } => Ty::Sum {
                left: Box::new(left.subst_var(var, replacement)),
                right: Box::new(right.subst_var(var, replacement)),
            },
            Ty::String(_) | Ty::Secret(_) => self.clone(),
            Ty::Ref { linearity, inner } => Ty::Ref {
                linearity: *linearity,
                inner: Box::new(inner.subst_var(var, replacement)),
            },
            Ty::Region { name, inner } => Ty::Region {
                name: name.clone(),
                inner: Box::new(inner.subst_var(var, replacement)),
            },
            Ty::Borrow { inner, mutable } => Ty::Borrow {
                inner: Box::new(inner.subst_var(var, replacement)),
                mutable: *mutable,
            },
            Ty::Effectful {
                param,
                ret,
                effects,
            } => Ty::Effectful {
                param: Box::new(param.subst_var(var, replacement)),
                ret: Box::new(ret.subst_var(var, replacement)),
                effects: effects.clone(),
            },
            Ty::List(inner) => Ty::List(Box::new(inner.subst_var(var, replacement))),
            Ty::Tuple(elems) => Ty::Tuple(
                elems
                    .iter()
                    .map(|t| t.subst_var(var, replacement))
                    .collect(),
            ),
        }
    }

    /// Check if this type contains a specific unification variable.
    /// Used for the occurs check during unification.
    pub fn contains_unif(&self, id: u32) -> bool {
        match self {
            Ty::Unif(i) => *i == id,
            Ty::Base(_) | Ty::Var(_) | Ty::String(_) | Ty::Secret(_) => false,
            Ty::Fun { param, ret } => param.contains_unif(id) || ret.contains_unif(id),
            Ty::Prod { left, right } | Ty::Sum { left, right } => {
                left.contains_unif(id) || right.contains_unif(id)
            }
            Ty::Ref { inner, .. }
            | Ty::Region { inner, .. }
            | Ty::Borrow { inner, .. }
            | Ty::List(inner)
            | Ty::ForAll { body: inner, .. }
            | Ty::Mu { body: inner, .. } => inner.contains_unif(id),
            Ty::Effectful { param, ret, .. } => param.contains_unif(id) || ret.contains_unif(id),
            Ty::Tuple(elems) => elems.iter().any(|t| t.contains_unif(id)),
        }
    }

    /// Resolve all unification variables using the given solution map.
    pub fn resolve(&self, solutions: &std::collections::HashMap<u32, Ty>) -> Ty {
        match self {
            Ty::Unif(id) => {
                if let Some(solution) = solutions.get(id) {
                    solution.resolve(solutions)
                } else {
                    self.clone()
                }
            }
            Ty::Base(_) | Ty::Var(_) | Ty::String(_) | Ty::Secret(_) => self.clone(),
            Ty::Fun { param, ret } => Ty::Fun {
                param: Box::new(param.resolve(solutions)),
                ret: Box::new(ret.resolve(solutions)),
            },
            Ty::Prod { left, right } => Ty::Prod {
                left: Box::new(left.resolve(solutions)),
                right: Box::new(right.resolve(solutions)),
            },
            Ty::Sum { left, right } => Ty::Sum {
                left: Box::new(left.resolve(solutions)),
                right: Box::new(right.resolve(solutions)),
            },
            Ty::Ref { linearity, inner } => Ty::Ref {
                linearity: *linearity,
                inner: Box::new(inner.resolve(solutions)),
            },
            Ty::Region { name, inner } => Ty::Region {
                name: name.clone(),
                inner: Box::new(inner.resolve(solutions)),
            },
            Ty::Borrow { inner, mutable } => Ty::Borrow {
                inner: Box::new(inner.resolve(solutions)),
                mutable: *mutable,
            },
            Ty::ForAll { var, body } => Ty::ForAll {
                var: var.clone(),
                body: Box::new(body.resolve(solutions)),
            },
            Ty::Mu { var, body } => Ty::Mu {
                var: var.clone(),
                body: Box::new(body.resolve(solutions)),
            },
            Ty::Effectful {
                param,
                ret,
                effects,
            } => Ty::Effectful {
                param: Box::new(param.resolve(solutions)),
                ret: Box::new(ret.resolve(solutions)),
                effects: effects.clone(),
            },
            Ty::List(inner) => Ty::List(Box::new(inner.resolve(solutions))),
            Ty::Tuple(elems) => Ty::Tuple(elems.iter().map(|t| t.resolve(solutions)).collect()),
        }
    }

    /// The type of `unfold e` for `e` of this type: `body` with the whole
    /// type in the place of `var`. `None` if this is not a recursive type.
    pub fn unfolded(&self) -> Option<Ty> {
        match self {
            Ty::Mu { var, body } => Some(body.subst_var(var, self)),
            _ => None,
        }
    }
}

/// Literal values
#[derive(Debug, Clone, PartialEq, Serialize)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case")]
pub enum Literal {
    Unit,
    Bool(bool),
    I32(i32),
    I64(i64),
    F32(f32),
    F64(f64),
    String(String),
}

/// Binary operators
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum BinOp {
    // Arithmetic
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    // Comparison
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
    // Logical
    And,
    Or,
}

/// Unary operators
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum UnaryOp {
    /// Logical negation
    Not,
    /// Arithmetic negation
    Neg,
}

/// Pattern for destructuring.
///
/// Used in core `ExprKind::Match` arms. Mirror of
/// `ephapax_surface::Pattern` so the core parser's direct path can
/// build structured patterns without round-tripping through surface.
#[derive(Debug, Clone, PartialEq, Serialize)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case")]
pub enum Pattern {
    /// Wildcard _
    Wildcard,
    /// Variable binding
    Var(Var),
    /// Literal value — matches an exact constant (added ephapax#61).
    Literal(Literal),
    /// Pair destructuring (p1, p2)
    Pair(Box<Pattern>, Box<Pattern>),
    /// Unit ()
    Unit,
    /// Tuple pattern (p1, p2, p3, ...)
    Tuple(Vec<Pattern>),
    /// Constructor pattern: `Some(x)`, `None`, `Ok((a, b))` (added
    /// ephapax#61 for core `match` parsing).
    Constructor { ctor: SmolStr, args: Vec<Pattern> },
}

impl Pattern {
    /// Collect every variable bound by this pattern (recursively).
    /// Wildcards, literals, and unit bind nothing; `Var` binds itself;
    /// constructor/tuple/pair patterns aggregate from sub-patterns.
    pub fn bound_vars(&self) -> Vec<Var> {
        match self {
            Pattern::Wildcard | Pattern::Literal(_) | Pattern::Unit => Vec::new(),
            Pattern::Var(v) => vec![v.clone()],
            Pattern::Constructor { args, .. } => {
                args.iter().flat_map(Pattern::bound_vars).collect()
            }
            Pattern::Pair(l, r) => {
                let mut out = l.bound_vars();
                out.extend(r.bound_vars());
                out
            }
            Pattern::Tuple(ps) => ps.iter().flat_map(Pattern::bound_vars).collect(),
        }
    }
}

/// Resume mode for effect handler continuations.
///
/// Controls whether the continuation can be called once or multiple times.
/// Critical for linear safety: `resume(multi)` is a type error if the
/// continuation captures linear values.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ResumeMode {
    /// One-shot: continuation called at most once. Safe with linear captures.
    Once,
    /// Multi-shot: continuation may be called multiple times.
    /// Type error if linear values are captured.
    Multi,
}

/// A clause in an effect handler.
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct HandlerClause {
    /// Effect operation name. Empty string = return clause.
    pub op: SmolStr,
    /// Parameter names bound in this clause.
    pub params: Vec<Var>,
    /// Resume mode (None for return clause which has no resume).
    pub resume_mode: Option<ResumeMode>,
    /// Handler body expression.
    pub body: Expr,
}

/// Identity of an expression node, for side tables keyed by expression
/// (the checker's type table, which codegen reads; v2 plan rung E5).
///
/// [`Expr::new`] gives every node a fresh id. A clone keeps the id of its
/// original, so a table entry still applies to it. The id is not part of
/// equality, of the `Debug` form or of the serialised form: two parses of
/// the same text are equal.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ExprId(u64);

impl ExprId {
    /// An id that no other expression of this process has.
    fn fresh() -> Self {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        ExprId(NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
    }
}

/// Expressions
#[derive(Clone, Serialize)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
    #[serde(skip)]
    pub id: ExprId,
}

impl PartialEq for Expr {
    fn eq(&self, other: &Self) -> bool {
        self.kind == other.kind && self.span == other.span
    }
}

impl std::fmt::Debug for Expr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Expr")
            .field("kind", &self.kind)
            .field("span", &self.span)
            .finish()
    }
}

#[derive(Debug, Clone, PartialEq, Serialize)]
#[serde(tag = "node", rename_all = "snake_case")]
pub enum ExprKind {
    /// Literal value
    Lit(Literal),

    /// Variable reference
    Var(Var),

    /// A generic function with explicit type arguments: `id[I32]` (v2
    /// plan rung E7). The checker takes the type arguments from here
    /// and not from the call; monomorphisation replaces the node with
    /// the name of the copy.
    TypeApp { name: Var, type_args: Vec<Ty> },

    // ===== String operations =====
    /// String allocation: String.new@r("...")
    StringNew { region: RegionName, value: String },

    /// String concatenation (consumes both)
    StringConcat { left: Box<Expr>, right: Box<Expr> },

    /// String length (borrows)
    StringLen(Box<Expr>),

    // ===== Secret operations =====
    /// `Secret.eq(&a, &b)`: if two secrets have the same bytes (borrows)
    SecretEq { left: Box<Expr>, right: Box<Expr> },

    /// `Secret.erase(a)`: overwrite a secret with zeros (consumes)
    SecretErase(Box<Expr>),

    // ===== Bindings =====
    /// Let binding: let x = e1 in e2
    Let {
        name: Var,
        ty: Option<Ty>,
        value: Box<Expr>,
        body: Box<Expr>,
    },

    /// Linear let binding: let! x = e1 in e2
    LetLin {
        name: Var,
        ty: Option<Ty>,
        value: Box<Expr>,
        body: Box<Expr>,
    },

    // ===== Functions =====
    /// Lambda: fn(x: T) -> e
    Lambda {
        param: Var,
        param_ty: Ty,
        body: Box<Expr>,
    },

    /// Application: e1 e2
    App { func: Box<Expr>, arg: Box<Expr> },

    // ===== Products =====
    /// Pair: (e1, e2)
    Pair { left: Box<Expr>, right: Box<Expr> },

    /// First projection: e.0
    Fst(Box<Expr>),

    /// Second projection: e.1
    Snd(Box<Expr>),

    // ===== Sums =====
    /// Left injection: inl[T] e
    Inl { ty: Ty, value: Box<Expr> },

    /// Right injection: inr[T] e
    Inr { ty: Ty, value: Box<Expr> },

    /// Case analysis
    Case {
        scrutinee: Box<Expr>,
        left_var: Var,
        left_body: Box<Expr>,
        right_var: Var,
        right_body: Box<Expr>,
    },

    /// Multi-arm pattern match: `match e of | P1 => e1 | P2 => e2 ... end`.
    ///
    /// Mirror of `SurfaceExprKind::Match`, kept in the core AST so the
    /// core parser's direct path can preserve structured pattern matching
    /// without having to round-trip through the surface→desugar→case
    /// lowering. The surface path still produces `Case` via desugar;
    /// this variant exists for the core-parser-direct path and tooling.
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
    },

    // ===== Control flow =====
    /// Conditional: if e1 then e2 else e3
    If {
        cond: Box<Expr>,
        then_branch: Box<Expr>,
        else_branch: Box<Expr>,
    },

    // ===== Regions =====
    /// Region scope: region r { e }
    Region { name: RegionName, body: Box<Expr> },

    // ===== Borrowing =====
    /// Create borrow: `&e` (shared) or `&mut e` (exclusive).
    /// `mutable: true` requires an `&mut T` parameter type and produces
    /// an `ExclBorrow` ownership classification at codegen.
    Borrow { inner: Box<Expr>, mutable: bool },

    /// Dereference: *e
    Deref(Box<Expr>),

    // ===== Resource management =====
    /// Explicit drop: drop(e)
    Drop(Box<Expr>),

    /// Explicit copy (unrestricted only): copy(e)
    Copy(Box<Expr>),

    // ===== Blocks =====
    /// Sequence of expressions
    Block(Vec<Expr>),

    // ===== Foreign Function Interface =====
    /// FFI call: __ffi("symbol_name", arg1, arg2, ...)
    ///
    /// Calls a C ABI function from a loaded shared library (typically
    /// the Zig FFI layer). The symbol name is resolved at link time.
    /// Arguments are marshalled to C-compatible types.
    FFI {
        /// The C symbol name to call (e.g. "gossamer_create")
        symbol: String,
        /// Arguments to pass to the foreign function
        args: Vec<Expr>,
    },

    // ===== Effects =====
    /// Perform an effect operation: `perform Op(args...)`
    Perform {
        /// Effect operation name (e.g. "print", "get", "put")
        op: SmolStr,
        /// Arguments to the operation
        args: Vec<Expr>,
    },

    /// Handle effects: `handle e with { return(x) => ..., |Op(args, resume) => ... }`
    Handle {
        /// The expression whose effects are handled
        body: Box<Expr>,
        /// Handler clauses: (op_name, param_names, resume_mode, handler_body)
        /// Empty op_name = return clause.
        clauses: Vec<HandlerClause>,
    },

    // ===== Operators =====
    /// Binary operation: e1 op e2
    BinOp {
        op: BinOp,
        left: Box<Expr>,
        right: Box<Expr>,
    },

    /// Unary operation: op e
    UnaryOp { op: UnaryOp, operand: Box<Expr> },

    // ===== Lists and Tuples (for self-hosting compiler) =====
    /// List literal [e1, e2, ...]
    ListLit(Vec<Expr>),

    /// List index access list[idx]
    ListIndex { list: Box<Expr>, index: Box<Expr> },

    /// Tuple literal (e1, e2, e3, ...)
    TupleLit(Vec<Expr>),

    /// Tuple field access tuple.N
    TupleIndex { tuple: Box<Expr>, index: usize },

    // ===== Recursive types (v2 plan decision D7, rung E9) =====
    /// `fold[ty](value)`: `value` has the unfolding of the recursive type
    /// `ty`, and the result has the type `ty`.
    Fold { ty: Ty, value: Box<Expr> },

    /// `unfold(e)`: `e` has a recursive type, and the result has its
    /// unfolding.
    Unfold(Box<Expr>),
}

impl Expr {
    pub fn new(kind: ExprKind, span: Span) -> Self {
        Self {
            kind,
            span,
            id: ExprId::fresh(),
        }
    }

    /// An expression with no source position: for a test, and for code that
    /// the compiler makes.
    pub fn dummy(kind: ExprKind) -> Self {
        Self::new(kind, Span::dummy())
    }

    /// Give this node a new id. A copy of a tree that will get its own
    /// entries in a table keyed by [`ExprId`] needs this on every node.
    pub fn renew_id(&mut self) {
        self.id = ExprId::fresh();
    }

    /// The direct sub-expressions, for a pass that rewrites a tree.
    pub fn children_mut(&mut self) -> Vec<&mut Expr> {
        // No `_` arm: a new expression form must list its children.
        let children: Vec<&mut Expr> = match &mut self.kind {
            ExprKind::Lit(_)
            | ExprKind::Var(_)
            | ExprKind::TypeApp { .. }
            | ExprKind::StringNew { .. } => vec![],
            ExprKind::StringConcat { left, right }
            | ExprKind::SecretEq { left, right }
            | ExprKind::Pair { left, right }
            | ExprKind::BinOp { left, right, .. } => vec![left, right],
            ExprKind::App { func, arg } => vec![func, arg],
            ExprKind::ListIndex { list, index } => vec![list, index],
            ExprKind::StringLen(e)
            | ExprKind::SecretErase(e)
            | ExprKind::Fst(e)
            | ExprKind::Snd(e)
            | ExprKind::Deref(e)
            | ExprKind::Drop(e)
            | ExprKind::Copy(e)
            | ExprKind::Unfold(e) => vec![e],
            ExprKind::Inl { value: e, .. }
            | ExprKind::Inr { value: e, .. }
            | ExprKind::Fold { value: e, .. }
            | ExprKind::Lambda { body: e, .. }
            | ExprKind::Region { body: e, .. }
            | ExprKind::Borrow { inner: e, .. }
            | ExprKind::UnaryOp { operand: e, .. }
            | ExprKind::TupleIndex { tuple: e, .. } => vec![e],
            ExprKind::Let { value, body, .. } | ExprKind::LetLin { value, body, .. } => {
                vec![value, body]
            }
            ExprKind::Case {
                scrutinee,
                left_body,
                right_body,
                ..
            } => vec![scrutinee, left_body, right_body],
            ExprKind::Match { scrutinee, arms } => {
                let mut children: Vec<&mut Expr> = vec![scrutinee];
                for arm in arms {
                    children.extend(arm.guard.as_deref_mut());
                    children.push(&mut arm.body);
                }
                children
            }
            ExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => vec![cond, then_branch, else_branch],
            ExprKind::Block(exprs)
            | ExprKind::ListLit(exprs)
            | ExprKind::TupleLit(exprs)
            | ExprKind::FFI { args: exprs, .. }
            | ExprKind::Perform { args: exprs, .. } => exprs.iter_mut().collect(),
            ExprKind::Handle { body, clauses } => {
                let mut children: Vec<&mut Expr> = vec![body];
                children.extend(clauses.iter_mut().map(|c| &mut c.body));
                children
            }
        };
        children
    }
}

/// A single arm in an `ExprKind::Match` expression (added ephapax#61).
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct MatchArm {
    pub pattern: Pattern,
    /// Optional guard `if e`.
    pub guard: Option<Box<Expr>>,
    pub body: Expr,
}

/// Top-level declarations
#[derive(Debug, Clone, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Decl {
    /// Function definition, optionally polymorphic.
    ///
    /// `type_params` lists universally quantified type variables (e.g. `<T, U>`).
    /// Empty for monomorphic functions.
    Fn {
        name: Var,
        #[serde(skip_serializing_if = "is_private")]
        visibility: Visibility,
        #[serde(skip_serializing_if = "Vec::is_empty")]
        type_params: Vec<SmolStr>,
        params: Vec<(Var, Ty)>,
        ret_ty: Ty,
        body: Expr,
    },

    /// Type alias
    Type {
        name: Var,
        #[serde(skip_serializing_if = "is_private")]
        visibility: Visibility,
        ty: Ty,
    },

    /// Module-level constant binding: `let NAME = expr`
    Const {
        name: Var,
        ty: Option<Ty>,
        value: Expr,
    },

    /// Foreign function and type declarations: `extern "abi" { ... }`.
    ///
    /// Items inside the block have no body — they declare signatures
    /// that resolve to host imports at codegen time. The `abi` string
    /// names the linkage target (e.g. `"gossamer"`, `"c"`, `"wasm"`).
    /// Extern types are opaque to the type checker (no constructors,
    /// no destructors known); extern fns get an ambient binding with
    /// the declared type.
    Extern { abi: String, items: Vec<ExternItem> },

    /// Algebraic data type declaration: `data Name(a, b) = C1 | C2(T) | ...`.
    ///
    /// Preserves the structured shape (variant names + payloads) for the
    /// surface IR / LSP / tooling layers. The runtime path
    /// (surface → desugar → core) does not use this variant — data
    /// semantics flow through the registry-based encoding in
    /// `ephapax-desugar`. The core parser produces `Decl::Data` directly
    /// (instead of folding into `Decl::Type` with a binary-sum encoding
    /// that discarded constructor names).
    Data {
        name: Var,
        #[serde(skip_serializing_if = "Vec::is_empty")]
        type_params: Vec<SmolStr>,
        constructors: Vec<ConstructorDef>,
    },
}

/// A single constructor inside a `data` declaration.
///
/// Mirror of `ephapax_surface::ConstructorDef` but with core `Ty`
/// field types instead of `SurfaceTy`.
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct ConstructorDef {
    /// Constructor name (e.g. `"Some"`, `"None"`).
    pub name: Var,
    /// Payload types (empty for nullary constructors).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub fields: Vec<Ty>,
}

/// A single declaration inside an `extern "abi" { ... }` block.
///
/// Extern items declare signatures only — no bodies. The checker
/// registers them as ambient bindings; codegen lowers fn items to
/// wasm `import` directives and treats type items as opaque externs.
#[derive(Debug, Clone, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ExternItem {
    /// `type Foo` — declares an opaque foreign type.
    Type { name: Var },
    /// `fn name(p1: T1, p2: T2): R` — declares a foreign function
    /// signature.
    Fn {
        name: Var,
        params: Vec<(Var, Ty)>,
        ret_ty: Ty,
    },
}

/// Helper for serde skip_serializing_if.
/// Visibility of a declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Default)]
#[serde(rename_all = "snake_case")]
pub enum Visibility {
    /// Accessible from other modules.
    Public,
    /// Only accessible within this module (default).
    #[default]
    Private,
}

/// Helper for serde skip_serializing_if.
fn is_private(v: &Visibility) -> bool {
    *v == Visibility::Private
}

/// An import declaration: `import module_name` or `import module_name (name1, name2)`.
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct Import {
    /// The module to import from.
    pub module: SmolStr,
    /// Specific names to import. Empty = import all public names.
    pub names: Vec<SmolStr>,
}

/// A complete module
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct Module {
    pub name: SmolStr,
    /// Import declarations.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub imports: Vec<Import>,
    pub decls: Vec<Decl>,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn string_is_linear() {
        let ty = Ty::String("r".into());
        assert!(ty.is_linear());
    }

    #[test]
    fn base_is_unrestricted() {
        let ty = Ty::Base(BaseTy::I32);
        assert!(!ty.is_linear());
    }

    // === Coq ↔ Rust bridge for `is_linear` (proof-debt P28) ===
    //
    // The tests below pin the truth table for every kernel-subset
    // variant of `Ty`, where "kernel" means the subset of Rust `Ty`
    // that corresponds to Coq's `ty` inductive (formal/Syntax.v:48-85).
    //
    // The cross-language specification lives at
    // docs/coq-rust-bridge/is_linear_ty.adoc; the canonical Coq
    // definition at formal/Syntax.v:467-473.
    //
    // Maintenance contract: any change to `Ty::is_linear()` MUST
    // be mirrored in formal/Syntax.v `is_linear_ty` (and the bridge
    // doc updated). If you add a new constructor to either side,
    // add a matching test below.

    fn boxed_base() -> Box<Ty> {
        Box::new(Ty::Base(BaseTy::I32))
    }

    #[test]
    fn coq_bridge_base_all_six_unrestricted() {
        // Coq: TBase _ falls through → false for every base.
        for base in [
            BaseTy::Unit,
            BaseTy::Bool,
            BaseTy::I32,
            BaseTy::I64,
            BaseTy::F32,
            BaseTy::F64,
        ] {
            assert!(
                !Ty::Base(base).is_linear(),
                "Coq bridge: TBase {base:?} should be NOT linear"
            );
        }
    }

    #[test]
    fn coq_bridge_string_always_linear() {
        // Coq: TString _ → true. Region irrelevant.
        assert!(Ty::String("r0".into()).is_linear());
        assert!(Ty::String("r1".into()).is_linear());
    }

    #[test]
    fn coq_bridge_ref_linearity_decides() {
        // Coq: TRef Lin _ → true; TRef Unr _ → false.
        let inner = boxed_base();
        let lin_ref = Ty::Ref {
            linearity: Linearity::Linear,
            inner: inner.clone(),
        };
        let unr_ref = Ty::Ref {
            linearity: Linearity::Unrestricted,
            inner,
        };
        assert!(lin_ref.is_linear(), "Coq bridge: TRef Lin _ → true");
        assert!(!unr_ref.is_linear(), "Coq bridge: TRef Unr _ → false");
    }

    #[test]
    fn coq_bridge_region_recurses_on_inner() {
        // Coq: TRegion _ T' → is_linear_ty T'.
        let lin_inner = Ty::String("r".into());
        let unr_inner = Ty::Base(BaseTy::I32);
        let lin_region = Ty::Region {
            name: "r".into(),
            inner: Box::new(lin_inner),
        };
        let unr_region = Ty::Region {
            name: "r".into(),
            inner: Box::new(unr_inner),
        };
        assert!(
            lin_region.is_linear(),
            "Coq bridge: TRegion _ (linear) → recurse"
        );
        assert!(
            !unr_region.is_linear(),
            "Coq bridge: TRegion _ (unrestricted) → recurse"
        );
    }

    #[test]
    fn coq_bridge_fun_borrow_fallthrough_unrestricted() {
        // Coq: TFun / TBorrow fall through → false regardless of
        // constituent linearity. A closure may not consume a captured
        // linear value (checked by the type checker's `check_lambda`),
        // and a borrow does not own its referent.
        let lin = Box::new(Ty::String("r".into()));
        let unr = boxed_base();

        let fun = Ty::Fun {
            param: lin.clone(),
            ret: unr.clone(),
        };
        let borrow = Ty::Borrow {
            inner: lin.clone(),
            mutable: false,
        };

        assert!(!fun.is_linear(), "Coq bridge: TFun is NOT linear");
        assert!(!borrow.is_linear(), "Coq bridge: TBorrow is NOT linear");
    }

    #[test]
    fn e0_prod_sum_join_diverges_from_coq() {
        // Deliberate divergence from Coq `is_linear_ty` (v2 plan E0):
        // TProd / TSum take the join of their components. Coq's
        // fallthrough to false is the refuted F5 shape
        // (`pair_dup_linear_string`), so the bridge no longer claims
        // agreement on these two constructors.
        let lin = Box::new(Ty::String("r".into()));
        let unr = boxed_base();
        for (l, r, expect) in [
            (lin.clone(), unr.clone(), true),
            (unr.clone(), lin.clone(), true),
            (unr.clone(), unr.clone(), false),
        ] {
            let prod = Ty::Prod {
                left: l.clone(),
                right: r.clone(),
            };
            let sum = Ty::Sum { left: l, right: r };
            assert_eq!(prod.is_linear(), expect, "Prod join");
            assert_eq!(sum.is_linear(), expect, "Sum join");
        }
    }

    #[test]
    fn effectful_fallthrough_unrestricted() {
        // Rust-only behaviour, NOT a Coq bridge: `Ty::Effectful` is a
        // function type with a named-effect row, while Coq's `TFunEff`
        // carries region lists (R_in, R_out). The two do not correspond;
        // they only agree that neither is linear.
        let effectful = Ty::Effectful {
            param: Box::new(Ty::String("r".into())),
            ret: boxed_base(),
            effects: vec!["IO".into()],
        };
        assert!(!effectful.is_linear(), "Ty::Effectful is NOT linear");
    }

    #[test]
    fn surface_only_forall_recurses_on_body() {
        // Rust-only behaviour: ForAll recurses on body.
        // The Coq kernel has no TForAll; this is documented in
        // docs/coq-rust-bridge/is_linear_ty.adoc as a surface-side
        // extension. Elaboration instantiates ForAll before lowering
        // to the kernel, so the bridge holds after elaboration.
        let lin_body = Ty::ForAll {
            var: "T".into(),
            body: Box::new(Ty::String("r".into())),
        };
        let unr_body = Ty::ForAll {
            var: "T".into(),
            body: boxed_base(),
        };
        assert!(lin_body.is_linear(), "ForAll over a linear body is linear");
        assert!(
            !unr_body.is_linear(),
            "ForAll over an unrestricted body is unrestricted"
        );
    }

    #[test]
    fn surface_only_var_unif_unrestricted() {
        // Conservative non-linear for unsubstituted type variables
        // (see is_linear() docstring). Coq kernel has no equivalent —
        // surface-only. (E7 makes unconstrained type parameters linear.)
        assert!(!Ty::Var("T".into()).is_linear());
        assert!(!Ty::Unif(0).is_linear());
    }

    #[test]
    fn e0_list_tuple_join() {
        // Surface-only constructors take the join (v2 plan E0).
        assert!(Ty::List(Box::new(Ty::String("r".into()))).is_linear());
        assert!(!Ty::List(Box::new(Ty::Base(BaseTy::I32))).is_linear());
        assert!(Ty::Tuple(vec![Ty::String("r".into()), Ty::Base(BaseTy::I32)]).is_linear());
        assert!(!Ty::Tuple(vec![Ty::Base(BaseTy::I32), Ty::Base(BaseTy::Bool)]).is_linear());
    }
}
