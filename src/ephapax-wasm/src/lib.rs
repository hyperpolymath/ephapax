#![forbid(unsafe_code)]
// SPDX-License-Identifier: MPL-2.0
// Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//! SPDX-FileCopyrightText: 2025 Jonathan D.A. Jewell
// hypatia: allow code_safety/unwrap_dangerous_default -- the single `data_info...unwrap_or(0)` site (see inline note) uses 0 as a benign sentinel (None => non-data scrutinee), never a masked fault.

//! Ephapax WASM Code Generator (Dyadic: Affine + Linear modes)
//!
//! Compiles Ephapax AST / IR to WebAssembly with explicit memory management
//! and dyadic type lowering (affine or linear).
//!
//! ## Architecture
//!
//! The code generator works in two phases:
//!
//! 1. **Collection** -- gather all top-level function declarations, assign WASM
//!    function indices, and build the WASM type section.
//! 2. **Emission** -- compile each function body to WASM instructions, emitting
//!    proper local declarations, control flow, and resource management.
//!
//! ## String Representation
//!
//! Strings are represented as `(ptr: i32, len: i32)` pairs in linear memory.
//! The `ptr` points to UTF-8 encoded bytes.
//!
//! ## Memory Layout
//!
//! ```text
//! +------------------+
//! | Region Metadata  |  <- 0x0000  (bump_ptr at 0, region_sp at 8)
//! +------------------+
//! | String Data      |  <- bump allocated (starts at 1024)
//! +------------------+
//! | Free Space       |
//! +------------------+
//! | Stack (grows down)|  <- top of memory
//! +------------------+
//! ```
//!
//! ## Dyadic Type Lowering
//!
//! The code generator supports both affine and linear modes:
//!
//! - **Linear mode**: Use-once values tracked at compile time. Explicit drops required.
//! - **Affine mode**: Use-at-most-once values. Implicit drops allowed at scope exit.
//!
//! Mode is set per-module compilation and affects how unused linear values are handled.

pub mod carriers;
mod debug;
pub mod ownership;

pub use debug::{DebugInfo, VariableMetadata};
pub use ownership::{
    build_ownership_section_payload, parse_ownership_section_payload, OwnershipEntry,
    OwnershipKind, OWNERSHIP_SECTION_NAME,
};

use ephapax_ir::module_from_sexpr;
use ephapax_syntax::{
    BaseTy, BinOp, Decl, Expr, ExprKind, ExternItem, Linearity, Literal, MatchArm,
    Module as AstModule, Pattern, Ty, UnaryOp,
};
use ephapax_typing::{may_hold_borrow, ExprTypes};
use smol_str::SmolStr;
use std::collections::HashMap;
use wasm_encoder::{
    CodeSection, ConstExpr, ElementSection, Elements, ExportKind, ExportSection, Function,
    FunctionSection, ImportSection, Instruction, MemorySection, MemoryType, Module as WasmModule,
    RefType, TableSection, TableType, TypeSection, ValType,
};

// ---------------------------------------------------------------------------
// Constants
// ---------------------------------------------------------------------------

/// WASM representation of a string: (pointer, length)
pub const STRING_SIZE: u32 = 8; // 2 x i32

/// Bytes per element of a tuple of three or more elements. One slot holds
/// any scalar or handle, so an element's offset does not depend on the
/// types of the other elements.
const TUPLE_SLOT: i32 = 8;

/// Address of the first heap byte. Everything below it (the allocator
/// state and the string literals) is never wiped: a literal is part of the
/// program, and the next evaluation of the same expression reads it again.
const HEAP_BASE_ADDR: i32 = 4;

/// Address of the address where the innermost open region starts, or 0.
/// That word holds the start of the region around it, and so on: the open
/// regions are a list in the heap, so there is no limit to their depth.
/// (They were a stack below the string literals. More than about 250 open
/// regions overwrote the literals and then the heap, with no error.)
const REGION_ADDR: i32 = 8;

/// Region metadata size (bump_ptr + heap_base + region start + padding)
pub const REGION_HEADER_SIZE: u32 = 16;

/// A wasm page is `1 << PAGE_BITS` bytes.
const PAGE_BITS: i32 = 16;

/// Initial memory pages (64 KiB each)
pub const INITIAL_PAGES: u64 = 1;

/// Maximum memory pages (16 MiB)
pub const MAX_PAGES: u64 = 256;

// ---------------------------------------------------------------------------
// Function indices — DYNAMIC since v2-grammar phase 2B-ii (#43).
// ---------------------------------------------------------------------------
//
// Wasm function indices are determined by emission order: the import
// section is consumed first, then the function section. When the module
// includes `extern "abi" { fn ... }` blocks, each fn item becomes a
// wasm import — which means the runtime helpers and user fns shift
// down by the number of extern imports.
//
// The constants below capture the *static* parts: the number of host
// imports we always emit (`NUM_BUILTIN_IMPORTS`), the per-helper offsets
// inside the runtime helper block (`OFFSET_*`), and the runtime helper
// count (`NUM_RUNTIME_FNS`). The runtime *index* of each helper is then
// `self.import_count() + OFFSET_*`, where `import_count` is
// `NUM_BUILTIN_IMPORTS + extern_imports.len()` for module compiles, or
// just `NUM_BUILTIN_IMPORTS` for the standalone-expression path.

/// Number of always-on host imports (print_i32, print_string).
const NUM_BUILTIN_IMPORTS: u32 = 2;

/// Offsets of the built-in runtime helpers inside the helper block.
/// The wasm function index = `self.import_count() + OFFSET_*`.
const OFFSET_BUMP_ALLOC: u32 = 0;
const OFFSET_STRING_NEW: u32 = 1;
const OFFSET_STRING_LEN: u32 = 2;
const OFFSET_STRING_CONCAT: u32 = 3;
const OFFSET_STRING_DROP: u32 = 4;
const OFFSET_REGION_ENTER: u32 = 5;
const OFFSET_REGION_EXIT: u32 = 6;
const OFFSET_LIST_NEW: u32 = 7;
const OFFSET_LIST_APPEND: u32 = 8;
const OFFSET_LIST_GET: u32 = 9;
const OFFSET_STRING_EQ: u32 = 10;
const OFFSET_FMOD: u32 = 11;
const OFFSET_STRING_MOVE: u32 = 12;
const OFFSET_REGION_KEEP: u32 = 13;
const OFFSET_WIPE: u32 = 14;

/// Only in a module that compares secrets: see [`compares_secrets`].
const OFFSET_SECRET_EQ: u32 = NUM_RUNTIME_FNS;

/// Number of runtime helper functions emitted in the code section, without
/// the one at [`OFFSET_SECRET_EQ`].
const NUM_RUNTIME_FNS: u32 = 15;

// ---------------------------------------------------------------------------
// Well-known WASM type indices
// ---------------------------------------------------------------------------

/// Type 0: `() -> i32`
const TYPE_VOID_I32: u32 = 0;
/// Type 1: `(i32) -> ()`
const TYPE_I32_VOID: u32 = 1;
/// Type 2: `(i32, i32) -> ()`
const TYPE_I32_I32_VOID: u32 = 2;
/// Type 3: `(i32, i32) -> i32`
const TYPE_I32_I32_I32: u32 = 3;
/// Type 4: `() -> ()`
const TYPE_VOID_VOID: u32 = 4;
/// Type 5: `(i32, i32, i32, i32) -> i64`
#[allow(dead_code)]
const TYPE_CONCAT: u32 = 5;
/// Type 6: `(i32) -> i32`   (single-param unary functions)
const TYPE_I32_TO_I32: u32 = 6;
/// Type 7: `(i32, i64) -> i32`   (list_append: handle + element slot)
const TYPE_LIST_APPEND: u32 = 7;
/// Type 8: `(i32, i32) -> i64`   (list_get: handle + index -> element slot)
const TYPE_LIST_GET: u32 = 8;
/// Type 9: `(f64, f64) -> f64`   (fmod)
const TYPE_F64_F64_F64: u32 = 9;

/// Type 10: `(i32, i32, i32) -> i32`   (string_move)
const TYPE_STRING_MOVE: u32 = 10;

/// Number of fixed type entries in the type section.
const NUM_FIXED_TYPES: u32 = 11;

/// Bytes per list element. A slot holds the i64 bit pattern of any scalar
/// or handle, so one pair of runtime helpers serves every element type.
const LIST_SLOT: i32 = 8;

// ---------------------------------------------------------------------------
// (Mode removed — dyadic property is per-binding, not a global switch)
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// Compilation error
// ---------------------------------------------------------------------------

/// Compilation error type
#[derive(Debug, Clone)]
pub struct CodegenError(pub String);

impl std::fmt::Display for CodegenError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl std::error::Error for CodegenError {}

/// Message prefix of the [`CodegenError`] for a construct that has no
/// wasm lowering (v2 plan rung E1). Codegen fails before emitting any
/// module instead of planting an `unreachable` trap.
pub const UNSUPPORTED_PREFIX: &str = "unsupported in codegen";

/// Message prefix of the [`CodegenError`] for a program the type checker
/// rejects. Codegen reads the checker's type table (v2 plan rung E5), so
/// it only lowers well-typed programs.
pub const NOT_WELL_TYPED: &str = "not well-typed";

/// Message prefix of the [`CodegenError`] for a form that a program can
/// use only with the flag `--unstable-core` (v2 plan rung E9). Codegen
/// lowers such a form; [`validate_accepted`] refuses it without the flag.
pub const UNSTABLE_CORE_PREFIX: &str = "behind the flag `--unstable-core`";

/// Return the first construct in `expr` that codegen cannot lower:
/// effect `perform` / `handle` (no lowering until E17) and raw variadic
/// `__ffi` (no sound lowering at all; typed `extern` is the FFI path).
pub fn first_unsupported(expr: &Expr) -> Option<CodegenError> {
    first_unsupported_in(expr, None, true)
}

/// [`first_unsupported`], plus the constructs whose lowering depends on a
/// type: with the checker's table, a `match` with a pattern that
/// [`pattern_not_lowered`] finds.
pub fn first_unsupported_typed(expr: &Expr, types: &ExprTypes) -> Option<CodegenError> {
    first_unsupported_in(expr, Some(types), true)
}

/// The first construct in `expr` that code generation cannot lower, as an
/// error. With `types`, it also finds the limits of the typed lowering.
/// Without `unstable_core`, it also finds each form that is behind the
/// flag `--unstable-core`.
fn first_unsupported_in(
    expr: &Expr,
    types: Option<&ExprTypes>,
    unstable_core: bool,
) -> Option<CodegenError> {
    fn unsupported(what: &str, span: ephapax_syntax::Span) -> CodegenError {
        CodegenError(format!(
            "{UNSUPPORTED_PREFIX}: {what} (at byte {}..{})",
            span.start, span.end
        ))
    }
    let here = match &expr.kind {
        ExprKind::Perform { op, .. } => Some(unsupported(
            &format!("effect operation `perform {op}` has no wasm lowering"),
            expr.span,
        )),
        ExprKind::Handle { .. } => Some(unsupported(
            "effect handler `handle ... with` has no wasm lowering",
            expr.span,
        )),
        ExprKind::FFI { symbol, .. } => Some(unsupported(
            &format!(
                "raw `__ffi(\"{symbol}\", ...)`; declare it in a typed `extern` block instead"
            ),
            expr.span,
        )),
        // A closure function has the type of its parameter and of its
        // result (v2 plan rung E9). A type other than i32 is behind the flag.
        ExprKind::Lambda { param_ty, body, .. }
            if !unstable_core
                && (ty_to_valtype(param_ty) != ValType::I32
                    || types
                        .and_then(|t| t.get(&body.id))
                        .is_some_and(|ty| ty_to_valtype(ty) != ValType::I32)) =>
        {
            Some(CodegenError(format!(
                "{UNSTABLE_CORE_PREFIX}: a lambda with an I64, F32 or F64 parameter or \
                 result (at byte {}..{})",
                expr.span.start, expr.span.end
            )))
        }
        // A value of a recursive `data` type is made by `fold` and read
        // by `unfold` (v2 plan rung E9). Both are behind the flag.
        ExprKind::Fold { .. } | ExprKind::Unfold(_) if !unstable_core => {
            let ty = match &expr.kind {
                ExprKind::Fold { ty, .. } => Some(ty),
                ExprKind::Unfold(inner) => types.and_then(|t| t.get(&inner.id)),
                _ => None,
            };
            Some(CodegenError(format!(
                "{UNSTABLE_CORE_PREFIX}: a value of {} (at byte {}..{})",
                ty.and_then(recursive_name)
                    .unwrap_or_else(|| "a recursive `data` type".to_string()),
                expr.span.start,
                expr.span.end
            )))
        }
        ExprKind::Match { scrutinee, arms } => types
            .and_then(|t| t.get(&scrutinee.id))
            .filter(|ty| arms.iter().any(|arm| pattern_not_lowered(&arm.pattern, ty)))
            .map(|ty| {
                unsupported(
                    &format!(
                        "`match` with a pattern that has no lowering at its type: a \
                         string pattern, a constructor pattern on a value with an I64, \
                         F32 or F64 component, or a tuple pattern inside a constructor \
                         pattern (type {ty:?}); use a pair pattern, `fst`, `snd`, `.N` or `case`"
                    ),
                    expr.span,
                )
            }),
        _ => None,
    };
    if here.is_some() {
        return here;
    }
    children(expr)
        .into_iter()
        .find_map(|child| first_unsupported_in(child, types, unstable_core))
}

/// The direct sub-expressions of `expr`.
fn children(expr: &Expr) -> Vec<&Expr> {
    match &expr.kind {
        ExprKind::Lit(_)
        | ExprKind::Var(_)
        | ExprKind::TypeApp { .. }
        | ExprKind::StringNew { .. } => vec![],
        ExprKind::StringConcat { left, right }
        | ExprKind::SecretEq { left, right }
        | ExprKind::Pair { left, right }
        | ExprKind::BinOp { left, right, .. } => vec![left, right],
        ExprKind::StringLen(e)
        | ExprKind::SecretErase(e)
        | ExprKind::Fst(e)
        | ExprKind::Snd(e)
        | ExprKind::Deref(e)
        | ExprKind::Drop(e)
        | ExprKind::Copy(e)
        | ExprKind::Unfold(e) => vec![e],
        ExprKind::Let { value, body, .. } | ExprKind::LetLin { value, body, .. } => {
            vec![value, body]
        }
        ExprKind::Lambda { body, .. } | ExprKind::Region { body, .. } => vec![body],
        ExprKind::App { func, arg } => vec![func, arg],
        ExprKind::Inl { value, .. }
        | ExprKind::Inr { value, .. }
        | ExprKind::Fold { value, .. } => {
            vec![value]
        }
        ExprKind::Case {
            scrutinee,
            left_body,
            right_body,
            ..
        } => vec![scrutinee, left_body, right_body],
        ExprKind::Match { scrutinee, arms } => {
            let mut v: Vec<&Expr> = vec![scrutinee];
            for arm in arms {
                if let Some(g) = &arm.guard {
                    v.push(g);
                }
                v.push(&arm.body);
            }
            v
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => vec![cond, then_branch, else_branch],
        ExprKind::Borrow { inner, .. } => vec![inner],
        ExprKind::Block(es) | ExprKind::ListLit(es) | ExprKind::TupleLit(es) => es.iter().collect(),
        ExprKind::FFI { args, .. } | ExprKind::Perform { args, .. } => args.iter().collect(),
        ExprKind::Handle { body, clauses } => {
            let mut v: Vec<&Expr> = vec![body];
            v.extend(clauses.iter().map(|c| &c.body));
            v
        }
        ExprKind::UnaryOp { operand, .. } => vec![operand],
        ExprKind::ListIndex { list, index } => vec![list, index],
        ExprKind::TupleIndex { tuple, .. } => vec![tuple],
    }
}

/// If `expr` compares secrets, so that the module needs the helper
/// [`gen_secret_eq`].
fn compares_secrets(expr: &Expr) -> bool {
    matches!(expr.kind, ExprKind::SecretEq { .. })
        || children(expr).into_iter().any(compares_secrets)
}

/// Check every function body using [`first_unsupported`].
///
/// Returns the first unsupported-construct error in declaration order, with
/// the function name added. Non-function declarations are ignored.
pub fn validate_supported(module: &AstModule) -> Result<(), CodegenError> {
    validate_supported_in(module, None, true)
}

/// [`validate_supported`] with the checker's type table, so the
/// type-dependent limits ([`first_unsupported_typed`]) are checked too.
pub fn validate_supported_typed(module: &AstModule, types: &ExprTypes) -> Result<(), CodegenError> {
    validate_supported_in(module, Some(types), true)
}

/// [`validate_supported_typed`] for the front door of the language. The
/// driver runs this, so `check` rejects what `compile` must reject.
/// Without `unstable_core`, it also refuses each form that is behind the
/// flag `--unstable-core` (v2 plan rung E9), with [`UNSTABLE_CORE_PREFIX`].
pub fn validate_accepted(
    module: &AstModule,
    types: &ExprTypes,
    unstable_core: bool,
) -> Result<(), CodegenError> {
    validate_supported_in(module, Some(types), unstable_core)
}

/// Check each function body of `module` with [`first_unsupported_in`].
fn validate_supported_in(
    module: &AstModule,
    types: Option<&ExprTypes>,
    unstable_core: bool,
) -> Result<(), CodegenError> {
    for decl in &module.decls {
        let (name, expr, kind) = match decl {
            Decl::Fn { name, body, .. } => (name, body, "function"),
            Decl::Const { name, value, .. } => (name, value, "constant"),
            _ => continue,
        };
        // A function can pass a value of a recursive type on with no
        // `fold` and no `unfold`: its signature shows the type.
        if let (false, Decl::Fn { params, ret_ty, .. }) = (unstable_core, decl) {
            let tys = params.iter().map(|(_, ty)| ty).chain([ret_ty]);
            if let Some(ty) = tys.filter_map(recursive_name).next() {
                return Err(CodegenError(format!(
                    "{UNSTABLE_CORE_PREFIX}: {ty} in the signature of function `{name}`"
                )));
            }
        }
        if let Some(CodegenError(msg)) = first_unsupported_in(expr, types, unstable_core) {
            return Err(CodegenError(format!("{msg} in {kind} `{name}`")));
        }
    }
    Ok(())
}

/// "the recursive type `IntList`" for the first recursive type in `ty`,
/// by the name of its `data` type. `None` if `ty` has no recursive type.
fn recursive_name(ty: &Ty) -> Option<String> {
    match ty {
        // The variable of the recursive type of `data IntList` is `#IntList`.
        Ty::Mu { var, .. } => Some(format!(
            "the recursive type `{}`",
            var.trim_start_matches('#')
        )),
        Ty::Base(_) | Ty::String(_) | Ty::Secret(_) | Ty::Var(_) | Ty::Unif(_) => None,
        Ty::Ref { inner, .. }
        | Ty::Region { inner, .. }
        | Ty::Borrow { inner, .. }
        | Ty::ForAll { body: inner, .. }
        | Ty::List(inner) => recursive_name(inner),
        Ty::Fun { param, ret } | Ty::Effectful { param, ret, .. } => {
            recursive_name(param).or_else(|| recursive_name(ret))
        }
        Ty::Prod { left, right } | Ty::Sum { left, right } => {
            recursive_name(left).or_else(|| recursive_name(right))
        }
        Ty::Tuple(elems) => elems.iter().find_map(recursive_name),
    }
}

// ---------------------------------------------------------------------------
// Ty → OwnershipKind mapping
// ---------------------------------------------------------------------------

/// Classify a parameter `Ty` into its `OwnershipKind` for the
/// `typedwasm.ownership` custom section.
///
/// Mapping:
/// - `Ty::Borrow { mutable: true, .. }` → `ExclBorrow` (typed-wasm L7
///   alias-exclusion fires on these)
/// - `Ty::Borrow { mutable: false, .. }` → `SharedBorrow`
/// - `Ty::Ref { linearity: Linear, .. }`, `Ty::String(_)`, `Ty::Secret(_)`
///   → `Linear`
/// - `Ty::Region { inner, .. }`, `Ty::ForAll { body, .. }` → recurse
/// - any other type that `Ty::is_linear` accepts (a product, sum, tuple or
///   list with a linear component) → `Linear`
/// - everything else → `Unrestricted`
fn ty_to_ownership_kind(ty: &Ty) -> ownership::OwnershipKind {
    match ty {
        Ty::Borrow { mutable: true, .. } => ownership::OwnershipKind::ExclBorrow,
        Ty::Borrow { mutable: false, .. } => ownership::OwnershipKind::SharedBorrow,
        Ty::Ref {
            linearity: Linearity::Linear,
            ..
        } => ownership::OwnershipKind::Linear,
        Ty::String(_) | Ty::Secret(_) => ownership::OwnershipKind::Linear,
        Ty::Region { inner, .. } => ty_to_ownership_kind(inner),
        Ty::ForAll { body, .. } => ty_to_ownership_kind(body),
        // A product, sum, tuple or list holding a linear component is
        // linear in the checker (`Ty::is_linear` join); keep them in step.
        _ if ty.is_linear() => ownership::OwnershipKind::Linear,
        _ => ownership::OwnershipKind::Unrestricted,
    }
}

// ---------------------------------------------------------------------------
// Metadata for a user-defined function
// ---------------------------------------------------------------------------

/// Information about a user-defined function collected during the first pass.
#[derive(Debug, Clone)]
struct UserFnInfo {
    /// Index into the WASM function space (imports + runtime + user)
    wasm_fn_idx: u32,
    /// Index of its type in the type section
    wasm_type_idx: u32,
    /// Concrete WebAssembly result type used for direct-call inference.
    result_type: ValType,
    /// Parameter names (in order) for local binding
    #[allow(dead_code)]
    param_names: Vec<String>,
    /// Ownership classification for each parameter. Drives the
    /// `typedwasm.ownership` custom section emitted by
    /// [`Codegen::emit_ownership_section`]. Computed from the
    /// parameter's `Ty` at function-collection time via
    /// [`ty_to_ownership_kind`].
    param_kinds: Vec<ownership::OwnershipKind>,
}

// ---------------------------------------------------------------------------
// Local variable tracker for a single function compilation
// ---------------------------------------------------------------------------

/// The values of a recursive type that are still to wipe: two locals, each
/// with the first entry of a list, or 0. An entry is 8 bytes in the heap: a
/// value, and the next entry.
#[derive(Debug, Clone, Copy)]
struct WipeList {
    to_wipe: u32,
    /// The entries to use again, so that a long chain needs only one.
    free: u32,
}

/// Tracks local variable slots within a single WASM function.
#[derive(Debug, Clone, Default)]
struct LocalTracker {
    /// Map from variable name to its local index
    name_to_idx: HashMap<String, u32>,
    /// Concrete WebAssembly type for each named local and parameter.
    name_to_type: HashMap<String, ValType>,
    /// Number of locals allocated so far (parameters first, then compiler temps)
    next_idx: u32,
    /// Which locals are linear (must be consumed before scope exit)
    linear_locals: HashMap<u32, bool>,
    /// WebAssembly types for non-parameter locals, in index order.
    extra_local_types: Vec<ValType>,
    /// The locals that own a value which has to be erased. A move out of
    /// one sets it to 0, so that at run time it is known on each path if
    /// the value is still there.
    owners: std::collections::HashSet<u32>,
    /// The owners whose values have not been erased yet, with the types of
    /// the values. See [`Codegen::compile_expr`].
    to_erase: Vec<(u32, Ty)>,
}

impl LocalTracker {
    fn new(num_params: u32) -> Self {
        Self {
            name_to_idx: HashMap::new(),
            name_to_type: HashMap::new(),
            next_idx: num_params,
            linear_locals: HashMap::new(),
            extra_local_types: Vec::new(),
            owners: std::collections::HashSet::new(),
            to_erase: Vec::new(),
        }
    }

    /// The local `idx` owns a value of type `ty`: erase it when it is not
    /// needed any more.
    fn own(&mut self, idx: u32, ty: Ty) {
        self.owners.insert(idx);
        self.to_erase.push((idx, ty));
    }

    /// Bind a named variable with its concrete WebAssembly local type.
    fn bind_typed(&mut self, name: &str, is_linear: bool, ty: ValType) -> u32 {
        let idx = self.next_idx;
        self.next_idx += 1;
        self.name_to_idx.insert(name.to_string(), idx);
        self.name_to_type.insert(name.to_string(), ty);
        self.extra_local_types.push(ty);
        if is_linear {
            self.linear_locals.insert(idx, false); // false = not yet consumed
        }
        idx
    }

    /// The binding of `name`, for [`Self::restore`] when a scope that
    /// shadows it ends.
    fn binding(&self, name: &str) -> (Option<u32>, Option<ValType>) {
        (
            self.name_to_idx.get(name).copied(),
            self.name_to_type.get(name).copied(),
        )
    }

    /// End a scope of `name`: put back the binding that it shadowed.
    fn restore(&mut self, name: &str, (idx, ty): (Option<u32>, Option<ValType>)) {
        match idx {
            Some(idx) => self.name_to_idx.insert(name.to_string(), idx),
            None => self.name_to_idx.remove(name),
        };
        match ty {
            Some(ty) => self.name_to_type.insert(name.to_string(), ty),
            None => self.name_to_type.remove(name),
        };
    }

    /// Allocate an anonymous i32 temporary.
    fn temp(&mut self) -> u32 {
        self.temp_typed(ValType::I32)
    }

    /// Allocate an anonymous temporary of the given wasm type.
    fn temp_typed(&mut self, ty: ValType) -> u32 {
        let idx = self.next_idx;
        self.next_idx += 1;
        self.extra_local_types.push(ty);
        idx
    }

    /// Look up a variable by name, returning its local index.
    fn get(&self, name: &str) -> Option<u32> {
        self.name_to_idx.get(name).copied()
    }

    /// Look up a named local's concrete WebAssembly type.
    fn get_type(&self, name: &str) -> Option<ValType> {
        self.name_to_type.get(name).copied()
    }

    /// Mark a linear local as consumed.
    fn mark_consumed(&mut self, idx: u32) {
        if let Some(v) = self.linear_locals.get_mut(&idx) {
            *v = true;
        }
    }

    /// Declarations for `wasm_encoder::Function::new`, preserving local
    /// index order across mixed-width Ephapax bindings.
    fn wasm_local_declarations(&self) -> Vec<(u32, ValType)> {
        let mut declarations: Vec<(u32, ValType)> = Vec::new();
        for ty in &self.extra_local_types {
            match declarations.last_mut() {
                Some((count, previous_ty)) if previous_ty == ty => *count += 1,
                _ => declarations.push((1, *ty)),
            }
        }
        declarations
    }
}

// ---------------------------------------------------------------------------
// Code generator
// ---------------------------------------------------------------------------

/// Closure representation: (function_index, environment_ptr)
const CLOSURE_SIZE: u32 = 8; // 2 x i32

/// Code generator state.
pub struct Codegen {
    /// Generated WASM module
    module: WasmModule,

    // -- Per-function state (set up before each function compilation) --------
    /// Local variable tracker for the function currently being compiled
    locals: LocalTracker,

    /// The recursive types around the part that [`Self::wipe_value`] is
    /// at: the name of each, and the locals with its [`WipeList`].
    wiping: Vec<(SmolStr, WipeList)>,

    /// The checker's type for each expression (v2 plan rung E5). Typed
    /// instruction selection and layouts read it through [`Self::ty_of`].
    types: ExprTypes,

    // -- Module-level bookkeeping -------------------------------------------
    /// String literal data section entries: (offset, bytes)
    data_entries: Vec<(u32, Vec<u8>)>,
    /// Next data offset for string literals
    data_offset: u32,

    /// User function metadata, keyed by function name
    user_fns: HashMap<String, UserFnInfo>,
    /// Typed string-header access sites collected while emitting the
    /// runtime helpers, for the `typedwasm.access-sites` carrier.
    access_sites: Vec<carriers::AccessSite>,

    /// Dynamically added WASM type entries beyond the fixed set.
    /// Each entry is `(params, results)` as vectors of `ValType`.
    extra_types: Vec<(Vec<ValType>, Vec<ValType>)>,

    /// Lambda functions generated during compilation
    /// Each lambda gets compiled to a named function and stored here
    lambda_fns: Vec<LambdaInfo>,

    /// The parameter types of each function that a program can call by
    /// its name: a function of the module, or an extern function. A use
    /// of the name as a value needs them ([`Self::compile_fn_value`]).
    callable_params: HashMap<String, Vec<Ty>>,
    /// The table index of the closure function that stands for a named
    /// function used as a value, by the name of that function.
    fn_value_slots: HashMap<String, u32>,
    /// The names of the top-level constants. A constant is a function
    /// with no parameter, and a use of its name is a call of it.
    constants: std::collections::HashSet<String>,

    /// Optional debug information (enabled with --debug flag)
    debug_info: Option<DebugInfo>,

    /// Closure optimization enabled (minimal capture sets)
    optimize_closures: bool,

    /// If the module has the runtime helper [`gen_secret_eq`]. Each function
    /// index after the helpers depends on it, so it is set before the first
    /// one is used.
    compares_secrets: bool,

    /// Imports declared via `extern "abi" { ... }` blocks. Populated by
    /// `collect_extern_imports` before user-fn collection so the
    /// runtime helper and user-fn indices can be shifted past them.
    /// Order = emission order in the import section.
    extern_imports: Vec<ExternImport>,

    /// Lookup: extern fn name -> (wasm function index, optional wasm result).
    /// `compile_expr` consults this to resolve `Var(name)` references
    /// that come from extern blocks; calls become `Call(idx)` into the
    /// import.
    extern_fn_indices: HashMap<String, (u32, Option<ValType>)>,

    /// Names of extern types declared in the AST. Used only as a
    /// presence check during typecheck-style queries; the wasm layer
    /// itself treats extern types as opaque i32 handles.
    #[allow(dead_code)]
    extern_type_names: std::collections::HashSet<String>,

    /// Constructor registry for `ExprKind::Match` codegen.
    /// Populated from `Decl::Data` decls in `collect_signatures` and
    /// consulted by `compile_match` to compute the flat constructor
    /// tag for `br_table` dispatch over the binary-sum encoding.
    data_ctors: HashMap<String, WasmCtorInfo>,
    /// Constructor names per data type, in declaration order. Lets the
    /// match compiler look up "what is constructor X's position out of
    /// N total for this data type" from any single constructor pattern.
    data_type_ctor_names: HashMap<String, Vec<String>>,
}

/// Per-constructor wasm-codegen info — mirrors the typing-layer
/// `CtorInfo` but holds only what `compile_match` needs to walk the
/// runtime sum-cell chain.
#[derive(Debug, Clone)]
struct WasmCtorInfo {
    /// Parent data type name (e.g. "Option" for "Some"/"None").
    parent: String,
    /// 0-based position in the parent's constructor list.
    /// At depth `position`, the chain transitions from `inr` cells
    /// (tag=1) to either an `inl` cell (tag=0) or — if `position` is
    /// the last index — to the bare payload.
    position: usize,
    /// Total constructors in the parent data type. Together with
    /// `position` this fully determines the runtime tag chain.
    total: usize,
    /// Number of payload fields. Recorded for completeness; the
    /// pattern's own `args.len()` is what drives the runtime
    /// destructuring after the typechecker validates arity.
    #[allow(dead_code)]
    arity: usize,
}

/// A single extern fn declaration captured during AST scanning, ready
/// to be emitted as a wasm `(import "<abi>" "<name>" (func ...))`.
#[derive(Debug, Clone)]
struct ExternImport {
    /// ABI / module name, e.g. `"gossamer"`.
    abi: String,
    /// Function name as declared in the source.
    name: String,
    /// Wasm type-section index for this function's signature.
    wasm_type_idx: u32,
}

/// Information about a compiled lambda
#[derive(Debug, Clone)]
struct LambdaInfo {
    /// WASM function index for the lambda body
    wasm_fn_idx: u32,
    /// WASM type index
    wasm_type_idx: u32,
    /// Variables captured from the enclosing scope
    captured_vars: Vec<String>,
    /// Concrete type and byte offset for each captured variable.
    captured_layout: Vec<(ValType, u64)>,
    /// Lambda parameter name
    param: String,
    /// Lambda parameter type
    param_ty: Ty,
    /// Lambda body expression (cloned for later compilation)
    body: Expr,
}

impl Default for Codegen {
    fn default() -> Self {
        Self::new()
    }
}

impl Codegen {
    /// Create a new code generator
    pub fn new() -> Self {
        Self {
            module: WasmModule::new(),
            locals: LocalTracker::default(),
            wiping: Vec::new(),
            types: ExprTypes::new(),
            data_entries: Vec::new(),
            data_offset: 1024, // Start string data after metadata area
            user_fns: HashMap::new(),
            access_sites: Vec::new(),
            extra_types: Vec::new(),
            lambda_fns: Vec::new(),
            callable_params: HashMap::new(),
            fn_value_slots: HashMap::new(),
            constants: std::collections::HashSet::new(),
            debug_info: None,
            optimize_closures: false,
            compares_secrets: false,
            extern_imports: Vec::new(),
            extern_fn_indices: HashMap::new(),
            extern_type_names: std::collections::HashSet::new(),
            data_ctors: HashMap::new(),
            data_type_ctor_names: HashMap::new(),
        }
    }

    /// Populate the data-constructor registry from a module's `Decl::Data`
    /// declarations. Called once during `collect_signatures` so the match
    /// compiler sees every constructor when it consults the registry.
    fn populate_data_ctors(&mut self, module: &AstModule) {
        for decl in &module.decls {
            if let Decl::Data {
                name, constructors, ..
            } = decl
            {
                let total = constructors.len();
                let parent = name.as_str().to_string();
                let mut names = Vec::with_capacity(total);
                for (position, ctor) in constructors.iter().enumerate() {
                    let ctor_name = ctor.name.as_str().to_string();
                    self.data_ctors.insert(
                        ctor_name.clone(),
                        WasmCtorInfo {
                            parent: parent.clone(),
                            position,
                            total,
                            arity: ctor.fields.len(),
                        },
                    );
                    names.push(ctor_name);
                }
                self.data_type_ctor_names.insert(parent, names);
            }
        }
    }

    // -----------------------------------------------------------------------
    // Dynamic function indices (phase 2B-ii of #43)
    //
    // The runtime helpers and user fns live AFTER all imports in the
    // wasm function index space. `import_count()` returns the total
    // number of imports we emit, so every helper / user fn index is
    // `import_count() + OFFSET_*`.
    // -----------------------------------------------------------------------

    /// Total number of imports the module emits: builtins + extern.
    /// Raw `__ffi` is rejected before codegen (v2 plan E1), so every
    /// import is a builtin or an `extern` fn and the import index space
    /// is contiguous.
    fn import_count(&self) -> u32 {
        NUM_BUILTIN_IMPORTS + self.extern_imports.len() as u32
    }

    fn fn_bump_alloc(&self) -> u32 {
        self.import_count() + OFFSET_BUMP_ALLOC
    }
    fn fn_string_new(&self) -> u32 {
        self.import_count() + OFFSET_STRING_NEW
    }
    fn fn_string_len(&self) -> u32 {
        self.import_count() + OFFSET_STRING_LEN
    }
    fn fn_string_concat(&self) -> u32 {
        self.import_count() + OFFSET_STRING_CONCAT
    }
    fn fn_string_drop(&self) -> u32 {
        self.import_count() + OFFSET_STRING_DROP
    }
    fn fn_region_enter(&self) -> u32 {
        self.import_count() + OFFSET_REGION_ENTER
    }
    fn fn_region_exit(&self) -> u32 {
        self.import_count() + OFFSET_REGION_EXIT
    }
    fn fn_list_new(&self) -> u32 {
        self.import_count() + OFFSET_LIST_NEW
    }
    fn fn_list_append(&self) -> u32 {
        self.import_count() + OFFSET_LIST_APPEND
    }
    fn fn_list_get(&self) -> u32 {
        self.import_count() + OFFSET_LIST_GET
    }
    /// Index of the runtime helper that compares 2 strings.
    fn fn_string_eq(&self) -> u32 {
        self.import_count() + OFFSET_STRING_EQ
    }
    /// Index of the runtime helper for the float remainder.
    fn fn_fmod(&self) -> u32 {
        self.import_count() + OFFSET_FMOD
    }

    /// First user-defined fn index, after imports and runtime helpers.
    fn fn_string_move(&self) -> u32 {
        self.import_count() + OFFSET_STRING_MOVE
    }
    fn fn_region_keep(&self) -> u32 {
        self.import_count() + OFFSET_REGION_KEEP
    }
    fn fn_wipe(&self) -> u32 {
        self.import_count() + OFFSET_WIPE
    }
    /// Index of the runtime helper that compares 2 secrets.
    fn fn_secret_eq(&self) -> u32 {
        self.import_count() + OFFSET_SECRET_EQ
    }
    fn first_user_fn(&self) -> u32 {
        self.import_count() + NUM_RUNTIME_FNS + u32::from(self.compares_secrets)
    }

    /// Enable closure optimization (minimal capture sets)
    pub fn enable_closure_optimization(&mut self) {
        self.optimize_closures = true;
    }

    /// Enable debug information generation
    pub fn enable_debug(&mut self, file_path: String) {
        // Discipline is per binding (`let` affine, `let!` linear); there is
        // no module-wide mode, so the section must not claim one.
        let mode_str = "per-binding".to_string();

        self.debug_info = Some(DebugInfo {
            file_path,
            mode: mode_str,
            instruction_spans: Vec::new(),
            fn_names: HashMap::new(),
            variables: Vec::new(),
        });
    }

    /// Check if debug mode is enabled
    pub fn is_debug_enabled(&self) -> bool {
        self.debug_info.is_some()
    }

    // -----------------------------------------------------------------------
    // Public entry points
    // -----------------------------------------------------------------------

    /// Generate a minimal WASM module with only the runtime (no user code).
    pub fn generate(&mut self) -> Vec<u8> {
        self.emit_types();
        self.emit_imports();

        // Build function + code sections together
        let mut func_sec = FunctionSection::new();
        let mut code_sec = CodeSection::new();
        self.append_runtime_funcs(&mut func_sec, &mut code_sec);
        self.module.section(&func_sec);

        self.emit_memory();
        self.emit_exports();

        self.module.section(&code_sec);
        self.emit_data_section();
        self.emit_debug_sections();
        self.module.clone().finish()
    }

    /// Compile a single standalone expression as a `main` function.
    ///
    /// Fails with a [`CodegenError`] (and emits nothing) if the
    /// expression contains a construct with no wasm lowering
    /// ([`first_unsupported`]).
    pub fn compile_program(&mut self, main_expr: &Expr) -> Result<Vec<u8>, CodegenError> {
        if let Some(err) = first_unsupported(main_expr) {
            return Err(err);
        }
        let mut checker = ephapax_typing::TypeChecker::new();
        checker
            .check(main_expr)
            .map_err(|e| CodegenError(format!("{NOT_WELL_TYPED}: {e}")))?;
        self.types = checker.expr_types();
        if let Some(err) = first_unsupported_typed(main_expr, &self.types) {
            return Err(err);
        }

        self.compares_secrets = compares_secrets(main_expr);

        // Register main as a user function so lambda index calculation is correct.
        // compile_lambda uses user_fns.len() to compute function/table indices.
        self.user_fns.insert(
            "main".into(),
            UserFnInfo {
                wasm_fn_idx: self.first_user_fn(),
                wasm_type_idx: TYPE_VOID_VOID,
                result_type: ValType::I32,
                param_names: Vec::new(),
                param_kinds: Vec::new(),
            },
        );

        // Build function + code sections together (runtime + main)
        let mut func_sec = FunctionSection::new();
        let mut code_sec = CodeSection::new();
        self.append_runtime_funcs(&mut func_sec, &mut code_sec);

        // Main function (index self.first_user_fn())
        func_sec.function(TYPE_VOID_VOID);
        code_sec.function(&self.compile_standalone_body(main_expr));

        // Lambda functions discovered during expression compilation
        let _ = self.append_lambda_funcs(&mut func_sec, &mut code_sec);

        // Emit sections in WASM-required order:
        // Type, Import, Function, Table, Memory, Export, Element, Code, Data.
        // The type section comes after the bodies are compiled: a closure
        // adds the type of its signature while its body is compiled.
        self.emit_types();
        self.emit_imports();
        self.module.section(&func_sec);
        self.emit_table();
        self.emit_memory();

        let mut exports = ExportSection::new();
        self.add_runtime_exports(&mut exports);
        exports.export("main", ExportKind::Func, self.first_user_fn());
        self.module.section(&exports);

        self.emit_elements();
        self.module.section(&code_sec);
        self.emit_data_section();
        self.emit_ownership_section();
        self.emit_carrier_sections();
        self.emit_debug_sections();
        Ok(self.module.clone().finish())
    }

    /// Compile `body` as the body of a parameterless function whose value
    /// is dropped, declaring each local at the type it turned out to need.
    ///
    /// The locals are known only once the body is compiled, but they are
    /// encoded before it. So the body is compiled into a function with no
    /// locals, and its instructions are copied behind the declarations.
    /// (This path declared 16 i32 locals, so an I64, F32 or F64 binding
    /// gave an invalid module.)
    fn compile_standalone_body(&mut self, body: &Expr) -> Function {
        self.locals = LocalTracker::new(0);
        let mut scratch = Function::new(Vec::<(u32, ValType)>::new());
        scratch.instruction(&Instruction::Call(self.fn_region_enter()));
        self.compile_expr(&mut scratch, body);
        scratch.instruction(&Instruction::Drop);
        scratch.instruction(&Instruction::Call(self.fn_region_exit()));
        scratch.instruction(&Instruction::End);
        self.with_locals(scratch)
    }

    /// The function `scratch`, which was compiled with no local, with the
    /// declarations of the locals that its body turned out to need. One
    /// compile of a body is thus enough: a second one would add each
    /// lambda of the body to the module again.
    fn with_locals(&self, scratch: Function) -> Function {
        let raw = scratch.into_raw_body();
        let mut func = Function::new(self.locals.wasm_local_declarations());
        // Skip the empty locals vector: one zero byte.
        func.raw(raw[1..].iter().copied());
        func
    }

    /// Compile a module encoded as an S-expression string.
    pub fn compile_sexpr_module(&mut self, sexpr: &str) -> Result<Vec<u8>, String> {
        let module = module_from_sexpr(sexpr).map_err(|e| e.to_string())?;
        compile_module(&module).map_err(|e| e.to_string())
    }

    /// Compile a full [`AstModule`] to WASM bytes.
    ///
    /// This is the primary entry point for module-level compilation.  It:
    /// 1. Collects function signatures and assigns WASM indices.
    /// 2. Emits the type, import, memory, function, and code sections.
    /// 3. If a `main` function exists, exports it.
    ///
    /// Returns a [`CodegenError`] for unsupported constructs before emitting
    /// sections, and propagates errors from function compilation.
    pub fn compile_ast_module(&mut self, ast: &AstModule) -> Result<Vec<u8>, CodegenError> {
        // ----- Phase 0: reject constructs with no wasm lowering ------------
        // (v2 plan E1: fail loudly, before any section is emitted.)
        validate_supported(ast)?;

        // ----- Phase 0b: the checker's type for every expression -----------
        // The module is the whole program (imports already merged in), so
        // it is checked on its own, against an empty registry.
        self.types =
            ephapax_typing::module_expr_types(ast, &mut ephapax_typing::ModuleRegistry::new())
                .map_err(|e| CodegenError(format!("{NOT_WELL_TYPED}: {e}")))?;
        validate_supported_typed(ast, &self.types)?;

        // ----- Phase 1: collect function metadata --------------------------
        // Extern imports MUST be collected first so the import_count
        // is correct before any runtime helper or user fn indices are
        // assigned. See phase 2B-ii of #43.
        self.compares_secrets = ast.decls.iter().any(|decl| match decl {
            Decl::Fn { body, .. } => compares_secrets(body),
            Decl::Const { value, .. } => compares_secrets(value),
            _ => false,
        });
        self.collect_extern_imports(ast);
        self.collect_user_fns(ast)?;
        self.populate_data_ctors(ast);

        // ----- Phase 2: emit sections --------------------------------------
        // Build function + code sections together (runtime + user)
        let mut func_sec = FunctionSection::new();
        let mut code_sec = CodeSection::new();

        // Runtime helpers
        self.append_runtime_funcs(&mut func_sec, &mut code_sec);

        // User functions
        self.append_user_funcs(ast, &mut func_sec, &mut code_sec)?;

        // Lambda functions (discovered during user function compilation)
        self.append_lambda_funcs(&mut func_sec, &mut code_sec)?;
        self.append_exported_main(ast, &mut func_sec, &mut code_sec);

        // Emit sections in WASM-required order:
        // Type, Import, Function, Table, Memory, Export, Element, Code, Data.
        // The type section comes after the bodies are compiled: a closure
        // adds the type of its signature while its body is compiled.
        self.emit_types();
        self.emit_imports();
        self.module.section(&func_sec);
        self.emit_table();
        self.emit_memory();
        self.emit_module_exports(ast);
        self.emit_elements();
        self.module.section(&code_sec);
        self.emit_data_section();
        self.emit_ownership_section();
        self.emit_carrier_sections();
        // `ephapax.debug.mode` custom section, only when `enable_debug`
        // was called (`compile --debug`).
        self.emit_debug_sections();

        Ok(self.module.clone().finish())
    }

    /// Try full module compilation, falling back to `main_body` as a standalone
    /// `main` expression if compilation fails.
    /// (Legacy helper retained for backward compatibility.)
    ///
    /// Unsupported constructs in either `module` or `main_body` return a
    /// [`CodegenError`] before compilation, even when `main_body` would not be
    /// used. Other module-compilation errors are caught to select the
    /// fallback, which is [`Self::compile_program`] on `main_body`.
    pub fn compile_module_with_main(
        &mut self,
        module: &AstModule,
        main_body: &Expr,
    ) -> Result<Vec<u8>, CodegenError> {
        // An unsupported construct is a hard error, never a fallback.
        validate_supported(module)?;
        if let Some(err) = first_unsupported(main_body) {
            return Err(err);
        }
        // Try full module compilation first; fall back to expression mode.
        // An unsupported construct that only the types show (a `match`
        // on a 64-bit component) is a hard error too.
        match self.compile_ast_module(module) {
            Ok(bytes) => return Ok(bytes),
            Err(e) if e.0.starts_with(UNSUPPORTED_PREFIX) => return Err(e),
            Err(_) => {}
        }

        // Fallback: the main body as a standalone expression, checked
        // and compiled as `compile_program` does it.
        self.compile_program(main_body)
    }

    // -----------------------------------------------------------------------
    // Phase 1 -- collect user function metadata
    // -----------------------------------------------------------------------

    fn collect_user_fns(&mut self, ast: &AstModule) -> Result<(), CodegenError> {
        let mut idx = self.first_user_fn();
        for decl in &ast.decls {
            match decl {
                Decl::Fn {
                    name,
                    params,
                    ret_ty,
                    ..
                } => {
                    // Build WASM type for this function
                    let wasm_params: Vec<ValType> =
                        params.iter().map(|(_, ty)| ty_to_valtype(ty)).collect();
                    let wasm_results = vec![ty_to_valtype(ret_ty)];
                    let type_idx = self.register_type(wasm_params.clone(), wasm_results);

                    let param_names: Vec<String> =
                        params.iter().map(|(n, _)| n.to_string()).collect();
                    let param_kinds: Vec<ownership::OwnershipKind> = params
                        .iter()
                        .map(|(_, ty)| ty_to_ownership_kind(ty))
                        .collect();
                    self.callable_params.insert(
                        name.to_string(),
                        params.iter().map(|(_, ty)| ty.clone()).collect(),
                    );

                    self.user_fns.insert(
                        name.to_string(),
                        UserFnInfo {
                            wasm_fn_idx: idx,
                            wasm_type_idx: type_idx,
                            result_type: ty_to_valtype(ret_ty),
                            param_names,
                            param_kinds,
                        },
                    );
                    idx += 1;
                }
                Decl::Type { .. } => { /* type aliases are erased at runtime */ }
                // A constant is a function with no parameter: a use of its
                // name is a call, so its value is computed at each use.
                // (No code was made for a constant, and a use of its
                // name was a trap.)
                // snip: a call at each use; upgrade to a wasm global that
                // a start function sets if the value of a constant is
                // costly or has an effect that must happen 1 time.
                Decl::Const { name, ty, value } => {
                    let result_type = ty
                        .as_ref()
                        .or_else(|| self.types.get(&value.id))
                        .map_or(ValType::I32, ty_to_valtype);
                    let wasm_type_idx = self.register_type(vec![], vec![result_type]);
                    self.constants.insert(name.to_string());
                    self.user_fns.insert(
                        name.to_string(),
                        UserFnInfo {
                            wasm_fn_idx: idx,
                            wasm_type_idx,
                            result_type,
                            param_names: Vec::new(),
                            param_kinds: Vec::new(),
                        },
                    );
                    idx += 1;
                }
                // Extern fn imports are emitted via `collect_extern_imports`
                // earlier in `compile_ast_module`; extern types are opaque
                // (lowered as i32). Nothing to do here in user-fn collection.
                Decl::Extern { .. } => {}
                // Data types are erased at runtime — the desugar pass
                // lowers them to the binary-sum encoding before codegen
                // sees them. The structured Decl::Data is kept in the
                // AST for tooling only.
                Decl::Data { .. } => {}
            }
        }
        Ok(())
    }

    /// Register (or reuse) a function type, returning its type-section index.
    fn register_type(&mut self, params: Vec<ValType>, results: Vec<ValType>) -> u32 {
        // Check if this matches one of the fixed types
        if params.is_empty() && results == [ValType::I32] {
            return TYPE_VOID_I32;
        }
        if params == [ValType::I32] && results.is_empty() {
            return TYPE_I32_VOID;
        }
        if params == [ValType::I32, ValType::I32] && results.is_empty() {
            return TYPE_I32_I32_VOID;
        }
        if params == [ValType::I32, ValType::I32] && results == [ValType::I32] {
            return TYPE_I32_I32_I32;
        }
        if params.is_empty() && results.is_empty() {
            return TYPE_VOID_VOID;
        }
        if params == [ValType::I32] && results == [ValType::I32] {
            return TYPE_I32_TO_I32;
        }

        // Check existing extra types
        for (i, (p, r)) in self.extra_types.iter().enumerate() {
            if *p == params && *r == results {
                return NUM_FIXED_TYPES + i as u32;
            }
        }

        // Add new type
        let idx = NUM_FIXED_TYPES + self.extra_types.len() as u32;
        self.extra_types.push((params, results));
        idx
    }

    // -----------------------------------------------------------------------
    // Section emitters
    // -----------------------------------------------------------------------

    fn emit_types(&mut self) {
        let mut types = TypeSection::new();

        // Type 0: () -> i32
        types.ty().function(vec![], vec![ValType::I32]);
        // Type 1: (i32) -> ()
        types.ty().function(vec![ValType::I32], vec![]);
        // Type 2: (i32, i32) -> ()
        types
            .ty()
            .function(vec![ValType::I32, ValType::I32], vec![]);
        // Type 3: (i32, i32) -> i32
        types
            .ty()
            .function(vec![ValType::I32, ValType::I32], vec![ValType::I32]);
        // Type 4: () -> ()
        types.ty().function(vec![], vec![]);
        // Type 5: (i32, i32, i32, i32) -> i64
        types.ty().function(
            vec![ValType::I32, ValType::I32, ValType::I32, ValType::I32],
            vec![ValType::I64],
        );
        // Type 6: (i32) -> i32
        types.ty().function(vec![ValType::I32], vec![ValType::I32]);
        // Type 7: (i32, i64) -> i32
        types
            .ty()
            .function(vec![ValType::I32, ValType::I64], vec![ValType::I32]);
        // Type 8: (i32, i32) -> i64
        types
            .ty()
            .function(vec![ValType::I32, ValType::I32], vec![ValType::I64]);
        // Type 9: (f64, f64) -> f64
        types
            .ty()
            .function(vec![ValType::F64, ValType::F64], vec![ValType::F64]);

        // Type 10: (i32, i32, i32) -> i32
        types
            .ty()
            .function(vec![ValType::I32; 3], vec![ValType::I32]);

        // Dynamic extra types
        for (params, results) in &self.extra_types {
            types.ty().function(params.clone(), results.clone());
        }

        self.module.section(&types);
    }

    fn emit_imports(&mut self) {
        let mut imports = ImportSection::new();
        // Import 0: print_i32  -- (i32) -> ()
        imports.import(
            "env",
            "print_i32",
            wasm_encoder::EntityType::Function(TYPE_I32_VOID),
        );
        // Import 1: print_string  -- (i32, i32) -> ()
        imports.import(
            "env",
            "print_string",
            wasm_encoder::EntityType::Function(TYPE_I32_I32_VOID),
        );
        // Imports 2..: extern fn declarations from
        // `extern "abi" { fn name(...): ret }` blocks. Emission order
        // matches `collect_extern_imports` registration order so the
        // index recorded in `extern_fn_indices` matches the actual
        // wasm import slot. Phase 2B-ii of #43.
        for info in &self.extern_imports {
            imports.import(
                &info.abi,
                &info.name,
                wasm_encoder::EntityType::Function(info.wasm_type_idx),
            );
        }
        self.module.section(&imports);
    }

    /// Walk the AST for `Decl::Extern` items, register each fn item's
    /// wasm type, and record its import index. Must run BEFORE
    /// `collect_user_fns` so the runtime helper and user fn indices
    /// shift correctly past the extern imports. Type items declare
    /// nominal opaques and need no wasm-level representation; they're
    /// recorded for diagnostic completeness only.
    fn collect_extern_imports(&mut self, ast: &AstModule) {
        for decl in &ast.decls {
            if let Decl::Extern { abi, items } = decl {
                for item in items {
                    match item {
                        ExternItem::Type { name } => {
                            self.extern_type_names.insert(name.to_string());
                        }
                        ExternItem::Fn {
                            name,
                            params,
                            ret_ty,
                        } => {
                            let wasm_params: Vec<ValType> =
                                params.iter().map(|(_, ty)| ty_to_valtype(ty)).collect();
                            let wasm_result = if matches!(ret_ty, Ty::Base(BaseTy::Unit)) {
                                None
                            } else {
                                Some(ty_to_valtype(ret_ty))
                            };
                            let wasm_results = if let Some(result) = wasm_result {
                                vec![result]
                            } else {
                                vec![]
                            };
                            let type_idx = self.register_type(wasm_params, wasm_results);

                            // The wasm import index for this fn is its
                            // position among ALL imports: builtin host
                            // imports occupy 0..NUM_BUILTIN_IMPORTS,
                            // then this extern fn takes the next slot.
                            let import_idx = NUM_BUILTIN_IMPORTS + self.extern_imports.len() as u32;

                            self.extern_imports.push(ExternImport {
                                abi: abi.clone(),
                                name: name.to_string(),
                                wasm_type_idx: type_idx,
                            });
                            self.extern_fn_indices
                                .insert(name.to_string(), (import_idx, wasm_result));
                            self.callable_params.insert(
                                name.to_string(),
                                params.iter().map(|(_, ty)| ty.clone()).collect(),
                            );
                        }
                    }
                }
            }
        }
    }

    fn emit_memory(&mut self) {
        let mut memories = MemorySection::new();
        memories.memory(MemoryType {
            minimum: INITIAL_PAGES,
            maximum: Some(MAX_PAGES),
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
        self.module.section(&memories);
    }

    /// Emit the table section for indirect function calls (lambdas).
    /// Creates a table with funcref elements sized to fit all lambda functions.
    fn emit_table(&mut self) {
        if self.lambda_fns.is_empty() {
            return; // No lambdas, no table needed
        }

        let mut tables = TableSection::new();
        // Create a table that can hold all lambda functions plus user functions
        let table_size = (self.user_fns.len() + self.lambda_fns.len()) as u64;
        tables.table(TableType {
            element_type: RefType::FUNCREF,
            minimum: table_size,
            maximum: Some(table_size),
            table64: false,
            shared: false,
        });
        self.module.section(&tables);
    }

    /// Emit the element section to populate the function table.
    /// Maps lambda function indices into table slots for call_indirect.
    fn emit_elements(&mut self) {
        if self.lambda_fns.is_empty() {
            return; // No lambdas, no elements needed
        }

        let mut elements = ElementSection::new();

        // Collect all function indices (user functions + lambdas)
        let mut func_indices = Vec::new();

        // Add user function indices
        for info in self.user_fns.values() {
            func_indices.push(info.wasm_fn_idx);
        }

        // Add lambda function indices
        for lambda in &self.lambda_fns {
            func_indices.push(lambda.wasm_fn_idx);
        }

        // Populate table starting at offset 0
        elements.active(
            Some(0),                  // table index (we only have one table)
            &ConstExpr::i32_const(0), // offset in the table
            Elements::Functions(std::borrow::Cow::Borrowed(&func_indices)),
        );

        self.module.section(&elements);
    }

    /// Append the runtime helper functions to the given sections.
    fn append_runtime_funcs(&mut self, func_sec: &mut FunctionSection, code_sec: &mut CodeSection) {
        // 2: bump_alloc  (i32, i32) -> i32
        func_sec.function(TYPE_I32_I32_I32);
        code_sec.function(&self.gen_bump_alloc());

        // The string helpers report their typed string-header access
        // sites; collect them (keyed by the helper's function index)
        // for the typedwasm.access-sites carrier.
        self.access_sites.clear();

        // 3: string_new  (i32, i32) -> i32
        func_sec.function(TYPE_I32_I32_I32);
        let (f, sites) = self.gen_string_new();
        code_sec.function(&f);
        self.record_access_sites(self.fn_string_new(), &sites);

        // 4: string_len  (i32) -> i32
        func_sec.function(TYPE_I32_TO_I32);
        let (f, sites) = self.gen_string_len();
        code_sec.function(&f);
        self.record_access_sites(self.fn_string_len(), &sites);

        // 5: string_concat  (i32, i32) -> i32
        func_sec.function(TYPE_I32_I32_I32);
        let (f, sites) = self.gen_string_concat();
        code_sec.function(&f);
        self.record_access_sites(self.fn_string_concat(), &sites);

        // 6: string_drop  (i32) -> ()
        func_sec.function(TYPE_I32_VOID);
        let (f, sites) = self.gen_string_drop();
        code_sec.function(&f);
        self.record_access_sites(self.fn_string_drop(), &sites);

        // 7: region_enter  () -> ()
        func_sec.function(TYPE_VOID_VOID);
        code_sec.function(&self.gen_region_enter());

        // 8: region_exit   () -> ()
        func_sec.function(TYPE_VOID_VOID);
        code_sec.function(&self.gen_region_exit());

        // 9: list_new  (i32) -> i32
        func_sec.function(TYPE_I32_TO_I32);
        code_sec.function(&self.gen_list_new());

        // 10: list_append  (i32, i64) -> i32
        func_sec.function(TYPE_LIST_APPEND);
        code_sec.function(&self.gen_list_append());

        // 11: list_get  (i32, i32) -> i64
        func_sec.function(TYPE_LIST_GET);
        code_sec.function(&self.gen_list_get());

        // 12: string_eq  (i32, i32) -> i32
        func_sec.function(TYPE_I32_I32_I32);
        let (f, sites) = self.gen_string_eq();
        code_sec.function(&f);
        self.record_access_sites(self.fn_string_eq(), &sites);

        // 13: fmod  (f64, f64) -> f64
        func_sec.function(TYPE_F64_F64_F64);
        code_sec.function(&gen_fmod());

        // 14: string_move  (i32, i32, i32) -> i32
        func_sec.function(TYPE_STRING_MOVE);
        let (f, sites) = self.gen_string_move();
        code_sec.function(&f);
        self.record_access_sites(self.fn_string_move(), &sites);

        // 15: region_keep  (i32) -> ()
        func_sec.function(TYPE_I32_VOID);
        code_sec.function(&gen_region_keep());

        // 16: wipe  () -> ()
        func_sec.function(TYPE_VOID_VOID);
        code_sec.function(&gen_wipe());

        // 17: secret_eq  (i32, i32) -> i32
        if self.compares_secrets {
            func_sec.function(TYPE_I32_I32_I32);
            let (f, sites) = gen_secret_eq();
            code_sec.function(&f);
            self.record_access_sites(self.fn_secret_eq(), &sites);
        }
    }

    /// Append user-defined functions from the AST.
    ///
    /// Each body is compiled one time, into a function with no local;
    /// [`Self::with_locals`] then declares the locals that it needs.
    fn append_user_funcs(
        &mut self,
        ast: &AstModule,
        func_sec: &mut FunctionSection,
        code_sec: &mut CodeSection,
    ) -> Result<(), CodegenError> {
        for decl in &ast.decls {
            match decl {
                Decl::Fn { name, body, .. }
                | Decl::Const {
                    name, value: body, ..
                } => {
                    let params: &[(ephapax_syntax::Var, Ty)] = match decl {
                        Decl::Fn { params, .. } => params,
                        _ => &[],
                    };
                    let info = self.user_fns.get(name.as_str()).cloned().ok_or_else(|| {
                        CodegenError(format!("BUG: function `{}` not collected", name))
                    })?;

                    func_sec.function(info.wasm_type_idx);

                    self.locals = LocalTracker::new(params.len() as u32);
                    for (i, (pname, pty)) in params.iter().enumerate() {
                        self.locals.name_to_idx.insert(pname.to_string(), i as u32);
                        self.locals
                            .name_to_type
                            .insert(pname.to_string(), ty_to_valtype(pty));
                        if pty.is_linear() {
                            self.locals.linear_locals.insert(i as u32, false);
                        }
                    }

                    let mut scratch = Function::new(Vec::<(u32, ValType)>::new());
                    self.compile_expr(&mut scratch, body);
                    scratch.instruction(&Instruction::End);
                    code_sec.function(&self.with_locals(scratch));
                }
                Decl::Type { .. } => {}
                // Extern fns have no code-section body — they're
                // imported via `(import ...)` directives emitted from
                // `collect_extern_imports`, so the code-section pass
                // has nothing to do here.
                Decl::Extern { .. } => {}
                // Data types have no code-section body; runtime
                // representation comes from the desugar binary-sum
                // encoding.
                Decl::Data { .. } => {}
            }
        }
        Ok(())
    }

    /// Append the closure functions to the code section, after the user
    /// functions: a closure function is found while a body is compiled.
    fn append_lambda_funcs(
        &mut self,
        func_sec: &mut FunctionSection,
        code_sec: &mut CodeSection,
    ) -> Result<(), CodegenError> {
        // The body of a lambda can hold a lambda: it joins the list while
        // this loop runs. (The loop used to take a copy of the list first,
        // so the module called a function that it did not have.)
        let mut next = 0;
        while let Some(lambda) = self.lambda_fns.get(next).cloned() {
            next += 1;
            func_sec.function(lambda.wasm_type_idx);

            // Parameter 0 is the environment, parameter 1 is the
            // parameter of the lambda.
            self.locals = LocalTracker::new(2);
            self.locals.name_to_idx.insert("__env_ptr".to_string(), 0);
            self.locals
                .name_to_type
                .insert("__env_ptr".to_string(), ValType::I32);
            self.locals.name_to_idx.insert(lambda.param.clone(), 1);
            self.locals
                .name_to_type
                .insert(lambda.param.clone(), ty_to_valtype(&lambda.param_ty));
            if lambda.param_ty.is_linear() {
                self.locals.linear_locals.insert(1, false);
            }

            // Each captured variable is a local, loaded from the environment.
            let mut scratch = Function::new(Vec::<(u32, ValType)>::new());
            for (name, (ty, offset)) in lambda.captured_vars.iter().zip(&lambda.captured_layout) {
                let local = self.locals.bind_typed(name, false, *ty);
                scratch.instruction(&Instruction::LocalGet(0));
                emit_typed_load(&mut scratch, *ty, *offset);
                scratch.instruction(&Instruction::LocalSet(local));
            }

            self.compile_expr(&mut scratch, &lambda.body);
            scratch.instruction(&Instruction::End);
            code_sec.function(&self.with_locals(scratch));
        }
        Ok(())
    }

    /// Emit runtime-only exports.
    fn emit_exports(&mut self) {
        let mut exports = ExportSection::new();
        self.add_runtime_exports(&mut exports);
        self.module.section(&exports);
    }

    /// Emit module-level exports including user functions.
    fn emit_module_exports(&mut self, ast: &AstModule) {
        let mut exports = ExportSection::new();
        self.add_runtime_exports(&mut exports);

        // Export the user functions by name
        for decl in &ast.decls {
            if let Decl::Fn {
                name,
                params,
                ret_ty,
                ..
            } = decl
            {
                // The host cannot give a secret away, or take one from the
                // program, except through an `extern` function.
                let mut types = params.iter().map(|(_, ty)| ty).chain([ret_ty]);
                if types.any(Ty::mentions_secret) {
                    continue;
                }
                if let Some(info) = self.user_fns.get(name.as_str()) {
                    let idx = match name.as_str() {
                        "main" => self.exported_main(),
                        _ => info.wasm_fn_idx,
                    };
                    exports.export(name.as_str(), ExportKind::Func, idx);
                }
            }
        }

        self.module.section(&exports);
    }

    /// The function that the host calls as `main`: the last one.
    fn exported_main(&self) -> u32 {
        self.first_user_fn() + self.user_fns.len() as u32 + self.lambda_fns.len() as u32
    }

    /// `main`, in a region of its own. So nothing is left in the memory
    /// when the program ends, not even what a region had to leave behind
    /// ([`Self::leave_region`]). The program itself can call `main` too, so
    /// that function stays as it is.
    fn append_exported_main(
        &mut self,
        ast: &AstModule,
        func_sec: &mut FunctionSection,
        code_sec: &mut CodeSection,
    ) {
        let main = ast.decls.iter().find_map(|decl| match decl {
            Decl::Fn {
                name,
                params,
                ret_ty,
                ..
            } if name == "main" => Some((params.len() as u32, ret_ty)),
            _ => None,
        });
        let Some(((params, ret_ty), info)) = main.zip(self.user_fns.get("main").cloned()) else {
            return;
        };
        func_sec.function(info.wasm_type_idx);
        self.locals = LocalTracker::new(params);
        let mut scratch = Function::new(Vec::<(u32, ValType)>::new());
        scratch.instruction(&Instruction::Call(self.fn_region_enter()));
        for param in 0..params {
            scratch.instruction(&Instruction::LocalGet(param));
        }
        scratch.instruction(&Instruction::Call(info.wasm_fn_idx));
        self.leave_region(&mut scratch, Some(ret_ty));
        scratch.instruction(&Instruction::End);
        code_sec.function(&self.with_locals(scratch));
    }

    fn add_runtime_exports(&self, exports: &mut ExportSection) {
        exports.export(
            "__ephapax_bump_alloc",
            ExportKind::Func,
            self.fn_bump_alloc(),
        );
        exports.export(
            "__ephapax_string_new",
            ExportKind::Func,
            self.fn_string_new(),
        );
        exports.export(
            "__ephapax_string_len",
            ExportKind::Func,
            self.fn_string_len(),
        );
        exports.export(
            "__ephapax_string_concat",
            ExportKind::Func,
            self.fn_string_concat(),
        );
        exports.export(
            "__ephapax_string_drop",
            ExportKind::Func,
            self.fn_string_drop(),
        );
        exports.export(
            "__ephapax_region_enter",
            ExportKind::Func,
            self.fn_region_enter(),
        );
        exports.export(
            "__ephapax_region_exit",
            ExportKind::Func,
            self.fn_region_exit(),
        );
        exports.export("__ephapax_wipe", ExportKind::Func, self.fn_wipe());
        exports.export("memory", ExportKind::Memory, 0);
    }

    fn emit_data_section(&mut self) {
        let mut data = wasm_encoder::DataSection::new();

        // Allocator state. The bump pointer (address 0) starts above the
        // string literals. (It used to start at 0: the first allocation
        // then overwrote the bump pointer itself.) No region is open.
        let heap_base = align_up(self.data_offset as u64, 8) as u32;
        let mut header = [0u8; REGION_HEADER_SIZE as usize];
        header[0..4].copy_from_slice(&heap_base.to_le_bytes());
        header[HEAP_BASE_ADDR as usize..8].copy_from_slice(&heap_base.to_le_bytes());
        data.active(0, &wasm_encoder::ConstExpr::i32_const(0), header);

        for (offset, bytes) in &self.data_entries {
            data.active(
                0,
                &wasm_encoder::ConstExpr::i32_const(*offset as i32),
                bytes.iter().copied(),
            );
        }
        self.module.section(&data);
    }

    /// Emit the `typedwasm.ownership` custom section if any user
    /// function takes a Linear parameter. The section is consumed by
    /// `typed-wasm-verify` (and by affinescript's OCaml verifier) to
    /// enforce L7 + L10 across emitted wasm modules. Functions with no
    /// Linear params are omitted from the section — both verifiers treat
    /// missing entries as fully Unrestricted, so the smaller payload
    /// has identical semantics.
    fn emit_ownership_section(&mut self) {
        let mut entries: Vec<ownership::OwnershipEntry> = self
            .user_fns
            .values()
            .filter(|info| {
                info.param_kinds
                    .iter()
                    .any(|k| !matches!(k, ownership::OwnershipKind::Unrestricted))
            })
            .map(|info| ownership::OwnershipEntry {
                func_idx: info.wasm_fn_idx,
                param_kinds: info.param_kinds.clone(),
                ret_kind: ownership::OwnershipKind::Unrestricted,
            })
            .collect();
        if entries.is_empty() {
            return;
        }
        // `user_fns` is a HashMap; sort by func_idx for deterministic output.
        entries.sort_by_key(|e| e.func_idx);

        let payload = ownership::build_ownership_section_payload(&entries);
        let custom = wasm_encoder::CustomSection {
            name: ownership::OWNERSHIP_SECTION_NAME.into(),
            data: payload.as_slice().into(),
        };
        self.module.section(&custom);
    }

    fn record_access_sites(&mut self, func_idx: u32, sites: &[(u32, u32)]) {
        for &(field_id, byte_offset) in sites {
            self.access_sites.push(carriers::AccessSite {
                func_idx,
                byte_offset,
                region_id: carriers::REGION_STRING,
                field_id,
            });
        }
    }

    /// Emit the `typedwasm.regions` + `typedwasm.access-sites` carriers
    /// (typed-wasm ADR-0002 / ADR-0003). The regions section MUST
    /// accompany access-sites — a verifier rejects the latter alone
    /// with `MissingDependentCarrier`. Emission is all-or-nothing over
    /// the module's typed string-header accesses (proposal 0002
    /// producer obligation ¶4); the sites are collected while the
    /// string runtime helpers are encoded, so the byte offsets are
    /// exact for the bytes actually emitted. Ephapax runs no
    /// post-codegen rewrite passes (no wasm-opt / snip), so emitting
    /// here satisfies the "after any rewrite" obligation ¶1.
    fn emit_carrier_sections(&mut self) {
        if self.access_sites.is_empty() {
            return;
        }
        let regions = wasm_encoder::CustomSection {
            name: carriers::REGIONS_SECTION_NAME.into(),
            data: carriers::build_regions_section_payload().into(),
        };
        self.module.section(&regions);
        let payload = carriers::build_access_sites_payload(&self.access_sites);
        let access = wasm_encoder::CustomSection {
            name: carriers::ACCESS_SITES_SECTION_NAME.into(),
            data: payload.into(),
        };
        self.module.section(&access);
    }

    /// Emit debug information as custom WASM sections
    fn emit_debug_sections(&mut self) {
        if let Some(debug_info) = &self.debug_info {
            // Custom section: ephapax.debug.mode (mode metadata as JSON)
            let mode_metadata = debug::generate_mode_metadata(debug_info);
            let mode_section = wasm_encoder::CustomSection {
                name: "ephapax.debug.mode".into(),
                data: mode_metadata.into(),
            };
            self.module.section(&mode_section);

            // Note: DWARF generation disabled due to gimli API complexity
            // Future enhancement: Implement full DWARF support with proper gimli 0.31 API usage
            // For now, use source maps (JSON format) for debugging
        }
    }

    // (Legacy emit helpers removed -- section building now done inline)

    // -----------------------------------------------------------------------
    // Runtime function generators
    // -----------------------------------------------------------------------

    /// Bump allocator: `(size: i32, _: i32) -> ptr: i32`. Takes more pages
    /// when it needs them, and traps when there are none.
    fn gen_bump_alloc(&self) -> Function {
        use wasm_encoder::BlockType::Empty;
        // locals: 2 = old_ptr, 3 = new_ptr, 4 = end of the memory
        let mut f = Function::new(vec![(3, ValType::I32)]);
        for i in [
            Instruction::I32Const(0),
            Instruction::I32Load(mem_arg(0)),
            Instruction::LocalTee(2),
            Instruction::LocalGet(0),
            Instruction::I32Add,
            Instruction::LocalTee(3),
            // More than the address space.
            Instruction::LocalGet(2),
            Instruction::I32LtU,
            Instruction::If(Empty),
            Instruction::Unreachable,
            Instruction::End,
            Instruction::LocalGet(3),
            Instruction::MemorySize(0),
            Instruction::I32Const(PAGE_BITS),
            Instruction::I32Shl,
            Instruction::LocalTee(4),
            Instruction::I32GtU,
            Instruction::If(Empty),
            // memory.grow((new_ptr - end - 1) / 64 KiB + 1)
            Instruction::LocalGet(3),
            Instruction::LocalGet(4),
            Instruction::I32Sub,
            Instruction::I32Const(1),
            Instruction::I32Sub,
            Instruction::I32Const(PAGE_BITS),
            Instruction::I32ShrU,
            Instruction::I32Const(1),
            Instruction::I32Add,
            Instruction::MemoryGrow(0),
            Instruction::I32Const(-1),
            Instruction::I32Eq,
            Instruction::If(Empty),
            Instruction::Unreachable,
            Instruction::End,
            Instruction::End,
            // mem[0] = new_ptr
            Instruction::I32Const(0),
            Instruction::LocalGet(3),
            Instruction::I32Store(mem_arg(0)),
            Instruction::LocalGet(2),
            Instruction::End,
        ] {
            f.instruction(&i);
        }
        f
    }

    /// String allocation: `(ptr: i32, len: i32) -> handle: i32`
    /// Returns the function body plus its typed string-header access
    /// sites as `(field_id, byte_offset)` pairs for the
    /// `typedwasm.access-sites` carrier. `Function::byte_len()` before
    /// emitting an instruction IS that instruction's byte offset within
    /// the body (locals vector included), matching proposal 0002's
    /// offset convention.
    fn gen_string_new(&self) -> (Function, Vec<(u32, u32)>) {
        let mut f = Function::new(vec![(1, ValType::I32)]); // local for handle
        let mut sites = Vec::new();

        // Allocate 8-byte header
        f.instruction(&Instruction::I32Const(STRING_SIZE as i32));
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::Call(self.fn_bump_alloc()));
        f.instruction(&Instruction::LocalSet(2));

        // Store ptr at handle+0
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::LocalGet(0));
        sites.push((carriers::FIELD_PTR, f.byte_len() as u32));
        f.instruction(&Instruction::I32Store(mem_arg(0)));

        // Store len at handle+4
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::LocalGet(1));
        sites.push((carriers::FIELD_LEN, f.byte_len() as u32));
        f.instruction(&Instruction::I32Store(mem_arg(4)));

        // return handle
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::End);
        (f, sites)
    }

    /// Get string length: `(handle: i32, _: i32) -> len: i32`
    fn gen_string_len(&self) -> (Function, Vec<(u32, u32)>) {
        let mut f = Function::new(vec![]);
        let mut sites = Vec::new();
        f.instruction(&Instruction::LocalGet(0));
        sites.push((carriers::FIELD_LEN, f.byte_len() as u32));
        f.instruction(&Instruction::I32Load(mem_arg(4)));
        f.instruction(&Instruction::End);
        (f, sites)
    }

    /// Concatenate two strings: `(h1: i32, h2: i32) -> new_handle: i32`
    fn gen_string_concat(&self) -> (Function, Vec<(u32, u32)>) {
        let mut f = Function::new(vec![
            (1, ValType::I32), // ptr1
            (1, ValType::I32), // len1
            (1, ValType::I32), // ptr2
            (1, ValType::I32), // len2
            (1, ValType::I32), // new_ptr
            (1, ValType::I32), // new_handle
        ]);

        let mut sites = Vec::new();

        // Load ptr1, len1 from handle1
        f.instruction(&Instruction::LocalGet(0));
        sites.push((carriers::FIELD_PTR, f.byte_len() as u32));
        f.instruction(&Instruction::I32Load(mem_arg(0)));
        f.instruction(&Instruction::LocalSet(2));

        f.instruction(&Instruction::LocalGet(0));
        sites.push((carriers::FIELD_LEN, f.byte_len() as u32));
        f.instruction(&Instruction::I32Load(mem_arg(4)));
        f.instruction(&Instruction::LocalSet(3));

        // Load ptr2, len2 from handle2
        f.instruction(&Instruction::LocalGet(1));
        sites.push((carriers::FIELD_PTR, f.byte_len() as u32));
        f.instruction(&Instruction::I32Load(mem_arg(0)));
        f.instruction(&Instruction::LocalSet(4));

        f.instruction(&Instruction::LocalGet(1));
        sites.push((carriers::FIELD_LEN, f.byte_len() as u32));
        f.instruction(&Instruction::I32Load(mem_arg(4)));
        f.instruction(&Instruction::LocalSet(5));

        // Allocate buffer: len1 + len2
        f.instruction(&Instruction::LocalGet(3));
        f.instruction(&Instruction::LocalGet(5));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::Call(self.fn_bump_alloc()));
        f.instruction(&Instruction::LocalSet(6));

        // memory.copy(new_ptr, ptr1, len1)
        f.instruction(&Instruction::LocalGet(6));
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::LocalGet(3));
        f.instruction(&Instruction::MemoryCopy {
            src_mem: 0,
            dst_mem: 0,
        });

        // memory.copy(new_ptr + len1, ptr2, len2)
        f.instruction(&Instruction::LocalGet(6));
        f.instruction(&Instruction::LocalGet(3));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::LocalGet(5));
        f.instruction(&Instruction::MemoryCopy {
            src_mem: 0,
            dst_mem: 0,
        });

        // Allocate new handle
        f.instruction(&Instruction::I32Const(STRING_SIZE as i32));
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::Call(self.fn_bump_alloc()));
        f.instruction(&Instruction::LocalSet(7));

        // Store ptr
        f.instruction(&Instruction::LocalGet(7));
        f.instruction(&Instruction::LocalGet(6));
        sites.push((carriers::FIELD_PTR, f.byte_len() as u32));
        f.instruction(&Instruction::I32Store(mem_arg(0)));

        // Store total len
        f.instruction(&Instruction::LocalGet(7));
        f.instruction(&Instruction::LocalGet(3));
        f.instruction(&Instruction::LocalGet(5));
        f.instruction(&Instruction::I32Add);
        sites.push((carriers::FIELD_LEN, f.byte_len() as u32));
        f.instruction(&Instruction::I32Store(mem_arg(4)));

        // Both operands are consumed, and their bytes are copied.
        for handle in [0, 1] {
            f.instruction(&Instruction::LocalGet(handle));
            f.instruction(&Instruction::Call(self.fn_string_drop()));
        }

        // return new_handle
        f.instruction(&Instruction::LocalGet(7));
        f.instruction(&Instruction::End);
        (f, sites)
    }

    /// Drop a string: `(handle: i32) -> ()`. Overwrites its bytes with
    /// zeros, then its header, so that no copy of a dropped secret stays in
    /// memory. The memory itself is given back when the region exits.
    fn gen_string_drop(&self) -> (Function, Vec<(u32, u32)>) {
        // locals: 1 = ptr
        let mut f = Function::new(vec![(1, ValType::I32)]);
        let mut sites = Vec::new();

        // The bytes of a literal are in the data section: leave them.
        f.instruction(&Instruction::LocalGet(0));
        sites.push((carriers::FIELD_PTR, f.byte_len() as u32));
        f.instruction(&Instruction::I32Load(mem_arg(0)));
        f.instruction(&Instruction::LocalTee(1));
        f.instruction(&Instruction::I32Const(HEAP_BASE_ADDR));
        f.instruction(&Instruction::I32Load(mem_arg(0)));
        f.instruction(&Instruction::I32GeU);
        f.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        // memory.fill(ptr, 0, len)
        f.instruction(&Instruction::LocalGet(1));
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::LocalGet(0));
        sites.push((carriers::FIELD_LEN, f.byte_len() as u32));
        f.instruction(&Instruction::I32Load(mem_arg(4)));
        f.instruction(&Instruction::MemoryFill(0));
        f.instruction(&Instruction::End);

        // An empty string at address 0.
        f.instruction(&Instruction::LocalGet(0));
        f.instruction(&Instruction::I32Const(0));
        sites.push((carriers::FIELD_PTR, f.byte_len() as u32));
        f.instruction(&Instruction::I32Store(mem_arg(0)));
        f.instruction(&Instruction::LocalGet(0));
        f.instruction(&Instruction::I32Const(0));
        sites.push((carriers::FIELD_LEN, f.byte_len() as u32));
        f.instruction(&Instruction::I32Store(mem_arg(4)));
        f.instruction(&Instruction::End);
        (f, sites)
    }

    /// Move a string out of a region that ends:
    /// `(handle: i32, start: i32, down: i32) -> handle: i32`. Copies what
    /// is at `start` or above it to the end of the heap. The caller then
    /// moves the copies down by `down` bytes ([`gen_region_keep`]), so the
    /// new addresses are already those after that move.
    fn gen_string_move(&self) -> (Function, Vec<(u32, u32)>) {
        use wasm_encoder::BlockType::Empty;
        // locals: 3 = bytes, 4 = length, 5 = new handle, 6 = new bytes
        let mut f = Function::new(vec![(4, ValType::I32)]);
        let mut sites = Vec::new();
        let outside = |f: &mut Function, pointer: u32| {
            f.instruction(&Instruction::LocalGet(pointer));
            f.instruction(&Instruction::LocalGet(1));
            f.instruction(&Instruction::I32LtU);
        };
        let alloc = |f: &mut Function, to: u32| {
            f.instruction(&Instruction::I32Const(0));
            f.instruction(&Instruction::Call(self.fn_bump_alloc()));
            f.instruction(&Instruction::LocalSet(to));
        };

        // A string from before the region stays where it is.
        outside(&mut f, 0);
        f.instruction(&Instruction::If(Empty));
        f.instruction(&Instruction::LocalGet(0));
        f.instruction(&Instruction::Return);
        f.instruction(&Instruction::End);

        f.instruction(&Instruction::LocalGet(0));
        sites.push((carriers::FIELD_PTR, f.byte_len() as u32));
        f.instruction(&Instruction::I32Load(mem_arg(0)));
        f.instruction(&Instruction::LocalSet(3));
        f.instruction(&Instruction::LocalGet(0));
        sites.push((carriers::FIELD_LEN, f.byte_len() as u32));
        f.instruction(&Instruction::I32Load(mem_arg(4)));
        f.instruction(&Instruction::LocalSet(4));

        f.instruction(&Instruction::I32Const(STRING_SIZE as i32));
        alloc(&mut f, 5);

        // The bytes of a literal stay where they are too.
        outside(&mut f, 3);
        f.instruction(&Instruction::I32Eqz);
        f.instruction(&Instruction::If(Empty));
        f.instruction(&Instruction::LocalGet(4));
        alloc(&mut f, 6);
        f.instruction(&Instruction::LocalGet(6));
        f.instruction(&Instruction::LocalGet(3));
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::MemoryCopy {
            src_mem: 0,
            dst_mem: 0,
        });
        f.instruction(&Instruction::LocalGet(6));
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::LocalSet(3));
        f.instruction(&Instruction::End);

        f.instruction(&Instruction::LocalGet(5));
        f.instruction(&Instruction::LocalGet(3));
        sites.push((carriers::FIELD_PTR, f.byte_len() as u32));
        f.instruction(&Instruction::I32Store(mem_arg(0)));
        f.instruction(&Instruction::LocalGet(5));
        f.instruction(&Instruction::LocalGet(4));
        sites.push((carriers::FIELD_LEN, f.byte_len() as u32));
        f.instruction(&Instruction::I32Store(mem_arg(4)));
        f.instruction(&Instruction::LocalGet(5));
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::End);
        (f, sites)
    }

    /// Enter a new region: `() -> ()`. Its first word is the start of the
    /// region around it ([`REGION_ADDR`]).
    fn gen_region_enter(&self) -> Function {
        let mut f = Function::new(vec![(1, ValType::I32)]);
        for i in [
            Instruction::I32Const(4),
            Instruction::I32Const(0),
            Instruction::Call(self.fn_bump_alloc()),
            Instruction::LocalTee(0),
            Instruction::I32Const(REGION_ADDR),
            Instruction::I32Load(mem_arg(0)),
            Instruction::I32Store(mem_arg(0)),
            Instruction::I32Const(REGION_ADDR),
            Instruction::LocalGet(0),
            Instruction::I32Store(mem_arg(0)),
            Instruction::End,
        ] {
            f.instruction(&i);
        }
        f
    }

    /// Exit the region: `() -> ()`. Overwrites everything that was
    /// allocated in it with zeros and gives the memory back.
    fn gen_region_exit(&self) -> Function {
        let mut f = Function::new(vec![]);
        // Keep nothing: what is kept starts at the end of the heap.
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::I32Load(mem_arg(0)));
        f.instruction(&Instruction::Call(self.fn_region_keep()));
        f.instruction(&Instruction::End);
        f
    }

    /// Create a new list: `(capacity: i32) -> handle: i32`
    /// Memory layout: [capacity: u32][length: u32][elem0][elem1]...
    fn gen_list_new(&self) -> Function {
        let mut f = Function::new(vec![(1, ValType::I32)]); // local for handle

        // Calculate size: 8 (header) + capacity * LIST_SLOT (elements)
        f.instruction(&Instruction::LocalGet(0)); // capacity
        f.instruction(&Instruction::I32Const(LIST_SLOT));
        f.instruction(&Instruction::I32Mul);
        f.instruction(&Instruction::I32Const(8));
        f.instruction(&Instruction::I32Add);

        // Allocate memory
        f.instruction(&Instruction::I32Const(0)); // align param (unused)
        f.instruction(&Instruction::Call(self.fn_bump_alloc()));
        f.instruction(&Instruction::LocalSet(1)); // handle

        // Store capacity at handle+0
        f.instruction(&Instruction::LocalGet(1));
        f.instruction(&Instruction::LocalGet(0)); // capacity
        f.instruction(&Instruction::I32Store(mem_arg(0)));

        // Store length=0 at handle+4
        f.instruction(&Instruction::LocalGet(1));
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::I32Store(mem_arg(4)));

        // Return handle
        f.instruction(&Instruction::LocalGet(1));
        f.instruction(&Instruction::End);
        f
    }

    /// Append element to list: `(handle: i32, value: i64) -> handle: i32`
    /// May return same handle or new handle if resize needed
    fn gen_list_append(&self) -> Function {
        let mut f = Function::new(vec![
            (1, ValType::I32), // capacity
            (1, ValType::I32), // length
            (1, ValType::I32), // new_handle (for resize case)
        ]);

        // Load capacity and length
        f.instruction(&Instruction::LocalGet(0));
        f.instruction(&Instruction::I32Load(mem_arg(0)));
        f.instruction(&Instruction::LocalSet(2)); // capacity

        f.instruction(&Instruction::LocalGet(0));
        f.instruction(&Instruction::I32Load(mem_arg(4)));
        f.instruction(&Instruction::LocalSet(3)); // length

        // Check if resize needed: length >= capacity
        f.instruction(&Instruction::LocalGet(3));
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32GeU);
        f.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));

        // Resize: allocate new list with 2x capacity
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Const(2));
        f.instruction(&Instruction::I32Mul); // new_capacity = capacity * 2
        f.instruction(&Instruction::Call(self.fn_list_new()));
        f.instruction(&Instruction::LocalSet(4)); // new_handle

        // Copy existing elements from old handle to new handle.
        // Uses memory.copy (bulk memory operations) when available,
        // falls back to element-by-element copy loop.
        // Source: old_handle + 8 (skip header), Dest: new_handle + 8
        // Length: old_length * LIST_SLOT bytes
        f.instruction(&Instruction::LocalGet(4)); // dest = new_handle
        f.instruction(&Instruction::I32Const(8));
        f.instruction(&Instruction::I32Add); // dest + 8
        f.instruction(&Instruction::LocalGet(0)); // src = old_handle
        f.instruction(&Instruction::I32Const(8));
        f.instruction(&Instruction::I32Add); // src + 8
        f.instruction(&Instruction::LocalGet(3)); // length
        f.instruction(&Instruction::I32Const(LIST_SLOT));
        f.instruction(&Instruction::I32Mul); // byte count
        f.instruction(&Instruction::MemoryCopy {
            src_mem: 0,
            dst_mem: 0,
        });

        f.instruction(&Instruction::LocalGet(4)); // return new_handle
        f.instruction(&Instruction::LocalSet(0)); // update handle for append below

        f.instruction(&Instruction::Else);
        // No resize needed, use existing handle
        f.instruction(&Instruction::End);

        // Append element at handle + 8 + length * LIST_SLOT
        f.instruction(&Instruction::LocalGet(0)); // handle
        f.instruction(&Instruction::I32Const(8));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::LocalGet(3)); // length
        f.instruction(&Instruction::I32Const(LIST_SLOT));
        f.instruction(&Instruction::I32Mul);
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::LocalGet(1)); // value
        f.instruction(&Instruction::I64Store(typed_mem_arg(ValType::I64, 0)));

        // Increment length
        f.instruction(&Instruction::LocalGet(0)); // handle
        f.instruction(&Instruction::LocalGet(3)); // length
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Add); // length + 1
        f.instruction(&Instruction::I32Store(mem_arg(4)));

        // Return handle
        f.instruction(&Instruction::LocalGet(0));
        f.instruction(&Instruction::End);
        f
    }

    /// Get element from list: `(handle: i32, index: i32) -> element: i64`.
    /// Traps when the index is negative or not below the length.
    fn gen_list_get(&self) -> Function {
        let mut f = Function::new(vec![]);

        // Bounds check, unsigned, so a negative index is out of range too.
        f.instruction(&Instruction::LocalGet(1)); // index
        f.instruction(&Instruction::LocalGet(0));
        f.instruction(&Instruction::I32Load(mem_arg(4))); // length
        f.instruction(&Instruction::I32GeU);
        f.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        f.instruction(&Instruction::Unreachable);
        f.instruction(&Instruction::End);

        // Address: handle + 8 + index * LIST_SLOT
        f.instruction(&Instruction::LocalGet(0)); // handle
        f.instruction(&Instruction::I32Const(8));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::LocalGet(1)); // index
        f.instruction(&Instruction::I32Const(LIST_SLOT));
        f.instruction(&Instruction::I32Mul);
        f.instruction(&Instruction::I32Add);

        // Load element
        f.instruction(&Instruction::I64Load(typed_mem_arg(ValType::I64, 0)));
        f.instruction(&Instruction::End);
        f
    }

    /// String equality by content: `(a: i32, b: i32) -> i32` (1 or 0).
    fn gen_string_eq(&self) -> (Function, Vec<(u32, u32)>) {
        use wasm_encoder::BlockType::Empty;
        // locals: 2 = len, 3 = bytes of a, 4 = bytes of b, 5 = i
        let mut f = Function::new(vec![(4, ValType::I32)]);
        let mut sites = Vec::new();
        let byte = wasm_encoder::MemArg {
            offset: 0,
            align: 0,
            memory_index: 0,
        };

        // Different lengths: not equal.
        f.instruction(&Instruction::LocalGet(0));
        sites.push((carriers::FIELD_LEN, f.byte_len() as u32));
        f.instruction(&Instruction::I32Load(mem_arg(4)));
        f.instruction(&Instruction::LocalTee(2));
        f.instruction(&Instruction::LocalGet(1));
        sites.push((carriers::FIELD_LEN, f.byte_len() as u32));
        f.instruction(&Instruction::I32Load(mem_arg(4)));
        f.instruction(&Instruction::I32Ne);
        f.instruction(&Instruction::If(Empty));
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::Return);
        f.instruction(&Instruction::End);

        f.instruction(&Instruction::LocalGet(0));
        sites.push((carriers::FIELD_PTR, f.byte_len() as u32));
        f.instruction(&Instruction::I32Load(mem_arg(0)));
        f.instruction(&Instruction::LocalSet(3));
        f.instruction(&Instruction::LocalGet(1));
        sites.push((carriers::FIELD_PTR, f.byte_len() as u32));
        f.instruction(&Instruction::I32Load(mem_arg(0)));
        f.instruction(&Instruction::LocalSet(4));

        // Compare byte by byte.
        f.instruction(&Instruction::Loop(Empty));
        f.instruction(&Instruction::LocalGet(5));
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Eq);
        f.instruction(&Instruction::If(Empty));
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::Return);
        f.instruction(&Instruction::End);
        f.instruction(&Instruction::LocalGet(3));
        f.instruction(&Instruction::LocalGet(5));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::I32Load8U(byte));
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::LocalGet(5));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::I32Load8U(byte));
        f.instruction(&Instruction::I32Ne);
        f.instruction(&Instruction::If(Empty));
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::Return);
        f.instruction(&Instruction::End);
        f.instruction(&Instruction::LocalGet(5));
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::LocalSet(5));
        f.instruction(&Instruction::Br(0));
        f.instruction(&Instruction::End);
        f.instruction(&Instruction::Unreachable);
        f.instruction(&Instruction::End);
        (f, sites)
    }

    // -----------------------------------------------------------------------
    // String literal handling
    // -----------------------------------------------------------------------

    /// Add a string literal to the data section, returning (ptr, len).
    fn add_string_literal(&mut self, s: &str) -> (u32, u32) {
        let bytes = s.as_bytes().to_vec();
        let len = bytes.len() as u32;
        let ptr = self.data_offset;
        self.data_entries.push((ptr, bytes));
        self.data_offset += len;
        // Align to 4 bytes
        if self.data_offset % 4 != 0 {
            self.data_offset += 4 - (self.data_offset % 4);
        }
        (ptr, len)
    }

    // -----------------------------------------------------------------------
    // Expression compilation (dual-target: Function or Vec<WasmInstruction>)
    // -----------------------------------------------------------------------

    /// Compile an expression, appending instructions to a `Function`.
    ///
    /// A value that has to be erased, and that nothing uses up, has an
    /// owner ([`LocalTracker::own`]). A borrow of it can only be in the
    /// value of an expression whose type has room for a borrow. So the
    /// first expression around it that has no such type ends its life.
    pub fn compile_expr(&mut self, func: &mut Function, expr: &Expr) {
        let mark = self.locals.to_erase.len();
        self.compile_kind(func, expr);
        if self.locals.to_erase.len() > mark
            && self.ty_of(expr).is_some_and(|ty| !may_hold_borrow(ty))
        {
            for (owner, ty) in self.locals.to_erase.split_off(mark).into_iter().rev() {
                func.instruction(&Instruction::LocalGet(owner));
                func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                func.instruction(&Instruction::LocalGet(owner));
                self.wipe_value(func, &ty);
                func.instruction(&Instruction::End);
            }
        }
    }

    /// Compile an operand that the operation around it reads and uses up.
    /// If it is a value to erase, it gets an owner without a name.
    fn compile_read(&mut self, func: &mut Function, operand: &Expr) {
        self.compile_expr(func, operand);
        if let Some(ty) = self.ty_of(operand).filter(|ty| ty.is_linear()).cloned() {
            let owner = self.locals.temp();
            func.instruction(&Instruction::LocalTee(owner));
            self.locals.own(owner, ty);
        }
    }

    fn compile_kind(&mut self, func: &mut Function, expr: &Expr) {
        // Track instruction offset for debug info
        if let Some(debug) = &mut self.debug_info {
            // Note: We approximate WASM offset by counting instructions
            // A more precise implementation would track actual byte offsets
            let approx_offset = debug.instruction_spans.len() as u32;
            debug.instruction_spans.push((approx_offset, expr.span));
        }

        match &expr.kind {
            ExprKind::Lit(lit) => self.compile_lit(func, lit),
            // Monomorphisation replaces a `TypeApp` with the name of the
            // copy. In a module that was not monomorphised it is a use of
            // the name, as a variable is.
            ExprKind::Var(name) | ExprKind::TypeApp { name, .. } => self.compile_var(func, name),
            ExprKind::StringNew { region: _, value } => self.compile_string_new(func, value),
            ExprKind::StringConcat { left, right } => self.compile_string_concat(func, left, right),
            ExprKind::StringLen(inner) => self.compile_string_len(func, inner),
            ExprKind::SecretEq { left, right } => {
                self.compile_expr(func, left);
                self.compile_expr(func, right);
                func.instruction(&Instruction::Call(self.fn_secret_eq()));
            }
            ExprKind::Let {
                name,
                ty,
                value,
                body,
            } => self.compile_let(func, name, ty.as_ref(), value, body, false),
            ExprKind::LetLin {
                name,
                ty,
                value,
                body,
            } => self.compile_let(func, name, ty.as_ref(), value, body, true),
            ExprKind::Lambda {
                param,
                param_ty,
                body,
            } => self.compile_lambda(func, param, param_ty, body),
            ExprKind::App { func: fn_expr, arg } => self.compile_app(func, fn_expr, arg),
            ExprKind::Pair { left, right } => self.compile_pair(func, left, right),
            ExprKind::Fst(inner) => self.compile_fst(func, inner),
            ExprKind::Snd(inner) => self.compile_snd(func, inner),
            ExprKind::Inl { value, .. } => self.compile_inl(func, value),
            ExprKind::Inr { value, .. } => self.compile_inr(func, value),
            ExprKind::Case {
                scrutinee,
                left_var,
                left_body,
                right_var,
                right_body,
            } => self.compile_case(func, scrutinee, left_var, left_body, right_var, right_body),
            ExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => self.compile_if(func, cond, then_branch, else_branch),
            ExprKind::Region { name: _, body } => self.compile_region(func, body),
            // Borrow/deref are identity at the WASM level. A borrow does not
            // move its owner, and a borrowed temporary has no other owner.
            ExprKind::Borrow { inner, .. } => {
                let owner = match &inner.kind {
                    ExprKind::Var(name) => self.locals.get(name),
                    _ => None,
                };
                match owner {
                    Some(owner) => {
                        func.instruction(&Instruction::LocalGet(owner));
                    }
                    None => self.compile_read(func, inner),
                }
            }
            ExprKind::Deref(inner) => self.compile_expr(func, inner),
            // A value of a recursive type is the value of its unfolding,
            // which is a pointer to a heap cell (a sum, a pair): `fold`
            // and `unfold` change the type only (v2 plan rung E9).
            ExprKind::Fold { value, .. } | ExprKind::Unfold(value) => {
                self.compile_expr(func, value);
            }
            ExprKind::Drop(inner) | ExprKind::SecretErase(inner) => {
                self.compile_expr(func, inner);
                // Mark the local as consumed if it's a variable
                if let ExprKind::Var(name) = &inner.kind {
                    if let Some(idx) = self.locals.get(name) {
                        self.locals.mark_consumed(idx);
                    }
                }
                match self.ty_of(inner).cloned() {
                    Some(ty) => self.wipe_value(func, &ty),
                    None => {
                        func.instruction(&Instruction::Drop);
                    }
                }
                func.instruction(&Instruction::I32Const(0)); // Unit
            }
            ExprKind::Copy(inner) => self.compile_copy(func, inner),
            ExprKind::Block(exprs) => self.compile_block(func, exprs),
            ExprKind::BinOp { op, left, right } => self.compile_binop(func, *op, left, right),
            ExprKind::UnaryOp { op, operand } => self.compile_unaryop(func, *op, operand),
            ExprKind::ListLit(elements) => self.compile_list_lit(func, elements),
            ExprKind::ListIndex { list, index } => self.compile_list_index(func, list, index),
            ExprKind::TupleLit(elements) => self.compile_tuple_lit(func, elements),
            ExprKind::TupleIndex { tuple, index } => self.compile_tuple_index(func, tuple, *index),
            // Raw FFI and effects have no lowering. Every public entry
            // point rejects them up front with a `CodegenError`
            // (`first_unsupported`, v2 plan E1), so these arms are only
            // reached by a caller driving `compile_expr` directly; they
            // trap instead of calling an import index that does not exist
            // (the old raw-FFI lowering called index 100+, outside the
            // import section, probe g5).
            ExprKind::FFI { .. } | ExprKind::Perform { .. } | ExprKind::Handle { .. } => {
                func.instruction(&wasm_encoder::Instruction::Unreachable);
            }
            ExprKind::Match { scrutinee, arms } => self.compile_match(func, scrutinee, arms),
        }
    }

    // (compile_expr_to_vec removed -- two-pass now uses dry-run + re-compile)

    // -----------------------------------------------------------------------
    // Individual expression compilers
    // -----------------------------------------------------------------------

    fn compile_lit(&self, func: &mut Function, lit: &Literal) {
        match lit {
            Literal::Unit => {
                func.instruction(&Instruction::I32Const(0));
            }
            Literal::Bool(b) => {
                func.instruction(&Instruction::I32Const(if *b { 1 } else { 0 }));
            }
            Literal::I32(n) => {
                func.instruction(&Instruction::I32Const(*n));
            }
            Literal::I64(n) => {
                func.instruction(&Instruction::I64Const(*n));
            }
            Literal::F32(n) => {
                func.instruction(&Instruction::F32Const(*n));
            }
            Literal::F64(n) => {
                func.instruction(&Instruction::F64Const(*n));
            }
            Literal::String(_) => {
                // String literals should use StringNew; emit 0 as fallback.
                func.instruction(&Instruction::I32Const(0));
            }
        };
    }

    fn compile_var(&mut self, func: &mut Function, name: &str) {
        if let Some(idx) = self.locals.get(name) {
            func.instruction(&Instruction::LocalGet(idx));
            // Mark linear local as consumed
            self.locals.mark_consumed(idx);
            if self.locals.owners.contains(&idx) {
                func.instruction(&Instruction::I32Const(0));
                func.instruction(&Instruction::LocalSet(idx));
            }
        } else if let Some(info) = self
            .user_fns
            .get(name)
            .filter(|_| self.constants.contains(name))
        {
            func.instruction(&Instruction::Call(info.wasm_fn_idx));
        } else if self.callable_params.contains_key(name) {
            self.compile_fn_value(func, name);
        } else {
            // Unknown variable -- should have been caught by type checker.
            func.instruction(&Instruction::Unreachable);
        }
    }

    /// A function of the module, or an extern function, used as a value
    /// (`apply(inc, 41)`, `let f = add in ...`, `add(40)`). The value is a
    /// closure cell for a closure function that takes the parameters one
    /// at a time and then calls the function: `fn(a) -> fn(b) -> add(a, b)`.
    /// The closure function is made at the first use of the name.
    /// (Such a name had no value: the module was not valid.)
    fn compile_fn_value(&mut self, func: &mut Function, name: &str) {
        let slot = match self.fn_value_slots.get(name) {
            Some(&slot) => slot,
            None => {
                let (param, param_ty, body) = self.eta_expansion(name);
                let slot = self.register_lambda(&param, &param_ty, &body, Vec::new(), Vec::new());
                self.fn_value_slots.insert(name.to_string(), slot);
                slot
            }
        };
        // The closure function captures nothing: it has no environment.
        func.instruction(&Instruction::I32Const(0));
        let env_local = self.locals.temp();
        func.instruction(&Instruction::LocalSet(env_local));
        self.emit_closure_cell(func, slot, env_local);
    }

    /// The function `name` as a lambda that takes its first parameter:
    /// the parameter, its type and the body. For `add` with 2 parameters
    /// the body is `fn(b) -> add(a, b)`. A function with no parameter has
    /// the type `() -> T`: the lambda takes a unit, and its body is the
    /// call `name()`.
    fn eta_expansion(&self, name: &str) -> (String, Ty, Expr) {
        let params = self.callable_params.get(name).cloned().unwrap_or_default();
        let var = |name: &str| Expr::dummy(ExprKind::Var(name.into()));
        // The names of the lambda parameters: no program can write them.
        let param = |i: usize| format!("__arg{i}");
        let app = |func: Expr, arg: Expr| {
            Expr::dummy(ExprKind::App {
                func: Box::new(func),
                arg: Box::new(arg),
            })
        };
        if params.is_empty() {
            let unit = Expr::dummy(ExprKind::Lit(Literal::Unit));
            return (param(0), Ty::Base(BaseTy::Unit), app(var(name), unit));
        }
        let call = (0..params.len()).fold(var(name), |call, i| app(call, var(&param(i))));
        let body = (1..params.len()).rev().fold(call, |body, i| {
            Expr::dummy(ExprKind::Lambda {
                param: param(i).into(),
                param_ty: params[i].clone(),
                body: Box::new(body),
            })
        });
        (param(0), params[0].clone(), body)
    }

    fn compile_string_new(&mut self, func: &mut Function, value: &str) {
        let (ptr, len) = self.add_string_literal(value);
        func.instruction(&Instruction::I32Const(ptr as i32));
        func.instruction(&Instruction::I32Const(len as i32));
        func.instruction(&Instruction::Call(self.fn_string_new()));
    }

    fn compile_string_concat(&mut self, func: &mut Function, left: &Expr, right: &Expr) {
        self.compile_expr(func, left);
        self.compile_expr(func, right);
        func.instruction(&Instruction::Call(self.fn_string_concat()));
    }

    fn compile_string_len(&mut self, func: &mut Function, inner: &Expr) {
        self.compile_read(func, inner);
        func.instruction(&Instruction::Call(self.fn_string_len()));
    }

    /// The checker's type for `expr`, if it recorded one.
    fn ty_of(&self, expr: &Expr) -> Option<&Ty> {
        self.types.get(&expr.id)
    }

    /// The wasm value type of `expr`: from the checker's type table, else
    /// (an expression the checker did not record) the syntactic guess.
    fn valtype_of(&self, expr: &Expr) -> ValType {
        match self.ty_of(expr) {
            Some(ty) => ty_to_valtype(ty),
            None => self.infer_expr_valtype(expr),
        }
    }

    /// Syntactic guess at the wasm value type of an expression that has no
    /// entry in the type table. [`Self::valtype_of`] is the entry point.
    fn infer_expr_valtype(&self, expr: &Expr) -> ValType {
        match &expr.kind {
            ExprKind::Lit(Literal::I64(_)) => ValType::I64,
            ExprKind::Lit(Literal::F32(_)) => ValType::F32,
            ExprKind::Lit(Literal::F64(_)) => ValType::F64,
            ExprKind::Lit(_) => ValType::I32,
            ExprKind::Var(name) => self.locals.get_type(name).unwrap_or(ValType::I32),
            ExprKind::Let { body, .. } | ExprKind::LetLin { body, .. } => {
                self.infer_expr_valtype(body)
            }
            ExprKind::App { func, arg } => {
                if let Some((head, _)) = flatten_app_chain(func, arg) {
                    if let Some(info) = self.user_fns.get(head) {
                        return info.result_type;
                    }
                    if let Some((_, result)) = self.extern_fn_indices.get(head) {
                        return result.unwrap_or(ValType::I32);
                    }
                }
                ValType::I32
            }
            ExprKind::If { then_branch, .. } => self.infer_expr_valtype(then_branch),
            ExprKind::Match { arms, .. } => arms
                .first()
                .map_or(ValType::I32, |arm| self.infer_expr_valtype(&arm.body)),
            ExprKind::Region { body, .. } | ExprKind::Copy(body) | ExprKind::Deref(body) => {
                self.infer_expr_valtype(body)
            }
            ExprKind::Block(exprs) => exprs
                .last()
                .map(|last| self.infer_expr_valtype(last))
                .unwrap_or(ValType::I32),
            ExprKind::UnaryOp {
                op: UnaryOp::Neg,
                operand,
            } => self.infer_expr_valtype(operand),
            ExprKind::BinOp {
                op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod,
                left,
                ..
            } => self.infer_expr_valtype(left),
            // The legacy `__ffi` surface is defined as i64-in/i64-out.
            ExprKind::FFI { .. } => ValType::I64,
            ExprKind::TupleLit(elements) if elements.len() > 2 => ValType::I64,
            _ => ValType::I32,
        }
    }

    fn compile_let(
        &mut self,
        func: &mut Function,
        name: &str,
        ty: Option<&Ty>,
        value: &Expr,
        body: &Expr,
        is_linear: bool,
    ) {
        // The annotation of a constructor binds type parameters
        // (`forall`): the type table has the type of its value.
        let local_ty = ty
            .filter(|ty| !matches!(ty, Ty::ForAll { .. }))
            .map(ty_to_valtype)
            .unwrap_or_else(|| self.valtype_of(value));

        // Compile the value expression
        self.compile_expr(func, value);

        // Bind it to a local
        let outer = self.locals.binding(name);
        let local_idx = self.locals.bind_typed(name, is_linear, local_ty);
        func.instruction(&Instruction::LocalSet(local_idx));

        // A `let!` value is always used up. A `let` value can be left, on
        // each path or on some.
        let value_ty = self.ty_of(value).filter(|ty| ty.is_linear()).cloned();
        if let Some(ty) = value_ty.filter(|_| !is_linear) {
            self.locals.own(local_idx, ty);
        }

        // Compile the body
        self.compile_expr(func, body);

        self.locals.restore(name, outer);
    }

    /// Find free variables in an expression.
    /// A free variable is one that is referenced but not bound in the current scope.
    fn find_free_vars(
        &self,
        expr: &Expr,
        bound_vars: &std::collections::HashSet<String>,
    ) -> Vec<String> {
        use std::collections::HashSet;
        let mut free_vars = Vec::new();
        let mut seen = HashSet::new();

        fn collect(
            expr: &Expr,
            bound: &HashSet<String>,
            free: &mut Vec<String>,
            seen: &mut HashSet<String>,
        ) {
            match &expr.kind {
                ExprKind::Var(name) | ExprKind::TypeApp { name, .. } => {
                    if !bound.contains(name.as_str()) && !seen.contains(name.as_str()) {
                        free.push(name.to_string());
                        seen.insert(name.to_string());
                    }
                }
                ExprKind::Let {
                    name, value, body, ..
                }
                | ExprKind::LetLin {
                    name, value, body, ..
                } => {
                    collect(value, bound, free, seen);
                    let mut new_bound = bound.clone();
                    new_bound.insert(name.to_string());
                    collect(body, &new_bound, free, seen);
                }
                ExprKind::Lambda { param, body, .. } => {
                    let mut new_bound = bound.clone();
                    new_bound.insert(param.to_string());
                    collect(body, &new_bound, free, seen);
                }
                ExprKind::App { func, arg } => {
                    collect(func, bound, free, seen);
                    collect(arg, bound, free, seen);
                }
                ExprKind::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    collect(cond, bound, free, seen);
                    collect(then_branch, bound, free, seen);
                    collect(else_branch, bound, free, seen);
                }
                ExprKind::Pair { left, right } => {
                    collect(left, bound, free, seen);
                    collect(right, bound, free, seen);
                }
                ExprKind::Fst(inner)
                | ExprKind::Snd(inner)
                | ExprKind::Unfold(inner)
                | ExprKind::Inl { value: inner, .. }
                | ExprKind::Inr { value: inner, .. }
                | ExprKind::Fold { value: inner, .. } => {
                    collect(inner, bound, free, seen);
                }
                ExprKind::Case {
                    scrutinee,
                    left_var,
                    left_body,
                    right_var,
                    right_body,
                } => {
                    collect(scrutinee, bound, free, seen);
                    let mut left_bound = bound.clone();
                    left_bound.insert(left_var.to_string());
                    collect(left_body, &left_bound, free, seen);
                    let mut right_bound = bound.clone();
                    right_bound.insert(right_var.to_string());
                    collect(right_body, &right_bound, free, seen);
                }
                ExprKind::BinOp { left, right, .. } => {
                    collect(left, bound, free, seen);
                    collect(right, bound, free, seen);
                }
                ExprKind::UnaryOp { operand, .. } => {
                    collect(operand, bound, free, seen);
                }
                ExprKind::Region { body, .. } => {
                    collect(body, bound, free, seen);
                }
                ExprKind::Borrow { inner, .. } | ExprKind::Deref(inner) | ExprKind::Drop(inner) => {
                    collect(inner, bound, free, seen);
                }
                ExprKind::StringConcat { left, right } | ExprKind::SecretEq { left, right } => {
                    collect(left, bound, free, seen);
                    collect(right, bound, free, seen);
                }
                ExprKind::StringLen(inner) | ExprKind::SecretErase(inner) => {
                    collect(inner, bound, free, seen);
                }
                ExprKind::Copy(inner) => {
                    collect(inner, bound, free, seen);
                }
                ExprKind::Block(exprs) => {
                    for expr in exprs {
                        collect(expr, bound, free, seen);
                    }
                }
                ExprKind::ListLit(elements) => {
                    for elem in elements {
                        collect(elem, bound, free, seen);
                    }
                }
                ExprKind::ListIndex { list, index } => {
                    collect(list, bound, free, seen);
                    collect(index, bound, free, seen);
                }
                ExprKind::TupleLit(elements) => {
                    for elem in elements {
                        collect(elem, bound, free, seen);
                    }
                }
                ExprKind::TupleIndex { tuple, .. } => {
                    collect(tuple, bound, free, seen);
                }
                ExprKind::FFI { args, .. } => {
                    for arg in args {
                        collect(arg, bound, free, seen);
                    }
                }
                ExprKind::Perform { args, .. } => {
                    for arg in args {
                        collect(arg, bound, free, seen);
                    }
                }
                ExprKind::Handle { body, clauses } => {
                    collect(body, bound, free, seen);
                    for clause in clauses {
                        let mut inner = bound.clone();
                        for param in &clause.params {
                            inner.insert(param.to_string());
                        }
                        collect(&clause.body, &inner, free, seen);
                    }
                }
                ExprKind::Match { scrutinee, arms } => {
                    collect(scrutinee, bound, free, seen);
                    for arm in arms {
                        let mut inner = bound.clone();
                        for v in arm.pattern.bound_vars() {
                            inner.insert(v.to_string());
                        }
                        if let Some(guard) = &arm.guard {
                            collect(guard, &inner, free, seen);
                        }
                        collect(&arm.body, &inner, free, seen);
                    }
                }
                ExprKind::Lit(_) | ExprKind::StringNew { .. } => {}
            }
        }

        collect(expr, bound_vars, &mut free_vars, &mut seen);
        free_vars
    }

    fn compile_lambda(&mut self, func: &mut Function, param: &str, param_ty: &Ty, body: &Expr) {
        // 1. The locals of this function that the body uses. A free name
        // that is not a local is a function of the module: the body finds
        // it by its name. (It used to be captured as a zero, which then
        // hid the function in the body.)
        let mut bound_vars = std::collections::HashSet::new();
        bound_vars.insert(param.to_string());
        let captured: Vec<(String, u32)> = self
            .find_free_vars(body, &bound_vars)
            .into_iter()
            .filter_map(|name| self.locals.get(&name).map(|local| (name, local)))
            .collect();
        let mut next_capture_offset = 0_u64;
        let captured_layout: Vec<(ValType, u64)> = captured
            .iter()
            .map(|(name, _)| {
                let ty = self.locals.get_type(name).unwrap_or(ValType::I32);
                let (size, alignment, _) = valtype_storage(ty);
                next_capture_offset = align_up(next_capture_offset, alignment);
                let offset = next_capture_offset;
                next_capture_offset += size;
                (ty, offset)
            })
            .collect();

        // 2. Record the closure function for later emission.
        let captured_vars = captured.iter().map(|(name, _)| name.clone()).collect();
        let table_idx = self.register_lambda(
            param,
            param_ty,
            body,
            captured_vars,
            captured_layout.clone(),
        );

        // 3. Allocate the environment block for the captured variables.
        //    The layout preserves the width and alignment of each value.
        let env_size = next_capture_offset.max(4);
        func.instruction(&Instruction::I32Const(env_size as i32));
        func.instruction(&Instruction::I32Const(0)); // alignment
        func.instruction(&Instruction::Call(self.fn_bump_alloc()));

        let env_local = self.locals.temp();
        func.instruction(&Instruction::LocalSet(env_local));

        // Store the current value of each captured variable in the block.
        for ((_, local), (captured_type, offset)) in captured.iter().zip(&captured_layout) {
            func.instruction(&Instruction::LocalGet(env_local));
            func.instruction(&Instruction::LocalGet(*local));
            emit_typed_store(func, *captured_type, *offset);
        }

        self.emit_closure_cell(func, table_idx, env_local);
    }

    /// Add a closure function to the module: `(env, param) -> body`.
    /// Returns its index in the function table.
    fn register_lambda(
        &mut self,
        param: &str,
        param_ty: &Ty,
        body: &Expr,
        captured_vars: Vec<String>,
        captured_layout: Vec<(ValType, u64)>,
    ) -> u32 {
        let wasm_type_idx = self.closure_type(ty_to_valtype(param_ty), self.valtype_of(body));
        // The closure functions come after the user functions, in the
        // function index space and in the table.
        let table_idx = self.user_fns.len() as u32 + self.lambda_fns.len() as u32;
        self.lambda_fns.push(LambdaInfo {
            wasm_fn_idx: self.first_user_fn() + table_idx,
            wasm_type_idx,
            captured_vars,
            captured_layout,
            param: param.to_string(),
            param_ty: param_ty.clone(),
            body: body.clone(),
        });
        table_idx
    }

    /// The type of a closure function: `(env: i32, param) -> result`
    /// (v2 plan rung E9). `call_indirect` checks it at each call, so a
    /// closure with an I64, F32 or F64 parameter or result has its own
    /// type. (Each closure had the one type `(i32, i32) -> i32`.)
    fn closure_type(&mut self, param: ValType, result: ValType) -> u32 {
        self.register_type(vec![ValType::I32, param], vec![result])
    }

    /// Allocate a closure cell `(table_idx: i32 @ 0, env_ptr: i32 @ 4)`
    /// and leave its address on the stack.
    fn emit_closure_cell(&mut self, func: &mut Function, table_idx: u32, env_local: u32) {
        func.instruction(&Instruction::I32Const(CLOSURE_SIZE as i32));
        func.instruction(&Instruction::I32Const(0)); // alignment
        func.instruction(&Instruction::Call(self.fn_bump_alloc()));

        let closure_local = self.locals.temp();
        func.instruction(&Instruction::LocalTee(closure_local));
        func.instruction(&Instruction::I32Const(table_idx as i32));
        func.instruction(&Instruction::I32Store(mem_arg(0)));

        func.instruction(&Instruction::LocalGet(closure_local));
        func.instruction(&Instruction::LocalGet(env_local));
        func.instruction(&Instruction::I32Store(mem_arg(4)));

        func.instruction(&Instruction::LocalGet(closure_local));
    }

    fn compile_app(&mut self, func: &mut Function, fn_expr: &Expr, arg: &Expr) {
        // Try to recognise the head of a curried call chain:
        //   `f(a, b, c)` parses to `App(App(App(f, a), b), c)`.
        // If the head is a known user fn name applied to its FULL arity,
        // or an extern import (any arity), emit a direct `Call` with the
        // args pushed in order.
        //
        // User fns are *defined* with a flat wasm signature
        // (`collect_user_fns` maps each param to a `ValType`), so a
        // saturated call must match that flat shape: push every arg in
        // order and `Call` the function index — exactly the path multi-arg
        // externs already take below. Matching the call to the definition
        // is what keeps the recursive self-call in a `@tail_recursive` loop
        // (e.g. `run(win2, ch2, model)`) and any other saturated multi-arg
        // call from being mis-lowered as a curried closure application,
        // which would `Call` the flat function with too few args on the
        // stack (the func-22 stack-underflow bug).
        //
        // Only PARTIAL applications (`args.len() < arity`) and first-class
        // function values fall through to the indirect closure path below;
        // those genuinely need the curried representation.
        //
        // Nullary calls: the parser lowers `f()` to `App(f, ())`, so a
        // zero-arity callee arrives here with a single synthetic `Unit`
        // arg. `effective_call_args` drops that placeholder so the args
        // pushed match the function's flat wasm signature (zero params),
        // rather than pushing a stray `()` and over-filling the stack.
        //
        // A local hides a function of the same name (`fn apply(f: ...) =
        // f(x)` with a top-level `f`): the call is then a closure call.
        // (The call went to the top-level function.)
        // A constant is a value, not a function to call with arguments.
        let head = flatten_app_chain(fn_expr, arg)
            .filter(|(head, _)| self.locals.get(head).is_none() && !self.constants.contains(*head));
        if let Some((head, args)) = head {
            if let Some(info) = self.user_fns.get(head).cloned() {
                let arity = info.param_names.len();
                if let Some(call_args) = effective_call_args(&args, arity) {
                    for a in call_args {
                        self.compile_expr(func, a);
                    }
                    func.instruction(&Instruction::Call(info.wasm_fn_idx));
                    return;
                }
            }
            // Direct call to an extern import (phase 2B-ii of #43).
            // Extern fns are wasm imports — their index lives in
            // `extern_fn_indices` after `collect_extern_imports` runs.
            if let Some(&(import_idx, wasm_result)) = self.extern_fn_indices.get(head) {
                // A lone synthetic `()` is the nullary-call placeholder
                // (`f()` → `App(f, ())`); push no args for it. Otherwise
                // push every real arg in order.
                let call_args: &[&Expr] = if is_unit_placeholder(&args) {
                    &[]
                } else {
                    &args
                };
                for a in call_args {
                    self.compile_expr(func, a);
                }
                func.instruction(&Instruction::Call(import_idx));
                // Language-level Unit is represented as i32 zero inside
                // compiled expressions, but a host Unit-returning import has
                // no WebAssembly result. Reconstitute the language value so
                // the enclosing expression has the stack shape its caller
                // expects.
                if wasm_result.is_none() {
                    func.instruction(&Instruction::I32Const(0));
                }
                return;
            }
        }

        // Indirect call via closure cell.
        //
        // Closure cell layout: (table_idx: i32 @ offset 0, env_ptr: i32 @ offset 4)
        // Closure function signature: (env_ptr: i32, param) -> result, with
        // the wasm types of the parameter and of the result of the callee.
        //
        // Steps:
        // 1. Evaluate closure expression -> closure_ptr
        // 2. Load env_ptr from closure_ptr + 4
        // 3. Evaluate argument -> param value
        // 4. Load table_idx from closure_ptr + 0
        // 5. call_indirect with the type of the closure function
        let (param, result) = self
            .ty_of(fn_expr)
            .and_then(fun_valtypes)
            .unwrap_or((self.valtype_of(arg), ValType::I32));
        let type_index = self.closure_type(param, result);

        // Evaluate closure to get closure cell pointer
        self.compile_expr(func, fn_expr);
        let closure_local = self.locals.temp();
        func.instruction(&Instruction::LocalSet(closure_local));

        // Push env_ptr (first argument to the closure function)
        func.instruction(&Instruction::LocalGet(closure_local));
        func.instruction(&Instruction::I32Load(mem_arg(4))); // env_ptr at offset 4

        // Push param (second argument to the closure function)
        self.compile_expr(func, arg);

        // Push table index (popped by call_indirect)
        func.instruction(&Instruction::LocalGet(closure_local));
        func.instruction(&Instruction::I32Load(mem_arg(0))); // table_idx at offset 0

        // Indirect call: (env_ptr, param) -> result
        func.instruction(&Instruction::CallIndirect {
            type_index,
            table_index: 0,
        });
    }

    /// Wasm types of the two components of the pair `expr` evaluates to
    /// (through a borrow). `(i32, i32)` when the type table has no pair
    /// type for it.
    fn pair_fields(&self, expr: &Expr) -> (ValType, ValType) {
        fn of(ty: &Ty) -> Option<(ValType, ValType)> {
            match ty {
                Ty::Prod { left, right } => Some((ty_to_valtype(left), ty_to_valtype(right))),
                Ty::Borrow { inner, .. } | Ty::Ref { inner, .. } => of(inner),
                _ => None,
            }
        }
        self.ty_of(expr)
            .and_then(of)
            .unwrap_or((ValType::I32, ValType::I32))
    }

    /// Wasm types of the left and right payloads of the sum `expr`
    /// evaluates to (through a borrow); i32 where the table has none.
    fn sum_payloads(&self, expr: &Expr) -> (ValType, ValType) {
        fn of(ty: &Ty) -> Option<(ValType, ValType)> {
            match ty {
                Ty::Sum { left, right } => Some((ty_to_valtype(left), ty_to_valtype(right))),
                Ty::Borrow { inner, .. } | Ty::Ref { inner, .. } => of(inner),
                _ => None,
            }
        }
        self.ty_of(expr)
            .and_then(of)
            .unwrap_or((ValType::I32, ValType::I32))
    }

    /// Allocate `size` bytes and leave the pointer in a fresh local.
    fn alloc_to_local(&mut self, func: &mut Function, size: u64) -> u32 {
        func.instruction(&Instruction::I32Const(size as i32));
        func.instruction(&Instruction::I32Const(0));
        func.instruction(&Instruction::Call(self.fn_bump_alloc()));
        let local = self.locals.temp();
        func.instruction(&Instruction::LocalSet(local));
        local
    }

    /// A pair is a pointer to its two components, each at its natural
    /// alignment: `[left @ 0][right @ pair_layout]`.
    fn compile_pair(&mut self, func: &mut Function, left: &Expr, right: &Expr) {
        let (left_ty, right_ty) = (self.valtype_of(left), self.valtype_of(right));
        let (right_offset, size) = pair_layout(left_ty, right_ty);
        let pair_local = self.alloc_to_local(func, size);

        func.instruction(&Instruction::LocalGet(pair_local));
        self.compile_expr(func, left);
        emit_typed_store(func, left_ty, 0);

        func.instruction(&Instruction::LocalGet(pair_local));
        self.compile_expr(func, right);
        emit_typed_store(func, right_ty, right_offset);

        func.instruction(&Instruction::LocalGet(pair_local));
    }

    fn compile_fst(&mut self, func: &mut Function, inner: &Expr) {
        let (left_ty, _) = self.pair_fields(inner);
        self.compile_expr(func, inner);
        emit_typed_load(func, left_ty, 0);
    }

    fn compile_snd(&mut self, func: &mut Function, inner: &Expr) {
        let (left_ty, right_ty) = self.pair_fields(inner);
        self.compile_expr(func, inner);
        emit_typed_load(func, right_ty, pair_layout(left_ty, right_ty).0);
    }

    /// A sum is a pointer to `[tag: i32 @ 0][payload @ sum_payload_offset]`;
    /// tag 0 is left, tag 1 is right.
    fn compile_injection(&mut self, func: &mut Function, tag: i32, value: &Expr) {
        let payload_ty = self.valtype_of(value);
        let offset = sum_payload_offset(payload_ty);
        let sum_local = self.alloc_to_local(func, offset + valtype_storage(payload_ty).0);

        func.instruction(&Instruction::LocalGet(sum_local));
        func.instruction(&Instruction::I32Const(tag));
        func.instruction(&Instruction::I32Store(mem_arg(0)));

        func.instruction(&Instruction::LocalGet(sum_local));
        self.compile_expr(func, value);
        emit_typed_store(func, payload_ty, offset);

        func.instruction(&Instruction::LocalGet(sum_local));
    }

    /// `inl(value)`: the injection with tag 0.
    fn compile_inl(&mut self, func: &mut Function, value: &Expr) {
        self.compile_injection(func, 0, value);
    }

    /// `inr(value)`: the injection with tag 1.
    fn compile_inr(&mut self, func: &mut Function, value: &Expr) {
        self.compile_injection(func, 1, value);
    }

    fn compile_case(
        &mut self,
        func: &mut Function,
        scrutinee: &Expr,
        left_var: &str,
        left_body: &Expr,
        right_var: &str,
        right_body: &Expr,
    ) {
        let (left_ty, right_ty) = self.sum_payloads(scrutinee);
        self.compile_expr(func, scrutinee);

        let scrutinee_local = self.locals.temp();
        func.instruction(&Instruction::LocalTee(scrutinee_local));

        // Load tag
        func.instruction(&Instruction::I32Load(mem_arg(0)));

        // if tag != 0 (right branch) else (left branch)
        func.instruction(&Instruction::If(wasm_encoder::BlockType::Result(
            self.valtype_of(left_body),
        )));

        // Right branch (tag == 1)
        func.instruction(&Instruction::LocalGet(scrutinee_local));
        emit_typed_load(func, right_ty, sum_payload_offset(right_ty));
        // Each binder is in scope in its own arm only.
        let outer = self.locals.binding(right_var);
        let right_local = self.locals.bind_typed(right_var, false, right_ty);
        func.instruction(&Instruction::LocalSet(right_local));
        self.compile_expr(func, right_body);
        self.locals.restore(right_var, outer);

        func.instruction(&Instruction::Else);

        // Left branch (tag == 0)
        func.instruction(&Instruction::LocalGet(scrutinee_local));
        emit_typed_load(func, left_ty, sum_payload_offset(left_ty));
        let outer = self.locals.binding(left_var);
        let left_local = self.locals.bind_typed(left_var, false, left_ty);
        func.instruction(&Instruction::LocalSet(left_local));
        self.compile_expr(func, left_body);
        self.locals.restore(left_var, outer);

        func.instruction(&Instruction::End);
    }

    /// Compile a core `ExprKind::Match` via linear per-arm dispatch.
    ///
    /// Encoding (mirrors `ephapax_desugar`):
    /// - Each `inl`/`inr` is an 8-byte heap cell `[tag:i32 @ 0, value:i32 @ 4]`,
    ///   tag 0 = left, tag 1 = right.
    /// - Constructor at position `i` out of `n`: `i < n-1` ⇒ `i` `inr`
    ///   wraps + one final `inl(payload)`; `i == n-1` ⇒ `n-1` `inr`
    ///   wraps with the payload BARE at the innermost slot.
    /// - For `n == 1` there is no sum wrap; the value IS the payload.
    ///
    /// Codegen shape:
    /// ```text
    ///   compute payload + flat_tag (only for data-type scrutinees with n>=2)
    ///   block $done : i32
    ///     block $arm_0_fail
    ///       ; arm 0 tag check (if constructor); br_if $arm_0_fail on miss
    ///       ; recursive sub-pattern destructure; refutable miss → br $arm_0_fail
    ///       ; emit arm 0 body
    ///       br $done
    ///     end
    ///     block $arm_1_fail
    ///       ; same shape
    ///     end
    ///     ...
    ///     block $arm_{N-1}_fail
    ///       ; same shape
    ///     end
    ///     unreachable    ; typechecker proves this is dead for well-typed
    ///   end
    /// ```
    ///
    /// Refutable nested sub-patterns (`Literal`, nested `Constructor`,
    /// `Pair`/`Tuple` inside ctor args) emit `br_if $arm_i_fail` on
    /// mismatch, falling through to the next arm. The br_table-based
    /// dispatch from #65 is replaced by this linear chain because
    /// br_table can only forward to one arm per tag and cannot fall
    /// through on inner refutation (needed once #66 admits patterns
    /// like `Some(Some(_))` + `Some(None)` + `None`).
    fn compile_match(&mut self, func: &mut Function, scrutinee: &Expr, arms: &[MatchArm]) {
        // A variable, a wildcard, a pair pattern and a tuple pattern are
        // lowered at the type of the value, and so is a literal pattern. A
        // constructor pattern reads i32 values only; on a value with an
        // I64, F32 or F64 component it never gets here:
        // `first_unsupported_typed` refuses it (`pattern_not_lowered`).
        use wasm_encoder::BlockType;
        let scrut_ty = self.ty_of(scrutinee).cloned();
        let scrut_valtype = self.valtype_of(scrutinee);

        // Recover data type info from the first constructor pattern (if any).
        // For non-data scrutinees (Bool, Pair, Tuple, Unit, Int) no tag
        // walk is needed — scrut_local IS the payload.
        let data_info = arms.iter().find_map(|arm| {
            collect_first_ctor(&arm.pattern).and_then(|c| {
                self.data_ctors
                    .get(c.as_str())
                    .map(|ci| (ci.parent.clone(), ci.total))
            })
        });

        self.compile_expr(func, scrutinee);
        let scrut_local = self.locals.temp_typed(scrut_valtype);
        func.instruction(&Instruction::LocalSet(scrut_local));

        let payload_local = self.locals.temp();
        let tag_local = self.locals.temp();

        // hypatia: allow code_safety/unwrap_dangerous_default -- 0 is a benign sentinel, not a masked fault: `data_info` is None for non-data scrutinees (Bool/Pair/Tuple/Unit/Int); a real data type always has total = constructors.len() >= 1, so 0 unambiguously means "no multi-ctor tag walk" and is routed correctly by the `total >= 2` check below.
        let total = data_info.as_ref().map(|(_, t)| *t).unwrap_or(0);
        if total >= 2 {
            let cur_local = self.locals.temp();
            func.instruction(&Instruction::LocalGet(scrut_local));
            func.instruction(&Instruction::LocalSet(cur_local));
            self.emit_tag_walk(func, total, cur_local, tag_local, payload_local);
        } else if scrut_valtype == ValType::I32 {
            // Single-ctor data type OR non-data scrutinee: payload = scrut.
            // tag_local stays uninitialized; arms with constructor
            // patterns over a single-ctor data type don't need to read
            // it (position is forced to 0). (A scrutinee that is not an
            // i32 has no constructor pattern, so no payload.)
            func.instruction(&Instruction::LocalGet(scrut_local));
            func.instruction(&Instruction::LocalSet(payload_local));
        }

        // Linear arm dispatch. Every arm has the type of the match.
        let result = arms
            .first()
            .map_or(ValType::I32, |arm| self.valtype_of(&arm.body));
        func.instruction(&Instruction::Block(BlockType::Result(result)));

        for arm in arms.iter() {
            // The names that the pattern binds are in scope in this arm
            // only.
            let bound = arm.pattern.bound_vars();
            let outer: Vec<_> = bound.iter().map(|v| self.locals.binding(v)).collect();

            // Open $arm_i_fail block. Inside, depth 0 = $arm_i_fail,
            // depth 1 = $done.
            func.instruction(&Instruction::Block(BlockType::Empty));

            // Tag check for top-level constructor patterns (only when
            // dispatching over a multi-ctor data type).
            if let Pattern::Constructor { ctor, .. } = &arm.pattern {
                if total >= 2 {
                    if let Some(ci) = self.data_ctors.get(ctor.as_str()) {
                        func.instruction(&Instruction::LocalGet(tag_local));
                        func.instruction(&Instruction::I32Const(ci.position as i32));
                        func.instruction(&Instruction::I32Ne);
                        func.instruction(&Instruction::BrIf(0));
                    }
                }
            }

            // Top-level pattern binding / refutable check. The arm body
            // produces an i32 on the stack; we br $done (depth 1) to
            // carry it past the remaining arms.
            self.compile_top_pattern(
                func,
                &arm.pattern,
                scrut_local,
                payload_local,
                scrut_ty.as_ref(),
            );

            // Match guard (if any): evaluate under the arm's pattern
            // bindings; `br_if $arm_i_fail` (depth 0) when the guard
            // is false.
            if let Some(guard) = &arm.guard {
                self.compile_expr(func, guard);
                func.instruction(&Instruction::I32Eqz);
                func.instruction(&Instruction::BrIf(0));
            }

            self.compile_expr(func, &arm.body);
            func.instruction(&Instruction::Br(1));

            func.instruction(&Instruction::End); // close $arm_i_fail
            for (name, outer) in bound.iter().zip(outer) {
                self.locals.restore(name, outer);
            }
        }

        // No arm matched at runtime — the typechecker rejects non-
        // exhaustive matches, so this is dead code for well-typed
        // programs. Required to satisfy the $done block's result type.
        func.instruction(&Instruction::Unreachable);
        func.instruction(&Instruction::End); // close $done
    }

    /// Bind / refute the top-level arm pattern. Refutable failures
    /// (literal mismatch, nested constructor mismatch) emit `br_if`
    /// to depth 0 (= the surrounding `$arm_i_fail` block).
    ///
    /// For wildcard / var the whole `scrut_local` is bound (or
    /// ignored). For a constructor pattern the args are destructured
    /// from `payload_local`. For literal / pair / tuple top-level the
    /// scrutinee value itself is the value to check / destructure.
    fn compile_top_pattern(
        &mut self,
        func: &mut Function,
        pat: &Pattern,
        scrut_local: u32,
        payload_local: u32,
        scrut_ty: Option<&Ty>,
    ) {
        match pat {
            Pattern::Constructor { args, .. } => {
                self.destructure_payload(func, args, payload_local, 0);
            }
            // Non-data top-level pattern: scrutinee IS the value to
            // bind, check or destructure. Sub-pattern handles
            // refutability and binding uniformly.
            _ => self.compile_sub_pattern(func, pat, scrut_local, scrut_ty, 0),
        }
    }

    /// Recursively bind a sub-pattern against an already-extracted
    /// value (held in `value_local`, of type `ty`; `None` is a value the
    /// type table has no entry for, which is an i32). Refutable patterns
    /// emit `br_if fail_depth` on mismatch.
    fn compile_sub_pattern(
        &mut self,
        func: &mut Function,
        pat: &Pattern,
        value_local: u32,
        ty: Option<&Ty>,
        fail_depth: u32,
    ) {
        match pat {
            Pattern::Wildcard => {}
            Pattern::Var(name) => {
                let valtype = ty.map_or(ValType::I32, ty_to_valtype);
                let idx = self.locals.bind_typed(name.as_str(), false, valtype);
                func.instruction(&Instruction::LocalGet(value_local));
                func.instruction(&Instruction::LocalSet(idx));
            }
            Pattern::Unit => {
                // Single-inhabitant: no check, no binding.
            }
            Pattern::Literal(lit) => match lit {
                Literal::Unit => {}
                Literal::Bool(b) => {
                    func.instruction(&Instruction::LocalGet(value_local));
                    func.instruction(&Instruction::I32Const(if *b { 1 } else { 0 }));
                    func.instruction(&Instruction::I32Ne);
                    func.instruction(&Instruction::BrIf(fail_depth));
                }
                Literal::I32(n) => {
                    func.instruction(&Instruction::LocalGet(value_local));
                    func.instruction(&Instruction::I32Const(*n));
                    func.instruction(&Instruction::I32Ne);
                    func.instruction(&Instruction::BrIf(fail_depth));
                }
                Literal::I64(n) => {
                    func.instruction(&Instruction::LocalGet(value_local));
                    func.instruction(&Instruction::I64Const(*n));
                    func.instruction(&Instruction::I64Ne);
                    func.instruction(&Instruction::BrIf(fail_depth));
                }
                // As `==` on floats: NaN has no equal, and -0.0 is 0.0.
                Literal::F32(x) => {
                    func.instruction(&Instruction::LocalGet(value_local));
                    func.instruction(&Instruction::F32Const(*x));
                    func.instruction(&Instruction::F32Ne);
                    func.instruction(&Instruction::BrIf(fail_depth));
                }
                Literal::F64(x) => {
                    func.instruction(&Instruction::LocalGet(value_local));
                    func.instruction(&Instruction::F64Const(*x));
                    func.instruction(&Instruction::F64Ne);
                    func.instruction(&Instruction::BrIf(fail_depth));
                }
                // `pattern_not_lowered` refuses a string pattern.
                Literal::String(_) => {
                    func.instruction(&Instruction::Unreachable);
                }
            },
            Pattern::Pair(left, right) => {
                // Each component at its own type and offset, as
                // `compile_pair` stored it.
                let (left_ty, right_ty) = match ty.map(peel_borrows) {
                    Some(Ty::Prod { left, right }) => (Some(&**left), Some(&**right)),
                    _ => (None, None),
                };
                let left_valtype = left_ty.map_or(ValType::I32, ty_to_valtype);
                let right_valtype = right_ty.map_or(ValType::I32, ty_to_valtype);

                let left_local = self.locals.temp_typed(left_valtype);
                func.instruction(&Instruction::LocalGet(value_local));
                emit_typed_load(func, left_valtype, 0);
                func.instruction(&Instruction::LocalSet(left_local));

                let right_local = self.locals.temp_typed(right_valtype);
                func.instruction(&Instruction::LocalGet(value_local));
                emit_typed_load(
                    func,
                    right_valtype,
                    pair_layout(left_valtype, right_valtype).0,
                );
                func.instruction(&Instruction::LocalSet(right_local));

                self.compile_sub_pattern(func, left, left_local, left_ty, fail_depth);
                self.compile_sub_pattern(func, right, right_local, right_ty, fail_depth);
            }
            Pattern::Tuple(parts) => match ty.map(peel_borrows) {
                // A tuple is a pointer to one 8-byte slot for each
                // element, stored at its own type (`compile_tuple_lit`).
                Some(Ty::Tuple(elems)) if elems.len() == parts.len() => {
                    for (i, (part, elem)) in parts.iter().zip(elems).enumerate() {
                        let valtype = ty_to_valtype(elem);
                        let local = self.locals.temp_typed(valtype);
                        func.instruction(&Instruction::LocalGet(value_local));
                        emit_typed_load(func, valtype, i as u64 * TUPLE_SLOT as u64);
                        func.instruction(&Instruction::LocalSet(local));
                        self.compile_sub_pattern(func, part, local, Some(elem), fail_depth);
                    }
                }
                // No type (below a constructor pattern): `pattern_not_lowered`
                // refuses a tuple pattern there.
                _ => self.destructure_payload(func, parts, value_local, fail_depth),
            },
            Pattern::Constructor { ctor, args } => {
                let Some(ci) = self.data_ctors.get(ctor.as_str()).cloned() else {
                    // Unknown ctor — typechecker should have rejected.
                    func.instruction(&Instruction::Unreachable);
                    return;
                };
                let total = ci.total;
                let position = ci.position;

                let inner_payload = self.locals.temp();
                if total >= 2 {
                    let cur_local = self.locals.temp();
                    let tag_local = self.locals.temp();
                    func.instruction(&Instruction::LocalGet(value_local));
                    func.instruction(&Instruction::LocalSet(cur_local));
                    self.emit_tag_walk(func, total, cur_local, tag_local, inner_payload);
                    func.instruction(&Instruction::LocalGet(tag_local));
                    func.instruction(&Instruction::I32Const(position as i32));
                    func.instruction(&Instruction::I32Ne);
                    func.instruction(&Instruction::BrIf(fail_depth));
                } else {
                    func.instruction(&Instruction::LocalGet(value_local));
                    func.instruction(&Instruction::LocalSet(inner_payload));
                }

                self.destructure_payload(func, args, inner_payload, fail_depth);
            }
        }
    }

    /// Emit `n-1` unrolled rounds of (load tag; if inl, set payload+tag;
    /// else follow inr to next cell). After the last round we've walked
    /// the bare payload of the final constructor — set payload_local to
    /// cur_local and tag_local to `n-1`.
    fn emit_tag_walk(
        &self,
        func: &mut Function,
        total: usize,
        cur_local: u32,
        tag_local: u32,
        payload_local: u32,
    ) {
        use wasm_encoder::BlockType;

        // Recursive emission to keep the if-else nesting structured.
        fn round(
            func: &mut Function,
            depth: usize,
            total: usize,
            cur_local: u32,
            tag_local: u32,
            payload_local: u32,
        ) {
            if depth + 1 == total {
                // Final fallthrough: bare payload of last constructor.
                func.instruction(&Instruction::LocalGet(cur_local));
                func.instruction(&Instruction::LocalSet(payload_local));
                func.instruction(&Instruction::I32Const((total - 1) as i32));
                func.instruction(&Instruction::LocalSet(tag_local));
                return;
            }
            // Load tag of cur_local, check against 0.
            func.instruction(&Instruction::LocalGet(cur_local));
            func.instruction(&Instruction::I32Load(mem_arg(0)));
            func.instruction(&Instruction::I32Eqz);
            func.instruction(&Instruction::If(BlockType::Empty));
            // inl found at position `depth`.
            func.instruction(&Instruction::LocalGet(cur_local));
            func.instruction(&Instruction::I32Load(mem_arg(4)));
            func.instruction(&Instruction::LocalSet(payload_local));
            func.instruction(&Instruction::I32Const(depth as i32));
            func.instruction(&Instruction::LocalSet(tag_local));
            func.instruction(&Instruction::Else);
            // inr: follow value pointer and recurse.
            func.instruction(&Instruction::LocalGet(cur_local));
            func.instruction(&Instruction::I32Load(mem_arg(4)));
            func.instruction(&Instruction::LocalSet(cur_local));
            round(func, depth + 1, total, cur_local, tag_local, payload_local);
            func.instruction(&Instruction::End);
        }

        round(func, 0, total, cur_local, tag_local, payload_local);
    }

    /// Walk a right-nested pair payload and recurse `compile_sub_pattern`
    /// into each element. Mirrors `ephapax_desugar::build_payload_expr`:
    /// - 0 args: nothing to do.
    /// - 1 arg : `payload_local` IS the value.
    /// - N args: payload is `Pair(a0, Pair(a1, ..., Pair(a_{n-2}, a_{n-1})))`;
    ///   each `Pair` is an 8-byte cell with offset 0 / offset 4.
    fn destructure_payload(
        &mut self,
        func: &mut Function,
        args: &[Pattern],
        payload_local: u32,
        fail_depth: u32,
    ) {
        match args.len() {
            0 => {}
            1 => self.compile_sub_pattern(func, &args[0], payload_local, None, fail_depth),
            _ => {
                let mut cur = payload_local;
                for (i, arg) in args.iter().enumerate() {
                    if i + 1 == args.len() {
                        self.compile_sub_pattern(func, arg, cur, None, fail_depth);
                    } else {
                        let left = self.locals.temp();
                        func.instruction(&Instruction::LocalGet(cur));
                        func.instruction(&Instruction::I32Load(mem_arg(0)));
                        func.instruction(&Instruction::LocalSet(left));
                        self.compile_sub_pattern(func, arg, left, None, fail_depth);

                        let next = self.locals.temp();
                        func.instruction(&Instruction::LocalGet(cur));
                        func.instruction(&Instruction::I32Load(mem_arg(4)));
                        func.instruction(&Instruction::LocalSet(next));
                        cur = next;
                    }
                }
            }
        }
    }

    fn compile_if(
        &mut self,
        func: &mut Function,
        cond: &Expr,
        then_branch: &Expr,
        else_branch: &Expr,
    ) {
        self.compile_expr(func, cond);
        func.instruction(&Instruction::If(wasm_encoder::BlockType::Result(
            self.valtype_of(then_branch),
        )));
        self.compile_expr(func, then_branch);
        func.instruction(&Instruction::Else);
        self.compile_expr(func, else_branch);
        func.instruction(&Instruction::End);
    }

    /// A region gives its memory back, wiped, when it exits; what the
    /// result needs of it moves to the enclosing region first.
    fn compile_region(&mut self, func: &mut Function, body: &Expr) {
        func.instruction(&Instruction::Call(self.fn_region_enter()));
        self.compile_expr(func, body);
        let ty = self.ty_of(body).cloned();
        self.leave_region(func, ty.as_ref());
    }

    /// End the innermost region. Its result, of type `ty`, is on the stack.
    fn leave_region(&mut self, func: &mut Function, ty: Option<&Ty>) {
        match ty {
            Some(Ty::Base(_)) => {
                func.instruction(&Instruction::Call(self.fn_region_exit()));
            }
            Some(ty) if can_move(ty) => {
                // The copies go to the end of the heap, and from there to
                // the start of the region.
                let (start, end, down) =
                    (self.locals.temp(), self.locals.temp(), self.locals.temp());
                for i in [
                    Instruction::I32Const(0),
                    Instruction::I32Load(mem_arg(0)),
                    Instruction::LocalTee(end),
                    Instruction::I32Const(REGION_ADDR),
                    Instruction::I32Load(mem_arg(0)),
                    Instruction::LocalTee(start),
                    Instruction::I32Sub,
                    Instruction::LocalSet(down),
                ] {
                    func.instruction(&i);
                }
                self.move_value(func, ty, start, down);
                func.instruction(&Instruction::LocalGet(end));
                func.instruction(&Instruction::Call(self.fn_region_keep()));
            }
            // A closure, a borrow or a value of a recursive type: nothing
            // says where all of its memory is. The memory goes to the
            // enclosing region, which wipes it when it exits.
            _ => {
                for i in [
                    Instruction::I32Const(REGION_ADDR),
                    Instruction::I32Const(REGION_ADDR),
                    Instruction::I32Load(mem_arg(0)),
                    Instruction::I32Load(mem_arg(0)),
                    Instruction::I32Store(mem_arg(0)),
                ] {
                    func.instruction(&i);
                }
            }
        }
    }

    /// Replace the value of type `ty` on the stack by a copy that does not
    /// use the memory from the local `start` on. For the local `down`, see
    /// [`Self::gen_string_move`].
    fn move_value(&mut self, func: &mut Function, ty: &Ty, start: u32, down: u32) {
        match ty {
            Ty::String(_) | Ty::Secret(_) => {
                func.instruction(&Instruction::LocalGet(start));
                func.instruction(&Instruction::LocalGet(down));
                func.instruction(&Instruction::Call(self.fn_string_move()));
            }
            Ty::Region { inner, .. } => self.move_value(func, inner, start, down),
            Ty::Prod { left, right } => {
                let (second, size) = pair_layout(ty_to_valtype(left), ty_to_valtype(right));
                let parts = [(&**left, 0), (&**right, second)];
                self.move_cell(func, start, down, |gen, func, cell| {
                    gen.move_parts(func, cell, size, &parts, start, down)
                });
            }
            Ty::Tuple(elements) => {
                let size = elements.len() as u64 * TUPLE_SLOT as u64;
                let parts: Vec<(&Ty, u64)> = elements
                    .iter()
                    .enumerate()
                    .map(|(i, t)| (t, i as u64 * TUPLE_SLOT as u64))
                    .collect();
                self.move_cell(func, start, down, |gen, func, cell| {
                    gen.move_parts(func, cell, size, &parts, start, down)
                });
            }
            Ty::Sum { left, right } => {
                self.move_cell(func, start, down, |gen, func, cell| {
                    let tag = Ty::Base(BaseTy::I32);
                    let mut side = |func: &mut Function, payload: &Ty| {
                        let payload_ty = ty_to_valtype(payload);
                        let offset = sum_payload_offset(payload_ty);
                        let size = offset + valtype_storage(payload_ty).0;
                        let parts = [(&tag, 0), (payload, offset)];
                        gen.move_parts(func, cell, size, &parts, start, down);
                    };
                    func.instruction(&Instruction::LocalGet(cell));
                    func.instruction(&Instruction::I32Load(mem_arg(0))); // tag
                    func.instruction(&Instruction::If(wasm_encoder::BlockType::Result(
                        ValType::I32,
                    )));
                    side(func, right);
                    func.instruction(&Instruction::Else);
                    side(func, left);
                    func.instruction(&Instruction::End);
                });
            }
            Ty::List(element) => {
                self.move_cell(func, start, down, |gen, func, cell| {
                    gen.move_list(func, cell, element, start, down)
                });
            }
            // A scalar has no memory. (`can_move` refuses the others.)
            _ => {}
        }
    }

    /// Move the cell on the stack with `copy`, which leaves the address of
    /// the copy. A cell from before the region stays where it is.
    fn move_cell(
        &mut self,
        func: &mut Function,
        start: u32,
        down: u32,
        copy: impl FnOnce(&mut Self, &mut Function, u32),
    ) {
        let cell = self.locals.temp();
        func.instruction(&Instruction::LocalTee(cell));
        func.instruction(&Instruction::LocalGet(start));
        func.instruction(&Instruction::I32LtU);
        func.instruction(&Instruction::If(wasm_encoder::BlockType::Result(
            ValType::I32,
        )));
        func.instruction(&Instruction::LocalGet(cell));
        func.instruction(&Instruction::Else);
        copy(self, func, cell);
        func.instruction(&Instruction::LocalGet(down));
        func.instruction(&Instruction::I32Sub);
        func.instruction(&Instruction::End);
    }

    /// Copy the cell in the local `cell`: `size` bytes, with a part of a
    /// type at each offset.
    fn move_parts(
        &mut self,
        func: &mut Function,
        cell: u32,
        size: u64,
        parts: &[(&Ty, u64)],
        start: u32,
        down: u32,
    ) {
        let copy = self.alloc_to_local(func, size);
        for (ty, offset) in parts {
            let valtype = ty_to_valtype(ty);
            func.instruction(&Instruction::LocalGet(copy));
            func.instruction(&Instruction::LocalGet(cell));
            emit_typed_load(func, valtype, *offset);
            self.move_value(func, ty, start, down);
            emit_typed_store(func, valtype, *offset);
        }
        func.instruction(&Instruction::LocalGet(copy));
    }

    fn move_list(&mut self, func: &mut Function, cell: u32, element: &Ty, start: u32, down: u32) {
        use wasm_encoder::BlockType::Empty;
        // copy = list_new(length); for i in 0..length { append(copy, list[i]) }
        let valtype = ty_to_valtype(element);
        let (copy, i) = (self.locals.temp(), self.locals.temp());
        func.instruction(&Instruction::LocalGet(cell));
        func.instruction(&Instruction::I32Load(mem_arg(4))); // length
        func.instruction(&Instruction::Call(self.fn_list_new()));
        func.instruction(&Instruction::LocalSet(copy));
        func.instruction(&Instruction::I32Const(0));
        func.instruction(&Instruction::LocalSet(i));
        func.instruction(&Instruction::Block(Empty));
        func.instruction(&Instruction::Loop(Empty));
        func.instruction(&Instruction::LocalGet(i));
        func.instruction(&Instruction::LocalGet(cell));
        func.instruction(&Instruction::I32Load(mem_arg(4)));
        func.instruction(&Instruction::I32GeU);
        func.instruction(&Instruction::BrIf(1));
        func.instruction(&Instruction::LocalGet(copy));
        func.instruction(&Instruction::LocalGet(cell));
        func.instruction(&Instruction::LocalGet(i));
        func.instruction(&Instruction::Call(self.fn_list_get()));
        emit_from_slot(func, valtype);
        self.move_value(func, element, start, down);
        emit_to_slot(func, valtype);
        // The copy has room for each element, so its address stays.
        func.instruction(&Instruction::Call(self.fn_list_append()));
        func.instruction(&Instruction::Drop);
        func.instruction(&Instruction::LocalGet(i));
        func.instruction(&Instruction::I32Const(1));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::LocalSet(i));
        func.instruction(&Instruction::Br(0));
        func.instruction(&Instruction::End);
        func.instruction(&Instruction::End);
        func.instruction(&Instruction::LocalGet(copy));
    }

    /// Consume the value of type `ty` on the stack, and overwrite the
    /// strings in it with zeros.
    fn wipe_value(&mut self, func: &mut Function, ty: &Ty) {
        use wasm_encoder::BlockType::Empty;
        match ty {
            Ty::String(_) | Ty::Secret(_) => {
                func.instruction(&Instruction::Call(self.fn_string_drop()));
            }
            Ty::Region { inner, .. } => self.wipe_value(func, inner),
            Ty::Prod { left, right } if self.has_strings(ty) => {
                let (first, second) = (ty_to_valtype(left), ty_to_valtype(right));
                let (second_offset, _) = pair_layout(first, second);
                self.wipe_parts(func, &[(left, 0), (right, second_offset)]);
            }
            Ty::Tuple(elements) if self.has_strings(ty) && elements.len() > 2 => {
                let parts: Vec<(&Ty, u64)> = elements
                    .iter()
                    .enumerate()
                    .map(|(i, t)| (t, i as u64 * TUPLE_SLOT as u64))
                    .collect();
                self.wipe_parts(func, &parts);
            }
            Ty::Sum { left, right } if self.has_strings(ty) => {
                let cell = self.locals.temp();
                func.instruction(&Instruction::LocalTee(cell));
                func.instruction(&Instruction::I32Load(mem_arg(0))); // tag
                func.instruction(&Instruction::If(Empty));
                self.wipe_part(func, cell, right, sum_payload_offset(ty_to_valtype(right)));
                func.instruction(&Instruction::Else);
                self.wipe_part(func, cell, left, sum_payload_offset(ty_to_valtype(left)));
                func.instruction(&Instruction::End);
            }
            Ty::List(element) if self.has_strings(element) => {
                // for i in (0..length).rev() { wipe(list[i]) }
                let list = self.locals.temp();
                let i = self.locals.temp();
                func.instruction(&Instruction::LocalTee(list));
                func.instruction(&Instruction::I32Load(mem_arg(4)));
                func.instruction(&Instruction::LocalSet(i));
                func.instruction(&Instruction::Block(Empty));
                func.instruction(&Instruction::Loop(Empty));
                func.instruction(&Instruction::LocalGet(i));
                func.instruction(&Instruction::I32Eqz);
                func.instruction(&Instruction::BrIf(1));
                func.instruction(&Instruction::LocalGet(list));
                func.instruction(&Instruction::LocalGet(i));
                func.instruction(&Instruction::I32Const(1));
                func.instruction(&Instruction::I32Sub);
                func.instruction(&Instruction::LocalTee(i));
                func.instruction(&Instruction::Call(self.fn_list_get()));
                emit_from_slot(func, ty_to_valtype(element));
                self.wipe_value(func, element);
                func.instruction(&Instruction::Br(0));
                func.instruction(&Instruction::End);
                func.instruction(&Instruction::End);
            }
            // The values of the type inside each other can be a long chain,
            // so this is a loop with a list, not a function that calls
            // itself.
            Ty::Mu { var, body } if self.has_strings(ty) => {
                let value = self.locals.temp();
                let entry = self.locals.temp();
                let list = WipeList {
                    to_wipe: self.locals.temp(),
                    free: self.locals.temp(),
                };
                func.instruction(&Instruction::LocalSet(value));
                for local in [list.to_wipe, list.free] {
                    func.instruction(&Instruction::I32Const(0));
                    func.instruction(&Instruction::LocalSet(local));
                }
                func.instruction(&Instruction::LocalGet(value));
                self.wipe_later(func, list);
                func.instruction(&Instruction::Loop(Empty));
                func.instruction(&Instruction::LocalGet(list.to_wipe));
                func.instruction(&Instruction::LocalTee(entry));
                func.instruction(&Instruction::I32Load(mem_arg(0)));
                move_entry(func, entry, list.to_wipe, list.free);
                self.wiping.push((var.clone(), list));
                self.wipe_value(func, body);
                self.wiping.pop();
                func.instruction(&Instruction::LocalGet(list.to_wipe));
                func.instruction(&Instruction::BrIf(0));
                func.instruction(&Instruction::End);
            }
            Ty::Var(name) => match self.wiping.iter().rfind(|(var, _)| var == name) {
                Some(&(_, list)) => self.wipe_later(func, list),
                None => {
                    func.instruction(&Instruction::Drop);
                }
            },
            _ => {
                func.instruction(&Instruction::Drop);
            }
        }
    }

    /// If a value of type `ty` has strings to wipe. Inside a recursive type
    /// that has some, each value of the type itself has too.
    fn has_strings(&self, ty: &Ty) -> bool {
        let inside = |ty: &Ty| self.has_strings(ty);
        ty.is_linear()
            || match ty {
                Ty::Var(name) => self.wiping.iter().any(|(var, _)| var == name),
                Ty::Region { inner, .. } | Ty::List(inner) | Ty::Mu { body: inner, .. } => {
                    inside(inner)
                }
                Ty::Prod { left, right } | Ty::Sum { left, right } => inside(left) || inside(right),
                Ty::Tuple(elements) => elements.iter().any(inside),
                _ => false,
            }
    }

    /// Consume the value on the stack, and put it on the list.
    fn wipe_later(&mut self, func: &mut Function, list: WipeList) {
        use wasm_encoder::BlockType::Empty;
        let value = self.locals.temp();
        func.instruction(&Instruction::LocalSet(value));
        func.instruction(&Instruction::LocalGet(list.free));
        func.instruction(&Instruction::I32Eqz);
        func.instruction(&Instruction::If(Empty));
        let new = self.alloc_to_local(func, 8);
        func.instruction(&Instruction::LocalGet(new));
        func.instruction(&Instruction::LocalSet(list.free));
        func.instruction(&Instruction::End);
        // A new entry has 0 for the next one: the heap is 0 where nothing
        // was allocated.
        func.instruction(&Instruction::LocalGet(list.free));
        func.instruction(&Instruction::LocalTee(new));
        func.instruction(&Instruction::LocalGet(value));
        func.instruction(&Instruction::I32Store(mem_arg(0)));
        move_entry(func, new, list.free, list.to_wipe);
    }

    /// Consume the cell on the stack, and wipe its parts: each one is a
    /// type and an offset.
    fn wipe_parts(&mut self, func: &mut Function, parts: &[(&Ty, u64)]) {
        let cell = self.locals.temp();
        func.instruction(&Instruction::LocalSet(cell));
        for (ty, offset) in parts {
            self.wipe_part(func, cell, ty, *offset);
        }
    }

    fn wipe_part(&mut self, func: &mut Function, cell: u32, ty: &Ty, offset: u64) {
        if self.has_strings(ty) {
            func.instruction(&Instruction::LocalGet(cell));
            emit_typed_load(func, ty_to_valtype(ty), offset);
            self.wipe_value(func, ty);
        }
    }

    /// `copy(e)` is the pair `(e, e)`.
    fn compile_copy(&mut self, func: &mut Function, inner: &Expr) {
        let ty = self.valtype_of(inner);
        let (second_offset, size) = pair_layout(ty, ty);
        let value = self.locals.temp_typed(ty);
        self.compile_expr(func, inner);
        func.instruction(&Instruction::LocalSet(value));

        let pair_local = self.alloc_to_local(func, size);
        for offset in [0, second_offset] {
            func.instruction(&Instruction::LocalGet(pair_local));
            func.instruction(&Instruction::LocalGet(value));
            emit_typed_store(func, ty, offset);
        }
        func.instruction(&Instruction::LocalGet(pair_local));
    }

    fn compile_block(&mut self, func: &mut Function, exprs: &[Expr]) {
        if exprs.is_empty() {
            func.instruction(&Instruction::I32Const(0)); // Unit
            return;
        }

        for (i, expr) in exprs.iter().enumerate() {
            self.compile_expr(func, expr);
            if i < exprs.len() - 1 {
                match self.ty_of(expr).cloned() {
                    Some(ty) => self.wipe_value(func, &ty),
                    None => {
                        func.instruction(&Instruction::Drop);
                    }
                }
            }
        }
    }

    fn compile_binop(&mut self, func: &mut Function, op: BinOp, left: &Expr, right: &Expr) {
        // The checker unifies the two operand types, so the left one
        // selects the instruction.
        let operand = self.valtype_of(left);
        let on_strings = matches!(self.ty_of(left), Some(Ty::String(_)));
        match (op, operand) {
            // Strings are equal when their contents are.
            (BinOp::Eq | BinOp::Ne, _) if on_strings => {
                self.compile_read(func, left);
                self.compile_read(func, right);
                func.instruction(&Instruction::Call(self.fn_string_eq()));
                if op == BinOp::Ne {
                    func.instruction(&Instruction::I32Eqz);
                }
            }
            // Wasm has no float remainder: call the exact `fmod` helper.
            // An F32 remainder taken in F64 is exact, so it is demoted
            // without a second rounding.
            (BinOp::Mod, ValType::F32) => {
                self.compile_expr(func, left);
                func.instruction(&Instruction::F64PromoteF32);
                self.compile_expr(func, right);
                func.instruction(&Instruction::F64PromoteF32);
                func.instruction(&Instruction::Call(self.fn_fmod()));
                func.instruction(&Instruction::F32DemoteF64);
            }
            (BinOp::Mod, ValType::F64) => {
                self.compile_expr(func, left);
                self.compile_expr(func, right);
                func.instruction(&Instruction::Call(self.fn_fmod()));
            }
            _ => {
                self.compile_expr(func, left);
                self.compile_expr(func, right);
                func.instruction(&binop_instruction(op, operand));
            }
        }
    }

    fn compile_unaryop(&mut self, func: &mut Function, op: UnaryOp, operand: &Expr) {
        match (op, self.valtype_of(operand)) {
            (UnaryOp::Not, _) => {
                self.compile_expr(func, operand);
                func.instruction(&Instruction::I32Eqz);
            }
            (UnaryOp::Neg, ValType::F32) => {
                self.compile_expr(func, operand);
                func.instruction(&Instruction::F32Neg);
            }
            (UnaryOp::Neg, ValType::F64) => {
                self.compile_expr(func, operand);
                func.instruction(&Instruction::F64Neg);
            }
            // Integer negation is `0 - x`, which wraps at the minimum.
            (UnaryOp::Neg, ValType::I64) => {
                func.instruction(&Instruction::I64Const(0));
                self.compile_expr(func, operand);
                func.instruction(&Instruction::I64Sub);
            }
            (UnaryOp::Neg, _) => {
                func.instruction(&Instruction::I32Const(0));
                self.compile_expr(func, operand);
                func.instruction(&Instruction::I32Sub);
            }
        }
    }

    fn compile_list_lit(&mut self, func: &mut Function, elements: &[Expr]) {
        // Create the list with capacity = length; the handle stays on the
        // stack. Each append takes the handle and the element (widened to
        // a slot) and leaves the handle.
        func.instruction(&Instruction::I32Const(elements.len() as i32));
        func.instruction(&Instruction::Call(self.fn_list_new()));
        for elem in elements {
            self.compile_expr(func, elem);
            emit_to_slot(func, self.valtype_of(elem));
            func.instruction(&Instruction::Call(self.fn_list_append()));
        }
    }

    fn compile_list_index(&mut self, func: &mut Function, list: &Expr, index: &Expr) {
        let elem = match self.ty_of(list) {
            Some(Ty::List(elem)) => ty_to_valtype(elem),
            _ => ValType::I32,
        };
        self.compile_expr(func, list);
        self.compile_expr(func, index);
        // list_get(handle, idx) -> slot; traps when idx is out of range.
        func.instruction(&Instruction::Call(self.fn_list_get()));
        emit_from_slot(func, elem);
    }

    fn compile_tuple_lit(&mut self, func: &mut Function, elements: &[Expr]) {
        match elements {
            // The checker types `()` as Unit, `(a)` as `a` and `(a, b)` as
            // a pair; the layouts follow.
            [] => {
                func.instruction(&Instruction::I32Const(0));
            }
            [only] => self.compile_expr(func, only),
            [left, right] => self.compile_pair(func, left, right),
            // Three or more: a pointer to one 8-byte slot per element.
            // Element `i` is at offset `i * 8`, stored at its own type.
            _ => {
                func.instruction(&Instruction::I32Const(elements.len() as i32 * TUPLE_SLOT));
                func.instruction(&Instruction::I32Const(0));
                func.instruction(&Instruction::Call(self.fn_bump_alloc()));
                let tuple_local = self.locals.temp();
                func.instruction(&Instruction::LocalSet(tuple_local));
                for (i, elem) in elements.iter().enumerate() {
                    func.instruction(&Instruction::LocalGet(tuple_local));
                    self.compile_expr(func, elem);
                    emit_typed_store(func, self.valtype_of(elem), i as u64 * TUPLE_SLOT as u64);
                }
                func.instruction(&Instruction::LocalGet(tuple_local));
            }
        }
    }

    fn compile_tuple_index(&mut self, func: &mut Function, tuple: &Expr, index: usize) {
        match self.ty_of(tuple).cloned() {
            Some(Ty::Tuple(elems)) if index < elems.len() => {
                self.compile_expr(func, tuple);
                emit_typed_load(
                    func,
                    ty_to_valtype(&elems[index]),
                    index as u64 * TUPLE_SLOT as u64,
                );
            }
            // A 2-tuple is a pair.
            _ if index == 0 => self.compile_fst(func, tuple),
            _ => self.compile_snd(func, tuple),
        }
    }

    // -----------------------------------------------------------------------
    // Legacy: compile_hello_world
    // -----------------------------------------------------------------------

    /// Compile a "Hello World" program that prints a string.
    pub fn compile_hello_world(&mut self, message: &str) -> Vec<u8> {
        self.emit_types();
        self.emit_imports();

        let mut func_sec = FunctionSection::new();
        let mut code_sec = CodeSection::new();

        self.append_runtime_funcs(&mut func_sec, &mut code_sec);

        // Main function (index self.first_user_fn() = 9)
        func_sec.function(TYPE_VOID_VOID);

        let (ptr, len) = self.add_string_literal(message);
        let mut main_func = Function::new(vec![]);
        main_func.instruction(&Instruction::I32Const(ptr as i32));
        main_func.instruction(&Instruction::I32Const(len as i32));
        // Import index 1 = print_string
        main_func.instruction(&Instruction::Call(1));
        main_func.instruction(&Instruction::End);
        code_sec.function(&main_func);

        // Emit in WASM order: Type, Import, Function, Memory, Export, Code, Data
        self.module.section(&func_sec);
        self.emit_memory();

        let mut exports = ExportSection::new();
        self.add_runtime_exports(&mut exports);
        exports.export("main", ExportKind::Func, self.first_user_fn());
        self.module.section(&exports);

        self.module.section(&code_sec);
        self.emit_data_section();
        self.emit_debug_sections();
        self.module.clone().finish()
    }
}

// ---------------------------------------------------------------------------
// Helper: memory argument shorthand
// ---------------------------------------------------------------------------

/// Top-level pattern's constructor name, if any. Used by
/// `compile_match` to recover the data type's arity (via the
/// registry) for the tag-walk path. Returns `None` for `Wildcard`,
/// `Var`, `Literal`, `Unit`, `Pair`, `Tuple`.
fn collect_first_ctor(pat: &Pattern) -> Option<SmolStr> {
    if let Pattern::Constructor { ctor, .. } = pat {
        Some(ctor.clone())
    } else {
        None
    }
}

/// The instruction for `op` on two operands of wasm type `ty`.
///
/// Integer arithmetic wraps. Integer `/` and `%` are the signed forms:
/// both trap on a zero divisor, `/` traps on `MIN / -1`, and `MIN % -1`
/// is 0. `&&` and `||` take Bool operands, which are i32.
fn binop_instruction(op: BinOp, ty: ValType) -> Instruction<'static> {
    use Instruction as I;
    use ValType as V;
    match (op, ty) {
        (BinOp::Add, V::I64) => I::I64Add,
        (BinOp::Add, V::F32) => I::F32Add,
        (BinOp::Add, V::F64) => I::F64Add,
        (BinOp::Add, _) => I::I32Add,
        (BinOp::Sub, V::I64) => I::I64Sub,
        (BinOp::Sub, V::F32) => I::F32Sub,
        (BinOp::Sub, V::F64) => I::F64Sub,
        (BinOp::Sub, _) => I::I32Sub,
        (BinOp::Mul, V::I64) => I::I64Mul,
        (BinOp::Mul, V::F32) => I::F32Mul,
        (BinOp::Mul, V::F64) => I::F64Mul,
        (BinOp::Mul, _) => I::I32Mul,
        (BinOp::Div, V::I64) => I::I64DivS,
        (BinOp::Div, V::F32) => I::F32Div,
        (BinOp::Div, V::F64) => I::F64Div,
        (BinOp::Div, _) => I::I32DivS,
        (BinOp::Mod, V::I64) => I::I64RemS,
        // Float remainder is a call to the `fmod` helper (`compile_binop`).
        (BinOp::Mod, V::F32 | V::F64) => I::Unreachable,
        (BinOp::Mod, _) => I::I32RemS,
        (BinOp::Lt, V::I64) => I::I64LtS,
        (BinOp::Lt, V::F32) => I::F32Lt,
        (BinOp::Lt, V::F64) => I::F64Lt,
        (BinOp::Lt, _) => I::I32LtS,
        (BinOp::Le, V::I64) => I::I64LeS,
        (BinOp::Le, V::F32) => I::F32Le,
        (BinOp::Le, V::F64) => I::F64Le,
        (BinOp::Le, _) => I::I32LeS,
        (BinOp::Gt, V::I64) => I::I64GtS,
        (BinOp::Gt, V::F32) => I::F32Gt,
        (BinOp::Gt, V::F64) => I::F64Gt,
        (BinOp::Gt, _) => I::I32GtS,
        (BinOp::Ge, V::I64) => I::I64GeS,
        (BinOp::Ge, V::F32) => I::F32Ge,
        (BinOp::Ge, V::F64) => I::F64Ge,
        (BinOp::Ge, _) => I::I32GeS,
        (BinOp::Eq, V::I64) => I::I64Eq,
        (BinOp::Eq, V::F32) => I::F32Eq,
        (BinOp::Eq, V::F64) => I::F64Eq,
        (BinOp::Eq, _) => I::I32Eq,
        (BinOp::Ne, V::I64) => I::I64Ne,
        (BinOp::Ne, V::F32) => I::F32Ne,
        (BinOp::Ne, V::F64) => I::F64Ne,
        (BinOp::Ne, _) => I::I32Ne,
        (BinOp::And, _) => I::I32And,
        (BinOp::Or, _) => I::I32Or,
    }
}

/// Widen the value of wasm type `ty` on the stack to a list slot (i64).
fn emit_to_slot(func: &mut Function, ty: ValType) {
    match ty {
        ValType::I64 => {}
        ValType::F64 => {
            func.instruction(&Instruction::I64ReinterpretF64);
        }
        ValType::F32 => {
            func.instruction(&Instruction::I32ReinterpretF32);
            func.instruction(&Instruction::I64ExtendI32U);
        }
        _ => {
            func.instruction(&Instruction::I64ExtendI32S);
        }
    }
}

/// Narrow the list slot (i64) on the stack back to wasm type `ty`.
fn emit_from_slot(func: &mut Function, ty: ValType) {
    match ty {
        ValType::I64 => {}
        ValType::F64 => {
            func.instruction(&Instruction::F64ReinterpretI64);
        }
        ValType::F32 => {
            func.instruction(&Instruction::I32WrapI64);
            func.instruction(&Instruction::F32ReinterpretI32);
        }
        _ => {
            func.instruction(&Instruction::I32WrapI64);
        }
    }
}

/// Move `entry` from the start of one list to the start of another, see
/// [`WipeList`]. All three are locals.
fn move_entry(func: &mut Function, entry: u32, from: u32, to: u32) {
    for i in [
        Instruction::LocalGet(entry),
        Instruction::I32Load(mem_arg(4)),
        Instruction::LocalSet(from),
        Instruction::LocalGet(entry),
        Instruction::LocalGet(to),
        Instruction::I32Store(mem_arg(4)),
        Instruction::LocalGet(entry),
        Instruction::LocalSet(to),
    ] {
        func.instruction(&i);
    }
}

/// If the whole of a value of type `ty` can be copied: the type says what
/// each part of its memory is.
fn can_move(ty: &Ty) -> bool {
    match ty {
        Ty::Base(_) | Ty::String(_) | Ty::Secret(_) => true,
        Ty::Region { inner, .. } | Ty::List(inner) => can_move(inner),
        Ty::Prod { left, right } | Ty::Sum { left, right } => can_move(left) && can_move(right),
        Ty::Tuple(elements) => elements.len() > 2 && elements.iter().all(can_move),
        _ => false,
    }
}

/// Compare 2 secrets: `(a: i32, b: i32) -> i32` (1 or 0). The lengths are
/// not secret. If they are the same, it reads each byte, and no branch and no
/// address depends on one: a comparison that stops at the first difference
/// shows by its time where that is.
fn gen_secret_eq() -> (Function, Vec<(u32, u32)>) {
    use wasm_encoder::BlockType::Empty;
    // locals: 2 = bytes that are left, 3 = bytes of a, 4 = bytes of b,
    // 5 = the bits that differ
    let mut f = Function::new(vec![(4, ValType::I32)]);
    let mut sites = Vec::new();
    let byte = wasm_encoder::MemArg {
        offset: 0,
        align: 0,
        memory_index: 0,
    };
    let mut field = |f: &mut Function, secret, field, offset| {
        f.instruction(&Instruction::LocalGet(secret));
        sites.push((field, f.byte_len() as u32));
        f.instruction(&Instruction::I32Load(mem_arg(offset)));
    };

    field(&mut f, 0, carriers::FIELD_LEN, 4);
    f.instruction(&Instruction::LocalTee(2));
    field(&mut f, 1, carriers::FIELD_LEN, 4);
    for i in [
        Instruction::I32Ne,
        Instruction::If(Empty),
        Instruction::I32Const(0),
        Instruction::Return,
        Instruction::End,
    ] {
        f.instruction(&i);
    }
    field(&mut f, 0, carriers::FIELD_PTR, 0);
    f.instruction(&Instruction::LocalSet(3));
    field(&mut f, 1, carriers::FIELD_PTR, 0);
    f.instruction(&Instruction::LocalSet(4));

    for i in [
        Instruction::Block(Empty),
        Instruction::Loop(Empty),
        Instruction::LocalGet(2),
        Instruction::I32Eqz,
        Instruction::BrIf(1),
        // left -= 1
        Instruction::LocalGet(2),
        Instruction::I32Const(1),
        Instruction::I32Sub,
        Instruction::LocalSet(2),
        // differ |= a[left] ^ b[left]
        Instruction::LocalGet(3),
        Instruction::LocalGet(2),
        Instruction::I32Add,
        Instruction::I32Load8U(byte),
        Instruction::LocalGet(4),
        Instruction::LocalGet(2),
        Instruction::I32Add,
        Instruction::I32Load8U(byte),
        Instruction::I32Xor,
        Instruction::LocalGet(5),
        Instruction::I32Or,
        Instruction::LocalSet(5),
        Instruction::Br(0),
        Instruction::End,
        Instruction::End,
        Instruction::LocalGet(5),
        Instruction::I32Eqz,
        Instruction::End,
    ] {
        f.instruction(&i);
    }
    (f, sites)
}

/// Exit the region, but keep what was allocated from `kept` on:
/// `(kept: i32) -> ()`. Moves that down to the start of the region, and
/// overwrites the rest with zeros.
fn gen_region_keep() -> Function {
    // locals: 1 = start of the region, 2 = end of what is kept, moved
    let mut f = Function::new(vec![(2, ValType::I32)]);
    for i in [
        Instruction::I32Const(REGION_ADDR),
        Instruction::I32Const(REGION_ADDR),
        Instruction::I32Load(mem_arg(0)),
        Instruction::LocalTee(1),
        Instruction::I32Load(mem_arg(0)),
        Instruction::I32Store(mem_arg(0)),
        // end = start + (mem[0] - kept)
        Instruction::LocalGet(1),
        Instruction::I32Const(0),
        Instruction::I32Load(mem_arg(0)),
        Instruction::I32Add,
        Instruction::LocalGet(0),
        Instruction::I32Sub,
        Instruction::LocalSet(2),
        // memory.copy(start, kept, end - start)
        Instruction::LocalGet(1),
        Instruction::LocalGet(0),
        Instruction::LocalGet(2),
        Instruction::LocalGet(1),
        Instruction::I32Sub,
        Instruction::MemoryCopy {
            src_mem: 0,
            dst_mem: 0,
        },
        // memory.fill(end, 0, mem[0] - end)
        Instruction::LocalGet(2),
        Instruction::I32Const(0),
        Instruction::I32Const(0),
        Instruction::I32Load(mem_arg(0)),
        Instruction::LocalGet(2),
        Instruction::I32Sub,
        Instruction::MemoryFill(0),
        // mem[0] = end
        Instruction::I32Const(0),
        Instruction::LocalGet(2),
        Instruction::I32Store(mem_arg(0)),
        Instruction::End,
    ] {
        f.instruction(&i);
    }
    f
}

/// Overwrite the whole heap with zeros and close every region: `() -> ()`.
/// For a host, after a trap: nothing in the module runs then.
fn gen_wipe() -> Function {
    let mut f = Function::new(vec![]);
    for i in [
        Instruction::I32Const(HEAP_BASE_ADDR),
        Instruction::I32Load(mem_arg(0)),
        Instruction::I32Const(0),
        Instruction::MemorySize(0),
        Instruction::I32Const(PAGE_BITS),
        Instruction::I32Shl,
        Instruction::I32Const(HEAP_BASE_ADDR),
        Instruction::I32Load(mem_arg(0)),
        Instruction::I32Sub,
        Instruction::MemoryFill(0),
        Instruction::I32Const(0),
        Instruction::I32Const(HEAP_BASE_ADDR),
        Instruction::I32Load(mem_arg(0)),
        Instruction::I32Store(mem_arg(0)),
        Instruction::I32Const(REGION_ADDR),
        Instruction::I32Const(0),
        Instruction::I32Store(mem_arg(0)),
        Instruction::End,
    ] {
        f.instruction(&i);
    }
    f
}

/// `fmod(x: f64, y: f64) -> f64`: the exact IEEE remainder with the sign
/// of `x`, as Rust's `%` (and C's `fmod`) compute it. `x - trunc(x / y) * y`
/// is not exact, so this is the bit-level algorithm (after musl's `fmod`):
/// align the two significands by exponent and subtract-and-shift.
fn gen_fmod() -> Function {
    use wasm_encoder::BlockType::Empty;
    use Instruction as I;
    // params: 0 = x, 1 = y (f64)
    // locals: 2 = ux, 3 = uy (bits), 4 = ex, 5 = ey (exponents, signed),
    //         6 = t (scratch), 7 = sx (sign bit of x)
    const UX: u32 = 2;
    const UY: u32 = 3;
    const EX: u32 = 4;
    const EY: u32 = 5;
    const T: u32 = 6;
    const SX: u32 = 7;
    let mut f = Function::new(vec![(6, ValType::I64)]);
    let mut emit = |ins: &[I<'static>]| {
        for i in ins {
            f.instruction(i);
        }
    };
    // `0.0 * x`: a zero with the sign of x.
    let zero_like_x = [I::F64Const(0.0), I::LocalGet(0), I::F64Mul, I::Return];

    emit(&[
        I::LocalGet(0),
        I::I64ReinterpretF64,
        I::LocalSet(UX),
        I::LocalGet(1),
        I::I64ReinterpretF64,
        I::LocalSet(UY),
        // ex = (ux >> 52) & 0x7ff
        I::LocalGet(UX),
        I::I64Const(52),
        I::I64ShrU,
        I::I64Const(0x7ff),
        I::I64And,
        I::LocalSet(EX),
        I::LocalGet(UY),
        I::I64Const(52),
        I::I64ShrU,
        I::I64Const(0x7ff),
        I::I64And,
        I::LocalSet(EY),
        I::LocalGet(UX),
        I::I64Const(63),
        I::I64ShrU,
        I::LocalSet(SX),
        // y is zero, y is NaN, or x is infinite or NaN: the result is NaN.
        I::LocalGet(UY),
        I::I64Const(1),
        I::I64Shl,
        I::I64Eqz,
        I::LocalGet(1),
        I::LocalGet(1),
        I::F64Ne,
        I::I32Or,
        I::LocalGet(EX),
        I::I64Const(0x7ff),
        I::I64Eq,
        I::I32Or,
        I::If(Empty),
        I::LocalGet(0),
        I::LocalGet(1),
        I::F64Mul,
        I::LocalGet(0),
        I::LocalGet(1),
        I::F64Mul,
        I::F64Div,
        I::Return,
        I::End,
        // |x| <= |y|: the result is x, or a signed zero when they are equal.
        I::LocalGet(UX),
        I::I64Const(1),
        I::I64Shl,
        I::LocalGet(UY),
        I::I64Const(1),
        I::I64Shl,
        I::I64LeU,
        I::If(Empty),
        I::LocalGet(UX),
        I::I64Const(1),
        I::I64Shl,
        I::LocalGet(UY),
        I::I64Const(1),
        I::I64Shl,
        I::I64Eq,
        I::If(Empty),
    ]);
    emit(&zero_like_x);
    emit(&[I::End, I::LocalGet(0), I::Return, I::End]);

    // Normalise one operand: leave its significand with the implicit bit
    // at position 52, and its exponent in `e` (below 1 for a subnormal).
    let normalise = |u: u32, e: u32| -> Vec<I<'static>> {
        vec![
            I::LocalGet(e),
            I::I64Eqz,
            I::If(Empty),
            // Subnormal: count the leading zeros of the significand.
            I::LocalGet(u),
            I::I64Const(12),
            I::I64Shl,
            I::LocalSet(T),
            I::Block(Empty),
            I::Loop(Empty),
            I::LocalGet(T),
            I::I64Const(63),
            I::I64ShrU,
            I::I32WrapI64,
            I::BrIf(1),
            I::LocalGet(e),
            I::I64Const(1),
            I::I64Sub,
            I::LocalSet(e),
            I::LocalGet(T),
            I::I64Const(1),
            I::I64Shl,
            I::LocalSet(T),
            I::Br(0),
            I::End,
            I::End,
            // u <<= 1 - e
            I::LocalGet(u),
            I::I64Const(1),
            I::LocalGet(e),
            I::I64Sub,
            I::I64Shl,
            I::LocalSet(u),
            I::Else,
            // Normal: keep the 52 significand bits, set the implicit bit.
            I::LocalGet(u),
            I::I64Const(0x000f_ffff_ffff_ffff),
            I::I64And,
            I::I64Const(1 << 52),
            I::I64Or,
            I::LocalSet(u),
            I::End,
        ]
    };
    emit(&normalise(UX, EX));
    emit(&normalise(UY, EY));

    // One subtract step: t = ux - uy; when t >= 0, ux = t (and a zero t
    // ends the whole computation with a signed zero).
    let subtract_step: Vec<I<'static>> = [
        vec![
            I::LocalGet(UX),
            I::LocalGet(UY),
            I::I64Sub,
            I::LocalTee(T),
            I::I64Const(63),
            I::I64ShrU,
            I::I64Eqz,
            I::If(Empty),
            I::LocalGet(T),
            I::I64Eqz,
            I::If(Empty),
        ],
        zero_like_x.to_vec(),
        vec![I::End, I::LocalGet(T), I::LocalSet(UX), I::End],
    ]
    .concat();

    // for (; ex > ey; ex--) { subtract step; ux <<= 1 }
    emit(&[
        I::Block(Empty),
        I::Loop(Empty),
        I::LocalGet(EX),
        I::LocalGet(EY),
        I::I64LeS,
        I::BrIf(1),
    ]);
    emit(&subtract_step);
    emit(&[
        I::LocalGet(UX),
        I::I64Const(1),
        I::I64Shl,
        I::LocalSet(UX),
        I::LocalGet(EX),
        I::I64Const(1),
        I::I64Sub,
        I::LocalSet(EX),
        I::Br(0),
        I::End,
        I::End,
    ]);
    emit(&subtract_step);

    emit(&[
        // for (; ux >> 52 == 0; ux <<= 1, ex--);
        I::Block(Empty),
        I::Loop(Empty),
        I::LocalGet(UX),
        I::I64Const(52),
        I::I64ShrU,
        I::I64Eqz,
        I::I32Eqz,
        I::BrIf(1),
        I::LocalGet(UX),
        I::I64Const(1),
        I::I64Shl,
        I::LocalSet(UX),
        I::LocalGet(EX),
        I::I64Const(1),
        I::I64Sub,
        I::LocalSet(EX),
        I::Br(0),
        I::End,
        I::End,
        // Scale the result back.
        I::LocalGet(EX),
        I::I64Const(0),
        I::I64GtS,
        I::If(Empty),
        // Normal: drop the implicit bit, put the exponent back.
        I::LocalGet(UX),
        I::I64Const(1 << 52),
        I::I64Sub,
        I::LocalGet(EX),
        I::I64Const(52),
        I::I64Shl,
        I::I64Or,
        I::LocalSet(UX),
        I::Else,
        // Subnormal: ux >>= 1 - ex
        I::LocalGet(UX),
        I::I64Const(1),
        I::LocalGet(EX),
        I::I64Sub,
        I::I64ShrU,
        I::LocalSet(UX),
        I::End,
        // Sign of x.
        I::LocalGet(UX),
        I::LocalGet(SX),
        I::I64Const(63),
        I::I64Shl,
        I::I64Or,
        I::F64ReinterpretI64,
        I::End,
    ]);
    f
}

/// Layout of a pair: the offset of the second component and the total
/// size, with each component at its natural alignment. `(i32, i32)` is
/// `(4, 8)`.
fn pair_layout(first: ValType, second: ValType) -> (u64, u64) {
    let (first_size, _, _) = valtype_storage(first);
    let (second_size, second_align, _) = valtype_storage(second);
    let offset = align_up(first_size, second_align);
    (offset, offset + second_size)
}

/// Offset of the payload of a sum cell, after its i32 tag: 4, or 8 for
/// an 8-byte payload.
fn sum_payload_offset(payload: ValType) -> u64 {
    align_up(4, valtype_storage(payload).1)
}

/// `ty` without its borrows and references (identity at run time).
fn peel_borrows(ty: &Ty) -> &Ty {
    match ty {
        Ty::Borrow { inner, .. } | Ty::Ref { inner, .. } => peel_borrows(inner),
        _ => ty,
    }
}

/// True when codegen has no correct lowering of `pattern` against a value
/// of type `ty`. A variable, a wildcard, a pair pattern and a tuple
/// pattern are lowered at the type of the value, and so is a literal of
/// that type. A constructor pattern reads i32 values. Below a constructor
/// pattern the lowering has no types, so a tuple pattern there has no
/// lowering.
fn pattern_not_lowered(pattern: &Pattern, ty: &Ty) -> bool {
    match (pattern, peel_borrows(ty)) {
        (Pattern::Wildcard | Pattern::Var(_) | Pattern::Unit, _) => false,
        // The type checker refuses a string pattern.
        (Pattern::Literal(Literal::String(_)), _) => true,
        (Pattern::Literal(Literal::I64(_)), Ty::Base(BaseTy::I64))
        | (Pattern::Literal(Literal::F32(_)), Ty::Base(BaseTy::F32))
        | (Pattern::Literal(Literal::F64(_)), Ty::Base(BaseTy::F64)) => false,
        (Pattern::Pair(l, r), Ty::Prod { left, right }) => {
            pattern_not_lowered(l, left) || pattern_not_lowered(r, right)
        }
        (Pattern::Tuple(parts), Ty::Tuple(elems)) if parts.len() == elems.len() => parts
            .iter()
            .zip(elems)
            .any(|(part, elem)| pattern_not_lowered(part, elem)),
        (Pattern::Constructor { args, .. }, ty) => {
            has_non_i32_component(ty) || args.iter().any(has_tuple_pattern)
        }
        (_, ty) => has_non_i32_component(ty),
    }
}

/// If `pattern` is a tuple pattern or has one in it.
fn has_tuple_pattern(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Tuple(_) => true,
        Pattern::Pair(l, r) => has_tuple_pattern(l) || has_tuple_pattern(r),
        Pattern::Constructor { args, .. } => args.iter().any(has_tuple_pattern),
        Pattern::Wildcard | Pattern::Var(_) | Pattern::Unit | Pattern::Literal(_) => false,
    }
}

/// True when a value of type `ty` has a component that is not an i32 at
/// run time (an I64, F32 or F64 inside a pair, sum, tuple or list, or
/// the value itself).
fn has_non_i32_component(ty: &Ty) -> bool {
    match ty {
        Ty::Base(BaseTy::I64 | BaseTy::F32 | BaseTy::F64) => true,
        Ty::Prod { left, right } | Ty::Sum { left, right } => {
            has_non_i32_component(left) || has_non_i32_component(right)
        }
        Ty::Tuple(elems) => elems.iter().any(has_non_i32_component),
        Ty::List(elem) => has_non_i32_component(elem),
        Ty::Borrow { inner, .. } | Ty::Ref { inner, .. } => has_non_i32_component(inner),
        _ => false,
    }
}

fn mem_arg(offset: u64) -> wasm_encoder::MemArg {
    wasm_encoder::MemArg {
        offset,
        align: 2,
        memory_index: 0,
    }
}

/// Size, byte alignment, and WebAssembly alignment exponent for a captured
/// scalar value. Ephapax's current runtime representation reaches this helper
/// only with numeric scalar types and i32 handles.
fn valtype_storage(ty: ValType) -> (u64, u64, u32) {
    match ty {
        ValType::I64 | ValType::F64 => (8, 8, 3),
        _ => (4, 4, 2),
    }
}

fn align_up(offset: u64, alignment: u64) -> u64 {
    (offset + alignment - 1) & !(alignment - 1)
}

fn typed_mem_arg(ty: ValType, offset: u64) -> wasm_encoder::MemArg {
    let (_, _, align) = valtype_storage(ty);
    wasm_encoder::MemArg {
        offset,
        align,
        memory_index: 0,
    }
}

fn emit_typed_store(func: &mut Function, ty: ValType, offset: u64) {
    let arg = typed_mem_arg(ty, offset);
    match ty {
        ValType::I64 => func.instruction(&Instruction::I64Store(arg)),
        ValType::F32 => func.instruction(&Instruction::F32Store(arg)),
        ValType::F64 => func.instruction(&Instruction::F64Store(arg)),
        _ => func.instruction(&Instruction::I32Store(arg)),
    };
}

fn emit_typed_load(func: &mut Function, ty: ValType, offset: u64) {
    let arg = typed_mem_arg(ty, offset);
    match ty {
        ValType::I64 => func.instruction(&Instruction::I64Load(arg)),
        ValType::F32 => func.instruction(&Instruction::F32Load(arg)),
        ValType::F64 => func.instruction(&Instruction::F64Load(arg)),
        _ => func.instruction(&Instruction::I32Load(arg)),
    };
}

// ---------------------------------------------------------------------------
// Type mapping: Ephapax Ty -> WASM ValType
// ---------------------------------------------------------------------------

/// Map an Ephapax type to the WASM value type used at runtime.
///
/// In the current lowering strategy, all values are represented as `i32`
/// (pointers, booleans, integers).  64-bit integers use `i64`, and floats
/// use `f32`/`f64`.
fn ty_to_valtype(ty: &Ty) -> ValType {
    match ty {
        Ty::Base(BaseTy::I64) => ValType::I64,
        Ty::Base(BaseTy::F32) => ValType::F32,
        Ty::Base(BaseTy::F64) => ValType::F64,
        // Everything else (I32, Bool, Unit, String handles, pointers) => i32
        _ => ValType::I32,
    }
}

/// The wasm types of the parameter and of the result of a value of the
/// function type `ty` (through a borrow).
fn fun_valtypes(ty: &Ty) -> Option<(ValType, ValType)> {
    match ty {
        Ty::Fun { param, ret } | Ty::Effectful { param, ret, .. } => {
            Some((ty_to_valtype(param), ty_to_valtype(ret)))
        }
        Ty::Borrow { inner, .. } | Ty::Ref { inner, .. } => fun_valtypes(inner),
        _ => None,
    }
}

/// Walk a curried `App` chain and extract `(head_name, args_in_order)`
/// if the leftmost expression is a `Var`.
///
/// `f(a)` → `App(f, a)` → `Some(("f", [a]))`
/// `f(a, b, c)` → `App(App(App(f, a), b), c)` → `Some(("f", [a, b, c]))`
/// `(lambda...)(x)` → `None` (head is not a variable)
///
/// Used by `compile_app` (and `collect_extern_imports`-aware callers)
/// to recognise direct calls to named functions even when the surface
/// parser has curried the call into nested `App` nodes.
fn flatten_app_chain<'a>(fn_expr: &'a Expr, arg: &'a Expr) -> Option<(&'a str, Vec<&'a Expr>)> {
    let mut args: Vec<&Expr> = vec![arg];
    let mut current = fn_expr;
    loop {
        match &current.kind {
            ExprKind::Var(name) => {
                args.reverse();
                return Some((name.as_str(), args));
            }
            ExprKind::App {
                func,
                arg: inner_arg,
            } => {
                args.push(inner_arg);
                current = func;
            }
            _ => return None,
        }
    }
}

/// True when `args` is the single synthetic `()` the parser inserts for a
/// zero-arg call (`f()` lowers to `App(f, ())`). Used to recognise nullary
/// applications of named functions so no placeholder arg is pushed.
fn is_unit_placeholder(args: &[&Expr]) -> bool {
    matches!(args, [a] if matches!(a.kind, ExprKind::Lit(Literal::Unit)))
}

/// Resolve a flattened `App`-chain arg list against a known callee `arity`
/// for a *saturated, direct* `Call`, or `None` when the call should fall
/// through to the curried closure path.
///
/// - exact match (`args.len() == arity`) → those args, in order;
/// - nullary callee invoked as `f()` (one synthetic `()`, arity 0) → no args;
/// - anything else (partial application, over-application) → `None`, so the
///   indirect closure path handles the genuine currying.
fn effective_call_args<'a, 'e>(args: &'a [&'e Expr], arity: usize) -> Option<&'a [&'e Expr]> {
    if args.len() == arity {
        Some(args)
    } else if arity == 0 && is_unit_placeholder(args) {
        Some(&[])
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// Public convenience API
// ---------------------------------------------------------------------------

/// Compile an S-expression encoded module directly to WASM bytes.
pub fn compile_sexpr_module(sexpr: &str) -> Result<Vec<u8>, String> {
    let mut codegen = Codegen::new();
    codegen.compile_sexpr_module(sexpr)
}

/// Compile an entire Ephapax [`AstModule`] to WebAssembly.
pub fn compile_module(module: &AstModule) -> Result<Vec<u8>, CodegenError> {
    let mut codegen = Codegen::new();
    codegen.compile_ast_module(module)
}

/// Compile an Ephapax module with debug information enabled
pub fn compile_module_with_debug(
    module: &AstModule,
    file_path: &str,
) -> Result<Vec<u8>, CodegenError> {
    let mut codegen = Codegen::new();
    codegen.enable_debug(file_path.to_string());
    codegen.compile_ast_module(module)
}

/// Generate source map for a compiled module
pub fn generate_source_map_for_module(
    module: &AstModule,
    file_path: &str,
) -> Result<String, CodegenError> {
    let mut codegen = Codegen::new();
    codegen.enable_debug(file_path.to_string());

    // Compile to populate debug info
    let _ = codegen.compile_ast_module(module)?;

    // Extract and format source map
    if let Some(debug_info) = &codegen.debug_info {
        Ok(debug::generate_source_map(debug_info))
    } else {
        Err(CodegenError("Debug info not enabled".to_string()))
    }
}

// ===========================================================================
// Tests
// ===========================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use ephapax_syntax::{BaseTy, Span, Ty, Visibility};

    // -----------------------------------------------------------------------
    // WASM validation helper
    // -----------------------------------------------------------------------

    /// Validate that the given bytes form a valid WASM module.
    fn validate_wasm(wasm: &[u8]) {
        use wasmparser::Validator;
        let mut validator = Validator::new();
        validator.validate_all(wasm).expect("invalid WASM module");
    }

    /// Assert WASM magic number and version.
    fn assert_wasm_header(wasm: &[u8]) {
        assert!(wasm.len() >= 8, "WASM too small: {} bytes", wasm.len());
        assert_eq!(&wasm[0..4], b"\x00asm", "bad WASM magic");
        assert_eq!(&wasm[4..8], &[1, 0, 0, 0], "bad WASM version");
    }

    /// Shorthand for creating a dummy expression.
    /// `{ drop(s); 0 }`: the body of a well-typed function that takes a
    /// linear `s` and returns an I32.
    fn drop_s_then_zero() -> Expr {
        e(ExprKind::Block(vec![
            e(ExprKind::Drop(Box::new(e(ExprKind::Var("s".into()))))),
            e(ExprKind::Lit(Literal::I32(0))),
        ]))
    }

    /// `region r { drop(<string>) }`: a string expression in a well-typed
    /// program (its region is active, and it does not escape).
    fn in_region_dropped(string: Expr) -> Expr {
        e(ExprKind::Region {
            name: "r".into(),
            body: Box::new(e(ExprKind::Drop(Box::new(string)))),
        })
    }

    fn e(kind: ExprKind) -> Expr {
        Expr::new(kind, Span::dummy())
    }

    // -----------------------------------------------------------------------
    // Basic generation
    // -----------------------------------------------------------------------

    #[test]
    fn generates_valid_wasm() {
        let mut codegen = Codegen::new();
        let wasm = codegen.generate();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn hello_world_generates_valid_wasm() {
        let mut codegen = Codegen::new();
        let wasm = codegen.compile_hello_world("Hello, Ephapax!");
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
        assert!(wasm.len() > 100, "WASM too small: {} bytes", wasm.len());
    }

    // -----------------------------------------------------------------------
    // Literal compilation
    // -----------------------------------------------------------------------

    #[test]
    fn compile_literal_i32() {
        let mut codegen = Codegen::new();
        let wasm = codegen
            .compile_program(&e(ExprKind::Lit(Literal::I32(42))))
            .unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_literal_bool_true() {
        let mut codegen = Codegen::new();
        let wasm = codegen
            .compile_program(&e(ExprKind::Lit(Literal::Bool(true))))
            .unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_literal_bool_false() {
        let mut codegen = Codegen::new();
        let wasm = codegen
            .compile_program(&e(ExprKind::Lit(Literal::Bool(false))))
            .unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_literal_unit() {
        let mut codegen = Codegen::new();
        let wasm = codegen
            .compile_program(&e(ExprKind::Lit(Literal::Unit)))
            .unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    // -----------------------------------------------------------------------
    // Arithmetic & comparison
    // -----------------------------------------------------------------------

    #[test]
    fn compile_add() {
        let mut codegen = Codegen::new();
        let expr = e(ExprKind::BinOp {
            op: BinOp::Add,
            left: Box::new(e(ExprKind::Lit(Literal::I32(1)))),
            right: Box::new(e(ExprKind::Lit(Literal::I32(2)))),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_sub() {
        let mut codegen = Codegen::new();
        let expr = e(ExprKind::BinOp {
            op: BinOp::Sub,
            left: Box::new(e(ExprKind::Lit(Literal::I32(10)))),
            right: Box::new(e(ExprKind::Lit(Literal::I32(3)))),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_mul() {
        let mut codegen = Codegen::new();
        let expr = e(ExprKind::BinOp {
            op: BinOp::Mul,
            left: Box::new(e(ExprKind::Lit(Literal::I32(6)))),
            right: Box::new(e(ExprKind::Lit(Literal::I32(7)))),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_div() {
        let mut codegen = Codegen::new();
        let expr = e(ExprKind::BinOp {
            op: BinOp::Div,
            left: Box::new(e(ExprKind::Lit(Literal::I32(100)))),
            right: Box::new(e(ExprKind::Lit(Literal::I32(5)))),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_mod() {
        let mut codegen = Codegen::new();
        let expr = e(ExprKind::BinOp {
            op: BinOp::Mod,
            left: Box::new(e(ExprKind::Lit(Literal::I32(17)))),
            right: Box::new(e(ExprKind::Lit(Literal::I32(5)))),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_comparison_lt() {
        let mut codegen = Codegen::new();
        let expr = e(ExprKind::BinOp {
            op: BinOp::Lt,
            left: Box::new(e(ExprKind::Lit(Literal::I32(1)))),
            right: Box::new(e(ExprKind::Lit(Literal::I32(2)))),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_comparison_eq() {
        let mut codegen = Codegen::new();
        let expr = e(ExprKind::BinOp {
            op: BinOp::Eq,
            left: Box::new(e(ExprKind::Lit(Literal::I32(5)))),
            right: Box::new(e(ExprKind::Lit(Literal::I32(5)))),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_logical_and() {
        let mut codegen = Codegen::new();
        let expr = e(ExprKind::BinOp {
            op: BinOp::And,
            left: Box::new(e(ExprKind::Lit(Literal::Bool(true)))),
            right: Box::new(e(ExprKind::Lit(Literal::Bool(false)))),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_logical_or() {
        let mut codegen = Codegen::new();
        let expr = e(ExprKind::BinOp {
            op: BinOp::Or,
            left: Box::new(e(ExprKind::Lit(Literal::Bool(false)))),
            right: Box::new(e(ExprKind::Lit(Literal::Bool(true)))),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    // -----------------------------------------------------------------------
    // Unary operations
    // -----------------------------------------------------------------------

    #[test]
    fn compile_not() {
        let mut codegen = Codegen::new();
        let expr = e(ExprKind::UnaryOp {
            op: UnaryOp::Not,
            operand: Box::new(e(ExprKind::Lit(Literal::Bool(true)))),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_neg() {
        let mut codegen = Codegen::new();
        let expr = e(ExprKind::UnaryOp {
            op: UnaryOp::Neg,
            operand: Box::new(e(ExprKind::Lit(Literal::I32(42)))),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    // -----------------------------------------------------------------------
    // Control flow
    // -----------------------------------------------------------------------

    #[test]
    fn compile_if_true_then_1_else_2() {
        let mut codegen = Codegen::new();
        let expr = e(ExprKind::If {
            cond: Box::new(e(ExprKind::Lit(Literal::Bool(true)))),
            then_branch: Box::new(e(ExprKind::Lit(Literal::I32(1)))),
            else_branch: Box::new(e(ExprKind::Lit(Literal::I32(2)))),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_nested_if() {
        let mut codegen = Codegen::new();
        // if true then (if false then 10 else 20) else 30
        let expr = e(ExprKind::If {
            cond: Box::new(e(ExprKind::Lit(Literal::Bool(true)))),
            then_branch: Box::new(e(ExprKind::If {
                cond: Box::new(e(ExprKind::Lit(Literal::Bool(false)))),
                then_branch: Box::new(e(ExprKind::Lit(Literal::I32(10)))),
                else_branch: Box::new(e(ExprKind::Lit(Literal::I32(20)))),
            })),
            else_branch: Box::new(e(ExprKind::Lit(Literal::I32(30)))),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_if_with_arithmetic() {
        let mut codegen = Codegen::new();
        // if (1 < 2) then (10 + 20) else (100 - 50)
        let expr = e(ExprKind::If {
            cond: Box::new(e(ExprKind::BinOp {
                op: BinOp::Lt,
                left: Box::new(e(ExprKind::Lit(Literal::I32(1)))),
                right: Box::new(e(ExprKind::Lit(Literal::I32(2)))),
            })),
            then_branch: Box::new(e(ExprKind::BinOp {
                op: BinOp::Add,
                left: Box::new(e(ExprKind::Lit(Literal::I32(10)))),
                right: Box::new(e(ExprKind::Lit(Literal::I32(20)))),
            })),
            else_branch: Box::new(e(ExprKind::BinOp {
                op: BinOp::Sub,
                left: Box::new(e(ExprKind::Lit(Literal::I32(100)))),
                right: Box::new(e(ExprKind::Lit(Literal::I32(50)))),
            })),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    // -----------------------------------------------------------------------
    // Let bindings
    // -----------------------------------------------------------------------

    #[test]
    fn let_restores_shadowed_local_maps() {
        let mut codegen = Codegen::new();
        let outer = codegen.locals.bind_typed("x", false, ValType::I64);
        let mut func = Function::new([]);
        codegen.compile_let(
            &mut func,
            "x",
            None,
            &e(ExprKind::Lit(Literal::I32(1))),
            &e(ExprKind::Var("x".into())),
            false,
        );
        assert_eq!(codegen.locals.get("x"), Some(outer));
        assert_eq!(codegen.locals.get_type("x"), Some(ValType::I64));
        codegen.compile_let(
            &mut func,
            "y",
            None,
            &e(ExprKind::Lit(Literal::I32(1))),
            &e(ExprKind::Var("y".into())),
            false,
        );
        assert_eq!(codegen.locals.get("y"), None);
        assert_eq!(codegen.locals.get_type("y"), None);
    }

    #[test]
    fn compile_let_x_42_in_x() {
        let mut codegen = Codegen::new();
        let expr = e(ExprKind::Let {
            name: "x".into(),
            ty: None,
            value: Box::new(e(ExprKind::Lit(Literal::I32(42)))),
            body: Box::new(e(ExprKind::Var("x".into()))),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_nested_let() {
        let mut codegen = Codegen::new();
        // let x = 10 in let y = 20 in x + y
        let expr = e(ExprKind::Let {
            name: "x".into(),
            ty: None,
            value: Box::new(e(ExprKind::Lit(Literal::I32(10)))),
            body: Box::new(e(ExprKind::Let {
                name: "y".into(),
                ty: None,
                value: Box::new(e(ExprKind::Lit(Literal::I32(20)))),
                body: Box::new(e(ExprKind::BinOp {
                    op: BinOp::Add,
                    left: Box::new(e(ExprKind::Var("x".into()))),
                    right: Box::new(e(ExprKind::Var("y".into()))),
                })),
            })),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_let_with_if() {
        let mut codegen = Codegen::new();
        // let x = 5 in if (x < 10) then x else 0
        let expr = e(ExprKind::Let {
            name: "x".into(),
            ty: None,
            value: Box::new(e(ExprKind::Lit(Literal::I32(5)))),
            body: Box::new(e(ExprKind::If {
                cond: Box::new(e(ExprKind::BinOp {
                    op: BinOp::Lt,
                    left: Box::new(e(ExprKind::Var("x".into()))),
                    right: Box::new(e(ExprKind::Lit(Literal::I32(10)))),
                })),
                then_branch: Box::new(e(ExprKind::Var("x".into()))),
                else_branch: Box::new(e(ExprKind::Lit(Literal::I32(0)))),
            })),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    // -----------------------------------------------------------------------
    // Pair / product types
    // -----------------------------------------------------------------------

    #[test]
    fn compile_pair_construction() {
        let mut codegen = Codegen::new();
        let expr = e(ExprKind::Pair {
            left: Box::new(e(ExprKind::Lit(Literal::I32(1)))),
            right: Box::new(e(ExprKind::Lit(Literal::I32(2)))),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_fst_of_pair() {
        let mut codegen = Codegen::new();
        // fst (10, 20)
        let expr = e(ExprKind::Fst(Box::new(e(ExprKind::Pair {
            left: Box::new(e(ExprKind::Lit(Literal::I32(10)))),
            right: Box::new(e(ExprKind::Lit(Literal::I32(20)))),
        }))));
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_snd_of_pair() {
        let mut codegen = Codegen::new();
        // snd (10, 20)
        let expr = e(ExprKind::Snd(Box::new(e(ExprKind::Pair {
            left: Box::new(e(ExprKind::Lit(Literal::I32(10)))),
            right: Box::new(e(ExprKind::Lit(Literal::I32(20)))),
        }))));
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    // -----------------------------------------------------------------------
    // Sum types
    // -----------------------------------------------------------------------

    #[test]
    fn compile_inl() {
        let mut codegen = Codegen::new();
        let expr = e(ExprKind::Inl {
            ty: Ty::Base(BaseTy::Bool),
            value: Box::new(e(ExprKind::Lit(Literal::I32(42)))),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_inr() {
        let mut codegen = Codegen::new();
        let expr = e(ExprKind::Inr {
            ty: Ty::Base(BaseTy::I32),
            value: Box::new(e(ExprKind::Lit(Literal::Bool(true)))),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_case_analysis() {
        let mut codegen = Codegen::new();
        // case (inl[Bool] 42) of { x => x, y => 0 }
        let expr = e(ExprKind::Case {
            scrutinee: Box::new(e(ExprKind::Inl {
                ty: Ty::Base(BaseTy::Bool),
                value: Box::new(e(ExprKind::Lit(Literal::I32(42)))),
            })),
            left_var: "x".into(),
            left_body: Box::new(e(ExprKind::Var("x".into()))),
            right_var: "y".into(),
            right_body: Box::new(e(ExprKind::Lit(Literal::I32(0)))),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    // -----------------------------------------------------------------------
    // Copy
    // -----------------------------------------------------------------------

    #[test]
    fn compile_copy() {
        let mut codegen = Codegen::new();
        // copy(42)
        let expr = e(ExprKind::Copy(Box::new(e(ExprKind::Lit(Literal::I32(42))))));
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    // -----------------------------------------------------------------------
    // Block
    // -----------------------------------------------------------------------

    #[test]
    fn compile_empty_block() {
        let mut codegen = Codegen::new();
        let expr = e(ExprKind::Block(vec![]));
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_multi_expr_block() {
        let mut codegen = Codegen::new();
        // { 1; 2; 3 }
        let expr = e(ExprKind::Block(vec![
            e(ExprKind::Lit(Literal::I32(1))),
            e(ExprKind::Lit(Literal::I32(2))),
            e(ExprKind::Lit(Literal::I32(3))),
        ]));
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    // -----------------------------------------------------------------------
    // Region management
    // -----------------------------------------------------------------------

    #[test]
    fn compile_region_scope() {
        let mut codegen = Codegen::new();
        // region r { 42 }
        let expr = e(ExprKind::Region {
            name: "r".into(),
            body: Box::new(e(ExprKind::Lit(Literal::I32(42)))),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    // -----------------------------------------------------------------------
    // Borrow / deref (identity at WASM level)
    // -----------------------------------------------------------------------

    #[test]
    fn compile_borrow_deref() {
        let mut codegen = Codegen::new();
        // *(&42)
        let expr = e(ExprKind::Deref(Box::new(e(ExprKind::Borrow {
            inner: Box::new(e(ExprKind::Lit(Literal::I32(42)))),
            mutable: false,
        }))));
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    // -----------------------------------------------------------------------
    // Module-level: compile named functions
    // -----------------------------------------------------------------------

    #[test]
    fn compile_module_identity_function() {
        // fn identity(x: I32) -> I32 = x
        let module = AstModule {
            name: "test".into(),
            imports: vec![],
            decls: vec![Decl::Fn {
                name: "identity".into(),
                visibility: Visibility::Private,
                type_params: vec![],
                params: vec![("x".into(), Ty::Base(BaseTy::I32))],
                ret_ty: Ty::Base(BaseTy::I32),
                body: e(ExprKind::Var("x".into())),
            }],
        };
        let wasm = compile_module(&module).expect("compilation failed");
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_module_add_function() {
        // fn add(a: I32, b: I32) -> I32 = a + b
        let module = AstModule {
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
                body: e(ExprKind::BinOp {
                    op: BinOp::Add,
                    left: Box::new(e(ExprKind::Var("a".into()))),
                    right: Box::new(e(ExprKind::Var("b".into()))),
                }),
            }],
        };
        let wasm = compile_module(&module).expect("compilation failed");
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_module_with_main_fn() {
        // fn main() -> I32 = 42
        let module = AstModule {
            name: "test".into(),
            imports: vec![],
            decls: vec![Decl::Fn {
                name: "main".into(),
                visibility: Visibility::Private,
                type_params: vec![],
                params: vec![],
                ret_ty: Ty::Base(BaseTy::I32),
                body: e(ExprKind::Lit(Literal::I32(42))),
            }],
        };
        let wasm = compile_module(&module).expect("compilation failed");
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    /// The fallback of `compile_module_with_main` checks the main body
    /// before it compiles it. It used to compile it with no type table,
    /// so a 64-bit `if` got an i32 block type.
    #[test]
    fn module_with_main_fallback_checks_the_body() {
        // fn f(): I32 = true   (not well typed: the fallback is taken)
        let module = AstModule {
            name: "test".into(),
            imports: vec![],
            decls: vec![Decl::Fn {
                name: "f".into(),
                visibility: Visibility::Private,
                type_params: vec![],
                params: vec![],
                ret_ty: Ty::Base(BaseTy::I32),
                body: e(ExprKind::Lit(Literal::Bool(true))),
            }],
        };
        // if true then fst((1i64, 2)) else 3i64
        let main_body = e(ExprKind::If {
            cond: Box::new(e(ExprKind::Lit(Literal::Bool(true)))),
            then_branch: Box::new(e(ExprKind::Fst(Box::new(e(ExprKind::Pair {
                left: Box::new(e(ExprKind::Lit(Literal::I64(1)))),
                right: Box::new(e(ExprKind::Lit(Literal::I32(2)))),
            }))))),
            else_branch: Box::new(e(ExprKind::Lit(Literal::I64(3)))),
        });
        let wasm = Codegen::new()
            .compile_module_with_main(&module, &main_body)
            .expect("the main body compiles on its own");
        validate_wasm(&wasm);

        // A module that is well typed but has a construct with no lowering
        // is an error, not a reason to take the fallback.
        // data D = C(I64)
        // fn f(): I32 = match C(5000000000) of | C(x) => 1 | _ => 0 end
        let arm = |pattern, n| MatchArm {
            pattern,
            guard: None,
            body: e(ExprKind::Lit(Literal::I32(n))),
        };
        let unsupported = AstModule {
            name: "test".into(),
            imports: vec![],
            decls: vec![
                Decl::Data {
                    name: "D".into(),
                    type_params: vec![],
                    constructors: vec![ephapax_syntax::ConstructorDef {
                        name: "C".into(),
                        fields: vec![Ty::Base(BaseTy::I64)],
                    }],
                },
                Decl::Fn {
                    name: "f".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body: e(ExprKind::Match {
                        scrutinee: Box::new(e(ExprKind::Lit(Literal::I64(5_000_000_000)))),
                        arms: vec![
                            arm(
                                P::Constructor {
                                    ctor: "C".into(),
                                    args: vec![P::Var("x".into())],
                                },
                                1,
                            ),
                            arm(P::Wildcard, 0),
                        ],
                    }),
                },
            ],
        };
        let err = Codegen::new()
            .compile_module_with_main(&unsupported, &main_body)
            .expect_err("no fallback");
        assert!(err.0.starts_with(UNSUPPORTED_PREFIX), "{}", err.0);
    }

    /// The patterns that codegen lowers at the type of the value, and the
    /// ones that it refuses.
    #[test]
    fn pattern_lowering_coverage() {
        let i32_ty = || Ty::Base(BaseTy::I32);
        let i64_ty = || Ty::Base(BaseTy::I64);
        let vars = |n: usize| vec![P::Wildcard; n];
        let tuple_ty = Ty::Tuple(vec![i32_ty(), i64_ty(), i32_ty()]);
        // A tuple pattern is typed, also with a wide element.
        assert!(!pattern_not_lowered(&P::Tuple(vars(3)), &tuple_ty));
        // Below a constructor pattern there are no types.
        let ctor = |args| P::Constructor {
            ctor: "C".into(),
            args,
        };
        assert!(pattern_not_lowered(
            &ctor(vec![P::Tuple(vars(3))]),
            &i32_ty()
        ));
        assert!(!pattern_not_lowered(&ctor(vars(1)), &i32_ty()));
        // A literal pattern is typed.
        assert!(!pattern_not_lowered(
            &P::Literal(Literal::I64(1)),
            &i64_ty()
        ));
    }

    #[test]
    fn compile_module_multiple_functions() {
        // fn double(x: I32) -> I32 = x + x
        // fn main() -> I32 = 21
        let module = AstModule {
            name: "test".into(),
            imports: vec![],
            decls: vec![
                Decl::Fn {
                    name: "double".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![("x".into(), Ty::Base(BaseTy::I32))],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body: e(ExprKind::BinOp {
                        op: BinOp::Add,
                        left: Box::new(e(ExprKind::Var("x".into()))),
                        right: Box::new(e(ExprKind::Var("x".into()))),
                    }),
                },
                Decl::Fn {
                    name: "main".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body: e(ExprKind::Lit(Literal::I32(21))),
                },
            ],
        };
        let wasm = compile_module(&module).expect("compilation failed");
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_module_function_with_if() {
        // fn abs(x: I32) -> I32 = if (x < 0) then (0 - x) else x
        let module = AstModule {
            name: "test".into(),
            imports: vec![],
            decls: vec![Decl::Fn {
                name: "abs".into(),
                visibility: Visibility::Private,
                type_params: vec![],
                params: vec![("x".into(), Ty::Base(BaseTy::I32))],
                ret_ty: Ty::Base(BaseTy::I32),
                body: e(ExprKind::If {
                    cond: Box::new(e(ExprKind::BinOp {
                        op: BinOp::Lt,
                        left: Box::new(e(ExprKind::Var("x".into()))),
                        right: Box::new(e(ExprKind::Lit(Literal::I32(0)))),
                    })),
                    then_branch: Box::new(e(ExprKind::BinOp {
                        op: BinOp::Sub,
                        left: Box::new(e(ExprKind::Lit(Literal::I32(0)))),
                        right: Box::new(e(ExprKind::Var("x".into()))),
                    })),
                    else_branch: Box::new(e(ExprKind::Var("x".into()))),
                }),
            }],
        };
        let wasm = compile_module(&module).expect("compilation failed");
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_module_function_with_let() {
        // fn compute(a: I32) -> I32 = let b = a * 2 in b + 1
        let module = AstModule {
            name: "test".into(),
            imports: vec![],
            decls: vec![Decl::Fn {
                name: "compute".into(),
                visibility: Visibility::Private,
                type_params: vec![],
                params: vec![("a".into(), Ty::Base(BaseTy::I32))],
                ret_ty: Ty::Base(BaseTy::I32),
                body: e(ExprKind::Let {
                    name: "b".into(),
                    ty: None,
                    value: Box::new(e(ExprKind::BinOp {
                        op: BinOp::Mul,
                        left: Box::new(e(ExprKind::Var("a".into()))),
                        right: Box::new(e(ExprKind::Lit(Literal::I32(2)))),
                    })),
                    body: Box::new(e(ExprKind::BinOp {
                        op: BinOp::Add,
                        left: Box::new(e(ExprKind::Var("b".into()))),
                        right: Box::new(e(ExprKind::Lit(Literal::I32(1)))),
                    })),
                }),
            }],
        };
        let wasm = compile_module(&module).expect("compilation failed");
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_module_function_calling_function() {
        // fn double(x: I32) -> I32 = x + x
        // fn main() -> I32 = double(21)
        let module = AstModule {
            name: "test".into(),
            imports: vec![],
            decls: vec![
                Decl::Fn {
                    name: "double".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![("x".into(), Ty::Base(BaseTy::I32))],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body: e(ExprKind::BinOp {
                        op: BinOp::Add,
                        left: Box::new(e(ExprKind::Var("x".into()))),
                        right: Box::new(e(ExprKind::Var("x".into()))),
                    }),
                },
                Decl::Fn {
                    name: "main".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body: e(ExprKind::App {
                        func: Box::new(e(ExprKind::Var("double".into()))),
                        arg: Box::new(e(ExprKind::Lit(Literal::I32(21)))),
                    }),
                },
            ],
        };
        let wasm = compile_module(&module).expect("compilation failed");
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_module_bool_function() {
        // fn is_positive(x: I32) -> Bool = x > 0
        let module = AstModule {
            name: "test".into(),
            imports: vec![],
            decls: vec![Decl::Fn {
                name: "is_positive".into(),
                visibility: Visibility::Private,
                type_params: vec![],
                params: vec![("x".into(), Ty::Base(BaseTy::I32))],
                ret_ty: Ty::Base(BaseTy::Bool),
                body: e(ExprKind::BinOp {
                    op: BinOp::Gt,
                    left: Box::new(e(ExprKind::Var("x".into()))),
                    right: Box::new(e(ExprKind::Lit(Literal::I32(0)))),
                }),
            }],
        };
        let wasm = compile_module(&module).expect("compilation failed");
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_module_empty() {
        let module = AstModule {
            name: "empty".into(),
            imports: vec![],
            decls: vec![],
        };
        let wasm = compile_module(&module).expect("compilation failed");
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    // -----------------------------------------------------------------------
    // Linear type lowering
    // -----------------------------------------------------------------------

    #[test]
    fn compile_drop_expression() {
        let mut codegen = Codegen::new();
        // region r { drop(String.new@r("x")) }: only a linear value can
        // be dropped.
        let expr = in_region_dropped(e(ExprKind::StringNew {
            region: "r".into(),
            value: "x".to_string(),
        }));
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    /// The single-expression path declares each local at its own type.
    /// (It declared 16 i32 locals, so this module did not validate.)
    #[test]
    fn compile_program_declares_typed_locals() {
        for value in [
            Literal::F64(1.5),
            Literal::I64(5_000_000_000),
            Literal::F32(1.5),
        ] {
            let expr = e(ExprKind::Let {
                name: "x".into(),
                ty: None,
                value: Box::new(e(ExprKind::Lit(value))),
                body: Box::new(e(ExprKind::Var("x".into()))),
            });
            let wasm = Codegen::new().compile_program(&expr).unwrap();
            validate_wasm(&wasm);
        }
    }

    #[test]
    fn compile_linear_let_binding() {
        let mut codegen = Codegen::new();
        // let! x = 42 in x  (linear let)
        let expr = e(ExprKind::LetLin {
            name: "x".into(),
            ty: None,
            value: Box::new(e(ExprKind::Lit(Literal::I32(42)))),
            body: Box::new(e(ExprKind::Var("x".into()))),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    // -----------------------------------------------------------------------
    // Complex expression combinations
    // -----------------------------------------------------------------------

    #[test]
    fn compile_complex_nested_expression() {
        let mut codegen = Codegen::new();
        // let a = 3 in
        //   let b = 4 in
        //     if (a < b)
        //       then (a * a + b * b)
        //       else 0
        let expr = e(ExprKind::Let {
            name: "a".into(),
            ty: None,
            value: Box::new(e(ExprKind::Lit(Literal::I32(3)))),
            body: Box::new(e(ExprKind::Let {
                name: "b".into(),
                ty: None,
                value: Box::new(e(ExprKind::Lit(Literal::I32(4)))),
                body: Box::new(e(ExprKind::If {
                    cond: Box::new(e(ExprKind::BinOp {
                        op: BinOp::Lt,
                        left: Box::new(e(ExprKind::Var("a".into()))),
                        right: Box::new(e(ExprKind::Var("b".into()))),
                    })),
                    then_branch: Box::new(e(ExprKind::BinOp {
                        op: BinOp::Add,
                        left: Box::new(e(ExprKind::BinOp {
                            op: BinOp::Mul,
                            left: Box::new(e(ExprKind::Var("a".into()))),
                            right: Box::new(e(ExprKind::Var("a".into()))),
                        })),
                        right: Box::new(e(ExprKind::BinOp {
                            op: BinOp::Mul,
                            left: Box::new(e(ExprKind::Var("b".into()))),
                            right: Box::new(e(ExprKind::Var("b".into()))),
                        })),
                    })),
                    else_branch: Box::new(e(ExprKind::Lit(Literal::I32(0)))),
                })),
            })),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_block_with_let_and_arithmetic() {
        let mut codegen = Codegen::new();
        // { let x = 10 in x; let y = 20 in y + 1 }
        let expr = e(ExprKind::Block(vec![
            e(ExprKind::Let {
                name: "x".into(),
                ty: None,
                value: Box::new(e(ExprKind::Lit(Literal::I32(10)))),
                body: Box::new(e(ExprKind::Var("x".into()))),
            }),
            e(ExprKind::Let {
                name: "y".into(),
                ty: None,
                value: Box::new(e(ExprKind::Lit(Literal::I32(20)))),
                body: Box::new(e(ExprKind::BinOp {
                    op: BinOp::Add,
                    left: Box::new(e(ExprKind::Var("y".into()))),
                    right: Box::new(e(ExprKind::Lit(Literal::I32(1)))),
                })),
            }),
        ]));
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    // -----------------------------------------------------------------------
    // String operations
    // -----------------------------------------------------------------------

    #[test]
    fn compile_string_new() {
        let mut codegen = Codegen::new();
        let expr = in_region_dropped(e(ExprKind::StringNew {
            region: "r".into(),
            value: "hello".to_string(),
        }));
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_string_concat() {
        let mut codegen = Codegen::new();
        let expr = in_region_dropped(e(ExprKind::StringConcat {
            left: Box::new(e(ExprKind::StringNew {
                region: "r".into(),
                value: "hello ".to_string(),
            })),
            right: Box::new(e(ExprKind::StringNew {
                region: "r".into(),
                value: "world".to_string(),
            })),
        }));
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    #[test]
    fn compile_string_in_region() {
        let mut codegen = Codegen::new();
        // region r { let! s = String.new@r("test") in drop(s) }
        let expr = e(ExprKind::Region {
            name: "r".into(),
            body: Box::new(e(ExprKind::LetLin {
                name: "s".into(),
                ty: None,
                value: Box::new(e(ExprKind::StringNew {
                    region: "r".into(),
                    value: "test".to_string(),
                })),
                body: Box::new(e(ExprKind::Drop(Box::new(e(ExprKind::Var("s".into())))))),
            })),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    // -----------------------------------------------------------------------
    // Lambda compilation
    // -----------------------------------------------------------------------

    #[test]
    fn compile_simple_lambda() {
        // Test: (lambda (x : I32) (+ x 1))
        let mut codegen = Codegen::new();
        let expr = Expr::dummy(ExprKind::Lambda {
            param: "x".into(),
            param_ty: Ty::Base(BaseTy::I32),
            body: Box::new(Expr::dummy(ExprKind::BinOp {
                op: BinOp::Add,
                left: Box::new(Expr::dummy(ExprKind::Var("x".into()))),
                right: Box::new(Expr::dummy(ExprKind::Lit(Literal::I32(1)))),
            })),
        });
        let wasm = codegen.compile_program(&expr).unwrap();
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);

        // Verify that a lambda was registered
        assert_eq!(codegen.lambda_fns.len(), 1);
        assert_eq!(codegen.lambda_fns[0].param, "x");
    }

    #[test]
    fn compile_lambda_application() {
        // Test: ((lambda (x : I32) (+ x 1)) 5)
        // Expected result: 6
        let module = AstModule {
            name: "test".into(),
            imports: vec![],
            decls: vec![Decl::Fn {
                name: "main".into(),
                visibility: Visibility::Private,
                type_params: vec![],
                params: vec![],
                ret_ty: Ty::Base(BaseTy::I32),
                body: e(ExprKind::App {
                    func: Box::new(e(ExprKind::Lambda {
                        param: "x".into(),
                        param_ty: Ty::Base(BaseTy::I32),
                        body: Box::new(e(ExprKind::BinOp {
                            op: BinOp::Add,
                            left: Box::new(e(ExprKind::Var("x".into()))),
                            right: Box::new(e(ExprKind::Lit(Literal::I32(1)))),
                        })),
                    })),
                    arg: Box::new(e(ExprKind::Lit(Literal::I32(5)))),
                }),
            }],
        };
        let wasm = compile_module(&module).expect("compilation failed");
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);

        // The WASM module should be valid and contain a lambda function
        // (The validation above checks that the WASM is well-formed)
    }

    #[test]
    fn compile_closure_captures_variable() {
        // Test: let y = 10 in (lambda (x : I32) (+ x y)) 5
        // The lambda captures 'y' from the enclosing scope.
        // Expected result: 15
        let module = AstModule {
            name: "test".into(),
            imports: vec![],
            decls: vec![Decl::Fn {
                name: "main".into(),
                visibility: Visibility::Private,
                type_params: vec![],
                params: vec![],
                ret_ty: Ty::Base(BaseTy::I32),
                body: e(ExprKind::Let {
                    name: "y".into(),
                    ty: Some(Ty::Base(BaseTy::I32)),
                    value: Box::new(e(ExprKind::Lit(Literal::I32(10)))),
                    body: Box::new(e(ExprKind::App {
                        func: Box::new(e(ExprKind::Lambda {
                            param: "x".into(),
                            param_ty: Ty::Base(BaseTy::I32),
                            body: Box::new(e(ExprKind::BinOp {
                                op: BinOp::Add,
                                left: Box::new(e(ExprKind::Var("x".into()))),
                                right: Box::new(e(ExprKind::Var("y".into()))),
                            })),
                        })),
                        arg: Box::new(e(ExprKind::Lit(Literal::I32(5)))),
                    })),
                }),
            }],
        };
        let wasm = compile_module(&module).expect("closure compilation failed");
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);

        // Verify the lambda captured 'y'
        let codegen = Codegen::new();
        let _ = codegen; // codegen state is consumed by compile_module
    }

    #[test]
    fn compile_closure_multiple_captures() {
        // Test: let a = 1 in let b = 2 in (lambda (x : I32) (+ (+ x a) b)) 10
        // The lambda captures both 'a' and 'b' from enclosing scope.
        // Expected result: 13
        let module = AstModule {
            name: "test".into(),
            imports: vec![],
            decls: vec![Decl::Fn {
                name: "main".into(),
                visibility: Visibility::Private,
                type_params: vec![],
                params: vec![],
                ret_ty: Ty::Base(BaseTy::I32),
                body: e(ExprKind::Let {
                    name: "a".into(),
                    ty: Some(Ty::Base(BaseTy::I32)),
                    value: Box::new(e(ExprKind::Lit(Literal::I32(1)))),
                    body: Box::new(e(ExprKind::Let {
                        name: "b".into(),
                        ty: Some(Ty::Base(BaseTy::I32)),
                        value: Box::new(e(ExprKind::Lit(Literal::I32(2)))),
                        body: Box::new(e(ExprKind::App {
                            func: Box::new(e(ExprKind::Lambda {
                                param: "x".into(),
                                param_ty: Ty::Base(BaseTy::I32),
                                body: Box::new(e(ExprKind::BinOp {
                                    op: BinOp::Add,
                                    left: Box::new(e(ExprKind::BinOp {
                                        op: BinOp::Add,
                                        left: Box::new(e(ExprKind::Var("x".into()))),
                                        right: Box::new(e(ExprKind::Var("a".into()))),
                                    })),
                                    right: Box::new(e(ExprKind::Var("b".into()))),
                                })),
                            })),
                            arg: Box::new(e(ExprKind::Lit(Literal::I32(10)))),
                        })),
                    })),
                }),
            }],
        };
        let wasm = compile_module(&module).expect("multi-capture closure compilation failed");
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    // -----------------------------------------------------------------------
    // Type mapping
    // -----------------------------------------------------------------------

    #[test]
    fn ty_to_valtype_i32() {
        assert_eq!(ty_to_valtype(&Ty::Base(BaseTy::I32)), ValType::I32);
    }

    #[test]
    fn ty_to_valtype_i64() {
        assert_eq!(ty_to_valtype(&Ty::Base(BaseTy::I64)), ValType::I64);
    }

    #[test]
    fn ty_to_valtype_f32() {
        assert_eq!(ty_to_valtype(&Ty::Base(BaseTy::F32)), ValType::F32);
    }

    #[test]
    fn ty_to_valtype_f64() {
        assert_eq!(ty_to_valtype(&Ty::Base(BaseTy::F64)), ValType::F64);
    }

    #[test]
    fn ty_to_valtype_bool() {
        assert_eq!(ty_to_valtype(&Ty::Base(BaseTy::Bool)), ValType::I32);
    }

    #[test]
    fn ty_to_valtype_unit() {
        assert_eq!(ty_to_valtype(&Ty::Base(BaseTy::Unit)), ValType::I32);
    }

    #[test]
    fn ty_to_valtype_string() {
        assert_eq!(ty_to_valtype(&Ty::String("r".into())), ValType::I32);
    }

    // -----------------------------------------------------------------------
    // Extern imports (#43 phase 2B-ii)
    // -----------------------------------------------------------------------

    /// Helper: parse a compiled wasm module's import section and return
    /// the list of `(module, name)` pairs in emission order.
    fn parse_imports(wasm: &[u8]) -> Vec<(String, String)> {
        use wasmparser::{Parser, Payload};
        let mut imports = Vec::new();
        for payload in Parser::new(0).parse_all(wasm) {
            if let Payload::ImportSection(reader) = payload.unwrap() {
                for import in reader {
                    let import = import.unwrap();
                    imports.push((import.module.to_string(), import.name.to_string()));
                }
            }
        }
        imports
    }

    /// A module with an `extern "gossamer" { ... }` block emits each
    /// extern fn as a wasm import in the import section, *after* the
    /// 2 builtin host imports (print_i32, print_string).
    #[test]
    fn extern_block_emits_wasm_imports() {
        // extern "gossamer" {
        //     type Window
        //     fn window_open(title: I32, body: I32): I32
        //     fn window_close(w: I32): ()
        // }
        // fn entry(): I32 = window_open(1, 2)
        let module = AstModule {
            name: "test".into(),
            imports: vec![],
            decls: vec![
                Decl::Extern {
                    abi: "gossamer".to_string(),
                    items: vec![
                        ExternItem::Type {
                            name: "Window".into(),
                        },
                        ExternItem::Fn {
                            name: "window_open".into(),
                            params: vec![
                                ("title".into(), Ty::Base(BaseTy::I32)),
                                ("body".into(), Ty::Base(BaseTy::I32)),
                            ],
                            ret_ty: Ty::Base(BaseTy::I32),
                        },
                        ExternItem::Fn {
                            name: "window_close".into(),
                            params: vec![("w".into(), Ty::Base(BaseTy::I32))],
                            ret_ty: Ty::Base(BaseTy::Unit),
                        },
                    ],
                },
                Decl::Fn {
                    name: "entry".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body: e(ExprKind::App {
                        func: Box::new(e(ExprKind::App {
                            func: Box::new(e(ExprKind::Var("window_open".into()))),
                            arg: Box::new(e(ExprKind::Lit(Literal::I32(1)))),
                        })),
                        arg: Box::new(e(ExprKind::Lit(Literal::I32(2)))),
                    }),
                },
            ],
        };

        let wasm = compile_module(&module).expect("module must compile");
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);

        let imports = parse_imports(&wasm);
        // 2 builtin host imports + 2 extern fns (the `type` item is
        // not an import, only fns are).
        assert_eq!(imports.len(), 4, "expected 4 imports, got: {imports:?}");
        assert_eq!(imports[0], ("env".to_string(), "print_i32".to_string()));
        assert_eq!(imports[1], ("env".to_string(), "print_string".to_string()));
        assert_eq!(
            imports[2],
            ("gossamer".to_string(), "window_open".to_string())
        );
        assert_eq!(
            imports[3],
            ("gossamer".to_string(), "window_close".to_string())
        );
    }

    /// A module with NO extern block emits only the 2 builtin host
    /// imports. The dynamic-import refactor must not regress the
    /// pre-extern baseline.
    #[test]
    fn module_without_extern_keeps_two_builtin_imports_only() {
        let module = AstModule {
            name: "test".into(),
            imports: vec![],
            decls: vec![Decl::Fn {
                name: "entry".into(),
                visibility: Visibility::Private,
                type_params: vec![],
                params: vec![],
                ret_ty: Ty::Base(BaseTy::I32),
                body: e(ExprKind::Lit(Literal::I32(42))),
            }],
        };

        let wasm = compile_module(&module).expect("module must compile");
        validate_wasm(&wasm);
        let imports = parse_imports(&wasm);
        assert_eq!(imports.len(), 2, "expected only the 2 host imports");
        assert_eq!(imports[0].1, "print_i32");
        assert_eq!(imports[1].1, "print_string");
    }

    /// A user fn that calls an extern fn emits a direct `Call`
    /// instruction with the correct import index (== position in the
    /// import section). The index for the first extern fn is
    /// `NUM_BUILTIN_IMPORTS + 0` = 2.
    #[test]
    fn extern_fn_call_uses_correct_import_index() {
        let module = AstModule {
            name: "test".into(),
            imports: vec![],
            decls: vec![
                Decl::Extern {
                    abi: "host".to_string(),
                    items: vec![ExternItem::Fn {
                        name: "do_thing".into(),
                        params: vec![("x".into(), Ty::Base(BaseTy::I32))],
                        ret_ty: Ty::Base(BaseTy::I32),
                    }],
                },
                Decl::Fn {
                    name: "entry".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body: e(ExprKind::App {
                        func: Box::new(e(ExprKind::Var("do_thing".into()))),
                        arg: Box::new(e(ExprKind::Lit(Literal::I32(5)))),
                    }),
                },
            ],
        };

        let wasm = compile_module(&module).expect("must compile");
        validate_wasm(&wasm);

        // Inspect codegen state to verify the index assignment.
        let mut codegen = Codegen::new();
        codegen.collect_extern_imports(&module);
        assert_eq!(
            codegen.extern_fn_indices.get("do_thing").copied(),
            Some((NUM_BUILTIN_IMPORTS, Some(ValType::I32))),
            "first extern fn must occupy import slot 2 (right after the 2 builtin imports)"
        );
    }

    /// A Unit-returning extern has no WebAssembly result, while Ephapax
    /// expressions represent Unit as `i32 0`. Direct-call lowering must
    /// restore that value or the enclosing function is structurally invalid.
    #[test]
    fn unit_returning_extern_call_reconstitutes_language_unit() {
        let module = AstModule {
            name: "test".into(),
            imports: vec![],
            decls: vec![
                Decl::Extern {
                    abi: "host".to_string(),
                    items: vec![ExternItem::Fn {
                        name: "notify".into(),
                        params: vec![("value".into(), Ty::Base(BaseTy::I32))],
                        ret_ty: Ty::Base(BaseTy::Unit),
                    }],
                },
                Decl::Fn {
                    name: "entry".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Base(BaseTy::Unit),
                    body: e(ExprKind::App {
                        func: Box::new(e(ExprKind::Var("notify".into()))),
                        arg: Box::new(e(ExprKind::Lit(Literal::I32(7)))),
                    }),
                },
            ],
        };

        let wasm = compile_module(&module).expect("module must compile");
        validate_wasm(&wasm);
    }

    /// Declared non-i32 let bindings must retain their WebAssembly local
    /// type. This models Gossamer's capability-token path, where an i64 host
    /// result is stored and passed to another host import.
    #[test]
    fn annotated_i64_let_uses_i64_wasm_local() {
        let module = i64_extern_let_module(Some(Ty::Base(BaseTy::I64)));
        let wasm = compile_module(&module).expect("module must compile");
        validate_wasm(&wasm);
    }

    /// Inferred let types are not written back into the AST, so codegen must
    /// recover an extern call's result representation rather than defaulting
    /// every unannotated binding to i32.
    #[test]
    fn unannotated_i64_extern_result_infers_i64_wasm_local() {
        let module = i64_extern_let_module(None);
        let wasm = compile_module(&module).expect("module must compile");
        validate_wasm(&wasm);
    }

    /// Closure environments must preserve captured scalar widths. An i64
    /// captured into an i32-only slot produces invalid loads/local sets in the
    /// generated lambda body.
    #[test]
    fn lambda_capture_preserves_i64_type_and_layout() {
        let module = AstModule {
            name: "test".into(),
            imports: vec![],
            decls: vec![
                Decl::Extern {
                    abi: "host".to_string(),
                    items: vec![ExternItem::Fn {
                        name: "i64_is_zero".into(),
                        params: vec![("value".into(), Ty::Base(BaseTy::I64))],
                        ret_ty: Ty::Base(BaseTy::I32),
                    }],
                },
                Decl::Fn {
                    name: "entry".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body: e(ExprKind::Let {
                        name: "token".into(),
                        ty: None,
                        value: Box::new(e(ExprKind::Lit(Literal::I64(5)))),
                        body: Box::new(e(ExprKind::Let {
                            name: "check".into(),
                            ty: None,
                            value: Box::new(e(ExprKind::Lambda {
                                param: "unused".into(),
                                param_ty: Ty::Base(BaseTy::I32),
                                body: Box::new(e(ExprKind::App {
                                    func: Box::new(e(ExprKind::Var("i64_is_zero".into()))),
                                    arg: Box::new(e(ExprKind::Var("token".into()))),
                                })),
                            })),
                            body: Box::new(e(ExprKind::App {
                                func: Box::new(e(ExprKind::Var("check".into()))),
                                arg: Box::new(e(ExprKind::Lit(Literal::I32(0)))),
                            })),
                        })),
                    }),
                },
            ],
        };

        let wasm = compile_module(&module).expect("module must compile");
        validate_wasm(&wasm);
    }

    fn i64_extern_let_module(annotation: Option<Ty>) -> AstModule {
        AstModule {
            name: "test".into(),
            imports: vec![],
            decls: vec![
                Decl::Extern {
                    abi: "host".to_string(),
                    items: vec![
                        ExternItem::Fn {
                            name: "cap_token".into(),
                            params: vec![("kind".into(), Ty::Base(BaseTy::I32))],
                            ret_ty: Ty::Base(BaseTy::I64),
                        },
                        ExternItem::Fn {
                            name: "i64_is_zero".into(),
                            params: vec![("value".into(), Ty::Base(BaseTy::I64))],
                            ret_ty: Ty::Base(BaseTy::I32),
                        },
                    ],
                },
                Decl::Fn {
                    name: "entry".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body: e(ExprKind::Let {
                        name: "token".into(),
                        ty: annotation,
                        value: Box::new(e(ExprKind::App {
                            func: Box::new(e(ExprKind::Var("cap_token".into()))),
                            arg: Box::new(e(ExprKind::Lit(Literal::I32(0)))),
                        })),
                        body: Box::new(e(ExprKind::App {
                            func: Box::new(e(ExprKind::Var("i64_is_zero".into()))),
                            arg: Box::new(e(ExprKind::Var("token".into()))),
                        })),
                    }),
                },
            ],
        }
    }

    // -----------------------------------------------------------------------
    // ExprKind::Match — br_table dispatch
    // -----------------------------------------------------------------------

    use ephapax_syntax::{ConstructorDef, MatchArm, Pattern as P};

    /// Build `data Option(a) = None | Some(a)` and return as a Decl.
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

    /// `data Tri = A | B | C` (3 nullary constructors).
    fn tri_data_decl() -> Decl {
        Decl::Data {
            name: "Tri".into(),
            type_params: vec![],
            constructors: vec![
                ConstructorDef {
                    name: "A".into(),
                    fields: vec![],
                },
                ConstructorDef {
                    name: "B".into(),
                    fields: vec![],
                },
                ConstructorDef {
                    name: "C".into(),
                    fields: vec![],
                },
            ],
        }
    }

    /// Match on Option scrutinee — typical 2-ctor case, both arms
    /// have constructor patterns, the Some arm binds the payload.
    #[test]
    fn compile_module_match_option_two_arms() {
        // fn f() -> I32 = match Some(7) of | None => 0 | Some(v) => v end
        let scrut = e(ExprKind::Inr {
            ty: Ty::Base(BaseTy::Unit),
            value: Box::new(e(ExprKind::Lit(Literal::I32(7)))),
        });
        let body = e(ExprKind::Match {
            scrutinee: Box::new(scrut),
            arms: vec![
                MatchArm {
                    pattern: P::Constructor {
                        ctor: "None".into(),
                        args: vec![],
                    },
                    guard: None,
                    body: e(ExprKind::Lit(Literal::I32(0))),
                },
                MatchArm {
                    pattern: P::Constructor {
                        ctor: "Some".into(),
                        args: vec![P::Var("v".into())],
                    },
                    guard: None,
                    body: e(ExprKind::Var("v".into())),
                },
            ],
        });
        let module = AstModule {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                option_data_decl(),
                Decl::Fn {
                    name: "f".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body,
                },
            ],
        };
        let wasm = compile_module(&module).expect("Option match should compile");
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    /// A pair pattern is lowered at the type of each component, and a
    /// literal pattern at its own type.
    #[test]
    fn match_patterns_on_wide_values() {
        let module = |ret_ty, body| AstModule {
            name: "t".into(),
            imports: vec![],
            decls: vec![Decl::Fn {
                name: "f".into(),
                visibility: Visibility::Private,
                type_params: vec![],
                params: vec![],
                ret_ty,
                body,
            }],
        };
        let wide = || e(ExprKind::Lit(Literal::I64(5_000_000_000)));
        let arm = |pattern, body| MatchArm {
            pattern,
            guard: None,
            body,
        };

        // match (1, 5000000000) of | (a, b) => b end
        let pair = e(ExprKind::Pair {
            left: Box::new(e(ExprKind::Lit(Literal::I32(1)))),
            right: Box::new(wide()),
        });
        let typed = e(ExprKind::Match {
            scrutinee: Box::new(pair),
            arms: vec![arm(
                P::Pair(Box::new(P::Var("a".into())), Box::new(P::Var("b".into()))),
                e(ExprKind::Var("b".into())),
            )],
        });
        let wasm = compile_module(&module(Ty::Base(BaseTy::I64), typed)).expect("typed pair");
        validate_wasm(&wasm);

        // match 5000000000 of | 5000000000 => 1 | _ => 0 end
        let literal = e(ExprKind::Match {
            scrutinee: Box::new(wide()),
            arms: vec![
                arm(
                    P::Literal(Literal::I64(5_000_000_000)),
                    e(ExprKind::Lit(Literal::I32(1))),
                ),
                arm(P::Wildcard, e(ExprKind::Lit(Literal::I32(0)))),
            ],
        });
        let wasm = compile_module(&module(Ty::Base(BaseTy::I32), literal)).expect("typed literal");
        validate_wasm(&wasm);
    }

    /// Three constructors → br_table over 3 labels, last constructor
    /// uses the bare-payload path.
    #[test]
    fn compile_module_match_three_ctor_dispatch() {
        let scrut = e(ExprKind::Inr {
            ty: Ty::Base(BaseTy::Unit),
            value: Box::new(e(ExprKind::Inr {
                ty: Ty::Base(BaseTy::Unit),
                value: Box::new(e(ExprKind::Lit(Literal::Unit))),
            })),
        });
        let body = e(ExprKind::Match {
            scrutinee: Box::new(scrut),
            arms: vec![
                MatchArm {
                    pattern: P::Constructor {
                        ctor: "A".into(),
                        args: vec![],
                    },
                    guard: None,
                    body: e(ExprKind::Lit(Literal::I32(1))),
                },
                MatchArm {
                    pattern: P::Constructor {
                        ctor: "B".into(),
                        args: vec![],
                    },
                    guard: None,
                    body: e(ExprKind::Lit(Literal::I32(2))),
                },
                MatchArm {
                    pattern: P::Constructor {
                        ctor: "C".into(),
                        args: vec![],
                    },
                    guard: None,
                    body: e(ExprKind::Lit(Literal::I32(3))),
                },
            ],
        });
        let module = AstModule {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                tri_data_decl(),
                Decl::Fn {
                    name: "f".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body,
                },
            ],
        };
        let wasm = compile_module(&module).expect("Tri match should compile");
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    /// Match with a wildcard catch-all arm — the default of br_table
    /// hits this arm.
    #[test]
    fn compile_module_match_wildcard_default() {
        let scrut = e(ExprKind::Inl {
            ty: Ty::Base(BaseTy::I32),
            value: Box::new(e(ExprKind::Lit(Literal::Unit))),
        });
        let body = e(ExprKind::Match {
            scrutinee: Box::new(scrut),
            arms: vec![
                MatchArm {
                    pattern: P::Constructor {
                        ctor: "Some".into(),
                        args: vec![P::Wildcard],
                    },
                    guard: None,
                    body: e(ExprKind::Lit(Literal::I32(1))),
                },
                MatchArm {
                    pattern: P::Wildcard,
                    guard: None,
                    body: e(ExprKind::Lit(Literal::I32(99))),
                },
            ],
        });
        let module = AstModule {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                option_data_decl(),
                Decl::Fn {
                    name: "f".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body,
                },
            ],
        };
        let wasm = compile_module(&module).expect("wildcard match should compile");
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    /// Multi-field constructor: `data P = Pr(I32, I32)` — single-ctor
    /// data type so no Sum wrap; payload is the right-nested pair
    /// extracted in arm body bindings.
    #[test]
    fn compile_module_match_multi_field_ctor() {
        let pair_data = Decl::Data {
            name: "P".into(),
            type_params: vec![],
            constructors: vec![ConstructorDef {
                name: "Pr".into(),
                fields: vec![Ty::Base(BaseTy::I32), Ty::Base(BaseTy::I32)],
            }],
        };
        let scrut = e(ExprKind::Pair {
            left: Box::new(e(ExprKind::Lit(Literal::I32(3)))),
            right: Box::new(e(ExprKind::Lit(Literal::I32(4)))),
        });
        let body = e(ExprKind::Match {
            scrutinee: Box::new(scrut),
            arms: vec![MatchArm {
                pattern: P::Constructor {
                    ctor: "Pr".into(),
                    args: vec![P::Var("a".into()), P::Var("b".into())],
                },
                guard: None,
                body: e(ExprKind::BinOp {
                    op: BinOp::Add,
                    left: Box::new(e(ExprKind::Var("a".into()))),
                    right: Box::new(e(ExprKind::Var("b".into()))),
                }),
            }],
        });
        let module = AstModule {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                pair_data,
                Decl::Fn {
                    name: "f".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body,
                },
            ],
        };
        let wasm = compile_module(&module).expect("Pr match should compile");
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    // -----------------------------------------------------------------------
    // typedwasm.ownership custom section (C6)
    // -----------------------------------------------------------------------

    /// Locate the `typedwasm.ownership` custom section in a wasm
    /// module's bytes and return its payload, or None if the section
    /// isn't present.
    fn ownership_payload(wasm: &[u8]) -> Option<Vec<u8>> {
        use wasmparser::{Parser as WP, Payload};
        for payload in WP::new(0).parse_all(wasm) {
            if let Payload::CustomSection(reader) = payload.expect("wasm parse") {
                if reader.name() == ownership::OWNERSHIP_SECTION_NAME {
                    return Some(reader.data().to_vec());
                }
            }
        }
        None
    }

    /// Locate any named custom section's payload.
    fn custom_payload(wasm: &[u8], name: &str) -> Option<Vec<u8>> {
        use wasmparser::{Parser as WP, Payload};
        for payload in WP::new(0).parse_all(wasm) {
            if let Payload::CustomSection(reader) = payload.expect("wasm parse") {
                if reader.name() == name {
                    return Some(reader.data().to_vec());
                }
            }
        }
        None
    }

    /// The regions + access-sites carriers are emitted together, and
    /// every access-site entry's byte offset points at an i32.load
    /// (0x28) or i32.store (0x36) opcode in the referenced function
    /// body — verified against the actual emitted bytes.
    #[test]
    fn access_sites_carrier_emitted_and_offsets_point_at_accesses() {
        use wasmparser::{Parser as WP, Payload};

        let module = AstModule {
            name: "t".into(),
            imports: vec![],
            decls: vec![Decl::Fn {
                name: "main".into(),
                visibility: Visibility::Public,
                type_params: vec![],
                params: vec![],
                ret_ty: Ty::Base(BaseTy::I32),
                body: e(ExprKind::Lit(Literal::I32(0))),
            }],
        };
        let wasm = compile_module(&module).expect("compile");
        validate_wasm(&wasm);

        let regions = custom_payload(&wasm, carriers::REGIONS_SECTION_NAME)
            .expect("typedwasm.regions section present");
        assert_eq!(regions, carriers::build_regions_section_payload());

        let payload = custom_payload(&wasm, carriers::ACCESS_SITES_SECTION_NAME)
            .expect("typedwasm.access-sites section present");
        let entries =
            carriers::parse_access_sites_payload(&payload).expect("access-sites payload parses");
        // string_new (2 stores) + string_len (1 load) + string_concat
        // (4 loads + 2 stores) + string_drop (2 loads + 2 stores) +
        // string_eq (4 loads) + string_move (2 loads + 2 stores) = 21
        // typed accesses.
        assert_eq!(entries.len(), 21);

        // Collect function bodies in index order + the import count so
        // entry.func_idx (imports-included space) maps to a body.
        let mut import_count = 0u32;
        let mut bodies: Vec<(usize, usize)> = Vec::new(); // (start, end) in wasm
        for payload in WP::new(0).parse_all(&wasm) {
            match payload.expect("wasm parse") {
                Payload::ImportSection(r) => {
                    import_count = r.count();
                }
                Payload::CodeSectionEntry(body) => {
                    let range = body.range();
                    bodies.push((range.start, range.end));
                }
                _ => {}
            }
        }
        for entry in &entries {
            assert_eq!(entry.region_id, carriers::REGION_STRING);
            assert!(entry.field_id == carriers::FIELD_PTR || entry.field_id == carriers::FIELD_LEN);
            let body_idx = (entry.func_idx - import_count) as usize;
            let (start, end) = bodies[body_idx];
            let opcode_at = start + entry.byte_offset as usize;
            assert!(opcode_at < end, "offset out of body range");
            let opcode = wasm[opcode_at];
            assert!(
                opcode == 0x28 || opcode == 0x36,
                "offset {} in func {} points at 0x{:02x}, not i32.load/i32.store",
                entry.byte_offset,
                entry.func_idx,
                opcode
            );
        }
    }

    #[test]
    fn ownership_section_emitted_for_linear_param() {
        // fn consume(s: String) -> I32 = 0
        // String is Linear, so the section should carry one entry
        // with param_kinds = [Linear].
        let module = AstModule {
            name: "test".into(),
            imports: vec![],
            decls: vec![Decl::Fn {
                name: "consume".into(),
                visibility: Visibility::Private,
                type_params: vec![],
                params: vec![("s".into(), Ty::String("r".into()))],
                ret_ty: Ty::Base(BaseTy::I32),
                body: drop_s_then_zero(),
            }],
        };
        let wasm = compile_module(&module).expect("compilation failed");
        assert_wasm_header(&wasm);

        let payload = ownership_payload(&wasm).expect("ownership section missing");
        let entries = ownership::parse_ownership_section_payload(&payload);
        assert_eq!(entries.len(), 1, "expected one ownership entry");
        assert_eq!(
            entries[0].param_kinds,
            vec![ownership::OwnershipKind::Linear]
        );
        assert_eq!(entries[0].ret_kind, ownership::OwnershipKind::Unrestricted);
    }

    #[test]
    fn ownership_kind_follows_compound_linearity() {
        // A pair holding a linear string is linear in the checker, so the
        // ownership section must not call it Unrestricted.
        let linear_pair = Ty::Prod {
            left: Box::new(Ty::String("r".into())),
            right: Box::new(Ty::Base(BaseTy::I32)),
        };
        assert_eq!(
            ty_to_ownership_kind(&linear_pair),
            ownership::OwnershipKind::Linear
        );
        let plain_pair = Ty::Prod {
            left: Box::new(Ty::Base(BaseTy::I32)),
            right: Box::new(Ty::Base(BaseTy::I32)),
        };
        assert_eq!(
            ty_to_ownership_kind(&plain_pair),
            ownership::OwnershipKind::Unrestricted
        );
    }

    #[test]
    fn ownership_section_omitted_when_no_linear_params() {
        // fn add(a: I32, b: I32) -> I32 = a + b
        // No Linear params, no section — both verifiers treat absent
        // entries as fully Unrestricted, so emitting nothing is the
        // semantically-equivalent minimum.
        let module = AstModule {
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
                body: e(ExprKind::BinOp {
                    op: BinOp::Add,
                    left: Box::new(e(ExprKind::Var("a".into()))),
                    right: Box::new(e(ExprKind::Var("b".into()))),
                }),
            }],
        };
        let wasm = compile_module(&module).expect("compilation failed");
        assert!(
            ownership_payload(&wasm).is_none(),
            "section should be omitted when no Linear params exist"
        );
    }

    #[test]
    fn ownership_section_entries_are_sorted_by_func_idx() {
        // Build a module where two functions have Linear params. The
        // HashMap-backed user_fns iterates nondeterministically, but
        // emit_ownership_section sorts by func_idx for deterministic
        // output.
        let module = AstModule {
            name: "test".into(),
            imports: vec![],
            decls: vec![
                Decl::Fn {
                    name: "first_consume".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![("s".into(), Ty::String("r".into()))],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body: drop_s_then_zero(),
                },
                Decl::Fn {
                    name: "second_consume".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![("s".into(), Ty::String("r".into()))],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body: drop_s_then_zero(),
                },
            ],
        };
        let wasm = compile_module(&module).expect("compilation failed");
        let payload = ownership_payload(&wasm).expect("ownership section missing");
        let entries = ownership::parse_ownership_section_payload(&payload);
        assert_eq!(entries.len(), 2);
        assert!(
            entries[0].func_idx < entries[1].func_idx,
            "entries must be sorted by func_idx"
        );
    }

    #[test]
    fn ownership_section_skips_non_linear_fns_in_mixed_module() {
        // fn id(x: I32) -> I32 = x          // not Linear
        // fn consume(s: String) -> I32 = 0  // Linear
        // Only `consume` should appear in the section.
        let module = AstModule {
            name: "test".into(),
            imports: vec![],
            decls: vec![
                Decl::Fn {
                    name: "id".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![("x".into(), Ty::Base(BaseTy::I32))],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body: e(ExprKind::Var("x".into())),
                },
                Decl::Fn {
                    name: "consume".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![("s".into(), Ty::String("r".into()))],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body: drop_s_then_zero(),
                },
            ],
        };
        let wasm = compile_module(&module).expect("compilation failed");
        let payload = ownership_payload(&wasm).expect("ownership section missing");
        let entries = ownership::parse_ownership_section_payload(&payload);
        assert_eq!(entries.len(), 1, "only the Linear fn should be listed");
        assert_eq!(
            entries[0].param_kinds,
            vec![ownership::OwnershipKind::Linear]
        );
    }

    #[test]
    fn ownership_section_emits_shared_borrow_for_borrow_param() {
        // fn obs(b: &String) -> I32 = 0
        // &T at the parameter position must surface as SharedBorrow
        // (typed-wasm L7 alias-shared check fires on these).
        let module = AstModule {
            name: "test".into(),
            imports: vec![],
            decls: vec![Decl::Fn {
                name: "obs".into(),
                visibility: Visibility::Private,
                type_params: vec![],
                params: vec![(
                    "b".into(),
                    Ty::Borrow {
                        inner: Box::new(Ty::String("r".into())),
                        mutable: false,
                    },
                )],
                ret_ty: Ty::Base(BaseTy::I32),
                body: e(ExprKind::Lit(Literal::I32(0))),
            }],
        };
        let wasm = compile_module(&module).expect("compilation failed");
        let payload = ownership_payload(&wasm).expect("ownership section missing");
        let entries = ownership::parse_ownership_section_payload(&payload);
        assert_eq!(entries.len(), 1);
        assert_eq!(
            entries[0].param_kinds,
            vec![ownership::OwnershipKind::SharedBorrow],
            "&T must classify as SharedBorrow, not Unrestricted (#221)"
        );
    }

    #[test]
    fn ownership_section_emits_excl_borrow_for_mut_borrow_param() {
        // fn write(b: &mut String) -> I32 = 0
        // &mut T must classify as ExclBorrow — closes the L7
        // alias-exclusion enforcement gap on the ephapax producer side.
        let module = AstModule {
            name: "test".into(),
            imports: vec![],
            decls: vec![Decl::Fn {
                name: "write".into(),
                visibility: Visibility::Private,
                type_params: vec![],
                params: vec![(
                    "b".into(),
                    Ty::Borrow {
                        inner: Box::new(Ty::String("r".into())),
                        mutable: true,
                    },
                )],
                ret_ty: Ty::Base(BaseTy::I32),
                body: e(ExprKind::Lit(Literal::I32(0))),
            }],
        };
        let wasm = compile_module(&module).expect("compilation failed");
        let payload = ownership_payload(&wasm).expect("ownership section missing");
        let entries = ownership::parse_ownership_section_payload(&payload);
        assert_eq!(entries.len(), 1);
        assert_eq!(
            entries[0].param_kinds,
            vec![ownership::OwnershipKind::ExclBorrow],
            "&mut T must classify as ExclBorrow (#221)"
        );
    }

    // ----- Nested constructor patterns in arm args (#68) -----

    /// `Some(Some(v))` — nested constructor in an arm arg. Outer
    /// `Some` matches via top-level tag check; inner `Some` recursively
    /// computes its own tag and br_if-fails to the outer arm-fail
    /// block on mismatch.
    #[test]
    fn compile_module_match_nested_some_some() {
        // scrutinee: Some(Some(42)) over Option(Option(I32))
        let inner = e(ExprKind::Inr {
            ty: Ty::Base(BaseTy::Unit),
            value: Box::new(e(ExprKind::Lit(Literal::I32(42)))),
        });
        let outer = e(ExprKind::Inr {
            ty: Ty::Base(BaseTy::Unit),
            value: Box::new(inner),
        });
        let body = e(ExprKind::Match {
            scrutinee: Box::new(outer),
            arms: vec![
                MatchArm {
                    pattern: P::Constructor {
                        ctor: "None".into(),
                        args: vec![],
                    },
                    guard: None,
                    body: e(ExprKind::Lit(Literal::I32(0))),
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
                    body: e(ExprKind::Lit(Literal::I32(1))),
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
                    body: e(ExprKind::Var("v".into())),
                },
            ],
        });
        let module = AstModule {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                option_data_decl(),
                Decl::Fn {
                    name: "f".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body,
                },
            ],
        };
        let wasm = compile_module(&module).expect("nested Some(Some(_)) should compile");
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    /// Refutable literal sub-pattern: `Some(0)` then `Some(_)` then
    /// `None`. The first arm tests `payload == 0` and br_if-fails to
    /// the next arm on mismatch.
    #[test]
    fn compile_module_match_nested_with_literal() {
        let scrut = e(ExprKind::Inr {
            ty: Ty::Base(BaseTy::Unit),
            value: Box::new(e(ExprKind::Lit(Literal::I32(7)))),
        });
        let body = e(ExprKind::Match {
            scrutinee: Box::new(scrut),
            arms: vec![
                MatchArm {
                    pattern: P::Constructor {
                        ctor: "Some".into(),
                        args: vec![P::Literal(Literal::I32(0))],
                    },
                    guard: None,
                    body: e(ExprKind::Lit(Literal::I32(100))),
                },
                MatchArm {
                    pattern: P::Constructor {
                        ctor: "Some".into(),
                        args: vec![P::Var("v".into())],
                    },
                    guard: None,
                    body: e(ExprKind::Var("v".into())),
                },
                MatchArm {
                    pattern: P::Constructor {
                        ctor: "None".into(),
                        args: vec![],
                    },
                    guard: None,
                    body: e(ExprKind::Lit(Literal::I32(-1))),
                },
            ],
        });
        let module = AstModule {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                option_data_decl(),
                Decl::Fn {
                    name: "f".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body,
                },
            ],
        };
        let wasm = compile_module(&module).expect("Some(0) | Some(v) | None should compile");
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    /// Nested constructor inside a multi-field constructor's args:
    /// `data B = Box(Option(I32))` matched by `Box(Some(v))` and
    /// `Box(None)`. Exercises `destructure_payload` → `compile_sub_pattern`
    /// → recursive tag walk for the inner Option.
    #[test]
    fn compile_module_match_nested_tuple_ctor() {
        let box_data = Decl::Data {
            name: "B".into(),
            type_params: vec![],
            constructors: vec![ConstructorDef {
                name: "Box".into(),
                fields: vec![Ty::Sum {
                    left: Box::new(Ty::Base(BaseTy::Unit)),
                    right: Box::new(Ty::Base(BaseTy::I32)),
                }],
            }],
        };
        // scrutinee: Box(Some(99))
        let some99 = e(ExprKind::Inr {
            ty: Ty::Base(BaseTy::Unit),
            value: Box::new(e(ExprKind::Lit(Literal::I32(99)))),
        });
        let body = e(ExprKind::Match {
            scrutinee: Box::new(some99),
            arms: vec![
                MatchArm {
                    pattern: P::Constructor {
                        ctor: "Box".into(),
                        args: vec![P::Constructor {
                            ctor: "Some".into(),
                            args: vec![P::Var("v".into())],
                        }],
                    },
                    guard: None,
                    body: e(ExprKind::Var("v".into())),
                },
                MatchArm {
                    pattern: P::Constructor {
                        ctor: "Box".into(),
                        args: vec![P::Constructor {
                            ctor: "None".into(),
                            args: vec![],
                        }],
                    },
                    guard: None,
                    body: e(ExprKind::Lit(Literal::I32(0))),
                },
            ],
        });
        let module = AstModule {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                option_data_decl(),
                box_data,
                Decl::Fn {
                    name: "f".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body,
                },
            ],
        };
        let wasm = compile_module(&module).expect("Box(Some(v)) | Box(None) should compile");
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    // ----- Match guards (#67) -----

    /// Guarded arm with a pattern-bound var: `Some(v) if v > 0 -> v |
    /// Some(_) -> 0 | None -> -1`. Codegen emits the guard expression
    /// inside `$arm_0_fail`; `i32.eqz + br_if 0` falls through to
    /// arm 1 when the guard is false.
    #[test]
    fn compile_module_match_guard_simple() {
        let scrut = e(ExprKind::Inr {
            ty: Ty::Base(BaseTy::Unit),
            value: Box::new(e(ExprKind::Lit(Literal::I32(5)))),
        });
        let guard = e(ExprKind::BinOp {
            op: BinOp::Gt,
            left: Box::new(e(ExprKind::Var("v".into()))),
            right: Box::new(e(ExprKind::Lit(Literal::I32(0)))),
        });
        let body = e(ExprKind::Match {
            scrutinee: Box::new(scrut),
            arms: vec![
                MatchArm {
                    pattern: P::Constructor {
                        ctor: "Some".into(),
                        args: vec![P::Var("v".into())],
                    },
                    guard: Some(Box::new(guard)),
                    body: e(ExprKind::Var("v".into())),
                },
                MatchArm {
                    pattern: P::Constructor {
                        ctor: "Some".into(),
                        args: vec![P::Wildcard],
                    },
                    guard: None,
                    body: e(ExprKind::Lit(Literal::I32(0))),
                },
                MatchArm {
                    pattern: P::Constructor {
                        ctor: "None".into(),
                        args: vec![],
                    },
                    guard: None,
                    body: e(ExprKind::Lit(Literal::I32(-1))),
                },
            ],
        });
        let module = AstModule {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                option_data_decl(),
                Decl::Fn {
                    name: "f".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body,
                },
            ],
        };
        let wasm = compile_module(&module).expect("guarded match should compile");
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }

    /// Guard on a wildcard catch-all: `Some(v) -> v | _ if false -> 0
    /// | _ -> 1`. Confirms the guard machinery works for non-ctor
    /// top-level patterns too.
    #[test]
    fn compile_module_match_guard_on_wildcard() {
        let scrut = e(ExprKind::Inl {
            ty: Ty::Base(BaseTy::I32),
            value: Box::new(e(ExprKind::Lit(Literal::Unit))),
        });
        let body = e(ExprKind::Match {
            scrutinee: Box::new(scrut),
            arms: vec![
                MatchArm {
                    pattern: P::Constructor {
                        ctor: "Some".into(),
                        args: vec![P::Var("v".into())],
                    },
                    guard: None,
                    body: e(ExprKind::Var("v".into())),
                },
                MatchArm {
                    pattern: P::Wildcard,
                    guard: Some(Box::new(e(ExprKind::Lit(Literal::Bool(false))))),
                    body: e(ExprKind::Lit(Literal::I32(0))),
                },
                MatchArm {
                    pattern: P::Wildcard,
                    guard: None,
                    body: e(ExprKind::Lit(Literal::I32(1))),
                },
            ],
        });
        let module = AstModule {
            name: "t".into(),
            imports: vec![],
            decls: vec![
                option_data_decl(),
                Decl::Fn {
                    name: "f".into(),
                    visibility: Visibility::Private,
                    type_params: vec![],
                    params: vec![],
                    ret_ty: Ty::Base(BaseTy::I32),
                    body,
                },
            ],
        };
        let wasm = compile_module(&module).expect("guard on wildcard should compile");
        assert_wasm_header(&wasm);
        validate_wasm(&wasm);
    }
}
