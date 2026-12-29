// SPDX-License-Identifier: MPL-2.0
// Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

//! Two promises of the language, each checked end to end:
//!
//! 1. A value bound with `let!` is never lost silently. The promise is on
//!    the value, so it follows the value into a `let`.
//! 2. The bytes of a dropped string, and of everything that a region
//!    allocated, are not in memory afterwards.

use ephapax_desugar::desugar;
use ephapax_parser::{parse_module, parse_surface_module};
use ephapax_syntax::{Expr, ExprKind, Literal, Module, Span};
use ephapax_typing::{type_check_module, TypeChecker, TypeError};
use wasmtime::{Engine, Instance, Linker, Store};

fn module(src: &str) -> Module {
    let surface = parse_surface_module(src, "t").unwrap_or_else(|e| panic!("parse: {e:?}\n{src}"));
    desugar(&surface).unwrap_or_else(|e| panic!("desugar: {e:?}\n{src}"))
}

/// `body`, in a region `r` of `main`.
fn main_with(body: &str) -> String {
    format!("fn main(): I32 =\n  region r {{\n    {body}\n  }}\n")
}

fn error_of(src: &str) -> TypeError {
    match type_check_module(&module(src)) {
        Ok(()) => panic!("accepted:\n{src}"),
        Err(e) => e.error,
    }
}

fn assert_lost(src: &str, binding: &str, origin: &str) {
    let err = error_of(src);
    assert!(
        matches!(&err, TypeError::PromiseLost { binding: b, origin: o } if b == binding && o == origin),
        "expected PromiseLost({binding}, {origin}), got {err:?}\n{src}"
    );
}

fn assert_discarded(src: &str, origin: &str) {
    let err = error_of(src);
    assert!(
        matches!(&err, TypeError::PromiseDiscarded { origin: o } if o == origin),
        "expected PromiseDiscarded({origin}), got {err:?}\n{src}"
    );
}

fn assert_accepted(src: &str) {
    if let Err(e) = type_check_module(&module(src)) {
        panic!("rejected: {e}\n{src}");
    }
}

const S: &str = "let! s = String.new@r(\"hi\") in";

#[test]
fn a_let_bang_value_cannot_be_lost_through_let() {
    for (body, binding) in [
        ("let t = s in 0", "t"),
        ("let t = s in let u = t in 0", "u"),
        ("let t = (s, 1) in 0", "t"),
        ("let t = (s, 1, 2) in 0", "t"),
        ("let t = [s] in 0", "t"),
        ("let t = inl[I32](s) in 0", "t"),
        ("let t = (1; s) in 0", "t"),
        ("let t = if true then s else s in 0", "t"),
        ("let t = (let! u = s in u) in 0", "t"),
    ] {
        let src = main_with(&format!("{S} {body}"));
        let err = error_of(&src);
        assert!(
            matches!(&err, TypeError::PromiseLost { binding: b, .. } if b == binding),
            "expected PromiseLost({binding}), got {err:?}\n{src}"
        );
    }
    // The error names the binding that made the promise.
    assert_lost(
        &main_with(&format!("{S} let t = s in let u = t in 0")),
        "u",
        "s",
    );
}

#[test]
fn a_let_bang_value_cannot_be_lost_inside_a_block_value() {
    // The `let!` is out of scope when its value reaches `t`.
    assert_lost(
        &main_with("let t = (let! s = String.new@r(\"hi\") in s) in 0"),
        "t",
        "s",
    );
}

#[test]
fn a_let_bang_value_cannot_be_lost_through_a_function() {
    assert_lost(
        "fn forget<a>(x: a): I32 =\n  let y = x in 0\n\nfn main(): I32 = 0\n",
        "y",
        "x",
    );
    assert_lost(
        &format!(
            "fn id<a>(x: a): a = x\n\n{}",
            main_with(&format!("{S} let t = id(s) in 0"))
        ),
        "t",
        "s",
    );
}

#[test]
fn a_let_bang_value_cannot_be_a_discarded_statement() {
    assert_discarded(&main_with(&format!("{S} (s; 0)")), "s");
    assert_discarded("fn main(): I32 =\n  let! x = 5 in (x; 0)\n", "x");
}

#[test]
fn a_let_bang_value_cannot_be_a_borrowed_temporary() {
    let id = "fn id<a>(x: a): a = x\n\n";
    assert_discarded(
        &format!("{id}{}", main_with(&format!("{S} String.len(&id(s))"))),
        "s",
    );
    // A temporary with no promise can be borrowed.
    assert_accepted(&format!(
        "{id}{}",
        main_with("String.len(&id(String.new@r(\"hi\")))")
    ));
}

/// The parser lowers `a; b` to a `let`, so a core block is built by hand.
#[test]
fn a_let_bang_value_cannot_be_a_discarded_block_statement() {
    let e = |kind| Expr::new(kind, Span::dummy());
    let x = || e(ExprKind::Var("x".into()));
    let let_bang = |statements| {
        e(ExprKind::LetLin {
            name: "x".into(),
            ty: None,
            value: Box::new(e(ExprKind::Lit(Literal::I32(5)))),
            body: Box::new(e(ExprKind::Block(statements))),
        })
    };
    let zero = e(ExprKind::Lit(Literal::I32(0)));
    let err = TypeChecker::new().check(&let_bang(vec![x(), zero.clone()]));
    assert!(
        matches!(err, Err(ref e) if matches!(&e.error, TypeError::PromiseDiscarded { origin } if origin == "x")),
        "got {err:?}"
    );
    // The value of the last statement is the value of the block.
    assert!(TypeChecker::new().check(&let_bang(vec![zero, x()])).is_ok());
}

#[test]
fn a_let_bang_number_keeps_its_promise_too() {
    assert_lost(
        "fn main(): I32 =\n  let! x = 5 in let y = x in 0\n",
        "y",
        "x",
    );
    assert_lost(
        "fn main(): I32 =\n  let! x = 5 in let y = (x, 1) in 0\n",
        "y",
        "x",
    );
    // Arithmetic uses the value.
    assert_accepted("fn main(): I32 =\n  let! x = 5 in let y = x + 1 in 0\n");
}

fn assert_borrow_outlives(src: &str) {
    let err = error_of(src);
    assert!(
        matches!(&err, TypeError::BorrowOutlivesOwner { owner } if owner == "s"),
        "expected BorrowOutlivesOwner(s), got {err:?}\n{src}"
    );
}

/// `drop` erases, so a borrow must not be read after it.
#[test]
fn a_borrow_cannot_be_used_after_its_owner() {
    for body in [
        "let b = &s in (drop(s); String.len(b))",
        "(drop(s); String.len(&s))",
        "let b = &s in let c = b in (drop(s); String.len(c))",
        "let! b = &s in (drop(s); String.len(b))",
        "let b = &s in let t = s in (drop(t); String.len(b))",
        "let b = &s in let n = String.len(s) in String.len(b)",
        "let b = (&s, 1) in (drop(s); String.len(b.0))",
        "let b = (&s, 1) in let (x, y) = b in (drop(s); String.len(x))",
        "let b = &s in ((if true then drop(s) else drop(s)); String.len(b))",
        "let b = (if true then &s else &s) in (drop(s); String.len(b))",
        "let b = &s in (drop(s); let s = 1 in String.len(b))",
        "let f = fn(x: I32) -> x + String.len(&s) in (drop(s); f(1))",
    ] {
        assert_borrow_outlives(&main_with(&format!("{S} {body}")));
    }
    assert_borrow_outlives(&main_with(
        "let s = String.new@r(\"hi\") in let b = &s in (drop(s); String.len(b))",
    ));
    // The callee would hold the borrow and the owner at the same time.
    assert_borrow_outlives(
        "fn f(b: &String@r, s: String@r): I32 = (drop(s); String.len(b))\nfn main(): I32 =\n  region r {\n    let! s = String.new@r(\"hi\") in f(&s, s)\n  }\n",
    );
}

#[test]
fn a_borrow_can_be_used_before_its_owner_ends() {
    for body in [
        "let b = &s in let n = String.len(b) in (drop(s); n)",
        "let n = String.len(&s) in let m = String.len(&s) in (drop(s); n + m)",
        "let b = (&s, 1) in let n = b.1 in (drop(s); n)",
        "let b = &s in if true then (let n = String.len(b) in (drop(s); n)) else (drop(s); 0)",
        "let f = fn(x: I32) -> x + String.len(&s) in let n = f(1) in (drop(s); n)",
        "(&s; (drop(s); 0))",
    ] {
        assert_accepted(&main_with(&format!("{S} {body}")));
    }
}

/// Only one branch runs, so the borrow in one does not hold off the drop
/// in the other.
#[test]
fn a_borrow_in_one_branch_does_not_stop_the_other() {
    for body in [
        "let! t = String.new@r(\"yo\") in let b = (if true then (drop(t); &s) else (drop(t); &s)) in let n = String.len(b) in (drop(s); n)",
        "let s2 = String.new@r(\"yo\") in let b = (if true then &s2 else (drop(s2); &s)) in let n = 1 in (drop(s); n)",
    ] {
        assert_accepted(&main_with(&format!("{S} {body}")));
    }
}

/// A borrow that can come from either branch needs both owners, and an owner
/// that one branch uses up is gone after both.
#[test]
fn a_borrow_from_one_of_two_owners_needs_both() {
    let t = "let t = String.new@r(\"yo\") in";
    for body in [
        "let b = (if true then &s else &t) in (drop(s); String.len(b))",
        "let b = (if true then &t else &s) in (drop(s); String.len(b))",
        "let b = (match 0 of | _ if true => &s | _ => &t end) in (drop(s); String.len(b))",
        "let b = (match 0 of | _ if true => &t | _ => &s end) in (drop(s); String.len(b))",
        "let b = (case inl[I32](1) of inl(x) -> &s inr(y) -> &t end) in (drop(s); String.len(b))",
        "let b = (case inl[I32](1) of inl(x) -> &t inr(y) -> &s end) in (drop(s); String.len(b))",
        "case inl[I32](&s) of inl(x) -> (drop(s); String.len(x)) inr(y) -> (drop(s); y) end",
        "case inr[I32](&s) of inl(x) -> (drop(s); x) inr(y) -> (drop(s); String.len(y)) end",
    ] {
        assert_borrow_outlives(&main_with(&format!("{S} {t} {body}")));
    }
    for body in [
        "let u = (if true then drop(s) else ()) in String.len(b)",
        "let u = (if true then () else drop(s)) in String.len(b)",
    ] {
        assert_borrow_outlives(&main_with(&format!(
            "let s = String.new@r(\"hi\") in let b = &s in {body}"
        )));
    }
}

/// A length is a number: it does not hold the borrow it was read through.
#[test]
fn a_number_read_through_a_borrow_does_not_hold_it() {
    assert_accepted(&main_with(&format!("{S} String.len(&s) + (drop(s); 0)")));
}

/// A binding that is used up in a branch or in a closure body is not the
/// owner of a later borrow.
#[test]
fn a_binding_used_up_elsewhere_is_not_the_owner() {
    for body in [
        "let s = if true then String.new@r(\"a\") else (let t = String.new@r(\"b\") in (drop(t); String.new@r(\"c\"))) in let n = String.len(&s) in (drop(s); n)",
        "let f = fn(x: String@r) -> let n = String.len(&x) in (drop(x); n) in f(String.new@r(\"hi\"))",
        "let f = fn(x: I32) -> let t = String.new@r(\"b\") in let n = String.len(&t) in (drop(t); n) in f(1) + f(2)",
    ] {
        assert_accepted(&main_with(body));
    }
    // A capture still counts when the closure is in another closure.
    assert_borrow_outlives(&main_with(&format!(
        "{S} let f = fn(x: I32) -> (let g = fn(y: I32) -> y + String.len(&s) in g(x)) in (drop(s); f(1))"
    )));
    assert_borrow_outlives(&main_with(&format!(
        "{S} let f = fn(x: I32) -> fn(y: I32) -> y + String.len(&s) in (drop(s); let g = f(1) in g(2))"
    )));
}

/// The value of a guard is used to pick the arm.
#[test]
fn a_promise_in_a_guard_does_not_reach_the_result() {
    assert_accepted(
        "fn main(): I32 =\n  let y = match 0 of | _ if (let! b = true in b) => 1 | _ => 2 end in 0\n",
    );
}

/// A number is not linear by its type, so only the promise protects it.
#[test]
fn taking_one_part_does_not_lose_the_promise_on_another() {
    for body in [
        "(n, 1).1",
        "(1, n).0",
        "((n, 1), 2).1",
        "((n, 1), 2).0.1",
        "(n, 1, 2).1",
        "(n, 1).1 + 1",
        "[n, 1][1]",
        "let p = ((n, 1), 2) in p.1",
        "let p = ((n, 1), 2) in let q = p.0 in q.1",
        "let! p = ((n, 1), 2) in p.1",
        "match (n, 1) of | (_, b) => b end",
    ] {
        assert_discarded(&main_with(&format!("let! n = 5 in {body}")), "n");
    }
    for (body, binding) in [
        ("let (a, b) = (n, 1) in b", "a"),
        ("let p = (n, 1) in let (a, b) = p in b", "a"),
        ("let p = (n, 1) in let q = p.0 in 0", "q"),
    ] {
        assert_lost(&main_with(&format!("let! n = 5 in {body}")), binding, "n");
    }
}

/// `fst` and `snd` have rules of their own: `p.0` is another form.
#[test]
fn fst_and_snd_do_not_lose_the_promise_on_the_other_part() {
    for body in [
        "fst((1, n))",
        "snd((n, 1))",
        "snd(fst(((n, 1), 2)))",
        "let p = (1, n) in fst(p)",
        "let p = (n, 1) in snd(p)",
    ] {
        assert_discarded(&main_with(&format!("let! n = 5 in {body}")), "n");
    }
    for body in ["fst((n, 1))", "snd((1, n))", "fst(snd((1, (n, 2))))"] {
        assert_accepted(&main_with(&format!("let! n = 5 in {body}")));
        let unused = format!("let! n = 5 in let q = {body} in 0");
        assert_lost(&main_with(&unused), "q", "n");
    }
}

/// The value of a condition is used to pick the branch.
#[test]
fn a_promise_in_a_condition_does_not_reach_the_result() {
    for body in [
        "let y = if (let! b = true in b) then 1 else 2 in 0",
        "let! b = true in let y = if b then 1 else 2 in 0",
    ] {
        assert_accepted(&main_with(body));
    }
    // A promise in a branch does reach it.
    assert_lost(
        &main_with("let! n = 5 in let y = if true then n else n in 0"),
        "y",
        "n",
    );
}

/// Only one arm runs, so a borrow in the value of one is not needed while
/// another runs.
#[test]
fn a_borrow_in_one_arm_does_not_stop_another() {
    for arms in [
        "| _ if true => &t | _ => (drop(t); &s)",
        "| 0 => &t | _ => (drop(t); &s)",
        "| 0 => &s | 1 => &t | _ => (drop(t); &s)",
    ] {
        assert_accepted(&main_with(&format!(
            "{S} let t = String.new@r(\"yo\") in let b = (match 0 of {arms} end) in let n = 1 in (drop(s); n)"
        )));
    }
}

/// A return clause takes the value of the body over, and its promise. Only
/// the core syntax has `handle`.
#[test]
fn a_return_clause_cannot_lose_the_value() {
    let check = |body: &str| {
        let src = format!("fn main(): I32 = {body}\n");
        type_check_module(&core_module(&src)).map_err(|e| e.error)
    };
    let lost = check("let! n = 5 in handle n with | return(x) => 0 end");
    assert!(
        matches!(&lost, Err(TypeError::PromiseLost { binding, origin }) if binding == "x" && origin == "n"),
        "got {lost:?}"
    );
    let kept = "let! n = 5 in handle n with | return(x) => x end";
    assert_eq!(check(kept), Ok(()));
    assert_eq!(check("handle 5 with | return(x) => 0 end"), Ok(()));
}

#[test]
fn taking_a_constructor_apart_does_not_lose_a_promise() {
    let opt = |arms: &str| {
        format!("data Opt = None | Some(I32)\nfn main(): I32 =\n  let! n = 5 in match Some(n) of {arms} end\n")
    };
    assert_discarded(&opt("| Some(_) => 1 | None => 0"), "n");
    assert_lost(&opt("| Some(x) => 1 | None => 0"), "x", "n");
    assert_accepted(&opt("| Some(x) => x | None => 0"));
    // The same with the constructor on the other side of the sum.
    let first = |arms: &str| {
        format!("data Opt = Some(I32) | None\nfn main(): I32 =\n  let! n = 5 in match Some(n) of {arms} end\n")
    };
    assert_lost(&first("| Some(x) => 1 | None => 0"), "x", "n");
    assert_accepted(&first("| Some(x) => x | None => 0"));
    let two = |arm: &str| {
        format!("data Two = Two(I32, I32)\nfn main(): I32 =\n  let! n = 5 in match Two(n, 1) of | {arm} end\n")
    };
    assert_discarded(&two("Two(_, b) => b"), "n");
    assert_accepted(&two("Two(a, b) => a + b"));
}

/// Only the core syntax gives a constructor pattern to the core checker.
#[test]
fn a_core_constructor_pattern_finds_the_promised_field() {
    let check = |body: &str| {
        let src = format!(
            "data Shape = Dot | Box(I32, I32, I32) | Line(I32)\nfn main(): I32 = let! n = 5 in match inr[()](inl[I32]((1, (n, 3)))) of {body} end\n"
        );
        type_check_module(&core_module(&src)).map_err(|e| e.error)
    };
    let rest = "| Dot => 0 | Line(x) => x";
    assert_eq!(check(&format!("| Box(a, b, c) => b {rest}")), Ok(()));
    let lost = check(&format!("| Box(a, b, c) => a {rest}"));
    assert!(
        matches!(&lost, Err(TypeError::PromiseLost { binding, origin }) if binding == "b" && origin == "n"),
        "got {lost:?}"
    );
    let discarded = check(&format!("| Box(a, _, c) => a {rest}"));
    assert!(
        matches!(&discarded, Err(TypeError::PromiseDiscarded { origin }) if origin == "n"),
        "got {discarded:?}"
    );
}

/// The part that has the promise is the one that is kept, or the program
/// looks at the value.
#[test]
fn taking_the_promised_part_keeps_the_promise() {
    for body in [
        "(n, 1).0",
        "((n, 1), 2).0.0",
        "let p = (n, 1) in let q = p.0 in q + 1",
        "let! p = (n, 1) in p.0",
        "let (a, b) = (n, 1) in a + b",
        "match n of | 0 => 1 | _ => 2 end",
        // The guard makes this one core `match`.
        "match (n, 1) of | (0, b) if b == 1 => 1 | (_, b) => b end",
    ] {
        assert_accepted(&main_with(&format!("let! n = 5 in {body}")));
    }
    // Taking a pair apart is a use of the pair.
    assert_accepted(&main_with("let! p = (1, 2) in p.1"));
    assert_accepted(&main_with("let! p = (1, 2) in let a = p.1 in 0"));
    assert_accepted(&main_with("let m = 5 in (m, 1).1"));
}

#[test]
fn branches_must_agree_on_a_promised_let() {
    let err = error_of(&main_with(&format!(
        "{S} let t = s in if true then (drop(t); 1) else 0"
    )));
    assert!(
        matches!(&err, TypeError::BranchLinearityMismatchDetailed { var, .. } if var == "t"),
        "got {err:?}"
    );
}

#[test]
fn let_stays_flexible() {
    for body in [
        // The affine promise is unchanged: a plain `let` can drop.
        "let s = String.new@r(\"hi\") in 0",
        "let s = String.new@r(\"hi\") in let t = s in 0",
        "let s = String.new@r(\"hi\") in if true then (drop(s); 1) else 0",
        // A promised value that is used, or dropped on purpose.
        "let! s = String.new@r(\"hi\") in let t = s in (drop(t); 0)",
        "let! s = String.new@r(\"hi\") in let t = s in String.len(t)",
        // What replaces a used value makes no promise.
        "let t = ((let! s = String.new@r(\"hi\") in drop(s)); String.new@r(\"yo\")) in 0",
        "let! s = String.new@r(\"hi\") in let n = String.len(s) in 0",
    ] {
        assert_accepted(&main_with(body));
    }
}

#[test]
fn the_error_says_what_happened_and_what_to_do() {
    let text = error_of(&main_with(&format!("{S} let t = s in 0"))).to_string();
    for part in ["`t`", "`s`", "silently lost", "drop(t)"] {
        assert!(text.contains(part), "{part} is not in: {text}");
    }
}

// --------------------------------------------------------------------------
// Erasure
// --------------------------------------------------------------------------

/// The core parser: the surface path has no `String.concat` yet, and a
/// secret that is only a literal is in the wasm file in any case.
fn core_module(src: &str) -> Module {
    parse_module(src, "t").unwrap_or_else(|e| panic!("parse: {e:?}\n{src}"))
}

/// Compile and run `src`; the result of `main`, and the memory after it.
fn run(src: &str) -> (i32, Vec<u8>) {
    let wasm =
        ephapax_wasm::compile_module(&core_module(src)).unwrap_or_else(|e| panic!("{e:?}\n{src}"));
    let engine = Engine::default();
    let m = wasmtime::Module::new(&engine, &wasm).expect("valid module");
    let mut store = Store::new(&engine, ());
    let mut linker = Linker::new(&engine);
    linker.define_unknown_imports_as_traps(&m).expect("imports");
    let instance: Instance = linker.instantiate(&mut store, &m).expect("instance");
    let main = instance
        .get_typed_func::<(), i32>(&mut store, "main")
        .expect("main");
    let result = main.call(&mut store, ()).expect("main runs");
    let memory = instance.get_memory(&mut store, "memory").expect("memory");
    (result, memory.data(&store).to_vec())
}

fn count(memory: &[u8], text: &str) -> usize {
    memory
        .windows(text.len())
        .filter(|w| *w == text.as_bytes())
        .count()
}

/// A string on the heap: a literal is in the data section, so "TOPSECRET"
/// is built from two parts and exists only at run time.
const JOINED_TEXT: &str = "String.concat(String.new@r(\"TOP\"), String.new@r(\"SECRET\"))";

#[test]
fn region_exit_erases_what_the_region_allocated() {
    let (n, memory) = run(&main_with(&format!(
        "let s = {JOINED_TEXT} in String.len(&s)"
    )));
    assert_eq!(n, 9);
    assert_eq!(count(&memory, "TOPSECRET"), 0);
}

/// `main` with no region, so that only `drop` can erase.
fn unscoped(rest: &str) -> String {
    format!("fn main(): I32 =\n  let! s = String.concat(String.new(\"TOP\"), String.new(\"SECRET\")) in\n  {rest}\n")
}

// The control for these searches of the memory is
// `the_host_erases_after_a_trap` in `erase_at_end_of_life.rs`: a string that
// is still in use at a trap is found.

#[test]
fn drop_erases_the_bytes() {
    for rest in [
        "(drop(s); 1)",
        "let p = (s, 1) in (drop(p); 1)",
        "let p = (1, s) in (drop(p); 1)",
        "let p = (1, 2, s) in (drop(p); 1)",
        "let p = [s] in (drop(p); 1)",
        "let p = inl[I32](s) in (drop(p); 1)",
        "let p = inr[I32](s) in (drop(p); 1)",
        "let p = (1, (s, 2)) in (drop(p); 1)",
    ] {
        let (n, memory) = run(&unscoped(rest));
        assert_eq!(n, 1, "{rest}");
        assert_eq!(count(&memory, "TOPSECRET"), 0, "{rest}");
    }
}

#[test]
fn joining_strings_erases_the_parts() {
    let (n, memory) = run(&unscoped(
        "let! t = String.concat(s, String.new(\"!\")) in let n = String.len(&t) in (drop(t); n)",
    ));
    assert_eq!(n, 10);
    assert_eq!(count(&memory, "TOPSECRET"), 0);
}

#[test]
fn dropping_a_literal_does_not_damage_the_program() {
    // Each call evaluates the same literal, so its bytes must survive.
    let src = "fn f(): I32 =\n  let! s = String.new(\"abc\") in\n  let n = String.len(&s) in\n  (drop(s); n)\n\nfn main(): I32 = f() + f() + f()\n";
    let (n, memory) = run(src);
    assert_eq!(n, 9);
    assert_eq!(count(&memory, "abc"), 1);
}

#[test]
fn a_heap_value_survives_its_region() {
    // The pair is allocated in `r`; later allocations must not reuse it.
    let src = "fn main(): I32 =\n  let p = region r { (40, 2) } in\n  let q = (7, 7) in\n  fst(p) + snd(p)\n";
    assert_eq!(run(src).0, 42);
}

#[test]
fn a_kept_region_is_erased_by_the_enclosing_region() {
    let src = "fn main(): I32 =\n  region a {\n    let p = region b { let s = String.concat(String.new@b(\"TOP\"), String.new@b(\"SECRET\")) in (1, 2) } in\n    fst(p) + snd(p)\n  }\n";
    let (n, memory) = run(src);
    assert_eq!(n, 3);
    assert_eq!(count(&memory, "TOPSECRET"), 0);
}
