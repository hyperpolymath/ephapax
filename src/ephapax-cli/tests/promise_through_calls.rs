// SPDX-License-Identifier: MPL-2.0
// Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

//! A `let!` value that goes through a function call or into `copy` keeps its
//! promise. The rule is that of `formal/Promise.v`; the differential test in
//! `ephapax-typing` compares small programs with it. These tests have what
//! that comparison does not reach: named functions, several parameters,
//! recursion, type parameters, `extern` functions and imports.

use ephapax_desugar::desugar;
use ephapax_parser::parse_surface_module;
use ephapax_typing::{
    type_check_module, type_check_module_with_registry, ModuleRegistry, TypeError,
};

fn check(src: &str) -> Result<(), TypeError> {
    let surface = parse_surface_module(src, "t").unwrap_or_else(|e| panic!("{e:?}\n{src}"));
    let core = desugar(&surface).unwrap_or_else(|e| panic!("{e:?}\n{src}"));
    type_check_module(&core).map_err(|e| e.error)
}

#[track_caller]
fn accepted(src: &str) {
    if let Err(e) = check(src) {
        panic!("rejected: {e}\n{src}");
    }
}

/// `want` is the name of the error and the binding whose value would be lost.
#[track_caller]
fn rejected(src: &str, want: (&str, &str)) {
    use TypeError::*;
    let got = match check(src) {
        Ok(()) => panic!("accepted, want {want:?}\n{src}"),
        Err(PromiseCopied { origin }) => ("copied", origin),
        Err(PromiseNotKept { origin, .. }) => ("not kept", origin),
        Err(PromiseToUnknown { origin }) => ("unknown", origin),
        Err(PromiseHidden { origin }) => ("hidden", origin),
        Err(PromiseLost { origin, .. }) => ("lost", origin),
        Err(PromiseDiscarded { origin }) => ("discarded", origin),
        Err(e) => panic!("want {want:?}, got {e:?}\n{src}"),
    };
    assert_eq!((got.0, got.1.as_str()), want, "{src}");
}

#[test]
fn copy_of_a_promised_value() {
    rejected(
        "fn main(): I32 = let! a = 1 in let p = copy(a) in 2",
        ("copied", "a"),
    );
    rejected(
        "fn main(): I32 = let! a = 1 in let b = a in copy(b).0",
        ("copied", "a"),
    );
    accepted("fn main(): I32 = let a = 1 in copy(a).0");
    accepted("fn main(): I32 = let! p = copy(1) in p.0");
}

#[test]
fn a_function_must_use_the_argument_exactly_once() {
    let main = "fn main(): I32 = let! a = 1 in f(a)";
    for ignores in [
        "fn f(x: I32): I32 = 2",
        "fn f(x: I32): I32 = if true then x else 2",
        "fn f(x: I32): I32 = x + x",
        "fn f(x: I32): I32 = let y = x in 2",
        "fn g(x: I32): I32 = 2\nfn f(x: I32): I32 = g(x)",
    ] {
        rejected(&format!("{ignores}\n{main}"), ("not kept", "a"));
        // The same function is fine for a value with no promise.
        accepted(&format!("{ignores}\nfn main(): I32 = let a = 1 in f(a)"));
    }
    for uses in [
        "fn f(x: I32): I32 = x",
        "fn f(x: I32): I32 = x + 1",
        "fn f(x: I32): I32 = if true then x else x + 2",
        "fn f(x: I32): I32 = let y = x in y",
        // The order of the declarations does not matter.
        "fn f(x: I32): I32 = g(x)\nfn g(x: I32): I32 = x * 2",
    ] {
        accepted(&format!("{uses}\n{main}"));
    }
}

#[test]
fn a_promise_comes_back_out_of_a_call() {
    let id = "fn id(x: I32): I32 = x\nfn main(): I32 = let! a = 1 in";
    rejected(&format!("{id} let b = id(a) in 2"), ("lost", "a"));
    accepted(&format!("{id} let b = id(a) in b"));
    accepted(&format!("{id} let b = id(a) + 1 in 2"));

    // Only the argument that is in the result.
    let first = "fn first(x: I32, y: I32): (I32, I32) = (x, y + 1)\nfn main(): I32 =";
    rejected(
        &format!("{first} let! a = 1 in first(a, 2).1"),
        ("discarded", "a"),
    );
    accepted(&format!("{first} let! a = 1 in first(a, 2).0"));
    accepted(&format!("{first} let! a = 1 in let p = first(2, a) in 3"));
}

#[test]
fn a_promise_that_a_function_makes_itself() {
    let make = "fn make(): I32 = let! a = 1 in a\nfn main(): I32 =";
    rejected(&format!("{make} let b = make() in 2"), ("lost", "make()"));
    accepted(&format!("{make} let b = make() in b"));
    accepted("fn make(): I32 = let a = 1 in a\nfn main(): I32 = let b = make() in 2");
    // The 8-node program that the differential test is too small for.
    rejected(
        "fn main(): I32 = region r { let s = (fn(n: I32) -> let! x = String.new@r(\"a\") in x)(1) in 1 }",
        ("lost", "x"),
    );
}

#[test]
fn a_function_with_some_of_its_arguments_holds_their_promises() {
    let add = "fn add(x: I32, y: I32): I32 = x + y\nfn main(): I32 = let! a = 1 in";
    rejected(&format!("{add} let g = add(a) in 2"), ("lost", "a"));
    accepted(&format!("{add} let g = add(a) in g(2)"));
    let twice = check(&format!("{add} let g = add(a) in g(2) + g(3)"));
    assert!(
        matches!(twice, Err(TypeError::LinearVariableReused(_))),
        "{twice:?}"
    );
}

/// Two calls of such a function would use the string twice.
#[test]
fn a_function_cannot_hold_a_string_that_has_no_promise() {
    let f = "fn f(s: String@r, n: I32): I32 = String.len(s) + n\n\
        fn three(s: String@r, n: I32, m: I32): I32 = String.len(s) + n + m\n\
        fn pair(p: (I32, String@r), n: I32): I32 = let (a, s) = p in String.len(s) + a + n\n\
        extern \"env\" { fn ext(s: String@r, n: I32): I32 }\n";
    let main = |body: &str| format!("{f}fn main(): I32 = region r {{ {body} }}");
    let s = "let s = String.new@r(\"a\") in";
    for body in [
        "let g = f(s) in g(1) + g(2)",
        "let g = f(s) in g(1)",
        "let g = three(s, 1) in g(1) + g(2)",
        "let g = three(s) in g(1)(2)",
        "let g = pair((1, s)) in g(1) + g(2)",
        "let g = ext(s) in g(1) + g(2)",
        "let g = (if true then f(s) else f(s)) in g(1) + g(2)",
        "let h = f in let g = h(s) in g(1) + g(2)",
        "(fn(h: I32 -> I32) -> h(1) + h(2))(f(s))",
        "let p = (f(s), 1) in p.0(1) + p.0(2)",
    ] {
        let got = check(&main(&format!("{s} {body}")));
        assert!(
            matches!(got, Err(TypeError::LinearArgumentHeld(_))),
            "{body}: {got:?}"
        );
    }
    for body in [
        "f(s, 1)",
        "f(s)(1)",
        "three(s)(1)(2)",
        "three(s, 1)(2)",
        "ext(s, 1)",
        "pair((1, s), 2)",
    ] {
        accepted(&main(&format!("{s} {body}")));
    }
    // With `let!` the function is a value to use once, too.
    let s = "let! s = String.new@r(\"a\") in";
    accepted(&main(&format!("{s} let g = f(s) in g(1)")));
    let twice = check(&main(&format!("{s} let g = f(s) in g(1) + g(2)")));
    assert!(
        matches!(twice, Err(TypeError::LinearVariableReused(_))),
        "{twice:?}"
    );
}

#[test]
fn functions_that_call_themselves_or_each_other() {
    accepted(
        "fn down(n: I32, x: I32): I32 = if n == 0 then x else down(n - 1, x)\n\
         fn main(): I32 = let! a = 1 in down(3, a)",
    );
    rejected(
        "fn down(n: I32, x: I32): I32 = if n == 0 then 0 else down(n - 1, x)\n\
         fn main(): I32 = let! a = 1 in down(3, a)",
        ("not kept", "a"),
    );
    rejected(
        "fn p(n: I32, x: I32): I32 = if n == 0 then x else q(n - 1, x)\n\
         fn q(n: I32, x: I32): I32 = if n == 0 then 7 else p(n - 1, x)\n\
         fn main(): I32 = let! a = 1 in p(3, a)",
        ("not kept", "a"),
    );
}

#[test]
fn promises_inside_recursive_data() {
    let list = "data L = Nil | Cons(I32, L)\n\
        fn sum(l: L): I32 = match l of | Nil => 0 | Cons(h, t) => h + sum(t) end\n\
        fn tail(l: L): I32 = match l of | Nil => 0 | Cons(h, t) => sum(t) end\n\
        fn app(a: L, b: L): L = match a of | Nil => b | Cons(h, t) => Cons(h, app(t, b)) end\n\
        fn main(): I32 = let! a = 1 in";
    accepted(&format!("{list} sum(Cons(a, Nil))"));
    accepted(&format!("{list} sum(Cons(2, Cons(3, Cons(a, Nil))))"));
    accepted(&format!("{list} sum(app(Cons(2, Cons(a, Nil)), Nil))"));
    rejected(&format!("{list} tail(Cons(a, Nil))"), ("not kept", "a"));
    rejected(
        &format!("{list} let l = app(Cons(2, Cons(a, Nil)), Nil) in 2"),
        ("lost", "a"),
    );
}

#[test]
fn a_promised_unit_value_inside_recursive_data() {
    let list = "data L = Nil | Cons((), L)\n\
        fn len(l: L): I32 = match l of | Nil => 0 | Cons(h, t) => 1 + len(t) end\n\
        fn main(): I32 = let! u = () in";
    rejected(&format!("{list} len(Cons(u, Nil))"), ("not kept", "u"));
    rejected(
        &format!("{list} len(Cons((), Cons(u, Nil)))"),
        ("not kept", "u"),
    );
}

#[test]
fn a_type_parameter_passes_every_part_on() {
    let id = "fn id<T>(x: T): T = x\nfn main(): I32 = let! a = 1 in";
    accepted(&format!("{id} id(a)"));
    accepted(&format!("{id} id((a, 2)).0"));
    rejected(&format!("{id} id((a, 2)).1"), ("discarded", "a"));
    rejected(&format!("{id} let b = id((a, 2)) in 3"), ("lost", "a"));
}

#[test]
fn a_function_that_is_known_by_its_type_only() {
    let call = "fn call(f: I32 -> I32): I32 = let! a = 1 in f(a)\nfn main(): I32 = 0";
    rejected(call, ("unknown", "a"));
    let apply = "fn apply(f: I32 -> I32): I32 = f(1)\nfn main(): I32 =";
    accepted(&format!("{apply} apply(fn(x: I32) -> 2)"));
    rejected(
        &format!("{apply} apply(fn(x: I32) -> let! a = x in a)"),
        ("hidden", "a"),
    );
    // Bound with `let`, it is known.
    accepted("fn main(): I32 = let! a = 1 in let f = fn(x: I32) -> x in f(a)");
    rejected(
        "fn main(): I32 = let! a = 1 in let f = fn(x: I32) -> 2 in f(a)",
        ("not kept", "a"),
    );
}

#[test]
fn an_extern_function_takes_over_what_it_gets() {
    accepted(
        "extern \"c\" { fn close(fd: I32, how: I32): I32 }\n\
         fn main(): I32 = let! a = 1 in close(a, 0)",
    );
}

#[test]
fn an_imported_function_is_known_by_its_body() {
    let core = |src: &str| {
        let surface = parse_surface_module(src, "t").unwrap_or_else(|e| panic!("{e:?}\n{src}"));
        desugar(&surface).unwrap_or_else(|e| panic!("{e:?}\n{src}"))
    };
    let mut registry = ModuleRegistry::new();
    let lib = "module lib\npub fn id(x: I32): I32 = x\npub fn zero(x: I32): I32 = 0";
    type_check_module_with_registry(&core(lib), &mut registry).expect("lib");
    let mut check = |import: &str, call: &str| {
        let src = format!("module app\n{import}\nfn main(): I32 = let! a = 1 in {call}");
        type_check_module_with_registry(&core(&src), &mut registry).map_err(|e| e.error)
    };
    for import in ["import lib", "import lib (id, zero)"] {
        assert_eq!(check(import, "id(a)"), Ok(()));
        let lost = check(import, "zero(a)");
        assert!(
            matches!(lost, Err(TypeError::PromiseNotKept { .. })),
            "{lost:?}"
        );
    }
}

/// The search for what a function does has to end. The binder of a `case` or
/// a `match` makes a promise of its own, a new one at each check of the body.
#[test]
fn a_recursive_function_that_gives_back_a_binder() {
    let programs = [
        "fn f(s: String@r, n: I32): String@r = match s of | x => if n == 0 then x else f(x, n - 1) end",
        "fn f(s: String@r + String@r, n: I32): String@r = case s of inl(x) -> if n == 0 then x else f(inl[String@r](x), n - 1) inr(y) -> y end",
        "fn f(s: (String@r, I32), n: I32): String@r = match s of | (x, y) => if n == 0 then x else f((x, y), n - 1) end",
        "fn f(s: String@r, n: I32): String@r = match s of | x => if n == 0 then x else g(x, n - 1) end\nfn g(s: String@r, n: I32): String@r = match s of | x => if n == 0 then x else f(x, n - 1) end",
    ];
    for src in programs {
        let core =
            ephapax_parser::parse_module(src, "t").unwrap_or_else(|e| panic!("{e:?}\n{src}"));
        let (done, result) = std::sync::mpsc::channel();
        std::thread::spawn(move || done.send(type_check_module(&core).map_err(|e| e.error)));
        let wait = std::time::Duration::from_secs(60);
        assert_eq!(result.recv_timeout(wait), Ok(Ok(())), "{src}");
        accepted(src);
    }
}

/// The result of a function that is known by its type only can hold any one
/// of its arguments, so it holds the promises of all of them.
#[test]
fn an_unknown_function_gives_back_any_of_its_arguments() {
    let relay = |call: &str| {
        format!(
            "fn relay(f: String@r -> String@r -> String@r, a: String@r, b: String@r): String@r = \
             {call}\n\
             fn first(x: String@r, y: String@r): String@r = let _ = drop(y) in x\n\
             fn second(x: String@r, y: String@r): String@r = let _ = drop(x) in y\n"
        )
    };
    for call in ["f(a, b)", "f(a)(b)", "let g = f(a) in g(b)"] {
        for f in ["first", "second"] {
            for (a, b) in [("let!", "let"), ("let", "let!"), ("let!", "let!")] {
                let main = |body: &str| {
                    format!(
                        "{}fn main(): I32 = region r {{ {a} a = String.new@r(\"a\") in \
                         {b} b = String.new@r(\"b\") in {body} }}",
                        relay(call)
                    )
                };
                let lost = check(&main(&format!("let c = relay({f}, a, b) in 1")));
                assert!(
                    matches!(lost, Err(TypeError::PromiseLost { .. })),
                    "{call}, {f}, {a}, {b}: {lost:?}"
                );
                accepted(&main(&format!("String.len(relay({f}, a, b))")));
            }
        }
    }
}

/// The marks of a constant can be known only after a constant that uses it
/// was checked.
#[test]
fn a_constant_that_names_a_constant() {
    accepted(
        "fn make(): I32 -> I32 = fn(x: I32) -> x\n\
         let f = make()\n\
         let g = f\n\
         let h = g\n\
         fn main(): I32 = let! a = 1 in h(a)",
    );
    let lost = check(
        "fn make(): I32 -> I32 = fn(x: I32) -> 1\n\
         let f = make()\n\
         let g = f\n\
         fn main(): I32 = let! a = 1 in g(a)",
    );
    assert!(
        matches!(lost, Err(TypeError::PromiseNotKept { .. })),
        "{lost:?}"
    );
}

/// Whatever an unknown function gives back, a string that it used up cannot
/// be in a number. It can be in a function.
#[test]
fn an_unknown_function_gives_back_a_string_where_there_is_room() {
    let main = |functions: &str, body: &str| {
        format!(
            "fn h(s: String@r, x: I32): I32 = String.len(s) + x\n{functions}\n\
             fn main(): I32 = region r {{ let! s = String.new@r(\"x\") in {body} }}"
        )
    };
    let run = "fn run(f: String@r -> I32 -> I32, s: String@r): I32 = f(s, 0)";
    let drops = "fn(t: String@r) -> (drop(t); fn(i: I32) -> i)";
    accepted(&main(run, &format!("let n = run({drops}, s) in 0")));

    // `f` can put `h(s)` in the pair.
    let hides = "fn(t: String@r) -> (h(t), 1)";
    let run = |rest: &str| {
        format!(
            "fn run(f: String@r -> (I32 -> I32, I32), s: String@r): I32 = let p = f(s) in {rest}"
        )
    };
    let call = format!("run({hides}, s)");
    rejected(&main(&run("p.1"), &call), ("discarded", "s"));
    rejected(&main(&run("0"), &call), ("lost", "s"));
    accepted(&main(&run("p.0(1)"), &call));

    // A number that a function holds can be in a number.
    rejected(
        "fn add(x: I32, y: I32): I32 = x + y\n\
         fn other(x: I32, y: I32): I32 = y + x\n\
         fn main(): I32 = let! a = 1 in let! b = 2 in \
         let n = (if true then add(a) else other(a))(b) in 0",
        ("unknown", "b"),
    );
}

/// The marks of `make` are not known when the constant is checked first.
#[test]
fn a_constant_that_calls_the_result_of_a_function() {
    let make = "fn make(): I32 -> I32 = fn(x: I32) -> x";
    let result = "let result = let f = make() in let! a = 1 in f(a)";
    accepted(&format!("{make}\n{result}\nfn main(): I32 = result"));
    accepted(&format!("{result}\n{make}\nfn main(): I32 = result"));
    // A constant and a function that need `result` first.
    accepted(&format!(
        "{make}\n{result}\nlet next = result + 1\n\
         let lent = (let b = &result in 1)\nfn main(): I32 = next + lent"
    ));
    let loses = "fn make(): I32 -> I32 = fn(x: I32) -> 2";
    rejected(
        &format!("{loses}\n{result}\nlet next = result\nfn main(): I32 = next"),
        ("not kept", "a"),
    );
}

/// Each lambda more doubled the time.
#[test]
fn many_lambdas_inside_each_other() {
    let nested = |last: &str| {
        let params: String = (0..60).map(|i| format!("fn(v{i}: I32) -> ")).collect();
        format!("fn main(): I32 = let f = {params}{last} in 0")
    };
    accepted(&nested("v0"));
    accepted(&nested("v59"));
    assert!(check(&nested("true + 1")).is_err());
}

/// The places of `x` in the result of `f` are the same two in each round,
/// in another order. The search for the marks never ended.
#[test]
fn a_recursive_function_that_swaps_its_result() {
    let src = "fn swap(p: (I32, I32)): (I32, I32) = match p of | (a, b) => (b, a) end\n\
        fn f(n: I32, x: I32): (I32, I32) = if n > 0 then swap(f(n - 1, x)) else (x, 0)\n\
        fn main(): I32 = let! a = 1 in";
    let (done, result) = std::sync::mpsc::channel();
    let all = format!("{src} match f(1, a) of | (p, q) => p + q end");
    std::thread::spawn(move || done.send(check(&all)));
    let wait = std::time::Duration::from_secs(60);
    assert_eq!(result.recv_timeout(wait), Ok(Ok(())));
    rejected(&format!("{src} f(1, a).0"), ("discarded", "a"));
}

/// A name that a pattern binds is strict in the function only.
#[test]
fn a_function_that_gives_back_a_name_of_a_pattern() {
    let check = |src: &str| {
        let core = ephapax_parser::parse_module(src, "t").unwrap_or_else(|e| panic!("{e:?}"));
        type_check_module(&core).map_err(|e| e.error)
    };
    let f = "fn f(s: String@r): String@r = match s of | x => x end\n\
             fn main(): I32 = region r {";
    let new = "String.new@r(\"a\")";
    assert_eq!(check(&format!("{f} let t = f({new}) in 0 }}")), Ok(()));
    let lost = check(&format!("{f} let! u = {new} in let t = f(u) in 0 }}"));
    assert!(
        matches!(lost, Err(TypeError::PromiseLost { .. })),
        "{lost:?}"
    );
}

#[test]
fn a_promised_unit_value_in_a_pair() {
    let main = "fn main(): () = let! u = () in id((u, 1)).0";
    accepted(&format!("fn id(p: ((), I32)): ((), I32) = p\n{main}"));
    rejected(
        &format!("fn id(p: ((), I32)): ((), I32) = ((), p.1)\n{main}"),
        ("not kept", "u"),
    );
}
