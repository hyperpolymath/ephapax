// SPDX-License-Identifier: MPL-2.0
// Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
//! A `match` runs its scrutinee once, takes the first arm that fits, and
//! refuses a missing case. The enumerated tests compare wasm and the
//! interpreter with [`first_fit`], a small matcher of their own.

use ephapax_interp::{Interpreter, Value};
use ephapax_syntax::Module as AstModule;
use wasmtime::{Caller, Engine, Instance, Linker, Module, Store};

/// The program `src`, as `ephapax run` gets it, or the text of its error.
fn load(src: &str) -> Result<AstModule, String> {
    ephapax_driver::load_source(src, "p", None, None)
        .and_then(ephapax_driver::Program::into_merged)
        .map_err(|e| format!("{e:?}"))
}

/// The program in wasm, with the number of calls of `tick` in the store.
/// The call number `n` (from 0) gives `n`.
fn start(module: &AstModule) -> (Store<i32>, Instance) {
    let wasm = ephapax_wasm::compile_module(module).unwrap_or_else(|e| panic!("{e}"));
    let engine = Engine::default();
    let mut linker = Linker::new(&engine);
    linker
        .func_wrap("h", "tick", |mut caller: Caller<'_, i32>| {
            *caller.data_mut() += 1;
            *caller.data() - 1
        })
        .unwrap()
        .func_wrap("env", "print_i32", |_: i32| {})
        .unwrap()
        .func_wrap("env", "print_string", |_: i32, _: i32| {})
        .unwrap();
    let mut store = Store::new(&engine, 0);
    let module = Module::new(&engine, wasm).unwrap();
    let instance = linker.instantiate(&mut store, &module).unwrap();
    (store, instance)
}

/// What `main` gives in wasm and in the interpreter, which must agree.
fn run(src: &str) -> i32 {
    let module = load(src).unwrap_or_else(|e| panic!("{e}\n{src}"));
    let (mut store, instance) = start(&module);
    let main = instance.get_typed_func::<(), i32>(&mut store, "main");
    let wasm = main.unwrap().call(&mut store, ()).unwrap();
    let mut interp = Interpreter::new();
    interp.load_module(&module);
    match interp.call("main", vec![]) {
        Ok(Value::I32(n)) => assert_eq!(n, wasm, "interpreter, wasm\n{src}"),
        other => panic!("{other:?}\n{src}"),
    }
    wasm
}

#[test]
fn the_scrutinee_runs_once() {
    let module = load(
        "extern \"h\" { fn tick(): I32 }
         fn main(): I32 = match tick() of | 5 => 1 | 1 => 2 | 2 => 3 | n => n + 10 end",
    )
    .unwrap();
    let (mut store, instance) = start(&module);
    let main = instance.get_typed_func::<(), i32>(&mut store, "main");
    assert_eq!(main.unwrap().call(&mut store, ()).unwrap(), 10);
    assert_eq!(*store.data(), 1, "calls of `tick`");

    // A scrutinee that uses up a `let!` value.
    let src = "fn eat(s: String@r): I32 = (drop(s); 3)
        fn main(): I32 = region r {
          let! s = String.new@r(\"abc\") in match eat(s) of | 0 => 1 | 1 => 7 | 3 => 2 | _ => 4 end
        }";
    assert_eq!(run(src), 2);
}

#[test]
fn literals_of_each_type() {
    for (ty, one, other) in [
        ("I32", "7", "8"),
        ("I64", "5000000000", "5000000001"),
        ("F32", "1.5f32", "2.5f32"),
        ("F64", "1.5", "2.5"),
        ("Bool", "true", "false"),
    ] {
        let src = format!(
            "fn top(x: {ty}): I32 = match x of | {one} => 1 | _ => 2 end
             fn guarded(x: {ty}): I32 = match x of | {one} if false => 0 | {one} => 1 | _ => 2 end
             fn inside(x: {ty}): I32 = match (x, 3) of | ({one}, 4) => 0 | ({one}, n) => n | _ => 2 end
             fn main(): I32 =
               top({one}) * 100000 + top({other}) * 10000 + guarded({one}) * 1000
               + guarded({other}) * 100 + inside({one}) * 10 + inside({other})"
        );
        assert_eq!(run(&src), 121_232, "{ty}");
    }
    // As `==`: NaN is not equal to a literal, and -0.0 is equal to 0.0.
    let src = "fn f(x: F64): I32 = match x of | 0.0 => 1 | _ => 2 end
        fn main(): I32 = f(0.0 / 0.0) * 10 + f(0.0 * (0.0 - 1.0))";
    assert_eq!(run(src), 21);
}

#[test]
fn errors() {
    let data = "data C = A | B(I32)\ndata D = X | Y\n";
    for (ty, arms, want) in [
        // These gave `()` for each value without an arm.
        ("I32", "| 0 => () | 1 => ()", "NonExhaustiveMatch"),
        ("Bool", "| true => ()", "NonExhaustiveMatch"),
        (
            "(I32, Bool)",
            "| (0, _) => () | (_, true) => ()",
            "NonExhaustiveMatch",
        ),
        ("I32", "| true => () | _ => ()", "TypeMismatch"),
        ("I32", "| _ => () | true => ()", "TypeMismatch"),
        // These arms took each value, as `_` does.
        (
            "C",
            "| A => () | 5 => ()",
            "constructors, a name or `_`, not a literal",
        ),
        (
            "C",
            "| A => () | () => ()",
            "constructors, a name or `_`, not a literal",
        ),
        (
            "C",
            "| A => () | (x, y) => ()",
            "constructors, a name or `_`, not a pair",
        ),
        // This one stood for `B`.
        ("C", "| A => () | Y => ()", "`Y` is a constructor of `D`"),
        (
            "(C, I32)",
            "| (A, 1) => () | _ => ()",
            "`A` inside another pattern",
        ),
    ] {
        let src = format!("{data}fn f(x: {ty}): () = match x of {arms} end\nfn main(): I32 = 1");
        // The text for a user, and the name of the error.
        let error = ephapax_driver::load_source(&src, "p", None, None)
            .and_then(ephapax_driver::Program::into_merged)
            .map(|_| ())
            .map_err(|e| format!("{e} {e:?}"))
            .expect_err(&src);
        assert!(error.contains(want), "{src}\n{error}");
    }
}

type Fit<V> = Box<dyn Fn(&V) -> Option<i32>>;

/// One pattern: its text, the expression that reads what it binds, and
/// what that expression gives for a value (`None`: the pattern does not
/// fit).
struct Pat<V> {
    text: String,
    reads: String,
    fits: Fit<V>,
}

/// The value of a `match` with `arms`: the arm number `i` gives
/// `100 * (i + 1)` and what it reads.
fn first_fit<V>(arms: &[&Pat<V>], value: &V) -> Option<i32> {
    let mut results = arms.iter().map(|arm| (arm.fits)(value)).zip(1..);
    results.find_map(|(fit, i)| Some(fit? + 100 * i))
}

/// Each list of 1, 2 or 3 patterns: the ones that cover all `values` give
/// the value of [`first_fit`], and the other ones are refused. `values`
/// has `(value, call)`, where `call` is an argument for the parameter of
/// type `ty`.
fn enumerate<V>(ty: &str, data: &str, pats: &[Pat<V>], values: &[(V, &str)]) -> (usize, usize) {
    let mut lists: Vec<Vec<&Pat<V>>> = vec![vec![]];
    let mut all = Vec::new();
    for _ in 0..3 {
        lists = lists
            .iter()
            .flat_map(|l| pats.iter().map(|p| l.iter().copied().chain([p]).collect()))
            .collect();
        all.extend(lists.iter().cloned());
    }
    let mut accepted = Vec::new();
    let (mut taken, mut refused) = (0, 0);
    for (n, arms) in all.iter().enumerate() {
        let text: String = (arms.iter().zip(1..))
            .map(|(p, i)| format!(" | {} => {} + {}", p.text, 100 * i, p.reads))
            .collect();
        let function = format!("fn f{n}(v: {ty}): I32 = match v of{text} end\n");
        let want: Option<Vec<i32>> = values.iter().map(|(v, _)| first_fit(arms, v)).collect();
        if let Some(want) = want {
            taken += 1;
            let calls = values.iter().map(|(_, arg)| format!("f{n}({arg})"));
            accepted.push((function, calls.zip(want).collect()));
        } else {
            refused += 1;
            let error = load(&format!("{data}{function}fn main(): I32 = 1")).expect_err(&function);
            assert!(error.contains("NonExhaustive"), "{function}{error}");
        }
    }
    for some in accepted.chunks(20) {
        check(data, some);
    }
    (taken, refused)
}

/// Run each call of each function of one module: `(function, [(call,
/// wanted value)])`.
fn check(data: &str, functions: &[(String, Vec<(String, i32)>)]) {
    let calls: Vec<_> = functions.iter().flat_map(|(_, calls)| calls).collect();
    let mut src = data.to_string();
    src.extend(functions.iter().map(|(text, _)| text.as_str()));
    for (n, (call, _)) in calls.iter().enumerate() {
        src += &format!("fn c{n}(): I32 = {call}\n");
    }
    src += "fn main(): I32 = 1";
    let module = load(&src).unwrap_or_else(|e| panic!("{e}\n{src}"));
    let (mut store, instance) = start(&module);
    let mut interp = Interpreter::new();
    interp.load_module(&module);
    for (n, (call, want)) in calls.iter().enumerate() {
        let name = format!("c{n}");
        let f = instance.get_typed_func::<(), i32>(&mut store, &name);
        let got = f.unwrap().call(&mut store, ()).unwrap();
        assert_eq!(got, *want, "wasm: {call}\n{src}");
        match interp.call(&name, vec![]) {
            Ok(Value::I32(got)) => assert_eq!(got, *want, "interpreter: {call}\n{src}"),
            other => panic!("{other:?}: {call}\n{src}"),
        }
    }
}

#[test]
fn each_short_match_on_a_pair() {
    type Column = Vec<(&'static str, &'static str, fn(i32) -> Option<i32>)>;
    let first: Column = vec![
        ("0", "0", |a| (a == 0).then_some(0)),
        ("1", "0", |a| (a == 1).then_some(0)),
        ("x", "x", Some),
    ];
    let second: Column = vec![
        ("true", "0", |b| (b == 1).then_some(0)),
        ("false", "0", |b| (b == 0).then_some(0)),
        ("y", "(if y then 10 else 0)", |b| Some(10 * b)),
    ];
    let mut pats: Vec<Pat<(i32, i32)>> = vec![Pat {
        text: "_".into(),
        reads: "0".into(),
        fits: Box::new(|_| Some(0)),
    }];
    for (left, reads_left, f) in first {
        for (right, reads_right, g) in &second {
            let g = *g;
            pats.push(Pat {
                text: format!("({left}, {right})"),
                reads: format!("{reads_left} + {reads_right}"),
                fits: Box::new(move |v| Some(f(v.0)? + g(v.1)?)),
            });
        }
    }
    // 2 stands for each I32 that is not a literal of a pattern.
    let values = [
        ((0, 0), "(0, false)"),
        ((0, 1), "(0, true)"),
        ((1, 0), "(1, false)"),
        ((1, 1), "(1, true)"),
        ((2, 0), "(2, false)"),
        ((2, 1), "(2, true)"),
    ];
    let (taken, refused) = enumerate("(I32, Bool)", "", &pats, &values);
    assert_eq!(taken + refused, 10 + 100 + 1000);
    assert!(taken > 300 && refused > 300, "{taken} {refused}");
}

#[test]
fn each_short_match_on_a_data_type() {
    // A value is the number of its constructor, and its field.
    type V = (i32, i32);
    let pat = |text: &str, reads: &str, fits: fn(&V) -> Option<i32>| Pat {
        text: text.into(),
        reads: reads.into(),
        fits: Box::new(fits),
    };
    let pats = [
        pat("_", "0", |_| Some(0)),
        pat("A", "0", |v| (v.0 == 0).then_some(0)),
        pat("B(0)", "0", |v| (*v == (1, 0)).then_some(0)),
        pat("B(n)", "n", |v| (v.0 == 1).then_some(v.1)),
        pat("K", "0", |v| (v.0 == 2).then_some(0)),
    ];
    let values = [
        ((0, 0), "A"),
        ((1, 0), "B(0)"),
        ((1, 7), "B(7)"),
        ((2, 0), "K"),
    ];
    let (taken, refused) = enumerate("C", "data C = A | B(I32) | K\n", &pats, &values);
    assert_eq!(taken + refused, 5 + 25 + 125);
    assert!(taken > 50 && refused > 50, "{taken} {refused}");
}
