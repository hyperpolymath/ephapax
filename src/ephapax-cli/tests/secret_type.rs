// SPDX-License-Identifier: MPL-2.0
// Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
//! The rules of the type `Secret` (docs/specs/SECRET-TYPE-PROPOSAL.adoc,
//! step 1), through `ephapax check`, so with the text that a programmer
//! sees. No program with a secret can run yet: one that follows the rules
//! gets the error [`ephapax_wasm::NOT_RUNNABLE_YET`] and no other.

use std::path::Path;
use std::process::Command;

const VAULT: &str = "extern \"vault\" {
  fn key(): Secret@r
  fn text(): String@r
  fn sign(k: &Secret@r): I32
  fn show(s: &String@r): I32
}
data Card = Card(Secret@r, I32)
data Maybe(a) = Nothing | Just(a)
data Keys = End | More(Secret@r, Keys)
type Key = Secret@r
";

/// The output of `ephapax <args>` on a file with the text `src`.
fn output(args: &[&str], src: &str) -> String {
    let dir = tempfile::tempdir().expect("tempdir");
    let file = dir.path().join("p.eph");
    std::fs::write(&file, src).expect("write");
    run(args, &file)
}

fn run(args: &[&str], file: &Path) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_ephapax"))
        .args(args)
        .arg(file)
        .output()
        .expect("ephapax runs");
    assert!(!out.status.success(), "{args:?} accepts {file:?}");
    [out.stdout, out.stderr]
        .map(|b| String::from_utf8_lossy(&b).into_owned())
        .concat()
}

/// Each of `cases`, `(declarations, text)`: `ephapax check` of the
/// declarations after [`VAULT`] says the text. A case that says it wants
/// another text also fails if the program follows the rules.
fn check_says<D: AsRef<str>>(cases: impl IntoIterator<Item = (D, &'static str)>) {
    let mut wrong = String::new();
    for (decls, want) in cases {
        let decls = decls.as_ref();
        let got = output(&["check"], &format!("{VAULT}{decls}"));
        let follows = got.contains(FOLLOWS_THE_RULES);
        if !got.contains(want) || follows != (want == FOLLOWS_THE_RULES) {
            wrong += &format!("{decls}\nwant: {want}\ngot: {got}\n");
        }
    }
    assert!(wrong.is_empty(), "{wrong}");
}

/// [`check_says`] for the body of `main`, in the region `r`.
fn body_says<B: AsRef<str>>(cases: impl IntoIterator<Item = (B, &'static str)>) {
    let main = |body: &str| format!("fn main(): I32 = region r {{ {body} }}");
    check_says(cases.into_iter().map(|(b, want)| (main(b.as_ref()), want)));
}

const FOLLOWS_THE_RULES: &str = ephapax_wasm::NOT_RUNNABLE_YET;

#[test]
fn a_program_that_erases_or_hands_on_each_secret_follows_the_rules() {
    let bodies = [
        "let! k = key() in let n = sign(&k) in (Secret.erase(k); n)",
        "let! k = key() in let n = sign(&k) in (drop(k); n)",
        "let! k: Secret@r = key() in (Secret.erase(k); 1)",
        "(Secret.erase(key()); 1)",
        "let! a = key() in let! b = key() in let same = Secret.eq(&a, &b) in
           (Secret.erase(a); Secret.erase(b); if same then 1 else 0)",
        "let! k = key() in if true then (Secret.erase(k); 1) else (Secret.erase(k); 2)",
        // In other values.
        "let! c = Card(key(), 1) in match c of | Card(k, n) => (Secret.erase(k); n) end",
        "match Card(key(), 1) of | Card(k, n) => (Secret.erase(k); n) end",
        "let! c = Card(key(), 1) in (drop(c); 1)",
        "let! l = [key(), key()] in (drop(l); 1)",
        "let (k, n) = (key(), 1) in (Secret.erase(k); n)",
        "let! p = (key(), 1) in let (k, n) = p in (Secret.erase(k); n)",
        "let! o = Just(key()) in match o of | Nothing => 0 | Just(k) => (Secret.erase(k); 1) end",
        // A region gives it to the one around it.
        "let! k = region s { key() } in (Secret.erase(k); 1)",
        // A function that makes one.
        "let f = fn(x: I32) -> key() in let! k = f(1) in (Secret.erase(k); 1)",
        // Any `let` can hold a borrow, or what is not secret.
        "let! k = key() in let b = &k in let n = sign(b) in (Secret.erase(k); n)",
    ];
    body_says(bodies.map(|body| (body, FOLLOWS_THE_RULES)));
    let programs = [
        "fn finish(k: Secret@r): I32 = (Secret.erase(k); 1)
         fn main(): I32 = region r { let! k = key() in finish(k) }",
        "fn wipe(l: Keys): I32 = match l of | End => 0
           | More(k, rest) => (Secret.erase(k); wipe(rest)) end
         fn main(): I32 = region r { wipe(More(key(), End)) }",
        "fn hand(k: Secret@r): Secret@r = k
         fn main(): I32 = region r { let! k = hand(key()) in (Secret.erase(k); 1) }",
        "fn id<T>(x: T): T = x
         fn main(): I32 = region r { let! k = id(key()) in (Secret.erase(k); 1) }",
        // A generic function can have a plain `let` for other types.
        "fn twice<T>(x: T): T = let y = x in y
         fn main(): I32 = region r { let! k = key() in (Secret.erase(k); twice(1)) }",
    ];
    check_says(programs.map(|decls| (decls, FOLLOWS_THE_RULES)));
}

#[test]
fn a_secret_is_not_lost() {
    let let_bang = "so bind it with `let!`, not `let`";
    let thrown = "thrown away here";
    let left = "still there at the end of its scope";
    body_says([
        ("let k = key() in sign(&k)", let_bang),
        ("let k = key() in (Secret.erase(k); 1)", let_bang),
        ("let k: Secret@r = key() in 1", let_bang),
        ("let l = [key(), key()] in 1", let_bang),
        ("let p = (1, key()) in 1", let_bang),
        ("let c = Card(key(), 1) in 1", let_bang),
        ("let o = Just(key()) in 1", let_bang),
        ("let _ = key() in 1", thrown),
        ("(key(); 1)", thrown),
        ("((key(), 1); 1)", thrown),
        ("match Card(key(), 1) of | Card(_, n) => n end", thrown),
        ("match key() of | _ => 1 end", thrown),
        ("let l = More(key(), End) in 1", let_bang),
        ("let r = { a = key(), b = 1 } in 1", let_bang),
        (
            "let! k = key() in let b = &k in (Secret.erase(k); sign(b))",
            "dropped or moved away",
        ),
        ("sign(&key())", "lends a secret that has no name"),
        ("let! k = key() in sign(&k)", left),
        ("let! k = key() in 1", left),
        ("let! _ = key() in 1", left),
        ("match Card(key(), 1) of | Card(k, n) => n end", left),
        ("match key() of | k => 1 end", let_bang),
        ("match key() of | _ => 1 | _ => 2 end", thrown),
        ("match (key(), 1) of | _ => 1 end", thrown),
        ("match (key(), 1) of | (_, 1) => 1 end", thrown),
        (
            "match key() of | \"x\" => 1 end",
            "String literal must be allocated",
        ),
        ("match Just(key()) of | Nothing => 0 | o => 1 end", ""),
        ("match Just(key()) of | Nothing => 0 | Just(_) => 1 end", ""),
        ("match Just(key()) of | Nothing => 0 | Just(k) => 1 end", ""),
        (
            "match Just(key()) of | Nothing => 0
               | Just(k) => if true then (Secret.erase(k); 1) else 2 end",
            "",
        ),
        (
            "match Just(key()) of | Nothing => 0 | Just(k) => let j = k in 1 end",
            "",
        ),
        (
            "match Card(key(), 1) of | Card(k, n) => if true then (Secret.erase(k); 1) else n end",
            "",
        ),
        (
            "let! k = key() in let f = fn(x: I32) -> sign(&k) in f(1)",
            left,
        ),
        (
            "let! k = key() in let! f = fn(x: I32) -> (Secret.erase(k); x) in f(1)",
            "",
        ),
        ("let (k, n) = (key(), 1) in n", left),
        ("let f = fn(k: Secret@r) -> 1 in f(key())", left),
        (
            "let! k = key() in if true then (Secret.erase(k); 1) else 2",
            "consumed in then-branch but not consumed in else-branch",
        ),
        ("let p = fst((1, key())) in 1", "would discard"),
        (
            "let! k = [key(), key()][0] in (drop(k); 1)",
            "would discard",
        ),
        (
            "let! k = key() in let f = fn(x: I32) -> (Secret.erase(k); x) in f(1)",
            "Closure consumes captured",
        ),
        (
            "let! k = key() in (Secret.erase(k); sign(&k))",
            "dropped or moved away",
        ),
        (
            "let! k = key() in (Secret.erase(k); Secret.erase(k); 1)",
            "more than once",
        ),
    ]);
    check_says([
        (
            "let k = key()\nfn main(): I32 = 1",
            "a constant can be used many times",
        ),
        ("fn f(k: Secret@r): I32 = 1\nfn main(): I32 = 1", left),
    ]);
}

/// The checks look at the types of a whole body, and at each copy of a
/// generic function.
#[test]
fn a_secret_is_not_lost_where_its_type_is_known_late() {
    check_says([
        (
            "fn run<T>(f: () -> T): I32 = let x = f(()) in 1
             fn main(): I32 = region r { run(key) }",
            "The generic function `run<Secret@r>` is used with a secret here",
        ),
        (
            "fn lose<T>(x: T): I32 = let y = x in 1
             fn main(): I32 = region r { lose(key()) }",
            "never used",
        ),
        (
            "fn id<T>(x: T): T = x
             fn main(): I32 = region r { let k = id(key()) in 1 }",
            "bind it with `let!`",
        ),
        (
            "fn id<T>(x: T): T = x
             fn main(): I32 = region r { (id(key()); 1) }",
            "thrown away here",
        ),
        (
            "fn id<T>(x: T): T = x
             fn main(): I32 = region r { sign(&id(key())) }",
            "lends a secret that has no name",
        ),
    ]);
}

#[test]
fn a_program_cannot_read_a_secret_or_make_one() {
    let not_text = "no way to read a `Secret` as text";
    let not_string = "A `String` cannot be used as a `Secret`";
    let equality = "Compare secrets with `Secret.eq(&a, &b)`";
    let cases = [
        ("String.len(&k)", not_text),
        ("String.len(k)", not_text),
        ("String.concat(k, text())", not_text),
        ("String.concat(text(), k)", not_text),
        ("show(&k)", not_text),
        ("(let! s: String@r = k in drop(s))", not_text),
        ("sign(k)", "Only lend the secret here"),
        ("k == text()", equality),
        ("&k == &k", equality),
        ("k != text()", equality),
        ("copy(k)", "A secret cannot be copied"),
        ("Secret.eq(k, k)", "Only lend the secret here"),
        (
            "Secret.eq(&k, 1)",
            "`Secret.eq` compares two borrowed secrets",
        ),
        (
            "Secret.erase(&k)",
            "`Secret.erase` needs a secret that you own",
        ),
        (
            "Secret.erase(1)",
            "`Secret.erase` needs a secret that you own",
        ),
        (
            "Secret.erase((k, 1))",
            "`Secret.erase` needs a secret that you own",
        ),
        (
            "Secret.erase(text())",
            "`Secret.erase` needs a secret that you own",
        ),
        ("*k", ""),
        (
            "(let! j: Secret@r = String.new@r(\"x\") in drop(j))",
            not_string,
        ),
        ("(let! j: Secret@r = \"x\" in drop(j))", not_string),
        ("sign(&\"x\")", not_string),
        ("(let! c = Card(text(), 1) in drop(c))", not_string),
        ("match k of | \"x\" => 1 | _ => 2 end", ""),
        (
            "Secret.new(\"x\")",
            "There is no `Secret.new` with 1 argument(s)",
        ),
        ("Secret.len(&k)", "There is no `Secret.len`"),
        (
            "Secret.eq(&k)",
            "There is no `Secret.eq` with 1 argument(s)",
        ),
        (
            "Secret.erase()",
            "There is no `Secret.erase` with 0 argument(s)",
        ),
    ];
    body_says(cases.map(|(expr, want)| (format!("let! k = key() in let r = {expr} in 1"), want)));
}

#[test]
fn the_host_only_borrows_a_secret() {
    let borrow = "so it can only borrow a secret";
    let whole = "can give a secret only as its whole result";
    let cases = [
        ("fn f(n: I32, k: &Secret@r): Secret@r", FOLLOWS_THE_RULES),
        ("fn f(k: Secret@r): I32", borrow),
        ("fn f(n: I32, k: Secret@r): I32", "`k: &Secret@r`"),
        ("fn f(k: &mut Secret@r): I32", borrow),
        ("fn f(k: [Secret@r]): I32", borrow),
        ("fn f(k: &[Secret@r]): I32", borrow),
        ("fn f(k: (Secret@r, I32)): I32", borrow),
        ("fn f(k: Card): I32", borrow),
        ("fn f(k: Key): I32", borrow),
        ("fn f(k: Secret@r -> I32): I32", borrow),
        ("fn f(): (Secret@r, I32)", whole),
        ("fn f(): &Secret@r", whole),
        ("fn f(): I32 -> Secret@r", whole),
    ];
    check_says(cases.map(|(signature, want)| {
        let decls = format!("extern \"other\" {{ {signature} }}\nfn main(): I32 = 1");
        (decls, want)
    }));
    let main = "`main` cannot take or return a secret";
    check_says([
        ("fn main(): Secret@r = key()", main),
        ("fn main(k: Secret@r): I32 = (Secret.erase(k); 1)", main),
        ("fn main(): (Secret@r, I32) = (key(), 1)", main),
        ("type K = Secret@r\nfn main(): K = key()", main),
    ]);
}

#[test]
fn a_secret_does_not_go_through_an_effect() {
    let programs = [
        "fn main(): I32 = region r { (perform put(key()); 1) }",
        "fn main(): I32 = region r { handle key() with | return(x) => 1 end }",
        "fn take(k: Secret@r): I32 = (Secret.erase(k); 1)
         fn main(): I32 = region r { let! k = perform get(1) in take(k) }",
        // A borrow, or a function that gives a secret. The handler could
        // take each for something else, or something else for it.
        "fn f(k: &Secret@r): I32 = (perform put(k); 1)
         fn main(): I32 = 1",
        "fn main(): I32 = region r { let! k = key() in
           let n = (handle perform put(&k) with | return(x) => x | put(b, resume) => show(b) end) in
           (Secret.erase(k); n) }",
        "fn main(): I32 = region r { (perform put(key); 1) }",
        "fn main(): I32 = region r { sign(perform get(1)) }",
        "fn main(): I32 = region r { let! s = text() in
           let n = (handle perform put(&s) with | return(x) => x | put(b, resume) => sign(b) end) in
           (drop(s); n) }",
        "fn f(k: &Secret@r): I32 = handle k with | return(x) => 1 end
         fn main(): I32 = 1",
        "fn put<T>(x: T): I32 = let! r = perform put(x) in r
         fn main(): I32 = region r { let! k = key() in
           let n = put(&k) in (Secret.erase(k); n) }",
    ];
    check_says(programs.map(|decls| (decls, "A secret cannot go through an effect")));
}

#[test]
fn the_name_secret_is_taken_and_longer_names_are_not() {
    for decl in [
        "data Secret = S(I32)",
        "data D = Secret(I32)",
        "data D = A | Secret",
        "type Secret = I32",
        "extern \"x\" { type Secret }",
        "fn f<Secret>(x: Secret): I32 = 1",
        "fn f(): I32 = Secret(1)",
    ] {
        let got = output(&["check"], &format!("{decl}\nfn main(): I32 = 1"));
        let want = "`Secret` is the name of the built-in type";
        assert!(got.contains(want), "{decl}: {got}");
    }
    // The type error shows that the parser takes these names.
    let got = output(
        &["check"],
        "data Secretary = Secretary(I32)\ndata Secret_ = SecretKey(I32)
         fn f(s: Secretary): Secretary = s
         fn main(): Bool = SecretKey(match f(Secretary(1)) of | Secretary(n) => n end)",
    );
    assert!(got.contains("Type mismatch"), "{got}");
}

/// No tool runs or compiles a program with a secret.
#[test]
fn a_program_with_a_secret_does_not_run_yet() {
    let programs = [
        "fn main(): I32 = region r { let! k = key() in (Secret.erase(k); 1) }",
        "fn main(): I32 = region r { (drop(key()); 1) }",
        "fn f(k: Secret@r): Secret@r = k\nfn main(): I32 = 1",
        "fn main(): I32 = 1",
    ];
    for program in programs {
        let src = format!("{VAULT}{program}");
        for args in [&["check"][..], &["run"], &["run", "--interp"], &["compile"]] {
            let got = output(args, &src);
            assert!(got.contains(FOLLOWS_THE_RULES), "{args:?} {program}: {got}");
        }
    }
}

/// The core parser and the IR have the type and the operations too.
#[test]
fn the_core_parser_and_the_ir_keep_a_secret() {
    let src = "fn f(a: Secret@r, b: &Secret@r): Bool =
        let! same = Secret.eq(&a, b) in (Secret.erase(a); same)";
    let module = ephapax_parser::parse_module(src, "m").expect("parses");
    ephapax_typing::type_check_module(&module).expect("follows the rules");
    let text = ephapax_ir::module_to_sexpr(&module);
    for part in ["(secret r)", "secret-eq", "secret-erase"] {
        assert!(text.contains(part), "{part}: {text}");
    }
    let back = ephapax_ir::module_from_sexpr(&text).expect("decodes");
    ephapax_typing::type_check_module(&back).expect("follows the rules");
    let error = ephapax_wasm::compile_module(&back).expect_err("no code yet");
    assert!(error.0.contains(FOLLOWS_THE_RULES), "{error:?}");
}

/// A block of the core language, which the surface language does not have:
/// there, `a; b` is `let _ = a in b`.
#[test]
fn a_block_of_the_core_does_not_lose_a_secret() {
    use ephapax_syntax::{Decl, Expr, ExprKind, Literal, Span};
    let src = "extern \"vault\" { fn key(): Secret@r }
        fn f(): I32 = key()";
    let mut module = ephapax_parser::parse_module(src, "m").expect("parses");
    let Some(Decl::Fn { body, .. }) = module.decls.last_mut() else {
        panic!("the function `f`");
    };
    let one = Expr::new(ExprKind::Lit(Literal::I32(1)), Span::dummy());
    *body = Expr::new(ExprKind::Block(vec![body.clone(), one]), Span::dummy());
    let error = ephapax_typing::type_check_module(&module).expect_err("loses it");
    assert_eq!(error.error, ephapax_typing::TypeError::SecretThrownAway);
}
