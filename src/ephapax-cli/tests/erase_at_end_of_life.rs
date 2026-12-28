// SPDX-License-Identifier: MPL-2.0
// Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

//! A string is erased as soon as nothing can use it any more. That can go
//! wrong in two ways: a string is erased too early, and the program reads
//! zeros; or a copy stays in the memory.
//!
//! [`random_programs`] looks for both. It makes programs together with the
//! value that each one must have, compares every string byte by byte in the
//! program itself, and then searches the memory.

use ephapax_parser::parse_module;
use ephapax_syntax::{Decl, ExprKind, Module as AstModule};
use std::sync::LazyLock;
use wasmtime::{Config, Engine, Instance, Linker, Module, OptLevel, Store};

struct Ended {
    /// The result of `main`, or `None` for a trap.
    result: Option<i32>,
    memory: Vec<u8>,
    /// The memory after `__ephapax_wipe`.
    wiped: Vec<u8>,
}

fn run(src: &str) -> Ended {
    let core = parse_module(src, "t").unwrap_or_else(|e| panic!("{e:?}\n{src}"));
    run_core(src, &core)
}

fn run_core(src: &str, core: &AstModule) -> Ended {
    let wasm = ephapax_wasm::compile_module(core).unwrap_or_else(|e| panic!("{e}\n{src}"));
    static ENGINE: LazyLock<Engine> = LazyLock::new(|| {
        // Compiling takes most of the time of these small programs.
        let mut config = Config::new();
        config.cranelift_opt_level(OptLevel::None);
        Engine::new(&config).unwrap()
    });
    let engine = &*ENGINE;
    let module = Module::new(engine, &wasm).unwrap_or_else(|e| panic!("{e:?}\n{src}"));
    let mut store = Store::new(engine, ());
    let mut linker = Linker::new(engine);
    linker.define_unknown_imports_as_traps(&module).unwrap();
    let instance: Instance = linker.instantiate(&mut store, &module).unwrap();
    let main = instance
        .get_typed_func::<(), i32>(&mut store, "main")
        .unwrap();
    let result = main.call(&mut store, ()).ok();
    let mem = instance.get_memory(&mut store, "memory").unwrap();
    let memory = mem.data(&store).to_vec();
    let wipe = instance
        .get_typed_func::<(), ()>(&mut store, "__ephapax_wipe")
        .unwrap();
    wipe.call(&mut store, ()).unwrap();
    let wiped = mem.data(&store).to_vec();
    Ended {
        result,
        memory,
        wiped,
    }
}

fn count(memory: &[u8], text: &str) -> usize {
    memory
        .windows(text.len())
        .filter(|w| *w == text.as_bytes())
        .count()
}

/// The memory from the heap on. The literals before it lie side by side, so
/// two of them can look like a joined string. The address is at 4.
fn heap(memory: &[u8]) -> &[u8] {
    let start = u32::from_le_bytes(memory[4..8].try_into().unwrap());
    &memory[start as usize..]
}

/// "TOPSECRET", which is in the memory at run time only.
const JOINED: &str = "String.concat(String.new@r(\"TOP\"), String.new@r(\"SECRET\"))";

/// Run `body` in a region and stop with a trap in that region, so that only
/// what was erased before the region ends is gone.
fn left_at_a_trap(functions: &str, body: &str) -> Ended {
    let body = body.replace('$', JOINED);
    let ended = run(&format!(
        "{functions}\nfn main(): I32 = region r {{ let n = ({body}) in n + [1][5] }}"
    ));
    assert_eq!(ended.result, None, "{body}");
    ended
}

#[test]
fn each_way_to_end_the_life_of_a_string() {
    let use_up = "fn f(s: String@r): I32 = String.len(s)";
    for (functions, body) in [
        ("", "String.len($)"),
        ("", "let! s = $ in String.len(s)"),
        ("", "if $ == String.new@r(\"x\") then 1 else 2"),
        ("", "if String.new@r(\"x\") == $ then 1 else 2"),
        ("", "let s = $ in 1"),
        ("", "let s = $ in String.len(&s)"),
        ("", "let s = $ in if false then (drop(s); 1) else 2"),
        ("", "let s = $ in if true then (drop(s); 1) else 2"),
        ("", "let s = $ in (s; 1)"),
        ("", "($; 1)"),
        ("", "String.len(&$)"),
        ("", "if true then String.len(&$) else 1"),
        ("", "let b = (let s = $ in &s) in String.len(b)"),
        (
            "",
            "let s = $ in let g = fn(x: I32) -> x + String.len(&s) in g(1)",
        ),
        (
            "",
            "let g = (let s = $ in fn(x: I32) -> x + String.len(&s)) in g(1)",
        ),
        (
            "",
            "let g = region q { let s = $ in fn(x: I32) -> x + String.len(&s) } in g(1)",
        ),
        (use_up, "f($)"),
        ("", "let p = (1, $) in 1"),
        ("", "let p = (1, 2, $) in 1"),
        ("", "let p = [$, $] in 1"),
        ("", "let p = inl[I32]($) in 1"),
        ("", "let p = region q { ($, 1) } in 1"),
        (
            "",
            "let p = region q { let s = $ in let n = String.len(&s) in (n, 1) } in p.0",
        ),
    ] {
        let ended = left_at_a_trap(functions, body);
        assert_eq!(count(&ended.memory, "TOPSECRET"), 0, "{body}");
    }
}

/// [`JOINED`] for the surface language, which cannot join strings.
const JOIN: &str = "join(String.new@r(\"TOP\"), String.new@r(\"SECRET\"))";

/// Run a program with `data` declarations, which stops with a trap in its
/// region. `$` is a joined string that nothing else has.
fn left_of_data(data: &str, body: &str) -> Ended {
    let src = format!(
        "{data}\nfn main(): I32 = region r {{ let n = ({}) in n + [1][5] }}",
        body.replace('$', JOIN)
    );
    let surface = ephapax_parser::parse_surface_module(&src, "t").unwrap_or_else(|e| {
        panic!("{e:?}\n{src}");
    });
    let mut core = ephapax_desugar::desugar(&surface).unwrap_or_else(|e| panic!("{e}\n{src}"));
    let join = "fn join(a: String@r, b: String@r): String@r = String.concat(a, b)";
    core.decls.extend(parse_module(join, "t").unwrap().decls);
    ephapax_typing::type_check_module(&core).unwrap_or_else(|e| panic!("{e}\n{src}"));
    let ended = run_core(&src, &core);
    assert_eq!(ended.result, None, "{src}");
    ended
}

#[test]
fn a_value_of_a_recursive_type() {
    let list = "data L = Nil | Cons(String@r, L)";
    let tree = "data T = Leaf | Node(T, (String@r, I32), T)";
    let rose = "data R = One(String@r) | Rose(String@r, [R])";
    let two = "data L = Nil | Cons(String@r, L)\ndata M = End | More(L, M, String@r)";
    for (data, body) in [
        (list, "let l = Nil in 1"),
        (list, "let l = Cons($, Nil) in 1"),
        (list, "(drop(Cons($, Cons($, Cons($, Nil)))); 1)"),
        (list, "let! l = Cons($, Cons($, Nil)) in (drop(l); 1)"),
        (list, "let l = Cons($, Nil) in if false then (drop(l); 1) else 2"),
        (
            list,
            "match Cons($, Cons($, Nil)) of | Nil => 0 | Cons(s, t) => (drop(t); String.len(s)) end",
        ),
        (tree, "let t = Node(Node(Leaf, ($, 1), Leaf), ($, 2), Node(Leaf, ($, 3), Leaf)) in 1"),
        (rose, "let t = Rose($, [Rose($, [One($)]), One($)]) in 1"),
        (two, "let m = More(Cons($, Cons($, Nil)), More(Nil, End, $), $) in 1"),
    ] {
        let ended = left_of_data(data, body);
        assert_eq!(count(&ended.memory, "TOPSECRET"), 0, "{data}\n{body}");
    }
}

/// The memory that the wipe itself uses is the same for each chain.
///
/// The 200 nested `let`s are compiled by recursive descent (parser,
/// typing, code generation and dropping the nested AST), which needs
/// more than the 2 MiB stack of a default test thread in a debug
/// build: CI died with "thread 'a_long_chain' has overflowed its
/// stack" before any assertion ran. Run the same assertions on a
/// thread with a larger stack. This does not change what is checked;
/// the compiler's own recursion depth on deeply nested programs is a
/// separate limit, not this test's subject.
#[test]
fn a_long_chain() {
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(a_long_chain_body)
        .unwrap()
        .join()
        .unwrap();
}

fn a_long_chain_body() {
    let used = |n: usize, end: &str| {
        let mut body = "let l0 = Nil in ".to_string();
        for i in 0..n {
            body += &format!("let l{} = Cons($, l{i}) in ", i + 1);
        }
        let ended = left_of_data("data L = Nil | Cons(String@r, L)", &(body + end));
        let left = count(&ended.memory, "TOPSECRET");
        (
            left,
            u32::from_le_bytes(ended.memory[..4].try_into().unwrap()),
        )
    };
    let wipe = |n: usize| {
        let (left, all) = used(n, "1");
        assert_eq!(left, 0);
        // A trap while the chain is still in use.
        let (left, chain) = used(n, "[1][5]");
        assert_eq!(left, n);
        all - chain
    };
    assert_eq!(wipe(2), wipe(200));
}

/// `{ a; b }` of the surface language is a block. The core parser makes a
/// `let _` of it, and the surface language cannot join strings, so this test
/// puts the block in by hand.
#[test]
fn a_statement_of_a_block() {
    let src = format!("fn main(): I32 = region r {{ ({JOINED}; [1][5]) }}");
    let mut core = parse_module(&src, "t").unwrap();
    let Decl::Fn { body, .. } = &mut core.decls[0] else {
        panic!("{src}")
    };
    let ExprKind::Region { body, .. } = &mut body.kind else {
        panic!("{src}")
    };
    let ExprKind::Let { value, body: b, .. } = &body.kind else {
        panic!("{src}")
    };
    body.kind = ExprKind::Block(vec![(**value).clone(), (**b).clone()]);
    let ended = run_core(&src, &core);
    assert_eq!(ended.result, None);
    assert_eq!(count(&ended.memory, "TOPSECRET"), 0);
}

/// The control for the search of the memory, and the reason for
/// `__ephapax_wipe`: a trap can come while the string is still in use.
#[test]
fn the_host_erases_after_a_trap() {
    let ended = left_at_a_trap("", "let s = $ in [1][5] + String.len(&s)");
    assert_eq!(count(&ended.memory, "TOPSECRET"), 1);
    assert_eq!(count(&ended.wiped, "TOPSECRET"), 0);
    // The program itself, with its literals, is still there.
    assert_eq!(count(&ended.wiped, "SECRET"), 1);
}

/// A closure and a value of a recursive type stay in the memory of their
/// region. `main` erases them at its end.
#[test]
fn nothing_is_left_when_main_ends() {
    for body in [
        "let g = region r { let s = $ in let n = String.len(&s) in fn(x: I32) -> x + n } in g(1)",
        "let p = region r { let s = $ in let n = String.len(&s) in (n, 1) } in p.0 + p.1",
    ] {
        let src = format!("fn main(): I32 = {}", body.replace('$', JOINED));
        let ended = run(&src);
        assert_eq!(ended.result, Some(10), "{src}");
        assert!(heap(&ended.memory).iter().all(|b| *b == 0), "{src}");
    }
}

/// The start of each region was on a stack with room for about 250 of them.
/// Below that, the literals and the heap were overwritten.
#[test]
fn many_open_regions() {
    let src = "fn d(n: I32): I32 = region r { let s = String.new@r(\"abc\") in \
               if n == 0 then String.len(&s) else (let m = d(n - 1) in m + String.len(&s)) }\n\
               fn main(): I32 = d(9999)";
    let ended = run(src);
    assert_eq!(ended.result, Some(30_000));
    // A program starts with one page, and this one needs more.
    assert!(ended.memory.len() > 65_536);
}

// ---------------------------------------------------------------------------
// Random programs
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
enum T {
    Int,
    Str,
    Pair(Box<T>, Box<T>),
    Triple(Box<T>, Box<T>, Box<T>),
    Sum(Box<T>, Box<T>),
    List(Box<T>),
}

#[derive(Clone, Debug)]
enum V {
    Int(i32),
    Str(String),
    /// A pair, a triple or a list.
    Parts(Vec<V>),
    /// If it is the right side, and the payload.
    Side(bool, Box<V>),
}

fn has_string(t: &T) -> bool {
    match t {
        T::Int => false,
        T::Str => true,
        T::Pair(a, b) | T::Sum(a, b) => has_string(a) || has_string(b),
        T::Triple(a, b, c) => has_string(a) || has_string(b) || has_string(c),
        T::List(a) => has_string(a),
    }
}

fn name(t: &T) -> String {
    match t {
        T::Int => "I32".into(),
        T::Str => "String@r".into(),
        T::Pair(a, b) => format!("({}, {})", name(a), name(b)),
        T::Triple(a, b, c) => format!("({}, {}, {})", name(a), name(b), name(c)),
        T::Sum(a, b) => format!("{} + {}", name(a), name(b)),
        T::List(a) => format!("[{}]", name(a)),
    }
}

/// A `let` binding in scope that is not used up on any path.
type Scope = Vec<(String, T, V)>;

struct Gen {
    seed: u64,
    names: u32,
}

impl Gen {
    fn below(&mut self, n: u64) -> u64 {
        self.seed ^= self.seed << 13;
        self.seed ^= self.seed >> 7;
        self.seed ^= self.seed << 17;
        (self.seed >> 11) % n
    }

    fn fresh(&mut self) -> String {
        self.names += 1;
        format!("v{}", self.names)
    }

    fn ty(&mut self, fuel: u32) -> T {
        let pick = self.below(if fuel == 0 { 4 } else { 9 });
        let mut part = || Box::new(self.ty(fuel.saturating_sub(1)));
        match pick {
            0 => T::Int,
            1..=3 => T::Str,
            4 | 5 => T::Pair(part(), part()),
            6 => T::Triple(part(), part(), part()),
            7 => T::Sum(Box::new(self.side()), Box::new(self.side())),
            _ => T::List(part()),
        }
    }

    /// One side of a sum. A program writes the type of the other side, and
    /// there `A + (B + C)` has no syntax, and `(A, B, C)` is not a triple.
    fn side(&mut self) -> T {
        let part = |s: &mut Self| Box::new(if s.below(3) == 0 { T::Int } else { T::Str });
        match self.below(6) {
            0 => T::Int,
            1 | 2 => T::Str,
            3 | 4 => T::Pair(part(self), part(self)),
            _ => T::List(part(self)),
        }
    }

    /// The string `text`. The program has no literal with "ZQ" in it, so
    /// each "ZQ" in the memory comes from the run.
    fn text(&mut self, text: &str) -> String {
        match text.split_once("ZQ") {
            None => format!("String.new@r(\"{text}\")"),
            Some((before, after)) => format!(
                "String.concat(String.new@r(\"{before}Z\"), {})",
                self.text(&format!("Q{after}"))
            ),
        }
    }

    /// An expression of type `t`, and its value.
    fn expr(&mut self, t: &T, scope: &mut Scope, fuel: u32) -> (String, V) {
        if fuel == 0 || self.below(5) == 0 {
            return self.build(t, scope, fuel);
        }
        let fuel = fuel - 1;
        match self.below(11) {
            // Move a binding.
            0..=2 => match scope.iter().rposition(|(_, u, _)| u == t) {
                Some(i) => {
                    let (x, _, v) = scope.remove(i);
                    (x, v)
                }
                None => self.build(t, scope, fuel),
            },
            // A binding that can be left on any path.
            3..=5 => {
                let u = self.ty(1);
                let (a, v) = self.expr(&u, scope, fuel);
                let x = self.fresh();
                scope.push((x.clone(), u, v));
                let (b, w) = self.expr(t, scope, fuel);
                scope.retain(|(y, ..)| *y != x);
                (format!("(let {x} = {a} in {b})"), w)
            }
            // Only one path uses a binding up.
            6 | 7 => {
                let u = self.ty(1);
                let (c, v) = self.expr(&u, scope, fuel);
                let (c, _) = self.check(&u, c, &v);
                let mut other = scope.clone();
                let (a, w) = self.expr(t, scope, fuel);
                let (b, x) = self.expr(t, &mut other, fuel);
                scope.retain(|(y, ..)| other.iter().any(|(z, ..)| y == z));
                match self.below(2) {
                    0 => (format!("(if {c} == 1 then {a} else {b})"), w),
                    _ => (format!("(if {c} == 0 then {a} else {b})"), x),
                }
            }
            // The value of a region.
            8 | 9 => {
                let (a, v) = self.expr(t, scope, fuel);
                let q = self.fresh();
                (format!("(region {q} {{ {a} }})"), v)
            }
            // Something else first.
            _ => {
                let u = self.ty(1);
                let (a, v) = self.expr(&u, scope, fuel);
                let (a, _) = self.check(&u, a, &v);
                let (b, w) = self.expr(t, scope, fuel);
                (format!("({a}; {b})"), w)
            }
        }
    }

    fn build(&mut self, t: &T, scope: &mut Scope, fuel: u32) -> (String, V) {
        let fuel = fuel.saturating_sub(1);
        match t {
            T::Int => {
                let u = if fuel == 0 { T::Int } else { self.ty(1) };
                if u == T::Int {
                    let n = self.below(100) as i32;
                    return (n.to_string(), V::Int(n));
                }
                let (a, v) = self.expr(&u, scope, fuel);
                self.check(&u, a, &v)
            }
            T::Str => {
                if fuel > 0 && self.below(3) == 0 {
                    let (a, v) = self.expr(t, scope, fuel);
                    let (b, w) = self.expr(t, scope, fuel);
                    if let (V::Str(v), V::Str(w)) = (v, w) {
                        return (format!("String.concat({a}, {b})"), V::Str(v + &w));
                    }
                }
                let text = match self.below(6) {
                    0 => String::new(),
                    1 => "plain".into(),
                    _ => format!("ZQ{}", self.below(1000)),
                };
                (self.text(&text), V::Str(text))
            }
            T::Pair(a, b) => self.parts(&[a, b], ("(", ")"), scope, fuel),
            T::Triple(a, b, c) => self.parts(&[a, b, c], ("(", ")"), scope, fuel),
            T::List(a) => match self.below(3) {
                0 => self.parts(&[a], ("[", "]"), scope, fuel),
                _ => self.parts(&[a, a, a], ("[", "]"), scope, fuel),
            },
            T::Sum(a, b) => {
                let right = self.below(2) == 1;
                let (payload, side, other) = if right { (b, "inr", a) } else { (a, "inl", b) };
                let (e, v) = self.expr(payload, scope, fuel);
                let e = format!("{side}[{}]({e})", name(other));
                (e, V::Side(right, Box::new(v)))
            }
        }
    }

    fn parts(
        &mut self,
        types: &[&T],
        (open, close): (&str, &str),
        scope: &mut Scope,
        fuel: u32,
    ) -> (String, V) {
        let (parts, values): (Vec<_>, Vec<_>) =
            types.iter().map(|t| self.expr(t, scope, fuel)).unzip();
        (
            format!("{open}{}{close}", parts.join(", ")),
            V::Parts(values),
        )
    }

    /// An expression that uses `e` up, and is 1 if its value is `v`.
    fn check(&mut self, t: &T, e: String, v: &V) -> (String, V) {
        let one = V::Int(1);
        let x = self.fresh();
        let code = match (t, v) {
            (T::Int, V::Int(n)) => format!("(if {e} == {n} then 1 else 0)"),
            (T::Str, V::Str(s)) => {
                let want = self.text(s);
                let n = s.len();
                // A name that a pattern binds must be used up.
                let bound = e.starts_with('v');
                match self.below(if bound { 3 } else { 9 }) {
                    0 => format!("(if {want} == {e} then 1 else 0)"),
                    1 => format!("same({e}, {want})"),
                    3 => format!("(if String.len(&keep({e})) == {n} then 1 else 0)"),
                    4 => format!("(let {x} = {e} in let b{x} = &{x} in if String.len(b{x}) == {n} then 1 else 0)"),
                    5 => format!("(let b{x} = (let {x} = {e} in &{x}) in if String.len(b{x}) == {n} then 1 else 0)"),
                    6 => format!("(let g{x} = region q{x} {{ let {x} = {e} in fn(y: I32) -> y + String.len(&{x}) }} in if g{x}(1) + g{x}(2) == {} then 1 else 0)", 2 * n + 3),
                    _ => format!("(if {e} == {want} then 1 else 0)"),
                }
            }
            (T::Pair(a, b), V::Parts(values)) => {
                let y = self.fresh();
                let first = self.check(a, x.clone(), &values[0]).0;
                let second = self.check(b, y.clone(), &values[1]).0;
                format!("(match {e} of | ({x}, {y}) => {first} * {second} end)")
            }
            (T::Triple(a, b, c), V::Parts(values)) if !has_string(t) => {
                let mut part = |i: usize, t| self.check(t, format!("{x}.{i}"), &values[i]).0;
                let (a, b, c) = (part(0, a), part(1, b), part(2, c));
                format!("(let {x} = {e} in {a} * {b} * {c})")
            }
            (T::Sum(a, b), V::Side(right, payload)) => {
                let (yes, no) = if *right { (b, a) } else { (a, b) };
                let yes = self.check(yes, x.clone(), payload).0;
                let no = if has_string(no) {
                    format!("(drop({x}); 0)")
                } else {
                    "0".into()
                };
                let (l, r) = if *right { (no, yes) } else { (yes, no) };
                format!("(case {e} of inl({x}) -> {l} inr({x}) -> {r} end)")
            }
            (T::List(a), V::Parts(values)) if !has_string(a) => {
                let i = self.below(values.len() as u64) as usize;
                let item = self.check(a, format!("{x}[{i}]"), &values[i]).0;
                format!("(let {x} = {e} in {item})")
            }
            // Nothing can take a string out of a list or a triple.
            (T::List(_) | T::Triple(..), _) => match self.below(2) {
                0 if !e.starts_with('v') => format!("(let {x} = {e} in 1)"),
                _ => format!("(drop({e}); 1)"),
            },
            _ => unreachable!("{t:?} {v:?}"),
        };
        (code, one)
    }
}

const FUNCTIONS: &str = "fn keep(s: String@r): String@r = s\n\
    fn same(s: String@r, t: String@r): I32 = \
    if keep(s) == t then 1 else 0\n";

#[test]
fn random_programs() {
    let programs: u64 = std::env::var("PROGRAMS").map_or(400, |n| n.parse().unwrap());
    let from: u64 = std::env::var("FROM").map_or(1, |n| n.parse().unwrap());
    let mut with_strings = 0;
    for seed in from..from + programs {
        let mut gen = Gen {
            seed: seed.wrapping_mul(0x9E37_79B9_7F4A_7C15),
            names: 0,
        };
        let t = gen.ty(2);
        let (e, v) = gen.expr(&t, &mut Vec::new(), 5);
        let (e, _) = gen.check(&t, e, &v);
        with_strings += usize::from(e.contains("Z\")"));

        let src = format!("{FUNCTIONS}fn main(): I32 = region r {{ {e} }}");
        let ended = run(&src);
        assert_eq!(ended.result, Some(1), "seed {seed}\n{src}");
        let clean = heap(&ended.memory).iter().all(|b| *b == 0);
        assert!(clean, "seed {seed}\n{src}");
        // Erased before the region ends, too.
        let src = format!("{FUNCTIONS}fn main(): I32 = region r {{ {e} + [1][5] }}");
        let ended = run(&src);
        assert_eq!(ended.result, None, "seed {seed}\n{src}");
        assert_eq!(
            count(heap(&ended.memory), "ZQ"),
            0,
            "seed {seed}, trap\n{src}"
        );
    }
    assert!(with_strings * 2 > programs as usize, "{with_strings}");
}
