// SPDX-License-Identifier: MPL-2.0
// Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
//
//! The compiler against the proved model of `Secret`, on every small program.
//!
//! `secret-verdicts.txt` holds each program of the test and what
//! `formal/SecretCheck.v` says about it: that it breaks a rule, or its result
//! and what the host sees. `verdicts.sh --check secret` recomputes that file
//! from the proofs. This test makes sure that the file holds exactly the
//! programs listed here, gives the text of each to the whole compiler, runs
//! what it accepts as wasm, and compares. `secret-differences.txt` lists the
//! known differences, and has to match exactly.
//!
//! After a wanted change, run with `UPDATE_DIFFERENCES=1` and review the diff.

use std::collections::HashMap;
use std::fmt::Write as _;
use std::path::PathBuf;
use std::rc::Rc;

use ephapax_driver::{DriverError, Program};
use wasmtime::{Caller, Config, Engine, Extern, Linker, Module, OptLevel, Store};

#[derive(Clone, PartialEq, Eq, Hash)]
enum T {
    Unit,
    Bool,
    Num,
    Str,
    Sec,
    Pair(Rc<T>, Rc<T>),
    Sum(Rc<T>, Rc<T>),
    Fun(Rc<T>, Rc<T>),
}

impl T {
    /// Text or a secret. At run time they are the same.
    fn buffer(&self) -> bool {
        matches!(self, T::Str | T::Sec)
    }
    /// What the programs put into pairs, sums and functions.
    fn small(&self) -> bool {
        self.buffer() || *self == T::Num
    }
    fn holds_buffer(&self) -> bool {
        match self {
            T::Pair(a, b) | T::Sum(a, b) => a.holds_buffer() || b.holds_buffer(),
            _ => self.buffer(),
        }
    }
    /// The same type, if a secret were text. The programs mix the two up, to
    /// see that both sides keep them apart.
    fn like(&self, other: &T) -> bool {
        match (self, other) {
            (T::Pair(a, b), T::Pair(c, d))
            | (T::Sum(a, b), T::Sum(c, d))
            | (T::Fun(a, b), T::Fun(c, d)) => a.like(c) && b.like(d),
            _ => self == other || (self.buffer() && other.buffer()),
        }
    }
    /// A type that a program has to name: in the Rocq file, and in Ephapax.
    fn named(&self) -> (&'static str, &'static str) {
        match self {
            T::Num => ("Secret.TNum", "I32"),
            T::Str => ("Secret.TStr", "String@r"),
            _ => ("Secret.TSec", "Secret@r"),
        }
    }
}

type R = Rc<E>;
/// Variables count binders outwards, as in the Rocq file.
enum E {
    Num,
    Str,
    Host,
    Boo(bool),
    Var(usize),
    Lend(usize),
    Eq(usize, usize),
    Erase(R),
    Drop(R),
    Len(R),
    Copy(R),
    Fst(R),
    Snd(R),
    Inl(T, R),
    Inr(T, R),
    Fn(T, R),
    Let(R, R),
    LetB(R, R),
    Split(R, R),
    App(R, R),
    Pair(R, R),
    If(R, R, R),
    Case(R, R, R),
}

type Found = Vec<(R, T)>;
type Memo = HashMap<(usize, Vec<T>), Rc<Found>>;

fn with(ctx: &[T], more: &[&T]) -> Vec<T> {
    ctx.iter().chain(more.iter().copied()).cloned().collect()
}

/// Every program of `n` nodes that is well typed if use is ignored and a
/// secret is text. The order is the order of the verdict file.
fn programs(memo: &mut Memo, n: usize, ctx: &[T]) -> Rc<Found> {
    let key = (n, ctx.to_vec());
    if let Some(found) = memo.get(&key) {
        return found.clone();
    }
    let mut out = Found::new();
    if n == 1 {
        leaves(ctx, &mut out);
    } else {
        for (e, t) in programs(memo, n - 1, ctx).iter() {
            one_part(e, t, &mut out);
        }
        for a in [T::Num, T::Str, T::Sec] {
            for (b, t) in programs(memo, n - 1, &with(ctx, &[&a])).iter() {
                if t.small() || *t == T::Unit {
                    let arrow = T::Fun(Rc::new(a.clone()), Rc::new(t.clone()));
                    out.push((Rc::new(E::Fn(a.clone(), b.clone())), arrow));
                }
            }
        }
        // A constant condition is not counted.
        for c in [true, false] {
            branches(memo, n - 1, ctx, &Rc::new(E::Boo(c)), &mut out);
        }
        for k in 1..n - 1 {
            for (a, ta) in programs(memo, k, ctx).iter() {
                if *ta == T::Bool {
                    branches(memo, n - 1 - k, ctx, a, &mut out);
                }
                bindings(memo, n - 1 - k, ctx, (a, ta), &mut out);
                for (b, tb) in programs(memo, n - 1 - k, ctx).iter() {
                    two_parts((a, ta), (b, tb), &mut out);
                }
            }
        }
    }
    let out = Rc::new(out);
    memo.insert(key, out.clone());
    out
}

fn leaves(ctx: &[T], out: &mut Found) {
    let mut add = |e: E, t: T| out.push((Rc::new(e), t));
    add(E::Num, T::Num);
    add(E::Str, T::Str);
    add(E::Host, T::Sec);
    let buffers: Vec<usize> = (0..ctx.len())
        .filter(|i| ctx[ctx.len() - 1 - i].buffer())
        .collect();
    for (i, t) in ctx.iter().rev().enumerate() {
        add(E::Var(i), t.clone());
    }
    for &i in &buffers {
        add(E::Lend(i), T::Num);
        for &j in buffers.iter().filter(|j| **j >= i) {
            add(E::Eq(i, j), T::Bool);
        }
    }
}

fn one_part(e: &R, t: &T, out: &mut Found) {
    let mut add = |made: fn(R) -> E, t: T| out.push((Rc::new(made(e.clone())), t));
    match t {
        T::Pair(a, b) => {
            add(E::Fst, (**a).clone());
            add(E::Snd, (**b).clone());
        }
        _ if t.buffer() => {
            add(E::Erase, T::Unit);
            add(E::Len, T::Num);
        }
        _ => {}
    }
    if t.holds_buffer() {
        add(E::Drop, T::Unit);
    }
    if t.small() {
        let t = Rc::new(t.clone());
        add(E::Copy, T::Pair(t.clone(), t.clone()));
        let other = Rc::new(T::Num);
        add(|e| E::Inl(T::Num, e), T::Sum(t.clone(), other.clone()));
        add(|e| E::Inr(T::Num, e), T::Sum(other, t));
    }
}

fn bindings(memo: &mut Memo, n: usize, ctx: &[T], (a, ta): (&R, &T), out: &mut Found) {
    for (b, tb) in programs(memo, n, &with(ctx, &[ta])).iter() {
        out.push((Rc::new(E::Let(a.clone(), b.clone())), tb.clone()));
        out.push((Rc::new(E::LetB(a.clone(), b.clone())), tb.clone()));
    }
    match ta {
        T::Pair(l, r) => {
            for (b, tb) in programs(memo, n, &with(ctx, &[l, r])).iter() {
                out.push((Rc::new(E::Split(a.clone(), b.clone())), tb.clone()));
            }
        }
        T::Sum(l, r) => {
            for j in 1..n {
                let right = programs(memo, n - j, &with(ctx, &[r]));
                for (x, tx) in programs(memo, j, &with(ctx, &[l])).iter() {
                    for (y, _) in right.iter().filter(|(_, ty)| ty.like(tx)) {
                        let made = E::Case(a.clone(), x.clone(), y.clone());
                        out.push((Rc::new(made), tx.clone()));
                    }
                }
            }
        }
        _ => {}
    }
}

fn two_parts((a, ta): (&R, &T), (b, tb): (&R, &T), out: &mut Found) {
    match ta {
        T::Fun(arg, result) if arg.like(tb) => {
            out.push((Rc::new(E::App(a.clone(), b.clone())), (**result).clone()));
        }
        _ => {}
    }
    if ta.small() && tb.small() {
        let t = T::Pair(Rc::new(ta.clone()), Rc::new(tb.clone()));
        out.push((Rc::new(E::Pair(a.clone(), b.clone())), t));
    }
}

fn branches(memo: &mut Memo, n: usize, ctx: &[T], c: &R, out: &mut Found) {
    for j in 1..n {
        let right = programs(memo, n - j, ctx);
        for (x, tx) in programs(memo, j, ctx).iter() {
            for (y, _) in right.iter().filter(|(_, ty)| ty.like(tx)) {
                let made = E::If(c.clone(), x.clone(), y.clone());
                out.push((Rc::new(made), tx.clone()));
            }
        }
    }
}

/// The closed programs that give a number, a `Bool` or `()`. First those with
/// no secret at the start, then the bodies of `let! k = key() in ...`, and then
/// those of `let! (a, b) = (key(), key()) in ...`. A body has at most `sizes`
/// nodes.
fn corpus(sizes: [usize; 3]) -> Found {
    let mut memo = Memo::new();
    let mut all = Found::new();
    let host = || Rc::new(E::Host);
    for (secrets, size) in sizes.into_iter().enumerate() {
        let ctx = vec![T::Sec; secrets];
        for n in 1..=size {
            for (e, t) in programs(&mut memo, n, &ctx).iter() {
                if !matches!(t, T::Num | T::Bool | T::Unit) {
                    continue;
                }
                let e = e.clone();
                let program = match secrets {
                    0 => e,
                    1 => Rc::new(E::LetB(host(), e)),
                    _ => Rc::new(E::Split(Rc::new(E::Pair(host(), host())), e)),
                };
                all.push((program, t.clone()));
            }
        }
    }
    all
}

fn sizes() -> [usize; 3] {
    let Ok(sizes) = std::env::var("SIZES") else {
        return [4, 5, 3];
    };
    let sizes: Vec<usize> = sizes.split(',').map(|n| n.parse().unwrap()).collect();
    sizes.try_into().expect("three sizes")
}

/// The program as `formal/SecretCheck.v` writes it.
fn coq(e: &E) -> String {
    match e {
        E::Num => "(Num 1)".into(),
        E::Str => "Str".into(),
        E::Host => "Host".into(),
        E::Boo(b) => format!("(Boo {b})"),
        E::Var(i) => format!("(Var {i})"),
        E::Lend(i) => format!("(Lend {i})"),
        E::Eq(i, j) => format!("(Eq {i} {j})"),
        E::Erase(a) => format!("(Erase {})", coq(a)),
        E::Drop(a) => format!("(Drop {})", coq(a)),
        E::Len(a) => format!("(Len {})", coq(a)),
        E::Copy(a) => format!("(Copy {})", coq(a)),
        E::Fst(a) => format!("(Fst {})", coq(a)),
        E::Snd(a) => format!("(Snd {})", coq(a)),
        E::Inl(t, a) => format!("(Inl {} {})", t.named().0, coq(a)),
        E::Inr(t, a) => format!("(Inr {} {})", t.named().0, coq(a)),
        E::Fn(t, a) => format!("(Fn {} {})", t.named().0, coq(a)),
        E::Let(a, b) => format!("(Let {} {})", coq(a), coq(b)),
        E::LetB(a, b) => format!("(LetB {} {})", coq(a), coq(b)),
        E::Split(a, b) => format!("(Split {} {})", coq(a), coq(b)),
        E::App(a, b) => format!("(App {} {})", coq(a), coq(b)),
        E::Pair(a, b) => format!("(Pair {} {})", coq(a), coq(b)),
        E::If(c, a, b) => format!("(If {} {} {})", coq(c), coq(a), coq(b)),
        E::Case(s, a, b) => format!("(Case {} {} {})", coq(s), coq(a), coq(b)),
    }
}

/// The same program in Ephapax. `d` is the number of binders around it.
fn text(d: usize, e: &E) -> String {
    let name = |i: &usize| format!("v{}", d - 1 - i);
    let here = |e: &R| text(d, e);
    let under = |e: &R| text(d + 1, e);
    match e {
        E::Num => "1".into(),
        E::Str => "String.new@r(\"\")".into(),
        E::Host => "key()".into(),
        E::Boo(b) => b.to_string(),
        E::Var(i) => name(i),
        E::Lend(i) => format!("sign(&{})", name(i)),
        E::Eq(i, j) => format!("Secret.eq(&{}, &{})", name(i), name(j)),
        E::Erase(a) => format!("Secret.erase({})", here(a)),
        E::Drop(a) => format!("drop({})", here(a)),
        E::Len(a) => format!("String.len({})", here(a)),
        E::Copy(a) => format!("copy({})", here(a)),
        E::Fst(a) => format!("fst({})", here(a)),
        E::Snd(a) => format!("snd({})", here(a)),
        E::Inl(t, a) => format!("inl[{}]({})", t.named().1, here(a)),
        E::Inr(t, a) => format!("inr[{}]({})", t.named().1, here(a)),
        E::Fn(t, a) => format!("(fn(v{d}: {}) -> {})", t.named().1, under(a)),
        E::Let(a, b) => format!("(let v{d} = {} in {})", here(a), under(b)),
        E::LetB(a, b) => format!("(let! v{d} = {} in {})", here(a), under(b)),
        E::Split(a, b) => {
            let body = text(d + 2, b);
            format!("(let (v{d}, v{}) = {} in {body})", d + 1, here(a))
        }
        E::App(a, b) => format!("{}({})", here(a), here(b)),
        E::Pair(a, b) => format!("({}, {})", here(a), here(b)),
        E::If(c, a, b) => format!("(if {} then {} else {})", here(c), here(a), here(b)),
        E::Case(s, a, b) => {
            let (a, b) = (under(a), under(b));
            format!(
                "(case {} of inl(v{d}) -> {a} inr(v{d}) -> {b} end)",
                here(s)
            )
        }
    }
}

const VAULT: &str = "extern \"vault\" {
  fn key(): Secret@r
  fn sign(k: &Secret@r): I32
  fn look(): I32
}
";

/// The program as the function `name`. Before the region ends, the host looks
/// for keys in the memory.
fn function(name: &str, e: &E, t: &T) -> String {
    let e = text(0, e);
    let (e, ty) = match t {
        T::Num => (e, "I32"),
        T::Bool => (format!("(if {e} then 1 else 0)"), "I32"),
        _ => (e, "()"),
    };
    format!("fn {name}(): {ty} = region r {{ let n = {e} in (look(); n) }}\n")
}

/// All of the compiler up to the wasm, or the name of its type error. Any
/// other error is a fault of the test: that text is no Ephapax program, so the
/// refusal says nothing about the rules.
fn compile(functions: &str) -> Result<Vec<u8>, String> {
    let src = format!("{VAULT}{functions}fn main(): I32 = 1");
    let core =
        match ephapax_driver::load_source(&src, "p", None, None).and_then(Program::into_merged) {
            Ok(core) => core,
            Err(DriverError::Type { error, .. }) => {
                let error = format!("{:?}", error.error);
                let end = error.find(|c: char| !c.is_alphanumeric());
                return Err(error[..end.unwrap_or(error.len())].to_string());
            }
            Err(error) => panic!("{error}\n{src}"),
        };
    Ok(ephapax_wasm::compile_module(&core).unwrap_or_else(|e| panic!("{e}\n{src}")))
}

const KEYS: [&[u8; 16]; 2] = [b"first key 012345", b"other key 678901"];

/// What the host sees: `g` it gave a key, `s2` or `s3` it was asked about the
/// first or the other one, `!` it found a key when the program was done.
#[derive(Default)]
struct Host {
    given: usize,
    seen: String,
}

fn memory(caller: &mut Caller<'_, Host>) -> wasmtime::Memory {
    match caller.get_export("memory") {
        Some(Extern::Memory(memory)) => memory,
        _ => panic!("no memory"),
    }
}

fn key(mut caller: Caller<'_, Host>) -> i32 {
    let bytes = KEYS[caller.data().given % 2];
    caller.data_mut().given += 1;
    caller.data_mut().seen.push('g');
    let mut call = |name: &str, args: (i32, i32)| {
        let f = caller.get_export(name).and_then(Extern::into_func).unwrap();
        let f = f.typed::<(i32, i32), i32>(&caller).unwrap();
        f.call(&mut caller, args).unwrap()
    };
    let start = call("__ephapax_bump_alloc", (16, 0));
    let handle = call("__ephapax_string_new", (start, 16));
    let memory = memory(&mut caller);
    memory.write(&mut caller, start as usize, bytes).unwrap();
    handle
}

fn sign(mut caller: Caller<'_, Host>, handle: i32) -> i32 {
    let memory = memory(&mut caller);
    let data = memory.data(&caller);
    let word = |at: usize| u32::from_le_bytes(data[at..at + 4].try_into().unwrap()) as usize;
    let (start, len) = (word(handle as usize), word(handle as usize + 4));
    let found = KEYS.iter().position(|k| data[start..start + len] == k[..]);
    let answer = found.map_or(9, |i| i as i32 + 2);
    write!(caller.data_mut().seen, "s{answer}").unwrap();
    answer
}

fn look(mut caller: Caller<'_, Host>) -> i32 {
    let memory = memory(&mut caller);
    let data = memory.data(&caller);
    if data.windows(16).any(|w| KEYS.iter().any(|k| w == &k[..])) {
        caller.data_mut().seen.push('!');
    }
    1
}

/// Runs the functions `p0`, `p1` and so on of one module: the result of each,
/// and what the host sees.
fn run(wasm: &[u8], count: usize) -> Vec<String> {
    let mut config = Config::new();
    config.cranelift_opt_level(OptLevel::None);
    let engine = Engine::new(&config).unwrap();
    let module = Module::new(&engine, wasm).expect("valid wasm");
    let mut linker = Linker::new(&engine);
    linker.func_wrap("vault", "key", key).unwrap();
    linker.func_wrap("vault", "sign", sign).unwrap();
    linker.func_wrap("vault", "look", look).unwrap();
    linker.define_unknown_imports_as_traps(&module).unwrap();
    let mut store = Store::new(&engine, Host::default());
    let instance = linker.instantiate(&mut store, &module).unwrap();
    (0..count)
        .map(|i| {
            *store.data_mut() = Host::default();
            let f = instance.get_typed_func::<(), i32>(&mut store, &format!("p{i}"));
            match f.unwrap().call(&mut store, ()) {
                Ok(n) => format!("Gives:{n}:{}", store.data().seen),
                Err(e) => format!("Traps:{e:?}"),
            }
        })
        .collect()
}

/// What the host sees of a verdict: it does not see `Secret.eq` or an erase.
fn host_part(verdict: &str) -> String {
    let (head, trace) = verdict.rsplit_once(':').expect("a trace");
    let trace = trace.replace("e0", "").replace("e1", "").replace('w', "");
    format!("{head}:{trace}")
}

/// Compares the compiler with the verdicts: the differences, and the number
/// of programs that both accept and that give the same.
fn compare(corpus: &Found, verdicts: &str) -> (String, usize) {
    let lines: Vec<&str> = verdicts.lines().collect();
    let stale = "the verdict file is out of date: see formal/experiments/promise/SECRET.md";
    assert_eq!(lines.len(), corpus.len(), "{stale}");
    let threads = std::thread::available_parallelism().map_or(1, usize::from);
    let work: Vec<(String, String, &str)> = corpus
        .iter()
        .zip(lines)
        .map(|((e, t), line)| {
            let (verdict, program) = line.split_once(' ').expect("a verdict and a program");
            assert_eq!(program, coq(e), "{stale}");
            assert_ne!(verdict, "Stuck", "{program}");
            (function("NAME", e, t), verdict.to_string(), program)
        })
        .collect();
    let parts: Vec<(String, usize)> = std::thread::scope(|scope| {
        let parts = work.chunks(work.len().div_ceil(threads));
        let running: Vec<_> = parts
            .map(|part| scope.spawn(|| compare_part(part)))
            .collect();
        running.into_iter().map(|t| t.join().unwrap()).collect()
    });
    let equal = parts.iter().map(|(_, n)| n).sum();
    (parts.into_iter().map(|(d, _)| d).collect(), equal)
}

fn compare_part(work: &[(String, String, &str)]) -> (String, usize) {
    let mut found = vec![String::new(); work.len()];
    let (mut accepted, mut equal) = (Vec::new(), 0);
    for (i, (source, verdict, program)) in work.iter().enumerate() {
        match (compile(&source.replace("NAME", "p")), verdict.as_str()) {
            (Ok(_), _) => accepted.push(i),
            (Err(_), "Refused") => {}
            (Err(error), _) => found[i] = format!("only-model-accepts {error} {program}\n"),
        }
    }
    for some in accepted.chunks(50) {
        let functions: String = some
            .iter()
            .enumerate()
            .map(|(n, i)| work[*i].0.replace("NAME", &format!("p{n}")))
            .collect();
        let wasm = compile(&functions).expect("each function compiles alone");
        for (i, got) in some.iter().zip(run(&wasm, some.len())) {
            let (_, verdict, program) = &work[*i];
            if verdict == "Refused" {
                found[*i] = format!("only-compiler-accepts {got} {program}\n");
            } else if got == host_part(verdict) {
                equal += 1;
            } else {
                found[*i] = format!("runs-differ {got} {verdict} {program}\n");
            }
        }
    }
    (found.concat(), equal)
}

fn root(path: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(path)
}

/// The programs alone, one on each line. `verdicts.sh` reads this.
#[test]
#[ignore = "writes the file named by PROGRAMS, for verdicts.sh"]
fn write_programs() {
    let mut out = String::new();
    for (e, _) in corpus(sizes()) {
        out += &coq(&e);
        out.push('\n');
    }
    std::fs::write(std::env::var("PROGRAMS").expect("PROGRAMS"), out).unwrap();
}

/// The compiler and the model agree, but for the differences in the file.
#[test]
fn the_compiler_follows_the_model_on_every_small_program() {
    let read = |path: &PathBuf| std::fs::read_to_string(path).unwrap();
    let verdicts = read(&root("formal/experiments/promise/secret-verdicts.txt"));
    let (differences, equal) = compare(&corpus(sizes()), &verdicts);
    assert!(!differences.contains("runs-differ"), "{differences}");
    let known = root("src/ephapax-cli/tests/secret-differences.txt");
    if std::env::var_os("UPDATE_DIFFERENCES").is_some() {
        std::fs::write(&known, &differences).unwrap();
    }
    let known = read(&known);
    for line in differences.lines() {
        assert!(known.lines().any(|k| k == line), "new difference: {line}");
    }
    assert_eq!(differences.lines().count(), known.lines().count(), "gone");
    // Not a comparison of two empty lists.
    assert!(equal > 250, "only {equal} programs run on both sides");

    // The compiler accepts more in one case only: a function that borrows a
    // secret from outside. The model has no such functions. The compiler
    // tracks the loan: `secret_type.rs` tests that such a function cannot be
    // called after the erase.
    for line in known.lines().filter(|l| l.starts_with("only-compiler")) {
        assert!(line.contains(" Gives:") && !line.contains('!'), "{line}");
        assert!(line.contains("(Fn "), "{line}");
        assert!(line.contains("(Lend ") || line.contains("(Eq "), "{line}");
    }
}

/// The differences on a larger file, made with `SIZES` and `verdicts.sh`.
#[test]
#[ignore = "reads the file named by VERDICTS"]
fn a_larger_run() {
    let verdicts = std::fs::read_to_string(std::env::var("VERDICTS").expect("VERDICTS")).unwrap();
    let (differences, equal) = compare(&corpus(sizes()), &verdicts);
    std::fs::write(std::env::var("OUT").expect("OUT"), &differences).unwrap();
    println!(
        "programs: {}, the same run: {equal}, differences: {}",
        verdicts.lines().count(),
        differences.lines().count()
    );
}
