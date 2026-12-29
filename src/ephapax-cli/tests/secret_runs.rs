// SPDX-License-Identifier: MPL-2.0
// Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//
//! Programs with the type `Secret` run (docs/specs/SECRET-TYPE-PROPOSAL.adoc,
//! step 2). Each test looks at the memory of the program: a secret that the
//! program has erased must be nowhere in it. [`random_programs`] also
//! compares wasm with the interpreter.

use ephapax_interp::{Interpreter, SecretBytes, Value};
use ephapax_syntax::Module as AstModule;
use std::sync::{Arc, LazyLock};
use wasmparser::{Operator, Parser, Payload};
use wasmtime::{Caller, Config, Engine, Extern, Instance, Linker, Module, OptLevel, Store};

/// The secrets that the host has. No program has the text of one. The
/// first two are the same.
const KEYS: [&[u8]; 7] = [
    b"KEY-one\0\xff\xfe-0123456789abcdef",
    b"KEY-one\0\xff\xfe-0123456789abcdef",
    b"KEY-two\0\xff\xfe-0123456789abcdef",
    b"KEY-one\0\xff\xfe-0123456789abcdeF",
    b"kEY-one\0\xff\xfe-0123456789abcdef",
    b"KEY-short",
    b"",
];

const VAULT: &str = "extern \"vault\" {
  fn key(n: I32): Secret@r
  fn sign(k: &Secret@r): I32
}
data Card = Card(Secret@r, I32)
data Maybe(a) = Nothing | Just(a)
data Keys = End | More(Secret@r, Keys)
fn keep(k: Secret@r): Secret@r = k
fn same(a: &Secret@r, b: &Secret@r): I32 = if Secret.eq(a, b) then 1 else 0
fn finish(k: Secret@r): I32 = (Secret.erase(k); 1)
fn id<T>(x: T): T = x
";

/// The program with the text `VAULT + src`, as `ephapax run` gets it.
fn load(src: &str) -> AstModule {
    let features = ephapax_driver::Features {
        unstable_core: true,
    };
    let text = format!("{VAULT}{src}");
    ephapax_driver::load_source_with(&text, "p", None, None, features)
        .and_then(ephapax_driver::Program::into_merged)
        .unwrap_or_else(|e| panic!("{e:?}\n{src}"))
}

fn compile(src: &str) -> Vec<u8> {
    ephapax_wasm::compile_module(&load(src)).unwrap_or_else(|e| panic!("{e}\n{src}"))
}

/// The store has the signature of each secret that the program lent.
type Host = Vec<i32>;

/// What [`KEYS`]`[n]` has as its signature. The host makes it from the bytes
/// that it finds in the memory of the program.
fn signature(bytes: &[u8]) -> i32 {
    bytes.iter().fold(7, |n: i32, b| {
        n.wrapping_mul(31).wrapping_add(i32::from(*b))
    })
}

/// `key`: put a secret into the memory of the program.
fn give(mut caller: Caller<'_, Host>, n: i32) -> i32 {
    let bytes = KEYS[n as usize];
    let mut call = |name: &str, args: (i32, i32)| {
        let f = caller.get_export(name).and_then(Extern::into_func).unwrap();
        let f = f.typed::<(i32, i32), i32>(&caller).unwrap();
        f.call(&mut caller, args).unwrap()
    };
    let len = bytes.len() as i32;
    let at = call("__ephapax_bump_alloc", (len, 0));
    let handle = call("__ephapax_string_new", (at, len));
    let memory = caller.get_export("memory").unwrap().into_memory().unwrap();
    memory.write(&mut caller, at as usize, bytes).unwrap();
    handle
}

/// `sign`: read the secret that the program lends.
fn sign(mut caller: Caller<'_, Host>, handle: i32) -> i32 {
    let memory = caller.get_export("memory").unwrap().into_memory().unwrap();
    let data = memory.data(&caller);
    let word = |at: usize| u32::from_le_bytes(data[at..at + 4].try_into().unwrap()) as usize;
    let (at, len) = (word(handle as usize), word(handle as usize + 4));
    let signed = signature(&data[at..at + len]);
    caller.data_mut().push(signed);
    signed
}

struct Ended {
    /// The result of `main`, or `None` for a trap.
    result: Option<i32>,
    memory: Vec<u8>,
    /// The memory after `__ephapax_wipe`.
    wiped: Vec<u8>,
    signed: Vec<i32>,
}

static ENGINE: LazyLock<Engine> = LazyLock::new(|| {
    // Compiling takes most of the time of these small programs.
    let mut config = Config::new();
    config.cranelift_opt_level(OptLevel::None);
    Engine::new(&config).unwrap()
});

fn start(engine: &Engine, wasm: &[u8]) -> (Store<Host>, Instance) {
    let module = Module::new(engine, wasm).expect("valid wasm");
    let mut store = Store::new(engine, Host::new());
    let mut linker = Linker::new(engine);
    linker.func_wrap("vault", "key", give).unwrap();
    linker.func_wrap("vault", "sign", sign).unwrap();
    linker.define_unknown_imports_as_traps(&module).unwrap();
    let instance = linker.instantiate(&mut store, &module).unwrap();
    (store, instance)
}

fn run(src: &str) -> Ended {
    run_wasm(&compile(src))
}

fn run_wasm(wasm: &[u8]) -> Ended {
    let (mut store, instance) = start(&ENGINE, wasm);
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
    Ended {
        result,
        memory,
        wiped: mem.data(&store).to_vec(),
        signed: store.into_data(),
    }
}

/// How many times a part of a key is in `memory`.
fn keys_in(memory: &[u8]) -> usize {
    let parts: [&[u8]; 4] = [b"EY-", b"\xff\xfe-", b"0123", b"cde"];
    let at = |part: &[u8]| memory.windows(part.len()).filter(|w| *w == part).count();
    parts.map(at).iter().sum()
}

#[test]
fn a_secret_is_erased_where_its_life_ends() {
    let zero = signature(KEYS[0]);
    let two = signature(KEYS[2]);
    for (body, want) in [
        ("let! k = key(0) in let n = sign(&k) in (Secret.erase(k); n)", zero),
        ("let! k = key(0) in let n = sign(&k) in (drop(k); n)", zero),
        ("(Secret.erase(key(0)); 1)", 1),
        ("(drop(key(0)); 1)", 1),
        ("let! k = key(0) in if 1 == 2 then (Secret.erase(k); 1) else (drop(k); 2)", 2),
        // The bytes are the same after each way to hand a secret on.
        ("let! k = keep(key(2)) in let n = sign(&k) in (finish(k); n)", two),
        ("let! k = id(key(2)) in let n = sign(&k) in finish(k) * n", two),
        ("let! k = region s { key(2) } in let n = sign(&k) in (Secret.erase(k); n)", two),
        ("let! k = region s { let x = (1, 2) in key(2) } in let n = sign(&k) in (Secret.erase(k); n)", two),
        ("let! p = region s { (key(0), key(2)) } in let (a, b) = p in
            let n = sign(&b) in (Secret.erase(a); Secret.erase(b); n)", two),
        ("let f = fn(x: I32) -> key(x) in let! k = f(2) in let n = sign(&k) in (Secret.erase(k); n)", two),
        ("let! k = key(2) in let f = fn(x: I32) -> x + sign(&k) in let n = f(1) in (Secret.erase(k); n)", two + 1),
        ("let! k = key(2) in let b = &k in let n = sign(b) in (Secret.erase(k); n)", two),
        // In other values.
        ("let! c = Card(key(2), 5) in match c of | Card(k, n) => let m = sign(&k) in (Secret.erase(k); m + n) end", two + 5),
        ("let! c = Card(key(0), 5) in (drop(c); 1)", 1),
        ("let! l = [key(0), key(2), key(5)] in (drop(l); 1)", 1),
        ("let! l = region s { [key(0), key(2)] } in (drop(l); 1)", 1),
        ("let! t = (key(0), 1, key(2)) in (drop(t); 1)", 1),
        ("let! r = { a = key(0), b = 1 } in (drop(r); 1)", 1),
        ("let! o = Just(key(2)) in match o of | Nothing => 0
            | Just(k) => let n = sign(&k) in (Secret.erase(k); n) end", two),
        ("let! o = region s { Just(key(2)) } in (drop(o); 1)", 1),
        ("let! l = More(key(0), More(key(2), End)) in (drop(l); 1)", 1),
        ("let! l = region s { More(key(0), More(key(2), End)) } in (drop(l); 1)", 1),
        ("match More(key(2), More(key(0), End)) of | End => 0
            | More(k, rest) => let n = sign(&k) in (Secret.erase(k); drop(rest); n) end", two),
    ] {
        let ended = run(&format!("fn main(): I32 = region r {{ {body} }}"));
        assert_eq!(ended.result, Some(want), "{body}");
        assert_eq!(keys_in(&ended.memory), 0, "{body}");
        // Before the region ends, too.
        let ended = run(&format!(
            "fn main(): I32 = region r {{ let n = ({body}) in n + [1][5] }}"
        ));
        assert_eq!(ended.result, None, "{body}");
        assert_eq!(keys_in(&ended.memory), 0, "trap after {body}");
    }
}

/// The search for a key finds one: the program stops while it has a secret.
#[test]
fn a_trap_leaves_a_secret_that_the_host_can_wipe() {
    let ended = run("fn main(): I32 = region r {
        let! k = key(0) in let n = [1][5] in (Secret.erase(k); n) }");
    assert_eq!(ended.result, None);
    assert_eq!(keys_in(&ended.memory), 4);
    assert_eq!(keys_in(&ended.wiped), 0);
}

/// A region gives its memory back, also when its value is a secret.
#[test]
fn a_secret_that_leaves_a_region_keeps_no_other_memory() {
    let used = |secret: &str| {
        let ended = run(&format!(
            "fn main(): I32 = region r {{
               let! k = {secret} in let n = [1][5] in (Secret.erase(k); n) }}"
        ));
        assert_eq!(keys_in(&ended.memory), 4, "{secret}");
        u32::from_le_bytes(ended.memory[..4].try_into().unwrap())
    };
    let alone = used("region s { key(0) }");
    let more = used("region s { let! a = key(2) in (Secret.erase(a); key(0)) }");
    assert_eq!(alone, more);
}

#[test]
fn secret_eq_compares_every_byte() {
    for (i, a) in KEYS.iter().enumerate() {
        for (j, b) in KEYS.iter().enumerate() {
            let ended = run(&format!(
                "fn main(): I32 = region r {{ let! a = key({i}) in let! b = key({j}) in
                 let n = if Secret.eq(&a, &b) then 1 else 0 in
                 let m = same(&a, &b) in let o = same(&b, &b) in
                 let s = sign(&a) in let t = sign(&b) in
                 (Secret.erase(a); Secret.erase(b); n + 10 * m + 100 * o) }}"
            ));
            let want = if a == b { 111 } else { 100 };
            assert_eq!(ended.result, Some(want), "{i} {j}");
            assert_eq!(ended.signed, [signature(a), signature(b)], "{i} {j}");
            assert_eq!(keys_in(&ended.memory), 0, "{i} {j}");
        }
    }
}

/// The host gets no function that takes or gives a secret.
#[test]
fn a_function_with_a_secret_in_its_type_is_not_exported() {
    let wasm = compile(
        "fn lend(k: &Secret@r): I32 = sign(k)
         fn wrap(k: Secret@r): Card = Card(k, 1)
         fn maker(n: I32): I32 -> Secret@r = fn(x: I32) -> key(x + n)
         fn twice(n: I32): I32 = n + n
         fn joined(s: String@r): String@r = s
         fn main(): I32 = region r { let! k = id(key(0)) in let n = lend(&k) in
           let! c = wrap(k) in (drop(c); let f = maker(0) in (drop(f(1)); twice(n))) }",
    );
    let (mut store, instance) = start(&ENGINE, &wasm);
    let names: Vec<String> = instance
        .exports(&mut store)
        .map(|e| e.name().to_string())
        .filter(|name| !name.starts_with("__ephapax_"))
        .collect();
    assert_eq!(names, ["memory", "twice", "joined", "main"]);
    let twice = signature(KEYS[0]).wrapping_mul(2);
    assert_eq!(run_wasm(&wasm).result, Some(twice));
}

/// For each function in `wasm` that reads single bytes: how many calls of it
/// there are in the module, and the first branch or
/// address that depends on a byte, if there is one.
///
/// Each value on the stack and in a local is either free of the bytes or
/// not. A local that gets a byte once has one from then on, also at the
/// start of a loop, so this goes over the code until nothing changes.
fn byte_readers(wasm: &[u8]) -> Vec<(usize, Result<(), String>)> {
    let (mut readers, mut calls) = (Vec::new(), Vec::new());
    let mut index = 0;
    for payload in Parser::new(0).parse_all(wasm) {
        let body = match payload.expect("valid wasm") {
            Payload::CodeSectionEntry(body) => body,
            // Each import is a function, and those come first.
            Payload::ImportSection(imports) => {
                index = imports.count();
                continue;
            }
            _ => continue,
        };
        let ops: Vec<Operator> = body
            .get_operators_reader()
            .unwrap()
            .into_iter()
            .collect::<Result<_, _>>()
            .unwrap();
        if ops
            .iter()
            .any(|op| matches!(op, Operator::I32Load8U { .. }))
        {
            readers.push((index, no_branch_on_a_byte(&ops)));
        }
        calls.extend(ops.iter().filter_map(|op| match op {
            Operator::Call { function_index } => Some(*function_index),
            _ => None,
        }));
        index += 1;
    }
    let calls_of = |reader| calls.iter().filter(|call| **call == reader).count();
    readers
        .into_iter()
        .map(|(reader, verdict)| (calls_of(reader), verdict))
        .collect()
}

fn no_branch_on_a_byte(ops: &[Operator]) -> Result<(), String> {
    use Operator as O;
    let mut locals = [false; 32];
    loop {
        let before = locals;
        let mut stack: Vec<bool> = Vec::new();
        for op in ops {
            let mut pop = || stack.pop().unwrap_or(false);
            let free = |byte: bool| match byte {
                true => Err(format!("{op:?} depends on a byte")),
                false => Ok(()),
            };
            match op {
                O::Block { .. } | O::Loop { .. } | O::End | O::Br { .. } | O::Unreachable => {}
                O::If { .. } | O::BrIf { .. } => free(pop())?,
                // The result of the function: one bit for the program.
                O::Return => {
                    pop();
                }
                O::I32Const { .. } => stack.push(false),
                O::LocalGet { local_index } => stack.push(locals[*local_index as usize]),
                O::LocalSet { local_index } => locals[*local_index as usize] |= pop(),
                O::LocalTee { local_index } => {
                    let value = pop();
                    locals[*local_index as usize] |= value;
                    stack.push(value);
                }
                O::I32Load { .. } => {
                    free(pop())?;
                    stack.push(false);
                }
                O::I32Load8U { .. } => {
                    free(pop())?;
                    stack.push(true);
                }
                O::I32Eqz => {
                    let value = pop();
                    stack.push(value);
                }
                O::I32Add | O::I32Sub | O::I32Xor | O::I32Or | O::I32Eq | O::I32Ne => {
                    let value = pop() | pop();
                    stack.push(value);
                }
                // This test does not know if its time depends on its operand.
                other => return Err(format!("{other:?} is new in this function")),
            }
        }
        if locals == before {
            return Ok(());
        }
    }
}

/// `String` equality stops at the first difference, so it shows that the
/// check finds a branch on a byte. A module that compares no secrets has no
/// function for it.
#[test]
fn no_branch_of_secret_eq_depends_on_a_byte() {
    let with = compile(
        "fn main(): I32 = region r { let! a = key(0) in let! b = key(1) in
         let n = same(&a, &b) in (Secret.erase(a); Secret.erase(b); n) }",
    );
    let readers = byte_readers(&with);
    assert_eq!(readers.len(), 2, "{readers:?}");
    let (calls, verdict) = &readers[0];
    let string_eq = verdict.as_ref().expect_err("stops at a difference");
    assert!(string_eq.contains("If"), "{string_eq}");
    assert_eq!(*calls, 0, "secrets are not compared as strings");
    assert_eq!(readers[1], (1, Ok(())));

    let without = ephapax_parser::parse_module("fn main(): I32 = 1", "m").unwrap();
    let without = ephapax_wasm::compile_module(&without).unwrap();
    assert_eq!(byte_readers(&without).len(), 1);
}

/// Each secret of `args`, for the interpreter, and its bytes.
fn secrets(args: &[usize]) -> (Vec<Value>, Vec<Arc<SecretBytes>>) {
    args.iter()
        .map(|n| {
            let secret = Value::secret(KEYS[*n].to_vec(), "host".into());
            let Value::Secret { bytes, .. } = &secret else {
                unreachable!()
            };
            let bytes = bytes.clone();
            (secret, bytes)
        })
        .unzip()
}

#[test]
fn the_interpreter_erases_a_secret_and_shows_none() {
    let (mut values, bytes) = secrets(&[0, 2]);
    let two = Value::pair(values.pop().unwrap(), values.pop().unwrap());
    for shown in [format!("{two}"), format!("{two:?}"), format!("{bytes:?}")] {
        assert_eq!(shown.matches("<secret>").count(), 2, "{shown}");
        assert_eq!(
            shown
                .replace("<secret>", "")
                .trim_matches(['(', ')', '[', ']']),
            ", "
        );
    }
    assert!(two.is_linear());
    assert!(bytes.iter().all(|b| !b.is_empty()));

    let mut interp = Interpreter::new();
    interp.load_module(&load(
        "fn early(a: Secret@r): I32 = (Secret.erase(a); [1][5])
         fn both(p: (Secret@r, Secret@r)): I32 = (drop(p); [1][5])
         fn late(a: Secret@r): I32 = let n = [1][5] in (Secret.erase(a); n)
         fn main(): I32 = 1",
    ));
    // The bytes are gone at the erase, not when the last copy is.
    let held = two.clone();
    interp.call("both", vec![two]).expect_err("stops");
    assert!(bytes.iter().all(|b| b.is_empty()));
    drop(held);
    for function in ["early", "late"] {
        let (values, bytes) = secrets(&[0]);
        let held = values.clone();
        interp.call(function, values).expect_err("stops");
        assert_eq!(bytes[0].is_empty(), function == "early", "{function}");
        // A trap leaves it, until nothing has the secret.
        drop(held);
        assert_eq!(Arc::strong_count(&bytes[0]), 1, "{function}");
    }
}

/// The checker refuses these programs. The interpreter does not trust it.
#[test]
fn the_interpreter_stops_a_wrong_use_of_a_secret() {
    let src = "fn twice(k: Secret@host): I32 = (Secret.erase(k); Secret.erase(k); 1)
        fn escape(k: Secret@host): Secret@host = region host { k }
        fn compare(k: Secret@host): Bool = Secret.eq(k, 1)";
    let mut interp = Interpreter::new();
    interp.load_module(&ephapax_parser::parse_module(src, "m").unwrap());
    for (function, want) in [
        ("twice", "Linear value used after consumption"),
        ("escape", "A secret escaped its region"),
        ("compare", "expected two borrowed secrets, got Secret, I32"),
    ] {
        let (values, _) = secrets(&[0]);
        let error = interp.call(function, values).expect_err(function);
        assert!(error.to_string().contains(want), "{function}: {error}");
    }
}

/// A type of the random programs.
#[derive(Clone, Debug, PartialEq)]
enum T {
    Secret,
    Pair(Box<T>, Box<T>),
    List(Box<T>),
    Maybe(Box<T>),
    Card,
}

/// The value of a binding: the keys inside it, in order.
type Held = (String, T, Vec<usize>);

struct Gen {
    seed: u64,
    names: u32,
    /// If the program stops with a trap.
    traps: bool,
}

impl Gen {
    fn below(&mut self, n: usize) -> usize {
        self.seed ^= self.seed << 13;
        self.seed ^= self.seed >> 7;
        self.seed ^= self.seed << 17;
        (self.seed >> 11) as usize % n
    }

    fn fresh(&mut self) -> String {
        self.names += 1;
        format!("v{}", self.names)
    }

    /// Take a random binding out of `scope`.
    fn take(&mut self, scope: &mut Vec<Held>) -> Held {
        let i = self.below(scope.len());
        scope.remove(i)
    }

    /// An expression that uses up each binding of `scope`, and its value.
    fn rest(&mut self, mut scope: Vec<Held>, fuel: u32) -> (String, i32) {
        if scope.is_empty() {
            let n = self.below(100) as i32;
            return (n.to_string(), n);
        }
        let choice = if fuel == 0 { 0 } else { self.below(16) };
        let fuel = fuel.saturating_sub(1);
        let x = self.fresh();
        match choice {
            0 | 1 => {
                let (name, ty, _) = self.take(&mut scope);
                let end = match self.below(3) {
                    0 if ty == T::Secret => format!("Secret.erase({name})"),
                    1 if ty == T::Secret => format!("finish({name})"),
                    _ => format!("drop({name})"),
                };
                let (rest, v) = self.rest(scope, fuel);
                (format!("({end}; {rest})"), v)
            }
            // Compare two secrets, or one with itself.
            2..=5 => {
                let secrets: Vec<_> = scope.iter().filter(|(_, t, _)| *t == T::Secret).collect();
                if secrets.is_empty() {
                    return self.rest(scope, fuel);
                }
                let (a, _, ka) = secrets[self.below(secrets.len())].clone();
                let (b, _, kb) = secrets[self.below(secrets.len())].clone();
                let same = i32::from(KEYS[ka[0]] == KEYS[kb[0]]);
                let code = match self.below(4) {
                    0 => format!("same(&{a}, &{b})"),
                    1 => format!("(let b{x} = &{a} in if Secret.eq(b{x}, &{b}) then 1 else 0)"),
                    2 => format!("(let f{x} = fn(i: I32) -> if Secret.eq(&{a}, &{b}) then i else 0 in f{x}(1))"),
                    _ => format!("(if Secret.eq(&{a}, &{b}) then 1 else 0)"),
                };
                let (rest, v) = self.rest(scope, fuel);
                (
                    format!("(let {x} = {code} in let r{x} = {rest} in {x} * 1000 + r{x})"),
                    same * 1000 + v,
                )
            }
            // Move one.
            6 | 7 => {
                let (name, ty, keys) = self.take(&mut scope);
                let value = match self.below(4) {
                    0 if ty == T::Secret => format!("keep({name})"),
                    1 => format!("id({name})"),
                    2 => name,
                    _ => format!("region q{x} {{ {name} }}"),
                };
                scope.push((x.clone(), ty, keys));
                let (rest, v) = self.rest(scope, fuel);
                (format!("(let! {x} = {value} in {rest})"), v)
            }
            // Put some in another value.
            8..=10 => {
                let (name, ty, mut keys) = self.take(&mut scope);
                let same_type = scope.iter().position(|(_, t, _)| *t == ty);
                let boxed = Box::new(ty.clone());
                let (value, ty) = match self.below(4) {
                    0 if !scope.is_empty() => {
                        let (other, t, more) = self.take(&mut scope);
                        keys.extend(more);
                        (format!("({name}, {other})"), T::Pair(boxed, Box::new(t)))
                    }
                    1 if same_type.is_some() => {
                        let (other, _, more) = scope.remove(same_type.unwrap());
                        keys.extend(more);
                        (format!("[{name}, {other}]"), T::List(boxed))
                    }
                    2 if ty == T::Secret => (format!("Card({name}, 7)"), T::Card),
                    _ => (format!("Just({name})"), T::Maybe(boxed)),
                };
                let value = match self.below(3) {
                    0 => format!("region q{x} {{ {value} }}"),
                    _ => value,
                };
                scope.push((x.clone(), ty, keys));
                let (rest, v) = self.rest(scope, fuel);
                (format!("(let! {x} = {value} in {rest})"), v)
            }
            // Take a value apart. Nothing can take a secret out of a list.
            11..=13 => {
                let (name, ty, mut keys) = self.take(&mut scope);
                match ty {
                    T::Pair(a, b) => {
                        let y = self.fresh();
                        let second = keys.split_off(count(&a, &keys));
                        scope.push((x.clone(), *a, keys));
                        scope.push((y.clone(), *b, second));
                        let (rest, v) = self.rest(scope, fuel);
                        (format!("(let ({x}, {y}) = {name} in {rest})"), v)
                    }
                    T::Maybe(a) => {
                        let nothing = self.rest(scope.clone(), 0).0;
                        scope.push((x.clone(), *a, keys));
                        let (rest, v) = self.rest(scope, fuel);
                        (format!("(match {name} of | Nothing => {nothing} | Just({x}) => {rest} end)"), v)
                    }
                    T::Card => {
                        scope.push((x.clone(), T::Secret, keys));
                        let (rest, v) = self.rest(scope, fuel);
                        (format!("(match {name} of | Card({x}, n{x}) => let r{x} = {rest} in n{x} + r{x} end)"), v + 7)
                    }
                    T::Secret | T::List(_) => {
                        scope.push((name, ty, keys));
                        self.rest(scope, fuel)
                    }
                }
            }
            // Two paths.
            14 => {
                let (a, v) = self.rest(scope.clone(), fuel);
                let traps = self.traps;
                let (b, w) = self.rest(scope, fuel);
                match self.below(2) {
                    // The other path does not run, and neither does its trap.
                    0 => {
                        self.traps = traps;
                        (format!("(if 1 == 1 then {a} else {b})"), v)
                    }
                    _ if !traps => (format!("(if 1 == 2 then {a} else {b})"), w),
                    _ => (format!("(if 1 == 1 then {a} else {b})"), v),
                }
            }
            _ => {
                let (rest, v) = self.rest(scope, fuel);
                if self.below(6) > 0 {
                    return (rest, v);
                }
                self.traps = true;
                (format!("(let {x} = [1][5] in {rest})"), v)
            }
        }
    }
}

/// How many of `keys`, which start with those of a value of type `ty`,
/// belong to it.
fn count(ty: &T, keys: &[usize]) -> usize {
    match ty {
        T::Secret | T::Card => 1,
        T::Maybe(a) => count(a, keys),
        T::Pair(a, b) => {
            let first = count(a, keys);
            first + count(b, &keys[first..])
        }
        // A list has two elements.
        T::List(a) => {
            let first = count(a, keys);
            first + count(a, &keys[first..])
        }
    }
}

/// Random programs that use each secret up on every path. The value of each
/// is known from its text. Wasm and the interpreter must both give it, or
/// both stop with a trap.
#[test]
fn random_programs() {
    let programs: u64 = std::env::var("PROGRAMS").map_or(120, |n| n.parse().unwrap());
    let from: u64 = std::env::var("FROM").map_or(1, |n| n.parse().unwrap());
    let (mut trapped, mut equal) = (0, 0);
    for seed in from..from + programs {
        let mut gen = Gen {
            seed: seed.wrapping_mul(0x9E37_79B9_7F4A_7C15),
            names: 0,
            traps: false,
        };
        let keys: Vec<usize> = (0..=gen.below(4)).map(|_| gen.below(KEYS.len())).collect();
        let held = keys.iter().enumerate();
        let scope = held.map(|(i, k)| (format!("k{i}"), T::Secret, vec![*k]));
        let (body, value) = gen.rest(scope.collect(), 12);
        let params: Vec<_> = (0..keys.len()).map(|i| format!("k{i}: Secret@r")).collect();
        let args: Vec<_> = keys.iter().map(|k| format!("key({k})")).collect();
        let body = format!("fn body({}): I32 = {body}", params.join(", "));
        let call = format!("body({})", args.join(", "));
        let want = (!gen.traps).then_some(value);
        trapped += usize::from(gen.traps);
        equal += usize::from(value >= 1000);

        let core = load(&format!("{body}\nfn main(): I32 = region r {{ {call} }}"));
        let ended = run_wasm(&ephapax_wasm::compile_module(&core).unwrap());
        assert_eq!(ended.result, want, "seed {seed}\n{body}");
        assert_eq!(keys_in(&ended.wiped), 0, "seed {seed}\n{body}");
        if want.is_some() {
            assert_eq!(keys_in(&ended.memory), 0, "seed {seed}\n{body}");
            // Erased before the region ends, too.
            let ended = run(&format!(
                "{body}\nfn main(): I32 = region r {{ {call} + [1][5] }}"
            ));
            assert_eq!(ended.result, None, "seed {seed}\n{body}");
            assert_eq!(keys_in(&ended.memory), 0, "seed {seed}, trap\n{body}");
        }

        let mut interp = Interpreter::new();
        interp.load_module(&core);
        let (values, bytes) = secrets(&keys);
        let held = values.clone();
        let result = match interp.call("body", values) {
            Ok(Value::I32(n)) => Some(n),
            Err(ephapax_interp::RuntimeError::IndexOutOfBounds { .. }) => None,
            other => panic!("seed {seed}: {other:?}\n{body}"),
        };
        assert_eq!(result, want, "seed {seed}, interpreter\n{body}");
        let erased = bytes.iter().all(|b| b.is_empty());
        assert!(erased || want.is_none(), "seed {seed}, interpreter\n{body}");
        drop(held);
    }
    let programs = programs as usize;
    assert!(
        trapped * 20 > programs && trapped * 2 < programs,
        "{trapped}"
    );
    assert!(equal * 5 > programs, "{equal}");
}

/// A benchmark, not a gate: the time on a shared machine is not reliable.
/// `cargo test --release -p ephapax-cli --test secret_runs -- --ignored --nocapture`
///
/// The same code with the comparison of strings, which stops at the first
/// difference, shows what this can measure.
#[test]
#[ignore = "a benchmark"]
fn the_time_of_secret_eq() {
    use std::time::{Duration, Instant};
    const ROUNDS: usize = 2000;
    const CALLS: u32 = 1000;
    let program = |key: usize| {
        compile(&format!(
            "extern \"bench\" {{ fn clock(n: I32): I32 }}
             fn loop(n: I32, a: &Secret@r, b: &Secret@r): I32 =
               if n == 0 then 0 else same(a, b) + loop(n - 1, a, b)
             fn main(): I32 = region r {{ let! a = key(0) in let! b = key({key}) in
               let s = clock(0) in let n = loop({CALLS}, &a, &b) in let e = clock(0) in
               (Secret.erase(a); Secret.erase(b); n) }}"
        ))
    };
    // The two helpers have the same type, so a call of one can become a
    // call of the other. There are 5 imports; see the `OFFSET_`s.
    let (secret_eq, string_eq) = ([0x10, 5 + 15], [0x10, 5 + 10]);
    let with_string_eq = |mut wasm: Vec<u8>| {
        let calls: Vec<usize> = (0..wasm.len() - 1)
            .filter(|i| wasm[*i..*i + 2] == secret_eq)
            .collect();
        assert_eq!(calls.len(), 1);
        wasm[calls[0]..calls[0] + 2].copy_from_slice(&string_eq);
        wasm
    };
    let engine = Engine::default();
    let median = |wasm: &[u8]| {
        let module = Module::new(&engine, wasm).unwrap();
        let mut linker = Linker::<Host>::new(&engine);
        linker.func_wrap("vault", "key", give).unwrap();
        linker.func_wrap("vault", "sign", sign).unwrap();
        let ticks = Arc::new(std::sync::Mutex::new(Vec::<Instant>::new()));
        let clock = ticks.clone();
        linker
            .func_wrap("bench", "clock", move |n: i32| {
                clock.lock().unwrap().push(Instant::now());
                n
            })
            .unwrap();
        linker.define_unknown_imports_as_traps(&module).unwrap();
        let mut store = Store::new(&engine, Host::new());
        let instance = linker.instantiate(&mut store, &module).unwrap();
        let main = instance
            .get_typed_func::<(), i32>(&mut store, "main")
            .unwrap();
        for _ in 0..ROUNDS {
            main.call(&mut store, ()).unwrap();
        }
        let ticks = ticks.lock().unwrap();
        let mut times: Vec<Duration> = ticks.chunks(2).map(|t| t[1] - t[0]).collect();
        times.sort();
        times[ROUNDS / 2].as_nanos() as f64 / f64::from(CALLS)
    };
    println!("ns for each call    first  last  equal");
    for name in ["Secret.eq", "string =="] {
        let times = [4, 3, 1].map(|key| {
            let wasm = program(key);
            match name {
                "Secret.eq" => median(&wasm),
                _ => median(&with_string_eq(wasm)),
            }
        });
        println!("{name}  {times:.1?}");
    }
}
