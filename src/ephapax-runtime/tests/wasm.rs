// SPDX-License-Identifier: MPL-2.0
// Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

//! The runtime as WebAssembly, unoptimised and optimised, with and without
//! `std`. An address is 32 bits there, so the native build cannot run it.
//!
//! These tests need the Rust target, so they are ignored by default. CI has
//! a job for them.
//!
//! ```bash
//! rustup target add wasm32-unknown-unknown
//! cargo test -p ephapax-runtime --test wasm -- --ignored
//! ```

use std::path::Path;
use std::process::Command;
use wasmtime::{Engine, Instance, Memory, Module, Store, Trap, WasmParams, WasmResults};

struct Runtime {
    store: Store<()>,
    instance: Instance,
    memory: Memory,
}

impl Runtime {
    fn new(engine: &Engine, module: &Module) -> Self {
        let mut store = Store::new(engine, ());
        let instance = Instance::new(&mut store, module, &[]).expect("no imports");
        let memory = instance.get_memory(&mut store, "memory").expect("memory");
        let mut runtime = Runtime {
            store,
            instance,
            memory,
        };
        runtime.call::<(), ()>("init", ());
        runtime
    }

    fn try_call<P: WasmParams, R: WasmResults>(
        &mut self,
        name: &str,
        params: P,
    ) -> wasmtime::Result<R> {
        let name = format!("__ephapax_{name}");
        self.instance
            .get_typed_func::<P, R>(&mut self.store, &name)?
            .call(&mut self.store, params)
    }

    fn call<P: WasmParams, R: WasmResults>(&mut self, name: &str, params: P) -> R {
        self.try_call(name, params)
            .unwrap_or_else(|e| panic!("{name}: {e:?}"))
    }

    fn string(&mut self, text: &str) -> u32 {
        let data: u32 = self.call("bump_alloc", text.len() as u32);
        self.memory
            .write(&mut self.store, data as usize, text.as_bytes())
            .expect("in memory");
        self.call("string_new", (data, text.len() as u32))
    }

    fn text(&mut self, handle: u32) -> String {
        let ptr = self.call::<u32, u32>("string_ptr", handle) as usize;
        let len = self.call::<u32, u32>("string_len", handle) as usize;
        String::from_utf8(self.memory.data(&self.store)[ptr..ptr + len].to_vec()).expect("text")
    }

    fn count(&self, text: &str) -> usize {
        self.memory
            .data(&self.store)
            .windows(text.len())
            .filter(|w| *w == text.as_bytes())
            .count()
    }
}

/// Run `test` on each build of the runtime.
fn on_each_build(name: &str, test: impl Fn(&mut Runtime)) {
    for release in [false, true] {
        for std in [false, true] {
            // A directory for each test and build: the outer `cargo test`
            // holds the lock of its own.
            let dir =
                Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{name}-{release}-{std}"));
            let mut cargo = Command::new(env!("CARGO"));
            cargo
                .args(["rustc", "--quiet", "--lib", "--crate-type", "cdylib"])
                .args(["--target", "wasm32-unknown-unknown", "--manifest-path"])
                .arg(concat!(env!("CARGO_MANIFEST_DIR"), "/Cargo.toml"))
                .arg("--target-dir")
                .arg(&dir);
            if release {
                cargo.arg("--release");
            }
            if !std {
                cargo.arg("--no-default-features");
            }
            assert!(cargo.status().expect("cargo runs").success());
            let profile = if release { "release" } else { "debug" };
            let wasm = dir.join(format!(
                "wasm32-unknown-unknown/{profile}/ephapax_runtime.wasm"
            ));
            println!("release: {release}, std: {std}");
            let engine = Engine::default();
            let module = Module::from_file(&engine, &wasm).expect("valid module");
            test(&mut Runtime::new(&engine, &module));
        }
    }
}

#[test]
#[ignore = "needs the target wasm32-unknown-unknown; CI runs it"]
fn strings_are_joined_and_erased() {
    on_each_build("strings", |rt| {
        let (top, secret) = (rt.string("TOP"), rt.string("SECRET"));
        let joined = rt.call("string_concat", (top, secret));
        assert_eq!(rt.text(joined), "TOPSECRET");
        assert_eq!(rt.count("SECRET"), 1, "the parts are erased");
        rt.call::<u32, ()>("string_drop", joined);
        assert_eq!(rt.count("SECRET"), 0);

        // A region erases what is not dropped, and gives its memory back.
        let before: u32 = rt.call("bump_alloc", 0u32);
        assert_eq!(rt.call::<(), u32>("region_enter", ()), 1);
        rt.string("SECRET");
        assert_eq!(rt.call::<(), u32>("in_region", ()), 1);
        assert_eq!(rt.call::<(), u32>("region_exit", ()), 1);
        assert_eq!(rt.count("SECRET"), 0);
        assert_eq!(rt.call::<u32, u32>("bump_alloc", 0), before);
        assert_eq!(rt.call::<(), u32>("region_exit", ()), 0, "no region");

        // A new start erases too.
        rt.string("SECRET");
        rt.call::<(), ()>("init", ());
        assert_eq!(rt.count("SECRET"), 0);
        for _ in 0..64 {
            assert_eq!(rt.call::<(), u32>("region_enter", ()), 1);
        }
        assert_eq!(rt.call::<(), u32>("region_enter", ()), 0, "64 at most");
    });
}

#[test]
#[ignore = "needs the target wasm32-unknown-unknown; CI runs it"]
fn joining_erases_both_parts() {
    on_each_build("both-parts", |rt| {
        let (left, right) = (rt.string("LEFT"), rt.string("RIGHT"));
        let joined = rt.call("string_concat", (left, right));
        assert_eq!(rt.text(joined), "LEFTRIGHT");
        for part in ["LEFT", "RIGHT"] {
            assert_eq!(rt.count(part), 1, "only the copy of {part} is left");
        }
        // The headers are erased too: a handle of a part has no text.
        assert_eq!((rt.text(left), rt.text(right)), Default::default());
    });
}

#[test]
#[ignore = "needs the target wasm32-unknown-unknown; CI runs it"]
fn the_heap_is_apart_from_the_memory_of_rust() {
    on_each_build("heap", |rt| {
        // What Rust has: its stack and its variables.
        let first: u32 = rt.call("bump_alloc", 1u32);
        let own = rt.memory.data(&rt.store)[..first as usize].to_vec();
        // Three times the first memory, so the heap has to grow.
        for i in 0..50 {
            let at: u32 = rt.call("bump_alloc", 65_537u32);
            assert_eq!(at % 4, 0);
            rt.memory
                .write(&mut rt.store, at as usize, &[0xAB; 65_537])
                .expect("in memory");
            assert_eq!(rt.call::<(), u32>("in_region", ()), 0, "round {i}");
        }
        let marks = |memory: &[u8]| memory.iter().filter(|b| **b == 0xAB).count();
        let now = &rt.memory.data(&rt.store)[..first as usize];
        assert_eq!(marks(now), marks(&own));

        // Too much memory is a trap, not a wrong address.
        for size in [u32::MAX, u32::MAX - 65_536] {
            let error = rt.try_call::<u32, u32>("bump_alloc", size).unwrap_err();
            assert!(error.downcast_ref::<Trap>().is_some(), "{error:?}");
        }
    });
}

#[test]
#[ignore = "needs the target wasm32-unknown-unknown; CI runs it"]
fn lists_grow_and_keep_their_elements() {
    on_each_build("lists", |rt| {
        // An odd length before the list: its header must stay aligned.
        rt.string("odd");
        let mut list: u32 = rt.call("list_new", 0u32);
        for i in 0..100 {
            let packed: i64 = rt.call("list_append", (list, i * 3));
            list = packed as u32;
        }
        assert_eq!(rt.call::<u32, u32>("list_len", list), 100);
        for i in 0..100 {
            assert_eq!(rt.call::<(u32, i32), i32>("list_get", (list, i)), i * 3);
        }
        assert_eq!(rt.call::<u32, i32>("list_pop", list), 297);
    });
}
