// SPDX-License-Identifier: MPL-2.0
// Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>

//! The interpreter erases a string before it frees the memory of it.
//!
//! The allocator of this test looks at each block that is freed. This is
//! the only test in the file, because it sees the blocks of all threads.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering};

use ephapax_interp::Interpreter;
use ephapax_parser::parse_module;

/// The number of freed blocks that still had the joined text.
static LEFT: AtomicUsize = AtomicUsize::new(0);

struct Looks;

unsafe impl GlobalAlloc for Looks {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // Zeros, so that no byte of the block is unknown.
        System.alloc_zeroed(layout)
    }

    // `realloc` is the default one: `alloc`, copy, then this.
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        let bytes = std::slice::from_raw_parts(block, layout.size());
        // The start is enough: a string that grows leaves a part of it.
        let joined = |w: &[u8]| w.starts_with(b"TOP") && w.ends_with(b"HI");
        if bytes.windows(5).any(joined) {
            LEFT.fetch_add(1, Ordering::Relaxed);
        }
        System.dealloc(block, layout);
    }
}

#[global_allocator]
static LOOKS: Looks = Looks;

#[test]
fn no_freed_block_has_a_string() {
    let joined = "String.concat(String.new@r(\"TOP\"), String.new@r(\"HIDDEN\"))";
    for body in [
        "String.len($)",
        "let! s = $ in (drop(s); 1)",
        "let s = $ in 1",
        "let s = $ in String.len(&s)",
        "let s = $ in if $ == s then 1 else 2",
        "let p = [$, $] in 1",
        "let p = ($, 1) in let q = p in 1",
        "let s = $ in let g = fn(x: I32) -> x + String.len(&s) in g(1)",
        "String.len(String.concat($, String.new@r(\"more\")))",
        "let s = $ in [1][5] + String.len(&s)",
    ] {
        let src = format!("fn main(): I32 = region r {{ {body} }}").replace('$', joined);
        let module = parse_module(&src, "t").unwrap_or_else(|e| panic!("{e:?}\n{src}"));
        LEFT.store(0, Ordering::Relaxed);
        let mut interpreter = Interpreter::new();
        interpreter.load_module(&module);
        let result = interpreter.call("main", vec![]);
        assert_eq!(result.is_err(), body.contains("[5]"), "{src}\n{result:?}");
        drop((result, interpreter));
        assert_eq!(LEFT.load(Ordering::Relaxed), 0, "{src}");
    }
    // The search does find one.
    drop(["TOP", "HIDDEN"].concat());
    assert_eq!(LEFT.load(Ordering::Relaxed), 1);
}
