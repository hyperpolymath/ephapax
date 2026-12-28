// SPDX-License-Identifier: MPL-2.0
// Owner: Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
// SPDX-FileCopyrightText: 2025 Jonathan D.A. Jewell

//! Ephapax WASM Runtime
//!
//! Low-level runtime support for Ephapax compiled to WebAssembly.
//! This provides the memory management primitives used by generated code.

#![cfg_attr(not(feature = "std"), no_std)]

// Additional modules for self-hosting compiler
pub mod list;

// Panic handler for no_std environments (WASM target)
#[cfg(all(not(feature = "std"), not(test), target_arch = "wasm32"))]
#[panic_handler]
fn panic(_info: &core::panic::PanicInfo) -> ! {
    // A trap, so that the host knows. A loop would never return to it.
    core::arch::wasm32::unreachable()
}

/// String handle: offset into linear memory
pub type StringHandle = u32;

/// Maximum depth of nested regions.
pub const MAX_REGION_DEPTH: usize = 64;

/// The state of the allocator. It is in variables, not at fixed addresses:
/// address 0 is the null pointer, and an optimised build makes a write to it
/// a trap; and the low addresses of the memory are the stack of Rust.
/// WebAssembly has one thread here, so `Relaxed` is an ordinary access.
mod state {
    use super::MAX_REGION_DEPTH;
    use core::sync::atomic::AtomicU32;

    /// Start of the heap, or 0 before `__ephapax_init`.
    pub static HEAP_START: AtomicU32 = AtomicU32::new(0);
    /// The next free address.
    pub static BUMP: AtomicU32 = AtomicU32::new(0);
    /// The end of the memory that the heap has.
    pub static HEAP_END: AtomicU32 = AtomicU32::new(0);
    /// The number of regions that are open.
    pub static DEPTH: AtomicU32 = AtomicU32::new(0);
    /// For each open region, the next free address when it began.
    pub static REGIONS: [AtomicU32; MAX_REGION_DEPTH] =
        [const { AtomicU32::new(0) }; MAX_REGION_DEPTH];
}
use core::sync::atomic::Ordering::Relaxed;

const PAGE: u32 = 65536;

/// Add pages for `bytes` to the memory. Returns the address of the first
/// one, or `None` when there is no more memory.
fn grow(bytes: u32) -> Option<u32> {
    #[cfg(target_arch = "wasm32")]
    {
        let old = core::arch::wasm32::memory_grow::<0>(bytes.div_ceil(PAGE) as usize);
        (old != usize::MAX).then(|| old as u32 * PAGE)
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let _ = bytes;
        None
    }
}

/// Stop the program: memory that is not there must not be written.
fn out_of_memory() -> ! {
    panic!("ephapax-runtime: out of memory")
}

/// Initialise the runtime. The heap is new pages at the end of the memory,
/// which nothing else uses. A second call erases the heap and starts again.
///
/// # Safety
///
/// Must be called before any other runtime function. Each handle from
/// before the call is dead.
#[no_mangle]
pub unsafe extern "C" fn __ephapax_init() {
    let mut start = state::HEAP_START.load(Relaxed);
    if start == 0 {
        start = grow(PAGE).unwrap_or_else(|| out_of_memory());
        state::HEAP_START.store(start, Relaxed);
        state::HEAP_END.store(start + PAGE, Relaxed);
    } else {
        wipe(start, state::BUMP.load(Relaxed) - start);
    }
    state::BUMP.store(start, Relaxed);
    state::DEPTH.store(0, Relaxed);
}

/// Bump allocate `size` bytes, return the address, a multiple of 4. Traps
/// when there is no more memory, before `__ephapax_init`, and when other
/// code took the pages that come after the heap.
///
/// # Safety
///
/// The runtime must be initialised.
#[no_mangle]
pub unsafe extern "C" fn __ephapax_bump_alloc(size: u32) -> u32 {
    let start = state::BUMP.load(Relaxed);
    if start == 0 {
        panic!("ephapax-runtime: not initialised");
    }
    let next = start
        .checked_add(size)
        .and_then(|end| end.checked_next_multiple_of(4))
        .unwrap_or_else(|| out_of_memory());
    let end = state::HEAP_END.load(Relaxed);
    if next > end {
        let pages = (next - end).div_ceil(PAGE);
        if grow(next - end) != Some(end) {
            out_of_memory();
        }
        state::HEAP_END.store(end.saturating_add(pages * PAGE), Relaxed);
    }
    state::BUMP.store(next, Relaxed);
    start
}

/// Create a new string from data pointer and length
/// Returns a handle (pointer to string header)
///
/// # Safety
///
/// `data_ptr` must point to valid memory of at least `len` bytes.
#[no_mangle]
pub unsafe extern "C" fn __ephapax_string_new(data_ptr: u32, len: u32) -> StringHandle {
    // Allocate header (8 bytes: ptr + len)
    let handle = __ephapax_bump_alloc(8);

    // Store pointer
    core::ptr::write(handle as *mut u32, data_ptr);
    // Store length
    core::ptr::write((handle + 4) as *mut u32, len);

    handle
}

/// Get the length of a string
///
/// # Safety
///
/// `handle` must be a valid string handle.
#[no_mangle]
pub unsafe extern "C" fn __ephapax_string_len(handle: StringHandle) -> u32 {
    core::ptr::read((handle + 4) as *const u32)
}

/// Get the data pointer of a string
///
/// # Safety
///
/// `handle` must be a valid string handle.
#[no_mangle]
pub unsafe extern "C" fn __ephapax_string_ptr(handle: StringHandle) -> u32 {
    core::ptr::read(handle as *const u32)
}

/// Concatenate two strings, consuming both handles
/// Returns a new handle
///
/// # Safety
///
/// Both handles must be valid string handles.
#[no_mangle]
pub unsafe extern "C" fn __ephapax_string_concat(
    h1: StringHandle,
    h2: StringHandle,
) -> StringHandle {
    let ptr1 = core::ptr::read(h1 as *const u32);
    let len1 = core::ptr::read((h1 + 4) as *const u32);
    let ptr2 = core::ptr::read(h2 as *const u32);
    let len2 = core::ptr::read((h2 + 4) as *const u32);

    let new_len = len1.checked_add(len2).unwrap_or_else(|| out_of_memory());
    let new_data = __ephapax_bump_alloc(new_len);

    // Copy first string
    core::ptr::copy_nonoverlapping(ptr1 as *const u8, new_data as *mut u8, len1 as usize);

    // Copy second string
    core::ptr::copy_nonoverlapping(
        ptr2 as *const u8,
        (new_data + len1) as *mut u8,
        len2 as usize,
    );

    // Both operands are consumed, and their bytes are copied.
    __ephapax_string_drop(h1);
    __ephapax_string_drop(h2);

    // Create new handle
    __ephapax_string_new(new_data, new_len)
}

/// Overwrite `len` bytes at `ptr` with zeros. The writes are volatile, so
/// the compiler cannot remove them as writes to memory that is not read.
unsafe fn wipe(ptr: u32, len: u32) {
    for i in 0..len {
        core::ptr::write_volatile((ptr + i) as *mut u8, 0);
    }
}

/// Drop a string: overwrite its bytes and its header with zeros. The
/// memory is given back on region exit. Bytes outside the heap (a literal)
/// belong to the program and stay.
///
/// # Safety
///
/// `handle` must be a valid string handle, and is dead after the call.
#[no_mangle]
pub unsafe extern "C" fn __ephapax_string_drop(handle: StringHandle) {
    let ptr = __ephapax_string_ptr(handle);
    let len = __ephapax_string_len(handle);
    let heap_end = state::BUMP.load(Relaxed);
    if ptr >= state::HEAP_START.load(Relaxed) && ptr < heap_end && len <= heap_end - ptr {
        wipe(ptr, len);
    }
    wipe(handle, 8);
}

// ============================================================================
// STRING OPERATIONS FOR SELF-HOSTING COMPILER
// ============================================================================

/// Get character code at index (returns -1 if out of bounds)
///
/// # Safety
///
/// `handle` must be a valid string handle.
#[no_mangle]
pub unsafe extern "C" fn __ephapax_string_char_code(handle: StringHandle, idx: i32) -> i32 {
    let ptr = __ephapax_string_ptr(handle);
    let len = __ephapax_string_len(handle) as i32;

    if idx < 0 || idx >= len {
        return -1;
    }

    let byte_ptr = ptr as *const u8;
    *byte_ptr.offset(idx as isize) as i32
}

/// Extract substring (returns new string handle)
///
/// # Safety
///
/// `handle` must be a valid string handle.
#[no_mangle]
pub unsafe extern "C" fn __ephapax_string_substr(
    handle: StringHandle,
    start: i32,
    substr_len: i32,
) -> StringHandle {
    let ptr = __ephapax_string_ptr(handle);
    let len = __ephapax_string_len(handle) as i32;

    // Bounds checking
    if start < 0 || start >= len || substr_len <= 0 {
        // Return empty string
        return __ephapax_string_new(0, 0);
    }

    let actual_len = if start + substr_len > len {
        len - start
    } else {
        substr_len
    };

    // Allocate new string data
    let new_data = __ephapax_bump_alloc(actual_len as u32);

    // Copy substring
    let src_ptr = (ptr as *const u8).offset(start as isize);
    core::ptr::copy_nonoverlapping(src_ptr, new_data as *mut u8, actual_len as usize);

    // Create handle
    __ephapax_string_new(new_data, actual_len as u32)
}

/// Create string from single character code
///
/// # Safety
///
/// char_code should be valid byte value (0-255)
#[no_mangle]
pub unsafe extern "C" fn __ephapax_string_from_char(char_code: i32) -> StringHandle {
    if !(0..=255).contains(&char_code) {
        // Return empty string for invalid char
        return __ephapax_string_new(0, 0);
    }

    // Allocate 1 byte
    let new_data = __ephapax_bump_alloc(1);
    *(new_data as *mut u8) = char_code as u8;

    __ephapax_string_new(new_data, 1)
}

/// String equality comparison
///
/// # Safety
///
/// Both handles must be valid string handles.
#[no_mangle]
pub unsafe extern "C" fn __ephapax_string_eq(h1: StringHandle, h2: StringHandle) -> i32 {
    let ptr1 = __ephapax_string_ptr(h1);
    let len1 = __ephapax_string_len(h1);
    let ptr2 = __ephapax_string_ptr(h2);
    let len2 = __ephapax_string_len(h2);

    if len1 != len2 {
        return 0;
    }

    if len1 == 0 {
        return 1; // Both empty
    }

    // SAFETY: Both handles are valid string handles (function contract above), so
    // `ptr1`/`ptr2` and `len1`/`len2` are matched ptr+len pairs as written by
    // `__ephapax_string_new`, each pointing at `len` valid bytes. The `len1 == 0`
    // early-return above guarantees `len > 0` here, and the `len1 != len2` guard
    // makes the two slices equal length. The slices are read-only and never escape
    // this function.
    let slice1 = core::slice::from_raw_parts(ptr1 as *const u8, len1 as usize);
    let slice2 = core::slice::from_raw_parts(ptr2 as *const u8, len2 as usize);

    if slice1 == slice2 {
        1
    } else {
        0
    }
}

// ============================================================================
// REGION MANAGEMENT
// ============================================================================

/// Enter a new region: save current bump pointer
///
/// Returns 1 on success, 0 if region stack is full.
///
/// # Safety
///
/// Must not exceed maximum region depth.
#[no_mangle]
pub unsafe extern "C" fn __ephapax_region_enter() -> u32 {
    let depth = state::DEPTH.load(Relaxed);
    let Some(region) = state::REGIONS.get(depth as usize) else {
        // Region stack full - cannot nest deeper
        return 0;
    };
    region.store(state::BUMP.load(Relaxed), Relaxed);
    state::DEPTH.store(depth + 1, Relaxed);

    1 // Success
}

/// Exit region: restore bump pointer, freeing all region allocations
///
/// Returns 1 on success, 0 if no region is active (underflow).
///
/// # Safety
///
/// Must have a matching `__ephapax_region_enter` call.
#[no_mangle]
pub unsafe extern "C" fn __ephapax_region_exit() -> u32 {
    let Some(depth) = state::DEPTH.load(Relaxed).checked_sub(1) else {
        // No region to exit - stack underflow
        return 0;
    };
    let saved_bump = state::REGIONS[depth as usize].load(Relaxed);

    // Nothing that was allocated in the region stays in memory.
    wipe(saved_bump, state::BUMP.load(Relaxed) - saved_bump);

    // Restore bump pointer (effectively frees all region allocations)
    state::BUMP.store(saved_bump, Relaxed);
    state::DEPTH.store(depth, Relaxed);

    1 // Success
}

/// Check if we're in any region
///
/// # Safety
///
/// Assumes runtime has been initialised.
#[no_mangle]
pub unsafe extern "C" fn __ephapax_in_region() -> u32 {
    u32::from(state::DEPTH.load(Relaxed) > 0)
}
