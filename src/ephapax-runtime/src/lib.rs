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
    // In WASM, we can't do much - just loop forever
    loop {}
}

/// String handle: offset into linear memory
pub type StringHandle = u32;

/// Memory layout constants
pub mod layout {
    /// Offset of bump pointer
    pub const BUMP_PTR: usize = 0;
    /// Offset of region stack pointer
    pub const REGION_SP: usize = 4;
    /// Start of region stack
    pub const REGION_STACK: usize = 8;
    /// Maximum region stack depth
    pub const MAX_REGION_DEPTH: usize = 64;
    /// Start of heap
    pub const HEAP_START: usize = REGION_STACK + MAX_REGION_DEPTH * 4;
}

/// Initialise runtime memory
///
/// # Safety
///
/// Must be called before any other runtime functions.
/// Assumes linear memory is properly allocated.
#[no_mangle]
pub unsafe extern "C" fn __ephapax_init() {
    // Set initial bump pointer
    core::ptr::write(layout::BUMP_PTR as *mut u32, layout::HEAP_START as u32);
    // Set initial region stack pointer (empty)
    core::ptr::write(layout::REGION_SP as *mut u32, layout::REGION_STACK as u32);
}

/// Bump allocate `size` bytes, return pointer
///
/// # Safety
///
/// Assumes runtime has been initialised and sufficient memory is available.
#[no_mangle]
pub unsafe extern "C" fn __ephapax_bump_alloc(size: u32) -> u32 {
    let bump_ptr = core::ptr::read(layout::BUMP_PTR as *const u32);
    let new_ptr = bump_ptr + size;
    core::ptr::write(layout::BUMP_PTR as *mut u32, new_ptr);
    bump_ptr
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

    let new_len = len1 + len2;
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
    let heap_end = core::ptr::read(layout::BUMP_PTR as *const u32);
    if ptr >= layout::HEAP_START as u32 && ptr < heap_end && len <= heap_end - ptr {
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
    let region_sp = core::ptr::read(layout::REGION_SP as *const u32);

    // Bounds check: ensure we don't exceed maximum region depth
    let max_sp = (layout::REGION_STACK + layout::MAX_REGION_DEPTH * 4) as u32;
    if region_sp >= max_sp {
        // Region stack full - cannot nest deeper
        return 0;
    }

    let bump_ptr = core::ptr::read(layout::BUMP_PTR as *const u32);

    // Push bump_ptr onto region stack
    core::ptr::write(region_sp as *mut u32, bump_ptr);

    // Increment region stack pointer
    core::ptr::write(layout::REGION_SP as *mut u32, region_sp + 4);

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
    let region_sp = core::ptr::read(layout::REGION_SP as *const u32);

    // Bounds check: ensure we have a region to exit
    if region_sp <= layout::REGION_STACK as u32 {
        // No region to exit - stack underflow
        return 0;
    }

    // Decrement and read saved bump_ptr
    let new_sp = region_sp - 4;
    let saved_bump = core::ptr::read(new_sp as *const u32);

    // Nothing that was allocated in the region stays in memory.
    let bump_ptr = core::ptr::read(layout::BUMP_PTR as *const u32);
    wipe(saved_bump, bump_ptr.saturating_sub(saved_bump));

    // Restore bump pointer (effectively frees all region allocations)
    core::ptr::write(layout::BUMP_PTR as *mut u32, saved_bump);
    core::ptr::write(layout::REGION_SP as *mut u32, new_sp);

    1 // Success
}

/// Check if we're in any region
///
/// # Safety
///
/// Assumes runtime has been initialised.
#[no_mangle]
pub unsafe extern "C" fn __ephapax_in_region() -> u32 {
    let region_sp = core::ptr::read(layout::REGION_SP as *const u32);
    if region_sp > layout::REGION_STACK as u32 {
        1
    } else {
        0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_string_from_char() {
        unsafe {
            // Initialize a small memory region for testing
            let mut memory = vec![0u8; 1024];
            let base = memory.as_mut_ptr();

            // Initialize runtime
            core::ptr::write(base as *mut u32, layout::HEAP_START as u32);

            // This test needs proper WASM memory simulation
            // For now, just verify the function signature is correct
        }
    }
}
