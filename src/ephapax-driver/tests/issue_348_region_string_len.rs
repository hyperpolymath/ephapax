// SPDX-License-Identifier: MPL-2.0
//! Issue #348: a region whose body is a `let`-bound `String.new@r`
//! followed by `String.len` must compile to a structurally valid module.

fn compile_and_validate(source: &str) {
    let program = ephapax_driver::load_source(source, "issue_348.eph", None, None)
        .expect("the program parses and type-checks");
    let module = program.into_merged().expect("the program merges");
    let wasm = ephapax_wasm::compile_module(&module).expect("codegen accepts the program");
    wasmparser::validate(&wasm).expect("the emitted wasm is structurally valid");
}

#[test]
fn region_let_string_new_then_string_len_is_valid_wasm() {
    compile_and_validate(
        "module seam_access\n\nfn main(): I32 = region r {\n    let s = String.new@r(\"hi\") in String.len(s)\n}\n",
    );
}

#[test]
fn region_let_lin_string_new_then_string_len_is_valid_wasm() {
    compile_and_validate(
        "fn main(): I32 =\n  region r {\n    let! s = String.new@r(\"hi\")\n    String.len(s)\n  }\n",
    );
}

#[test]
fn region_let_string_new_then_string_len_is_valid_wasm_with_debug_info() {
    let source = "module seam_access\n\nfn main(): I32 = region r {\n    let s = String.new@r(\"hi\") in String.len(s)\n}\n";
    let program = ephapax_driver::load_source(source, "issue_348.eph", None, None)
        .expect("the program parses and type-checks");
    let module = program.into_merged().expect("the program merges");
    let wasm = ephapax_wasm::compile_module_with_debug(&module, "issue_348.eph")
        .expect("codegen accepts the program");
    wasmparser::validate(&wasm).expect("the emitted wasm is structurally valid");
}
