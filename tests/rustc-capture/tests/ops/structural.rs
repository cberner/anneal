// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `Clone`, `PartialEq`, and `Ord` impls of library types whose method only
//! applies the method of the parts
//! (`Trusted.MirSemantics.StructuralContracts`), and the derives that call
//! them.

use serde_json::{Value, json};

use crate::{common::*, targets::captured_for};

fn int(width: &str) -> Value {
    json!({"kind": "int", "width": width, "signed": false})
}

fn vec_of(elem: Value) -> Value {
    json!({"kind": "vec", "elem": elem})
}

/// The derived impls of structs with `Vec`, `Option`, and `bool` fields all
/// capture, except two that the census names. `Debug::fmt` calls a `Formatter`,
/// so the request excludes it. `Hash::hash` is generic over the `Hasher`, and
/// nothing here calls it.
#[test]
fn captures_derives_on_vec_option_and_bool_fields() {
    let fixture = Capture::new(
        b"#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]\n\
          pub struct DVec { pub v: Vec<u8>, pub n: usize }\n\
          #[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]\n\
          pub struct DOpt { pub v: Option<Vec<u8>>, pub b: bool }\n\
          #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]\n\
          pub struct DScalar { pub v: u8 }\n",
    );
    let out = fixture
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    assert_eq!(manifest["unsupported"], json!([]));
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let census = manifest["census"].as_array().unwrap();
    for ty in ["DVec", "DOpt", "DScalar"] {
        for method in [
            "core::clone::Clone>::clone",
            "core::cmp::PartialEq>::eq",
            "core::cmp::PartialOrd>::partial_cmp",
            "core::cmp::Ord>::cmp",
        ] {
            let identity = format!("rust-path-v1::<{ty} as {method}");
            assert!(bodies.iter().any(|b| b["identity"] == identity), "{identity}");
        }
        let hash = format!("<{ty} as core::hash::Hash>::hash");
        let item = census.iter().find(|item| item["path"] == hash).expect("census names `hash`");
        assert_eq!(item["selected"], json!(false), "{item}");
        assert_eq!(item["generic"], json!({"instances": [], "instantiable_downstream": true}));
    }
    let ops = core_calls(&manifest);
    let option = json!({"kind": "option", "elem": vec_of(int("i8"))});
    for op in [
        json!({"kind": "clone", "ty": vec_of(int("i8"))}),
        json!({"kind": "eq", "ty": vec_of(int("i8")), "is_ne": false}),
        json!({"kind": "cmp", "ty": vec_of(int("i8"))}),
        json!({"kind": "clone", "ty": option}),
        json!({"kind": "eq", "ty": option, "is_ne": false}),
        json!({"kind": "cmp", "ty": option}),
        json!({"kind": "cmp", "ty": {"kind": "bool"}}),
    ] {
        assert!(ops.contains(&json!({"kind": "structural", "op": op})), "{op}: {ops:?}");
    }
}

/// With 32-bit pointers the same derives make the same calls.
#[test]
fn captures_derives_for_a_target_with_32_bit_pointers() {
    let source = "#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]\n\
        pub struct S { pub v: Vec<u16>, pub n: Option<usize>, pub b: bool, pub t: (u64, u8) }";
    let arm = captured_for("armv7-unknown-linux-gnueabihf", source);
    let kinds = |fixture: &Capture| -> Vec<Value> {
        let calls = core_calls(&fixture.manifest());
        calls.iter().map(|op| json!([op["kind"], op["op"]["kind"]])).collect()
    };
    assert_eq!(kinds(&arm), kinds(&captured_for("x86_64-unknown-linux-gnu", source)));
    for kind in ["clone", "eq", "cmp"] {
        assert!(kinds(&arm).contains(&json!(["structural", kind])), "{:?}", kinds(&arm));
    }
    compile_captured_lean_if_trusted_sources_present(&arm.output.join("Captured.lean"));
}

/// The derived impls compare a field of type `T` by a call, also when `T` is an
/// integer.
#[test]
fn captures_derives_on_fields_of_generic_type() {
    let ops = selected_core_calls(
        "#[derive(PartialEq, Eq, PartialOrd, Ord)]\n\
         pub struct G<T>(pub T, pub Vec<u8>);\n\
         pub fn selected(a: &G<u32>, b: &G<u32>) -> (bool, core::cmp::Ordering) {\n\
             (a == b, a.cmp(b))\n\
         }",
    );
    let eq = json!({"kind": "eq", "ty": int("i32"), "is_ne": false});
    assert!(ops.contains(&json!({"kind": "structural", "op": eq})), "{ops:?}");
}

#[test]
fn captures_structural_comparisons_of_library_types() {
    for (ty, captured) in [
        ("Vec<u8>", vec_of(int("i8"))),
        ("Vec<Vec<u16>>", vec_of(vec_of(int("i16")))),
        ("Box<Vec<usize>>", json!({"kind": "box", "pointee": vec_of(int("isize"))})),
        ("Option<Vec<u8>>", json!({"kind": "option", "elem": vec_of(int("i8"))})),
        // `[u8]` has operations of its own, but `[i8]` has none.
        ("[u16]", json!({"kind": "slice", "elem": int("i16")})),
        (
            "[i8]",
            json!({"kind": "slice", "elem": {"kind": "int", "width": "i8", "signed": true}}),
        ),
        ("bool", json!({"kind": "bool"})),
        ("char", json!({"kind": "char"})),
    ] {
        for (ret, body, op) in [
            ("bool", "a == b", json!({"kind": "eq", "ty": captured, "is_ne": false})),
            ("bool", "a != b", json!({"kind": "eq", "ty": captured, "is_ne": true})),
            ("core::cmp::Ordering", "a.cmp(b)", json!({"kind": "cmp", "ty": captured})),
        ] {
            let source = format!("pub fn selected(a: &{ty}, b: &{ty}) -> {ret} {{ {body} }}");
            let expected = json!({"kind": "structural", "op": op});
            assert_eq!(selected_core_calls(&source), [expected], "{source}");
        }
    }
}

#[test]
fn captures_structural_clones_of_library_types() {
    for (ty, kind) in [
        ("Vec<P>", "vec"),
        ("Box<Vec<u8>>", "box"),
        ("Option<P>", "adt_enum"),
        ("Result<P, u8>", "adt_enum"),
        ("Result<u8, P>", "adt_enum"),
        ("[P; 2]", "array"),
        ("[u8; 4]", "array"),
        ("(usize, P)", "struct"),
        ("(P, (bool, char))", "struct"),
    ] {
        let source = format!(
            "#[derive(Clone)]\npub struct P(pub Vec<u8>);\n\
             pub fn selected(a: &{ty}) -> {ty} {{ a.clone() }}"
        );
        let calls = selected_core_calls(&source);
        assert_eq!(calls.len(), 1, "{ty}: {calls:?}");
        assert_eq!(calls[0]["kind"], "structural", "{ty}: {calls:?}");
        assert_eq!(calls[0]["op"]["kind"], "clone", "{ty}: {calls:?}");
        assert_eq!(calls[0]["op"]["ty"]["kind"], kind, "{ty}: {calls:?}");
    }
}

/// The model orders values part by part. It never calls a hand-written impl,
/// which may do anything. `element_impls.rs` has the functions for which
/// capture runs the code of the library instead.
#[test]
fn refuses_cmp_that_runs_a_hand_written_impl() {
    for ty in ["Vec<S>", "Box<S>", "Vec<Outer>", "(u8, S)", "[S]"] {
        assert_selected_refused(
            &format!(
                "use core::cmp::Ordering;\n\
                 #[derive(PartialEq, PartialOrd, Eq)]\n\
                 pub struct S(pub Vec<u8>);\n\
                 impl Ord for S {{ fn cmp(&self, _: &S) -> Ordering {{ Ordering::Equal }} }}\n\
                 #[derive(PartialEq, PartialOrd, Eq, Ord)]\n\
                 pub struct Outer {{ pub s: S, pub n: u8 }}\n\
                 pub fn selected(a: &{ty}, b: &{ty}) -> Ordering {{ a.cmp(b) }}"
            ),
            "the `Ord` impl of `S` is not derived",
        );
    }
}

/// Floats compare by value, not by their parts (NaN is not equal to itself).
/// `Box` is fundamental, so a crate may implement a trait for a `Box` of its
/// own type, instead of the impl in `alloc`.
#[test]
fn refuses_impls_that_the_model_does_not_have() {
    for (source, needle) in [
        (
            "pub fn selected(a: &(f32, u8), b: &(f32, u8)) -> bool { a == b }",
            "the `PartialEq` impl of `f32` is not modeled",
        ),
        (
            "pub struct L(pub u8);\n\
             impl PartialEq for Box<L> { fn eq(&self, _: &Self) -> bool { true } }\n\
             pub fn selected(a: &Box<L>, b: &Box<L>) -> bool { a == b }",
            "the `PartialEq` method of `L` does not resolve",
        ),
        (
            "pub struct L(pub Vec<u8>);\n\
             impl Clone for Box<L> { fn clone(&self) -> Self { Box::new(L(Vec::new())) } }\n\
             pub fn selected(a: &[Box<L>; 1]) -> [Box<L>; 1] { a.clone() }",
            "the `Clone` method of `L` does not resolve",
        ),
    ] {
        assert_selected_refused(source, needle);
    }
}

/// The impls of `Vec` are in `alloc`, whatever crate re-exports the type.
#[test]
fn refusals_name_the_crate_that_defines_the_callee() {
    assert_selected_refused(
        "pub fn selected(a: &Vec<u8>, b: &Vec<u8>) -> Option<core::cmp::Ordering> {\n\
             a.partial_cmp(b)\n\
         }",
        "`<alloc::vec::Vec<T, A1> as core::cmp::PartialOrd<alloc::vec::Vec<T, A2>>>::partial_cmp`",
    );
}
