// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri, Lean `decide +kernel`, and opt-in `anneal-mir-eval` probes for
//! the padding of the elements of a `Vec`.
//!
//! A program can read padding through a transmuted reference if it has a value.
//! It keeps its value where the library copies the bytes of an element: if it
//! moves the element from one place in a buffer to another (except in
//! `reverse`), and if it clones the element of a buffer and the type is
//! `TrivialClone`. `vec![x; n]` makes it zero for some types of a zero `x`.
//! Everywhere else the padding has no value, and reading it is undefined
//! behavior.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{LeanQuery, LegOutcome, ThreeWayDisposition, classify_three_way},
    verdict::{Expectation, IntKind, MirValue},
};

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal,
};

const DEFS: &str = "
    #[derive(Clone, Copy)]
    #[repr(C)]
    pub struct Copied { pub a: u32, pub b: u8 }

    #[derive(Clone)]
    #[repr(C)]
    pub struct OneByOne { pub a: u32, pub b: u8 }

    /// Not `TrivialClone`, because it has a type parameter.
    #[derive(Clone, Copy)]
    #[repr(C)]
    pub struct Generic<T> { pub a: T, pub b: u8 }

    #[derive(Clone)]
    pub struct Marker;

    /// The sixth byte at `x`, which is padding in every type below.
    fn padding<T>(x: &T) -> u8 {
        unsafe { core::mem::transmute::<&T, &[u8; 8]>(x)[5] }
    }
";

/// Each program's name, element type of the slice `s`, body, and result, or
/// `None` for undefined behavior. The sixth byte of the first element of `s` is
/// `6`, and that of the second is `10`.
const PROGRAMS: &[(&str, &str, &str, Option<u8>)] = &[
    ("to_vec", "Copied", "padding(&s.to_vec()[0])", Some(6)),
    ("to_vec_one_by_one", "OneByOne", "padding(&s.to_vec()[0])", None),
    ("to_vec_generic", "Generic<u32>", "padding(&s.to_vec()[0])", None),
    ("from_slice", "(u32, u8)", "padding(&Vec::from(s)[1])", Some(10)),
    ("clone_vec", "Copied", "padding(&s.to_vec().clone()[1])", Some(10)),
    ("clone_nested", "Copied", "padding(&vec![s.to_vec(); 2][0][0])", Some(6)),
    (
        // `vec![x; 1]` makes the padding of `x` zero, and the clone of that
        // `Vec` drops it, because the array is not `TrivialClone`.
        "clone_nested_one_by_one",
        "Copied",
        "let none: [Marker; 0] = []; padding(&vec![vec![(none, 0u32, 0u8); 1]; 2][0][0])",
        None,
    ),
    ("clone_elements", "Copied", "padding(&vec![s[0]; 2][0])", None),
    ("zero_tuples", "Copied", "padding(&vec![(0u32, 0u8); 2][1])", Some(0)),
    ("zero_options", "Copied", "padding(&vec![None::<u32>; 2][1])", Some(0)),
    ("zero_arrays", "Copied", "padding(&vec![[(0u32, 0u8); 16]; 1][0][3])", Some(0)),
    ("zero_long_arrays", "Copied", "padding(&vec![[(0u32, 0u8); 17]; 1][0][3])", None),
    ("zero_structs", "Copied", "padding(&vec![Copied { a: 0, b: 0 }; 2][1])", None),
    (
        "zero_long_tuples",
        "Copied",
        "padding(&vec![(0u32, 0u8, (), (), (), (), (), (), ()); 2][1])",
        None,
    ),
    ("nonzero_tuples", "Copied", "padding(&vec![(0u32, 1u8); 2][1])", None),
    ("insert", "Copied", "let mut v = s.to_vec(); v.insert(0, s[1]); padding(&v[0])", None),
    (
        "insert_moves",
        "Copied",
        "let mut v = s.to_vec(); v.insert(0, s[1]); padding(&v[1])",
        Some(6),
    ),
    ("remove", "Copied", "padding(&s.to_vec().remove(0))", None),
    ("remove_moves", "Copied", "let mut v = s.to_vec(); v.remove(0); padding(&v[0])", Some(10)),
    (
        "swap_remove_moves",
        "Copied",
        "let mut v = s.to_vec(); v.swap_remove(0); padding(&v[0])",
        Some(10),
    ),
    (
        "extend",
        "Copied",
        "let mut v: Vec<Copied> = Vec::new(); v.extend(&s.to_vec()); padding(&v[1])",
        Some(10),
    ),
    ("swap", "Copied", "let mut v = s.to_vec(); v.swap(0, 1); padding(&v[0])", Some(10)),
    ("reverse", "Copied", "let mut v = s.to_vec(); v.reverse(); padding(&v[0])", None),
];

#[test]
fn padding_of_vec_elements_passes_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-vec-padding-")
        .tempdir()
        .expect("create Vec padding differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let mut src = DEFS.to_owned();
    for (id, elem, body, _) in PROGRAMS {
        src.push_str(&format!(
            "
    pub fn {id}() -> u8 {{
        let words = [[1u32, 0x0807_0605], [2, 0x0c0b_0a09]];
        let s: &[{elem}] =
            unsafe {{ core::mem::transmute::<&[[u32; 2]; 2], &[{elem}; 2]>(&words) }};
        {body}
    }}
"
        ));
    }
    let src_path = work_dir.join("vec_padding.rs");
    fs::write(&src_path, src).expect("write vec_padding.rs");
    let ids: Vec<_> = PROGRAMS.iter().map(|program| program.0).collect();
    let compiled = env.capture_and_compile_v2(&work_dir, "vec_padding", &src_path, &ids);

    let query = LeanQuery { args: Vec::new(), caller_mem: Vec::new() };
    let query_lean = render_lean_query_literal(&query);
    let mut lean = BATCH_LEAN_PREAMBLE.to_owned();
    for (id, _, _, result) in PROGRAMS {
        let outcome = match result {
            Some(value) => format!("isScalar .i8 {value}"),
            None => "isUb".to_owned(),
        };
        lean.push_str(&format!(
            "\ntheorem case_{id} : {outcome} (runCase prog_{id} {query_lean}) = true := by\n\
             \x20 decide +kernel\n"
        ));
    }
    env.check_lean_file(&work_dir, &compiled.lean_path, "VecPaddingMatrix.lean", &lean);

    let value = |value: u8| MirValue::Int { int_kind: IntKind::U8, bits: value.into() };
    let miri_cases: Vec<_> = PROGRAMS
        .iter()
        .map(|(id, _, _, result)| {
            let expected = if result.is_some() { Expectation::Pass } else { Expectation::Ub };
            mk_miri_case(id, &src_path, id, expected, result.map(value))
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for Vec padding probes");
    for (id, _, _, result) in PROGRAMS {
        let miri_leg = observed_to_leg(&miri_outcomes[*id]);
        let lean_leg = match result {
            Some(result) => LegOutcome::Ok(canonical_mir_value(&value(*result))),
            None => LegOutcome::Ub("undefined behavior".to_owned()),
        };
        let body_id = compiled.body_ids_by_fn[*id];
        let mirror_leg = env
            .run_mir_eval_query(&work_dir, &compiled.capture_json, body_id, &query)
            .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".into()));
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        let expected = if env.mir_eval.is_some() {
            ThreeWayDisposition::Pass3Way
        } else {
            ThreeWayDisposition::MirrorLag
        };
        assert!(
            !v.blocks_merge && v.disposition == expected,
            "{id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?} verdict={v:?}"
        );
    }
}
