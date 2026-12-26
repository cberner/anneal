// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri, Lean `decide +kernel`, and opt-in `anneal-mir-eval` probes for
//! typed copies of unions (`Trusted.MirSemantics.copyUnionBytesV2`).
//!
//! A typed copy of a union keeps the bytes that some field can have data in.
//! The other bytes of the copy have no value, and reading one of them is
//! undefined behavior. Each program copies a union whose bytes all have a value
//! and reads one byte of the copy.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{LeanQuery, LegOutcome, ThreeWayDisposition, classify_three_way},
    verdict::{Expectation, IntKind, MirValue},
};

use super::{
    prov_scalar_and_ptr_splice_probes::{
        BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
        render_lean_query_literal,
    },
    slice_raw_parts_tb_probes::BATCH_TB_LEAN_PREAMBLE,
};

/// `copied!` makes a typed copy of the bytes of `$words` at the 8-byte type
/// `$ty`. `byte!` reads one byte of an 8-byte value.
const BY_REFERENCE: &str = "
    macro_rules! copied {
        ($words:ident as $ty:ty) => {
            *unsafe { core::mem::transmute::<&[u32; 2], &$ty>(&$words) }
        };
    }
    macro_rules! byte {
        ($value:ident[$i:literal]) => {
            unsafe { core::mem::transmute::<&_, &[Byte; 8]>(&$value)[$i].value }
        };
    }
";

/// The same through raw pointers, because the model has no rule for a transmute
/// between references under Tree Borrows.
const BY_POINTER: &str = "
    macro_rules! copied {
        ($words:ident as $ty:ty) => {
            unsafe { *(&raw const $words).cast::<$ty>() }
        };
    }
    macro_rules! byte {
        ($value:ident[$i:literal]) => {
            unsafe { *(&raw const $value).cast::<u8>().add($i) }
        };
    }
";

const TYPES: &str = "
    use core::mem::{MaybeUninit, transmute};

    /// A byte that may have no value.
    #[derive(Clone, Copy)]
    pub union Byte { pub none: (), pub value: u8 }

    /// Bytes 2 and 3 are padding.
    #[derive(Clone, Copy)]
    #[repr(C)]
    pub struct Padded { pub a: u16, pub b: u32 }

    /// Byte 1 is padding.
    #[derive(Clone, Copy)]
    #[repr(C)]
    pub struct Half { pub a: u8, pub b: u16 }

    /// No field covers bytes 5 to 7.
    #[derive(Clone, Copy)]
    #[repr(C)]
    pub union Narrow { pub word: u32, pub bytes: [u8; 5] }

    /// `words` covers the padding of `padded`.
    #[derive(Clone, Copy)]
    #[repr(C)]
    pub union Covered { pub padded: Padded, pub words: [u32; 2] }

    #[derive(Clone, Copy)]
    #[repr(C)]
    pub union Nested { pub narrow: Narrow, pub byte: u8 }

    #[derive(Clone, Copy)]
    #[repr(C)]
    pub struct Holder { pub word: u32, pub half: MaybeUninit<Half> }

    #[derive(Clone, Copy)]
    #[repr(C, u32)]
    pub enum Payload { Half(MaybeUninit<Half>), Empty }

    /// The tag is byte 0, and bytes 1 to 3 are padding. Bytes 6 and 7 are data
    /// of `Long` only.
    #[derive(Clone, Copy)]
    #[repr(C, u8)]
    pub enum Variants { Short(u16), Long(u32) }

    #[derive(Clone, Copy)]
    #[repr(C)]
    pub union OfEnum { pub variants: Variants, pub byte: u8 }

    #[inline(never)]
    fn same(narrow: Narrow) -> Narrow { narrow }

    /// The bytes `1` to `8`.
    const NARROW: Narrow = unsafe { transmute([0x0403_0201u32, 0x0807_0605]) };
";

/// The bytes `1` to `8`.
const WORDS: &str = "let words = [0x0403_0201u32, 0x0807_0605];";

/// The tag of `Payload::Half` and the bytes `5` to `8`.
const HALF: &str = "let words = [0u32, 0x0807_0605];";

/// The tag of `Variants::Short`, the bytes `2` to `8`.
const SHORT: &str = "let words = [0x0403_0200u32, 0x0807_0605];";

/// Each program's name, memory, body, and result, or `None` for undefined
/// behavior.
const PROGRAMS: &[(&str, &str, &str, Option<u8>)] = &[
    ("source", WORDS, "byte!(words[5])", Some(6)),
    // The example of undefined behavior in the documentation of `MaybeUninit`
    // (`library/core/src/mem/maybe_uninit.rs:319-329`).
    (
        "unsound_identity",
        WORDS,
        "let copy: MaybeUninit<Padded> = unsafe { transmute(words) };
         let back: [u32; 2] = unsafe { transmute(copy) };
         back[1] as u8",
        None,
    ),
    ("copy", WORDS, "let copy = copied!(words as MaybeUninit<Padded>); byte!(copy[2])", None),
    (
        "copy_data",
        WORDS,
        "let copy = copied!(words as MaybeUninit<Padded>); byte!(copy[4])",
        Some(5),
    ),
    ("narrow", WORDS, "let copy = copied!(words as Narrow); byte!(copy[5])", None),
    ("narrow_data", WORDS, "let copy = copied!(words as Narrow); byte!(copy[4])", Some(5)),
    ("call", WORDS, "let copy = same(copied!(words as Narrow)); byte!(copy[5])", None),
    ("call_data", WORDS, "let copy = same(copied!(words as Narrow)); byte!(copy[4])", Some(5)),
    ("constant", "", "let copy = NARROW; byte!(copy[5])", None),
    ("constant_data", "", "let copy = NARROW; byte!(copy[4])", Some(5)),
    (
        "field_write",
        WORDS,
        "let mut copy = copied!(words as Narrow); copy.word = 9; byte!(copy[4])",
        Some(5),
    ),
    ("in_struct", WORDS, "let copy = copied!(words as Holder); byte!(copy[5])", None),
    ("in_struct_data", WORDS, "let copy = copied!(words as Holder); byte!(copy[6])", Some(7)),
    (
        "in_array",
        WORDS,
        "let copy = copied!(words as [MaybeUninit<Half>; 2]); byte!(copy[5])",
        None,
    ),
    (
        "in_array_data",
        WORDS,
        "let copy = copied!(words as [MaybeUninit<Half>; 2]); byte!(copy[4])",
        Some(5),
    ),
    ("in_payload", HALF, "let copy = copied!(words as Payload); byte!(copy[5])", None),
    ("in_payload_data", HALF, "let copy = copied!(words as Payload); byte!(copy[6])", Some(7)),
    ("enum_padding", SHORT, "let copy = copied!(words as OfEnum); byte!(copy[1])", None),
    ("enum_tag", SHORT, "let copy = copied!(words as OfEnum); byte!(copy[0])", Some(0)),
    // A copy of the union keeps the bytes of every variant, and a copy of the
    // enum only those of its variant.
    ("enum_other_variant", SHORT, "let copy = copied!(words as OfEnum); byte!(copy[6])", Some(7)),
    ("enum_alone", SHORT, "let copy = copied!(words as Variants); byte!(copy[6])", None),
    ("nested", WORDS, "let copy = copied!(words as Nested); byte!(copy[5])", None),
    ("nested_data", WORDS, "let copy = copied!(words as Nested); byte!(copy[4])", Some(5)),
    // Without padding, a copy keeps every byte.
    ("covered", WORDS, "let copy = copied!(words as Covered); byte!(copy[2])", Some(3)),
    ("buffer", WORDS, "let copy = copied!(words as MaybeUninit<[u8; 8]>); byte!(copy[5])", Some(6)),
    ("zeroed", "", "let zero = MaybeUninit::<Padded>::zeroed(); byte!(zero[2])", None),
    ("zeroed_data", "", "let zero = MaybeUninit::<Padded>::zeroed(); byte!(zero[4])", Some(0)),
    ("new", "", "let new = MaybeUninit::new(Padded { a: 1, b: 2 }); byte!(new[2])", None),
];

/// The machine of the model that runs a program.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Machine {
    Default,
    TreeBorrows,
}

/// Run functions of `src` in live Miri, in the kernel on `machine`, and for the
/// default machine in `anneal-mir-eval` if it is opted in. `programs` has the
/// name of each function and the `u8` that it returns, or `None` if it has
/// undefined behavior.
pub(super) fn check_byte_programs(
    name: &str,
    machine: Machine,
    src: &str,
    programs: &[(&str, Option<u8>)],
) {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix(&format!("anneal-diff-{name}-"))
        .tempdir()
        .expect("create differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let src_path = work_dir.join(format!("{name}.rs"));
    fs::write(&src_path, src).expect("write programs");
    let ids: Vec<_> = programs.iter().map(|program| program.0).collect();
    let (compiled, preamble, tb) = match machine {
        Machine::Default => {
            (env.capture_and_compile_v2(&work_dir, name, &src_path, &ids), BATCH_LEAN_PREAMBLE, "")
        }
        Machine::TreeBorrows => (
            env.capture_and_compile_v3_tb(&work_dir, name, &src_path, &ids),
            BATCH_TB_LEAN_PREAMBLE,
            "Tb",
        ),
    };

    let query = LeanQuery { args: Vec::new(), caller_mem: Vec::new() };
    let query_lean = render_lean_query_literal(&query);
    let mut lean = preamble.to_owned();
    for (id, result) in programs {
        let outcome = match result {
            Some(value) => format!("isScalar{tb} .i8 {value}"),
            None => format!("isUb{tb}"),
        };
        lean.push_str(&format!(
            "\ntheorem case_{id} : {outcome} (runCase{tb} prog_{id} {query_lean}) = true := by\n\
             \x20 decide +kernel\n"
        ));
    }
    env.check_lean_file(&work_dir, &compiled.lean_path, "Matrix.lean", &lean);

    let value = |value: u8| MirValue::Int { int_kind: IntKind::U8, bits: value.into() };
    let miri_cases: Vec<_> = programs
        .iter()
        .map(|(id, result)| {
            let expected = if result.is_some() { Expectation::Pass } else { Expectation::Ub };
            mk_miri_case(id, &src_path, id, expected, result.map(value))
        })
        .collect();
    let miri_outcomes = env.miri_session.run_cases(&miri_cases).expect("execute live Miri batch");
    let evaluated = machine == Machine::Default && env.mir_eval.is_some();
    for (id, result) in programs {
        let miri_leg = observed_to_leg(&miri_outcomes[*id]);
        let lean_leg = match result {
            Some(result) => LegOutcome::Ok(canonical_mir_value(&value(*result))),
            None => LegOutcome::Ub("undefined behavior".to_owned()),
        };
        let mirror_leg = evaluated
            .then(|| {
                let body_id = compiled.body_ids_by_fn[*id];
                env.run_mir_eval_query(&work_dir, &compiled.capture_json, body_id, &query)
            })
            .flatten()
            .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_run".into()));
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        let expected =
            if evaluated { ThreeWayDisposition::Pass3Way } else { ThreeWayDisposition::MirrorLag };
        assert!(
            !v.blocks_merge && v.disposition == expected,
            "{id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?} verdict={v:?}"
        );
    }
}

fn check_union_programs(name: &str, machine: Machine, macros: &str) {
    let mut src = format!("{TYPES}{macros}");
    for (id, memory, body, _) in PROGRAMS {
        src.push_str(&format!(
            "\n    pub fn {id}() -> u8 {{\n        {memory}\n        {body}\n    }}\n"
        ));
    }
    let results: Vec<_> = PROGRAMS.iter().map(|program| (program.0, program.3)).collect();
    check_byte_programs(name, machine, &src, &results);
}

#[test]
fn copies_of_unions_have_no_values_in_padding() {
    check_union_programs("union_copy", Machine::Default, BY_REFERENCE);
}

#[test]
fn copies_of_unions_have_no_values_in_padding_under_tree_borrows() {
    check_union_programs("union_copy_tb", Machine::TreeBorrows, BY_POINTER);
}
