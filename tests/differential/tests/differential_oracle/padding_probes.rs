// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri, Lean `decide +kernel`, and opt-in `anneal-mir-eval` probes for
//! the padding of statics and constants.
//!
//! A typed copy does not keep padding, also where `rustc` evaluates a constant.
//! So the padding of a static or of a constant has no value, and reading it is
//! undefined behavior. `rustc` follows this rule only with
//! `-Zextra-const-ub-checks`, which capture passes. Each program reads one byte
//! of a constant or a static of 8 bytes.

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

const TYPES: &str = "
    use core::mem::{MaybeUninit, transmute};

    /// A byte that may have no value.
    #[derive(Clone, Copy)]
    pub union Byte { pub none: (), pub value: u8 }

    /// Bytes 2 and 3 are padding.
    #[derive(Clone, Copy)]
    #[repr(C)]
    pub struct Padded { pub a: u16, pub b: u32 }

    /// No field covers bytes 5 to 7.
    #[derive(Clone, Copy)]
    #[repr(C)]
    pub union Narrow { pub word: u32, pub bytes: [u8; 5] }

    /// The bytes `1` to `8`.
    const WORDS: [u32; 2] = [0x0403_0201, 0x0807_0605];
";

/// `byte!` reads one byte of an 8-byte value. The byte may have no value.
const BY_REFERENCE: &str = "
    macro_rules! byte {
        ($value:ident[$i:literal]) => {
            unsafe { transmute::<&_, &[Byte; 8]>(&$value)[$i].value }
        };
    }
";

/// The same through a raw pointer, because the model has no rule for a
/// transmute between references under Tree Borrows.
const BY_POINTER: &str = "
    macro_rules! byte {
        ($value:ident[$i:literal]) => {
            unsafe { *(&$value as *const _ as *const u8).add($i) }
        };
    }
";

const CONSTANTS: &str = "
    static STRUCT: Padded = unsafe { transmute(WORDS) };
    static UNION: Narrow = unsafe { transmute(WORDS) };
    const CONSTANT: MaybeUninit<Padded> = unsafe { transmute(WORDS) };
";

/// The name of a function, its body, and the `u8` that it returns, or `None` if
/// it has undefined behavior.
pub(super) type Program = (&'static str, &'static str, Option<u8>);

const PROGRAMS: &[Program] = &[
    ("words", "byte!(WORDS[5])", Some(6)),
    ("static_struct", "byte!(STRUCT[2])", None),
    ("static_struct_data", "byte!(STRUCT[4])", Some(5)),
    ("static_union", "byte!(UNION[5])", None),
    ("static_union_data", "byte!(UNION[4])", Some(5)),
    ("borrowed_constant", "byte!(CONSTANT[2])", None),
    ("borrowed_constant_data", "byte!(CONSTANT[4])", Some(5)),
    ("constant", "let value = CONSTANT; byte!(value[2])", None),
    ("constant_data", "let value = CONSTANT; byte!(value[4])", Some(5)),
];

/// The machine of the model that runs a program.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Machine {
    Default,
    /// The default machine, for programs that `anneal-mir-eval` refuses.
    KernelOnly,
    /// The default machine, for programs that Rust defines, and that the model
    /// and `anneal-mir-eval` refuse.
    Refused,
    TreeBorrows,
    /// The Tree Borrows machine, for programs that Rust defines and that the
    /// model refuses.
    TreeBorrowsRefused,
}

impl Machine {
    fn refuses(self) -> bool {
        matches!(self, Self::Refused | Self::TreeBorrowsRefused)
    }

    fn tree_borrows(self) -> bool {
        matches!(self, Self::TreeBorrows | Self::TreeBorrowsRefused)
    }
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
    let (compiled, preamble, tb) = if machine.tree_borrows() {
        let compiled = env.capture_and_compile_v3_tb(&work_dir, name, &src_path, &ids);
        (compiled, BATCH_TB_LEAN_PREAMBLE, "Tb")
    } else {
        (env.capture_and_compile_v2(&work_dir, name, &src_path, &ids), BATCH_LEAN_PREAMBLE, "")
    };

    let query = LeanQuery { args: Vec::new(), caller_mem: Vec::new() };
    let query_lean = render_lean_query_literal(&query);
    let mut lean = preamble.to_owned();
    if machine.refuses() {
        lean.push_str(&format!(
            "
private noncomputable def isUnsupported :
    Option (StepResult State{tb} TerminalOut) → Bool
  | some (.fault .unsupported) => true
  | _ => false
"
        ));
    }
    for (id, result) in programs {
        let outcome = match result {
            _ if machine.refuses() => "isUnsupported".to_owned(),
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
    let evaluated = !machine.tree_borrows() && env.mir_eval.is_some();
    for (id, result) in programs {
        let miri_leg = observed_to_leg(&miri_outcomes[*id]);
        // The verdict below does not compare Miri with a program's own result.
        let as_expected = match (&miri_leg, result) {
            (LegOutcome::Ok(found), Some(result)) => *found == canonical_mir_value(&value(*result)),
            // A wrong program can have undefined behavior for another reason.
            (LegOutcome::Ub(reason), None) => {
                ["uninitialized", "invalid tag", "invalid value", "in-bounds pointer arithmetic"]
                    .iter()
                    .any(|part| reason.contains(part))
            }
            _ => false,
        };
        assert!(as_expected, "{id}: Miri has {miri_leg:?}, but the program says {result:?}");
        let lean_leg = match result {
            _ if machine.refuses() => LegOutcome::Unsupported("refused".into()),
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
        let supported = !machine.refuses();
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, supported, false);
        let expected = match machine {
            Machine::Default if evaluated => ThreeWayDisposition::Pass3Way,
            Machine::Refused | Machine::TreeBorrowsRefused => {
                ThreeWayDisposition::UnbridgedLeanRefusal
            }
            _ => ThreeWayDisposition::MirrorLag,
        };
        let mirror_refuses = matches!(mirror_leg, LegOutcome::Unsupported(_));
        assert!(
            !v.blocks_merge
                && v.disposition == expected
                && (machine == Machine::Default || mirror_refuses),
            "{id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?} verdict={v:?}"
        );
    }
}

/// [`check_byte_programs`] for functions that use [`TYPES`], `byte!`, and
/// `definitions`.
pub(super) fn check_programs(
    name: &str,
    machine: Machine,
    definitions: &str,
    programs: &[Program],
) {
    let byte = match machine {
        Machine::Default | Machine::KernelOnly | Machine::Refused => BY_REFERENCE,
        Machine::TreeBorrows | Machine::TreeBorrowsRefused => BY_POINTER,
    };
    let mut src = format!("{TYPES}{byte}{definitions}");
    for (id, body, _) in programs {
        src.push_str(&format!("\n    pub fn {id}() -> u8 {{ {body} }}\n"));
    }
    let results: Vec<_> = programs.iter().map(|program| (program.0, program.2)).collect();
    check_byte_programs(name, machine, &src, &results);
}

#[test]
fn constants_have_no_values_in_padding() {
    check_programs("constant_padding", Machine::Default, CONSTANTS, PROGRAMS);
}

#[test]
fn constants_have_no_values_in_padding_under_tree_borrows() {
    check_programs("constant_padding_tb", Machine::TreeBorrows, CONSTANTS, PROGRAMS);
}
