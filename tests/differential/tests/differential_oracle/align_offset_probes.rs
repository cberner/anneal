// Copyright 2027 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri and Lean `decide +kernel` probes for `<*const T>::align_offset`
//! and `<*mut T>::align_offset` (`CoreCallOp.ptrAlignOffset`), in the default
//! profile and under Tree Borrows.
//!
//! The model does not know the address of an allocation, so a call has a choice
//! of results. Miri picks an address, and the result that it returns must be
//! one of these: the run of the model that has this result as its choice
//! returns it. Where the alignment of the allocation decides the result, no
//! other choice may give another number of elements. A run can always return
//! `usize::MAX`, which the documentation permits.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{LeanAllocation, LeanIntWidth, LeanMutability, LeanQuery, LeanVal},
    verdict::{Expectation, IntKind, MirValue, ObservedOutcome},
};

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, le_bytes_with_prov, mk_miri_case, ptr_arg,
    render_lean_query_literal, scalar_val,
};

const FUNCTIONS: &str = "
pub fn bytes(p: *const u8) -> usize { p.align_offset(64) }
pub fn words(p: *mut u16, align: usize) -> usize { p.align_offset(align) }
pub fn triples(p: *const [u8; 3]) -> usize { p.align_offset(8) }
pub fn units(p: *const (), align: usize) -> usize { p.align_offset(align) }

/// The result bounds what the function reads.
pub unsafe fn read_aligned(p: *const u8) -> usize {
    let offset = p.align_offset(4);
    if offset < 4 { unsafe { *p.add(offset) as usize } } else { 0 }
}
";

const MIRI_WRAPPERS: &str = "
#[repr(align(64))]
struct Line([u8; 128]);
static LINE: Line = Line([0; 128]);

fn line(offset: usize) -> *const u8 { LINE.0.as_ptr().wrapping_add(offset) }

pub fn miri_line_start() -> usize { bytes(line(0)) }
pub fn miri_line_inside() -> usize { bytes(line(3)) }
pub fn miri_line_past_end() -> usize { bytes(line(133)) }
pub fn miri_words_even() -> usize { words(line(2) as *mut u16, 16) }
pub fn miri_words_odd() -> usize { words(line(1) as *mut u16, 4) }
pub fn miri_words_align_one() -> usize { words(line(1) as *mut u16, 1) }
pub fn miri_triples() -> usize { triples(line(1) as *const [u8; 3]) }
pub fn miri_units_aligned() -> usize { units(line(16) as *const (), 16) }
pub fn miri_units_unaligned() -> usize { units(line(1) as *const (), 16) }
pub fn miri_address() -> usize { bytes(std::ptr::without_provenance(70)) }
pub fn miri_null() -> usize { bytes(std::ptr::null()) }
pub fn miri_address_odd() -> usize { words(std::ptr::without_provenance_mut(3), 4) }
pub fn miri_bytes_anywhere() -> usize { let a = [0u8; 4]; bytes(a.as_ptr()) }
pub fn miri_words_anywhere() -> usize { let mut a = [0u16; 2]; words(a.as_mut_ptr(), 64) }
pub fn miri_read_aligned() -> usize {
    let a = [1u8, 2, 3, 4];
    unsafe { read_aligned(a.as_ptr()) }
}
pub fn miri_not_a_power() -> usize { words(line(0) as *mut u16, 6) }
pub fn miri_zero() -> usize { words(line(0) as *mut u16, 0) }
";

/// Runs of a program with one choice for every step, and checks of their
/// results. `V2` stands for the default profile and `Tb` for Tree Borrows, whose
/// choice `c + 1` is the choice `c` of an operation.
const LEAN_RUNS: &str = "
private noncomputable def runChoiceV2 (c : Choice) :
    Nat → Program → State → Option (StepResult State TerminalOut)
  | 0, _, _ => none
  | n + 1, p, s =>
    match evalStepV2Choice p c s with
    | .step s' => runChoiceV2 c n p s'
    | other => some other

private noncomputable def caseV2 (p : Program) (q : Query) (c : Choice) :
    Option TerminalOut :=
  match Trusted.MirSemantics.getElem? p.bodies p.entryDefId with
  | none => none
  | some body =>
    if !BodyStaticAdmittedV2 p body then none
    else match initStateV2 p q with
    | .error _ => none
    | .ok s =>
      match runChoiceV2 c 64 p s with
      | some (.done out) => some out
      | _ => none

private noncomputable def runChoiceTb (c : Choice) :
    Nat → Program → StateTb → Option (StepResult StateTb TerminalOut)
  | 0, _, _ => none
  | n + 1, p, s =>
    match evalStepTbWith p { bodyMeta := [] } (c + 1) s with
    | .step s' => runChoiceTb c n p s'
    | other => some other

private noncomputable def caseTb (p : Program) (q : Query) (c : Choice) :
    Option TerminalOut :=
  match initStateTbWith p { bodyMeta := [] } q with
  | .error _ => none
  | .ok s =>
    match runChoiceTb c 64 p s with
    | some (.done out) => some out
    | _ => none

private noncomputable def returns (n : Nat) : Option TerminalOut → Bool
  | some (.returned out) =>
    match out.ret with
    | .scalar v =>
      IntWidth.beq v.width .isize && !v.signed && v.bits == BitVec.ofNat 128 n
    | _ => false
  | _ => false

private noncomputable def panics : Option TerminalOut → Bool
  | some (.aborted _) => true
  | _ => false
";

enum Want {
    /// Each run returns this or `usize::MAX`, and one returns this.
    Only(u64),
    /// Each run returns `usize::MAX`.
    Nothing,
    /// A run with a choice below the bound returns it, plus the number added.
    Below(u64, u64),
    Panic,
}

struct Probe {
    id: &'static str,
    function: &'static str,
    args: Vec<LeanVal>,
    memory: Vec<LeanAllocation>,
    want: Want,
}

fn memory(align_log2: u32, bytes: &[u8]) -> Vec<LeanAllocation> {
    vec![LeanAllocation {
        alloc_id: 2,
        align_log2,
        mutability: LeanMutability::Mut,
        bytes: le_bytes_with_prov(bytes, None),
        live: true,
    }]
}

fn probes() -> Vec<Probe> {
    let align = |bits: u128| scalar_val(LeanIntWidth::Isize, bits);
    let line = |id, function, offset, rest: &[LeanVal], want| {
        let args = [&[ptr_arg(Some(2), offset)], rest].concat();
        Probe { id, function, args, memory: memory(6, &[0; 128]), want }
    };
    let address = |id, function, offset, rest: &[LeanVal], want| {
        let args = [&[ptr_arg(None, offset)], rest].concat();
        Probe { id, function, args, memory: vec![], want }
    };
    let array = |id, function, align_log2, bytes: &[u8], rest: &[LeanVal], want| {
        let args = [&[ptr_arg(Some(2), 0)], rest].concat();
        Probe { id, function, args, memory: memory(align_log2, bytes), want }
    };
    vec![
        line("line_start", "bytes", 0, &[], Want::Only(0)),
        line("line_inside", "bytes", 3, &[], Want::Only(61)),
        line("line_past_end", "bytes", 133, &[], Want::Only(59)),
        line("words_even", "words", 2, &[align(16)], Want::Only(7)),
        line("words_odd", "words", 1, &[align(4)], Want::Nothing),
        line("words_align_one", "words", 1, &[align(1)], Want::Only(0)),
        line("triples", "triples", 1, &[], Want::Only(5)),
        line("units_aligned", "units", 16, &[align(16)], Want::Only(0)),
        line("units_unaligned", "units", 1, &[align(16)], Want::Nothing),
        address("address", "bytes", 70, &[], Want::Only(58)),
        address("null", "bytes", 0, &[], Want::Only(0)),
        address("address_odd", "words", 3, &[align(4)], Want::Nothing),
        array("bytes_anywhere", "bytes", 0, &[0; 4], &[], Want::Below(64, 0)),
        array("words_anywhere", "words", 1, &[0; 4], &[align(64)], Want::Below(32, 0)),
        array("read_aligned", "read_aligned", 0, &[1, 2, 3, 4], &[], Want::Below(4, 1)),
        line("not_a_power", "words", 0, &[align(6)], Want::Panic),
        line("zero", "words", 0, &[align(0)], Want::Panic),
    ]
}

#[test]
fn align_offset_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::tempdir().unwrap();
    let work = fs::canonicalize(work.path()).unwrap();
    let probes = probes();

    // `Pass` only asks Miri for the value.
    let miri_source = work.join("align_offset_miri.rs");
    fs::write(&miri_source, format!("{FUNCTIONS}{MIRI_WRAPPERS}")).unwrap();
    let usize_value = |bits| MirValue::Int { int_kind: IntKind::Usize, bits };
    let cases: Vec<_> = probes
        .iter()
        .map(|Probe { id, .. }| {
            let function = format!("miri_{id}");
            let value = Some(usize_value(0));
            mk_miri_case(id, &miri_source, &function, Expectation::Pass, value)
        })
        .collect();
    let observed = env.miri_session.run_cases(&cases).unwrap();

    let max = u64::MAX;
    let mut checks = [String::new(), String::new()];
    for Probe { id, function, args, memory, want } in &probes {
        let query = LeanQuery { args: args.clone(), caller_mem: memory.clone() };
        let query = render_lean_query_literal(&query);
        let miri = &observed[*id];
        let returned = || match miri {
            ObservedOutcome::Returned { value: MirValue::Int { bits, .. } } => {
                u64::try_from(*bits).unwrap()
            }
            other => panic!("{id}: {other:?}"),
        };
        for (run, checks) in ["caseV2", "caseTb"].into_iter().zip(&mut checks) {
            let run = format!("{run} prog_{function} {query}");
            let mut check = |name: &str, prop: String| {
                let run = run.split(' ').next().unwrap();
                checks.push_str(&format!(
                    "theorem {id}_{run}_{name} : {prop} := by decide +kernel\n"
                ));
            };
            let fails = |choices: &[u64]| {
                format!("({choices:?} : List Nat).all (fun c => returns {max} ({run} c)) = true")
            };
            match *want {
                Want::Only(wanted) => {
                    assert_eq!(returned(), wanted, "{id}");
                    check("result", format!("returns {wanted} ({run} {wanted}) = true"));
                    let near = [wanted + 1, wanted + 2, wanted + 32, wanted + 64, max];
                    check("others", fails(&near));
                }
                Want::Nothing => {
                    assert_eq!(returned(), max, "{id}");
                    check("result", fails(&[0, 1, 2, 3, 4, 7, 8, 15, 16, max]));
                }
                Want::Below(bound, added) => {
                    let value = returned();
                    assert!((added..bound + added).contains(&value), "{id}: {value}");
                    let choice = value - added;
                    check("result", format!("returns {value} ({run} {choice}) = true"));
                    let failed = if added == 0 { max } else { 0 };
                    check("bound", format!("returns {failed} ({run} {bound}) = true"));
                }
                Want::Panic => {
                    assert!(matches!(miri, ObservedOutcome::Panic { .. }), "{id}: {miri:?}");
                    check("result", format!("panics ({run} 0) = true"));
                    check("other", format!("panics ({run} 1) = true"));
                }
            }
        }
    }

    let source = work.join("align_offset.rs");
    fs::write(&source, FUNCTIONS).unwrap();
    let functions = ["bytes", "words", "triples", "units", "read_aligned"];
    let [default, tree_borrows] = ["default", "tree-borrows"].map(|name| {
        let dir = work.join(name);
        fs::create_dir(&dir).unwrap();
        dir
    });
    let compiled = [
        env.capture_and_compile_v2(&default, "align_offset", &source, &functions),
        env.capture_and_compile_v3_tb(&tree_borrows, "align_offset", &source, &functions),
    ];
    for ((dir, compiled), checks) in [default, tree_borrows].iter().zip(compiled).zip(checks) {
        let lean = format!("{BATCH_LEAN_PREAMBLE}\n{LEAN_RUNS}\n{checks}");
        env.check_lean_file(dir, &compiled.lean_path, "AlignOffset.lean", &lean);
    }
}
