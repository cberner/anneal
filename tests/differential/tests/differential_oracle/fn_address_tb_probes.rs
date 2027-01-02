// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Function addresses under Tree Borrows, where a raw pointer can access one as
//! the address of data. The model numbers the functions of a program, so one
//! that has moved, or that has parts of two others, can look like the address
//! of another function. Really it is that of none, and Miri reports the call.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{LeanQuery, LegOutcome},
    verdict::{Expectation, IntKind, MirValue},
};

use super::{
    prov_scalar_and_ptr_splice_probes::{
        BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
        render_lean_query_literal,
    },
    slice_raw_parts_tb_probes::BATCH_TB_LEAN_PREAMBLE,
};

const FN_ADDRESS_DEFS: &str = r#"
use std::{mem::MaybeUninit, ptr};

type F = fn() -> u8;
type Half = MaybeUninit<u32>;

fn one() -> u8 { 1 }
fn two() -> u8 { 2 }

macro_rules! moved {
    ($($name:ident: $from:ident, $ty:ty, |$p:ident| $to:expr;)*) => {$(
        pub fn $name() -> u8 {
            let mut f: F = $from;
            let _others: [F; 2] = [one, two];
            let slot = &raw mut f as *mut *const $ty;
            unsafe {
                let $p = *slot;
                *slot = $to;
            }
            f()
        }
    )*};
}

moved! {
    unmoved: two, u8, |p| p;
    wrapping_add: one, u8, |p| p.wrapping_add(1);
    wrapping_sub: two, u8, |p| p.wrapping_sub(1);
    wrapping_offset: two, u8, |p| p.wrapping_offset(-1);
    wrapping_byte_add: one, u32, |p| p.wrapping_byte_add(1);
    wrapping_byte_sub: two, u32, |p| p.wrapping_byte_sub(1);
    wrapping_byte_offset: two, u32, |p| p.wrapping_byte_offset(-1);
    there_and_back: two, u8, |p| p.wrapping_add(1).wrapping_sub(1);
    add: one, u8, |p| p.add(1);
    index: one, [u8; 2], |p| (&raw const (*p)[1]).cast();
    through_usize: one, u8, |p| (p as usize + 1) as *const u8;
}

pub fn as_usize() -> u8 {
    let mut f: F = one;
    let _others: [F; 2] = [one, two];
    unsafe { *(&raw mut f as *mut usize) += 1 };
    f()
}

macro_rules! split {
    ($($name:ident: |$to:ident, $from:ident| $body:expr;)*) => {$(
        pub fn $name() -> u8 {
            let mut to: [F; 2] = [one, two];
            let from: [F; 2] = [two, two];
            let $to = &raw mut to;
            let $from = &raw const from;
            unsafe { $body };
            to[0]()
        }
    )*};
}

split! {
    write_half: |to, from| to.cast::<u32>().add(1).cast::<F>().write_unaligned((*from)[0]);
    read_half: |to, from| (*to)[0] = from.cast::<u32>().add(1).cast::<F>().read_unaligned();
    copy_half: |to, from| *to.cast::<Half>() = *from.cast::<Half>();
    copy_bytes: |to, from| ptr::copy_nonoverlapping(from.cast::<u8>(), to.cast::<u8>(), 4);
}

pub fn write_integer() -> u8 {
    let mut bytes = [0_u8; 8];
    unsafe { (&raw mut bytes as *mut u8).add(1).cast::<u32>().write_unaligned(0x04030201) };
    bytes[1]
}

pub fn data() -> u8 {
    let bytes = [3_u8, 4];
    unsafe { *(&raw const bytes as *const u8).wrapping_add(1) }
}
"#;

/// A program without function pointers. In both profiles, any raw pointer may
/// be the argument.
const NEXT_DEF: &str = "pub fn next(p: *const u8) -> *const u8 { p.wrapping_add(1) }\n";

/// A packed struct without a pointer, which no access can split.
const PASS_DEF: &str = "\
#[repr(C, packed)]
pub struct Packed(u8, u32);
pub fn pass(v: Vec<Packed>) -> Vec<Packed> { v }
";

/// The definitions that run a probe, for a machine that watches the run. The
/// claims about a program with raw pointers are about that one. It knows
/// whether the program has function pointers.
pub(super) fn watched_preamble() -> String {
    let (imports, definitions) =
        BATCH_TB_LEAN_PREAMBLE.split_once("\nprivate ").expect("find the first definition");
    format!("{imports}\nattribute [local instance] watchedRuns\n\nprivate {definitions}")
}

/// What the machine says about a call of the probe.
#[derive(Clone, Copy)]
enum Lean {
    Returns,
    Refuses,
    Undefined,
}

#[test]
fn fn_address_tb_differential_probes_pass_live() {
    use Lean::{Refuses, Returns, Undefined};

    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-fn-address-tb-")
        .tempdir()
        .expect("create differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");

    // The byte that Miri returns, or `None` for undefined behavior.
    let probes = [
        ("unmoved", Some(2), Returns),
        ("wrapping_add", None, Refuses),
        ("wrapping_sub", None, Refuses),
        ("wrapping_offset", None, Refuses),
        ("wrapping_byte_add", None, Refuses),
        ("wrapping_byte_sub", None, Refuses),
        ("wrapping_byte_offset", None, Refuses),
        // This one is sound. The model does not know the way back.
        ("there_and_back", Some(2), Refuses),
        ("add", None, Undefined),
        ("index", None, Undefined),
        ("through_usize", None, Refuses),
        ("as_usize", None, Refuses),
        ("write_half", None, Refuses),
        ("read_half", None, Refuses),
        ("copy_half", None, Refuses),
        ("copy_bytes", None, Refuses),
        ("write_integer", Some(1), Returns),
        ("data", Some(4), Returns),
    ];

    let source = work_dir.join("fn_address_tb.rs");
    fs::write(&source, FN_ADDRESS_DEFS).expect("write captured source");
    let selected = probes.map(|(name, ..)| name);
    let compiled = env.capture_and_compile_v3_tb(&work_dir, "fn_address_tb", &source, &selected);
    let query = render_lean_query_literal(&LeanQuery { args: vec![], caller_mem: vec![] });
    let preamble = watched_preamble();
    let mut lean = format!(
        "{preamble}
private noncomputable def isRefusedTb :
    Option (StepResult StateTb TerminalOut) → Bool
  | some (.fault .unsupported) => true
  | _ => false
"
    );
    for (name, byte, expected) in &probes {
        let run = format!("(runCaseTb prog_{name} {query})");
        let check = match expected {
            Returns => format!("isScalarTb .i8 {} {run}", byte.unwrap()),
            Refuses => format!("isRefusedTb {run}"),
            Undefined => format!("isUbTb {run}"),
        };
        lean.push_str(&format!("theorem case_{name} : {check} = true := by decide +kernel\n"));
    }
    env.check_lean_file(&work_dir, &compiled.lean_path, "FnAddressTb.lean", &lean);

    let miri_source = work_dir.join("fn_address_tb_miri.rs");
    let wrappers: String = selected
        .iter()
        .map(|name| format!("pub fn miri_{name}() -> u8 {{ {name}() }}\n"))
        .collect();
    fs::write(&miri_source, format!("{FN_ADDRESS_DEFS}\n{wrappers}")).expect("write Miri source");
    let value = |bits: u8| MirValue::Int { int_kind: IntKind::U8, bits: bits.into() };
    let cases: Vec<_> = probes
        .iter()
        .map(|(name, byte, _)| {
            let expected = if byte.is_some() { Expectation::Pass } else { Expectation::Ub };
            mk_miri_case(name, &miri_source, &format!("miri_{name}"), expected, byte.map(value))
        })
        .collect();
    let outcomes = env.miri_session.run_cases(&cases).expect("run Miri");
    for (name, byte, _) in &probes {
        let miri = observed_to_leg(&outcomes[*name]);
        match byte {
            Some(byte) => {
                assert_eq!(miri, LegOutcome::Ok(canonical_mir_value(&value(*byte))), "{name}");
            }
            None => assert!(matches!(miri, LegOutcome::Ub(_)), "{name}: {miri:?}"),
        }
    }
}

/// A caller may pass the address of a function as a raw pointer. A program
/// without function pointers can do nothing with it but move it, so this stays
/// admitted: the function returns for every raw pointer.
#[test]
fn a_program_without_function_pointers_moves_any_raw_pointer() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-next-")
        .tempdir()
        .expect("create differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let source = work_dir.join("next.rs");
    fs::write(&source, NEXT_DEF).expect("write captured source");
    let v2 = env.capture_and_compile_v2(&work_dir, "next_v2", &source, &["next"]);
    let lean = format!(
        "{BATCH_LEAN_PREAMBLE}
theorem next_returns (a : Option AllocId) (o : UInt64) :
    runCase prog_next {{ args := [.ptr ⟨a, o, .isize⟩], callerMem := ⟨[]⟩ }} =
      some (.done (.returned ⟨.ptr (ptrWrappingAdd 1 ⟨a, o, .isize⟩ 1), ⟨[]⟩⟩)) := by
  cases a <;> rfl
"
    );
    env.check_lean_file(&work_dir, &v2.lean_path, "NextV2.lean", &lean);
    let tb_dir = work_dir.join("tb");
    fs::create_dir(&tb_dir).expect("create directory");
    let tb = env.capture_and_compile_v3_tb(&tb_dir, "next_tb", &source, &["next"]);
    // Only the kernel can evaluate a run of this machine in little memory, so
    // these are examples. Allocation 0 has the functions.
    let preamble = watched_preamble();
    let lean = format!(
        "{preamble}
private noncomputable def movesTb (a : Option AllocId) (o : UInt64) : Bool :=
  match runCaseTb prog_next {{ args := [.ptr ⟨a, o, .isize⟩], callerMem := ⟨[]⟩ }} with
  | some (.done (.returned ⟨.ptr p, ⟨[]⟩⟩)) => p.allocId == a && p.offsetBytes == o + 1
  | _ => false
theorem next_returns :
    ([none, some 0, some 7].all fun a =>
      [0, 1, 18446744073709551615].all fun o => movesTb a o) = true := by decide +kernel
"
    );
    env.check_lean_file(&tb_dir, &tb.lean_path, "NextTb.lean", &lean);
}

#[test]
fn a_vec_of_packed_structs_without_pointers_stays_admitted() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-packed-")
        .tempdir()
        .expect("create differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let source = work_dir.join("pass.rs");
    fs::write(&source, PASS_DEF).expect("write captured source");
    let compiled = env.capture_and_compile_v3_tb(&work_dir, "pass", &source, &["pass"]);
    let lean = format!(
        "{BATCH_TB_LEAN_PREAMBLE}
private noncomputable def returnsVecTb : Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.returned ⟨.vec p len cap, _⟩)) =>
    p.allocId == some 1 && p.offsetBytes == 0 && len == 1 && cap == 1
  | _ => false
theorem pass_returns :
    let memory : CallerMemory := ⟨[{{ allocId := 1, alignLog2 := 0, mutability := .mut
                                     bytes := List.replicate 5 (.init 7 none), live := true }}]⟩
    returnsVecTb (runCaseTb prog_pass
      {{ args := [.vec ⟨some 1, 0, .isize⟩ 1 1], callerMem := memory }}) = true := by
  decide +kernel
"
    );
    env.check_lean_file(&work_dir, &compiled.lean_path, "Pass.lean", &lean);
}
