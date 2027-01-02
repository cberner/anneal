// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri, Lean `decide +kernel`, and opt-in `anneal-mir-eval` probes for
//! functions with a `&mut` parameter to a place that holds references, and for
//! what they leave there (`Trusted.MirSemantics.leavesCallerSafeV2`).
//!
//! Most functions store a reference into the slice that they were given, or one
//! into their own local. The second dangles when the function returns. The call
//! itself has no fault, but the caller has one as soon as it reads the
//! reference. So Miri runs a caller that reads it, the exit check must be false
//! in Lean, and the evaluator must refuse the call.
//!
//! Other functions pass on a reference to a place in which a reference already
//! dangles. Miri checks only the first reference, so the model may not call
//! that undefined.
//!
//! The last two tests are about Tree Borrows, whose rules do not follow the
//! references behind a reference.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocByte, LeanAllocation, LeanIntWidth, LeanMutability, LeanPtrVal, LeanQuery,
        LeanVal, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};

use super::{
    padding_probes::{Machine, check_byte_programs},
    prov_scalar_and_ptr_splice_probes::{
        BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, le_bytes_with_prov, mk_miri_case,
        observed_to_leg, ptr_arg, render_lean_query_literal, scalar_val,
    },
};

const DEFS: &str = r#"
    // The fields of a `core::slice::Iter`, and of its `Enumerate`.
    pub struct Rest<'a> { pub rest: &'a [u8] }
    pub struct Counted<'a> { pub rest: &'a [u8], pub at: usize }

    pub fn store<'a>(slot: &mut &'a u8, given: &'a [u8], own: bool) -> usize {
        let local = [7u8, 8];
        let part = unsafe { core::mem::transmute::<&[u8], &'a [u8]>(&local) };
        *slot = if own { &part[1] } else { &given[1] };
        given.len()
    }

    pub fn note<'a>(slot: &mut Option<&'a u8>, given: &'a [u8], own: bool) -> usize {
        let local = [7u8, 8];
        let part = unsafe { core::mem::transmute::<&[u8], &'a [u8]>(&local) };
        *slot = Some(if own { &part[1] } else { &given[1] });
        given.len()
    }

    pub fn put<'a>(slot: &mut Rest<'a>, given: &'a [u8], own: bool) -> usize {
        let local = [7u8, 8];
        let part = unsafe { core::mem::transmute::<&[u8], &'a [u8]>(&local) };
        slot.rest = if own { part } else { given };
        given.len()
    }

    pub fn count<'a>(slot: &mut Counted<'a>, given: &'a [u8], own: bool) -> usize {
        let local = [7u8, 8];
        let part = unsafe { core::mem::transmute::<&[u8], &'a [u8]>(&local) };
        slot.rest = if own { part } else { given };
        slot.at += 1;
        given.len()
    }

    pub fn nested_ref_passthrough(r: &mut &usize, x: usize) -> usize {
        let _ = **r;
        x
    }

    pub fn mut_outer_nested_str_passthrough(s: &mut &str) -> usize {
        let _ = s;
        0
    }
"#;

/// The functions that store a reference, the value of `slot` before the call,
/// how the caller reads the reference in it, and the words that follow the
/// pointer in memory.
const STORES: [(&str, &str, &str, &[u64]); 4] = [
    ("store", "&first[0]", "*slot", &[]),
    ("note", "Some(&first[0])", "*slot.unwrap()", &[]),
    ("put", "Rest { rest: &first }", "slot.rest[1]", &[2]),
    ("count", "Counted { rest: &first, at: 0 }", "slot.rest[1]", &[2, 0]),
];

struct Probe {
    id: String,
    func: &'static str,
    query: LeanQuery,
    /// The body of a caller that makes the same call, and reads the reference
    /// that it leaves.
    caller: String,
    /// The value that the call returns.
    result: u64,
    /// Whether the caller can read the reference.
    safe: bool,
}

fn alloc(alloc_id: u64, align_log2: u32, bytes: Vec<LeanAllocByte>) -> LeanAllocation {
    LeanAllocation { alloc_id, align_log2, mutability: LeanMutability::Mut, bytes, live: true }
}

/// Allocation 1: a pointer to the start of allocation 2, and `rest`.
fn slot(rest: &[u64]) -> LeanAllocation {
    let mut bytes = le_bytes_with_prov(&[0; 8], Some(2));
    bytes.extend(rest.iter().flat_map(|n| le_bytes_with_prov(&n.to_le_bytes(), None)));
    alloc(1, 3, bytes)
}

fn probes() -> Vec<Probe> {
    let mut probes = Vec::new();
    for (func, init, read, rest) in STORES {
        for own in [false, true] {
            let given =
                LeanPtrVal { alloc_id: Some(3), offset_bytes: 0, width: LeanIntWidth::Isize };
            let given = LeanVal::SlicePtr { ptr: given, len: 2 };
            probes.push(Probe {
                id: format!("{func}_{}", if own { "own" } else { "given" }),
                func,
                query: LeanQuery {
                    args: vec![ptr_arg(Some(1), 0), given, LeanVal::Bool(own)],
                    caller_mem: vec![
                        slot(rest),
                        alloc(2, 0, le_bytes_with_prov(&[1, 2], None)),
                        alloc(3, 0, le_bytes_with_prov(&[3, 4], None)),
                    ],
                },
                caller: format!(
                    "let (first, given) = ([1u8, 2], [3u8, 4]);
        let mut slot = {init};
        let result = {func}(&mut slot, &given, core::hint::black_box({own}));
        core::hint::black_box({read});
        result"
                ),
                result: 2,
                safe: !own,
            });
        }
    }
    probes.push(Probe {
        id: "nested_ref".into(),
        func: "nested_ref_passthrough",
        query: LeanQuery {
            args: vec![ptr_arg(Some(1), 0), scalar_val(LeanIntWidth::Isize, 7)],
            caller_mem: vec![slot(&[]), alloc(2, 3, le_bytes_with_prov(&5u64.to_le_bytes(), None))],
        },
        caller: "nested_ref_passthrough(&mut &5, core::hint::black_box(7))".into(),
        result: 7,
        safe: true,
    });
    probes.push(Probe {
        id: "mut_outer_nested_str".into(),
        func: "mut_outer_nested_str_passthrough",
        query: LeanQuery {
            args: vec![ptr_arg(Some(1), 0)],
            caller_mem: vec![slot(&[2]), alloc(2, 0, le_bytes_with_prov(b"ab", None))],
        },
        caller: "mut_outer_nested_str_passthrough(&mut \"ab\")".into(),
        result: 0,
        safe: true,
    });
    probes
}

#[test]
fn references_in_caller_memory_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-stored-reference-")
        .tempdir()
        .expect("create stored reference differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("stored_reference_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");
    let src_path = cap_dir.join("stored_reference_v2.rs");
    fs::write(&src_path, DEFS).expect("write stored_reference_v2.rs");
    let probes = probes();
    let mut selected: Vec<_> = probes.iter().map(|p| p.func).collect();
    selected.dedup();
    let compiled =
        env.capture_and_compile_v2(&cap_dir, "stored_reference_v2", &src_path, &selected);

    let value = |p: &Probe| MirValue::Int { int_kind: IntKind::Usize, bits: p.result.into() };
    let mut lean = format!(
        "{BATCH_LEAN_PREAMBLE}\n\
         /-- Whether the call leaves its caller safe, if it ends. -/\n\
         private noncomputable def leavesSafe (p : Program) (q : Query) : Option Bool :=\n\
         \x20 match runCase p q with\n\
         \x20 | some (.done out) => some (leavesCallerSafeV2 q.callerMem out)\n\
         \x20 | _ => none\n\
         -- So the claim about this program covers what each of its calls leaves.\n\
         theorem parameters : prog_store.bodies.all bodyStoresRefsV2 = true := by decide +kernel\n"
    );
    let mut miri_src = DEFS.to_owned();
    for Probe { id, func, query, caller, result, safe } in &probes {
        let query = render_lean_query_literal(query);
        lean.push_str(&format!(
            "theorem case_{id} : isScalar .isize {result} (runCase prog_{func} {query}) = true ∧\n\
             \x20   leavesSafe prog_{func} {query} = some {safe} := by decide +kernel\n"
        ));
        miri_src
            .push_str(&format!("\n    pub fn miri_{id}() -> usize {{\n        {caller}\n    }}\n"));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "StoredReferenceMatrix.lean", &lean);

    let miri_src_path = work_dir.join("stored_reference_miri.rs");
    fs::write(&miri_src_path, miri_src).expect("write Miri source");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|p| {
            let (expected, ret) =
                if p.safe { (Expectation::Pass, Some(value(p))) } else { (Expectation::Ub, None) };
            mk_miri_case(&p.id, &miri_src_path, &format!("miri_{}", p.id), expected, ret)
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for stored reference probes");

    for p in &probes {
        let id = &p.id;
        let miri_leg = observed_to_leg(&miri_outcomes[id.as_str()]);
        assert_eq!(matches!(miri_leg, LegOutcome::Ub(_)), !p.safe, "{id}: miri={miri_leg:?}");
        // The claim about the crate is false if a call fails the exit check.
        let lean_leg = if p.safe {
            LegOutcome::Ok(canonical_mir_value(&value(p)))
        } else {
            LegOutcome::Unsupported("leavesCallerSafeV2 is false".to_owned())
        };
        let body_id = compiled.body_ids_by_fn[p.func];
        let mirror_leg =
            env.run_mir_eval_query(&cap_dir, &compiled.capture_json, body_id, &p.query);
        if !p.safe {
            let refused = matches!(mirror_leg, None | Some(LegOutcome::Unsupported(_)));
            assert!(refused, "{id}: mirror={mirror_leg:?}");
        }
        let mirror_leg =
            mirror_leg.unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".into()));
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, p.safe, false);
        let expected = match (p.safe, env.mir_eval.is_some()) {
            (false, _) => ThreeWayDisposition::UnbridgedLeanRefusal,
            (true, true) => ThreeWayDisposition::Pass3Way,
            (true, false) => ThreeWayDisposition::MirrorLag,
        };
        assert!(
            !v.blocks_merge && v.disposition == expected,
            "{id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?} verdict={v:?}"
        );
    }
}

const HELD: &str = "
    use std::{borrow::Cow, ops::Bound};
    macro_rules! dangle {
        ($t:ty, $gone:ident) => {
            unsafe { core::mem::transmute::<&$t, &'static $t>(&$gone) }
        };
    }
    pub struct Held<'a> { pub part: &'a u32, pub at: usize }
    pub fn at(held: &Held<'_>) -> usize { held.at }
    pub fn bump(held: &mut Held<'_>) -> usize { held.at += 1; held.at }
    pub fn keep(_: &mut &u32) -> usize { 1 }
    pub fn keep_shared(_: &&u32) -> usize { 1 }
";

/// The local `held` of each function, the statement that makes the reference in
/// it dangle, what the function does with `held` then, and what it returns.
const HOLDERS: [(&str, &str, &str, &str, u64); 8] = [
    ("borrow", HELD_ZERO, HELD_GONE, "let r = &held; r.at", 3),
    ("pass", HELD_ZERO, HELD_GONE, "at(&held)", 3),
    ("pass_mut", HELD_ZERO, HELD_GONE, "bump(&mut held)", 4),
    ("pass_slot", "&0", "held = dangle!(u32, gone)", "keep(&mut held)", 1),
    ("borrow_shared", "&0", "held = dangle!(u32, gone)", "let _r = &held; 1", 1),
    ("pass_shared", "&0", "held = dangle!(u32, gone)", "keep_shared(&held)", 1),
    (
        "borrow_bound",
        "Bound::<&[u8]>::Included(&[7])",
        "held = Bound::Included(dangle!([u8; 1], bytes))",
        "let _r = &held; 1",
        1,
    ),
    (
        "borrow_cow",
        "Cow::<[u8]>::Borrowed(&[7])",
        "held = Cow::Borrowed(dangle!([u8; 1], bytes))",
        "let _r = &held; 1",
        1,
    ),
];
const HELD_ZERO: &str = "Held { part: &0, at: 3 }";
const HELD_GONE: &str = "held.part = dangle!(u32, gone)";

/// A reference to a place that holds a dangling reference has no undefined
/// behavior in Miri, and the model has no answer (`storedRefValidV2`).
#[test]
fn dangling_references_behind_a_reference_have_no_verdict_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-dangling-reference-")
        .tempdir()
        .expect("create dangling reference differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("dangling_reference_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");
    let mut source = HELD.to_owned();
    for (func, init, part, end, _) in HOLDERS {
        source.push_str(&format!(
            "
    pub fn {func}() -> usize {{
        let mut held = {init};
        {{
            let gone = 5;
            let bytes = [gone as u8];
            {part};
        }}
        {end}
    }}
"
        ));
    }
    let src_path = cap_dir.join("dangling_reference_v2.rs");
    fs::write(&src_path, &source).expect("write dangling_reference_v2.rs");
    let funcs: Vec<_> = HOLDERS.iter().map(|&(func, ..)| func).collect();
    let compiled = env.capture_and_compile_v2(&cap_dir, "dangling_reference_v2", &src_path, &funcs);

    let query = LeanQuery { args: vec![], caller_mem: vec![] };
    let mut lean = format!(
        "{BATCH_LEAN_PREAMBLE}\n\
         private def isUnsupported : Option (StepResult State TerminalOut) → Bool\n\
         \x20 | some (.fault .unsupported) => true\n\
         \x20 | _ => false\n"
    );
    for &func in &funcs {
        let query = render_lean_query_literal(&query);
        lean.push_str(&format!(
            "theorem admitted_{func} :\n\
             \x20   prog_{func}.bodies.all (BodyStaticAdmittedV2 prog_{func}) = true := by\n\
             \x20 decide +kernel\n\
             theorem case_{func} : isUnsupported (runCase prog_{func} {query}) = true := by\n\
             \x20 decide +kernel\n"
        ));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "DanglingReferenceMatrix.lean", &lean);

    let value = |bits: u64| MirValue::Int { int_kind: IntKind::Usize, bits: bits.into() };
    let miri_cases: Vec<_> = HOLDERS
        .into_iter()
        .map(|(func, _, _, _, result)| {
            mk_miri_case(func, &src_path, func, Expectation::Pass, Some(value(result)))
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for dangling reference probes");
    for (func, _, _, _, result) in HOLDERS {
        let miri_leg = observed_to_leg(&miri_outcomes[func]);
        assert_eq!(miri_leg, LegOutcome::Ok(canonical_mir_value(&value(result))), "{func}");
        let body_id = compiled.body_ids_by_fn[func];
        let mirror_leg = env.run_mir_eval_query(&cap_dir, &compiled.capture_json, body_id, &query);
        let refused = matches!(mirror_leg, None | Some(LegOutcome::Unsupported(_)));
        assert!(refused, "{func}: {mirror_leg:?}");
        let lean_leg = LegOutcome::Unsupported("a reference behind a reference".to_owned());
        let mirror_leg =
            mirror_leg.unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".into()));
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, false, false);
        assert!(
            !v.blocks_merge && v.disposition == ThreeWayDisposition::UnbridgedLeanRefusal,
            "{func}: miri={miri_leg:?} mirror={mirror_leg:?} verdict={v:?}"
        );
    }
}

/// Functions that copy a reference to a place that holds a reference, each with
/// a caller.
const LOADS: &str = "
    pub struct Named<'a> { pub count: u8, pub name: &'a u8 }
    pub enum Either<'a> { Left(&'a u8), Right(u8) }
    pub struct Outer<'a> { pub held: &'a Named<'a>, pub n: u8 }

    fn of_struct(x: &&Named<'_>) -> u8 { x.count }
    fn of_option(x: &&Option<&u8>) -> u8 { match **x { Some(_) => 7, None => 0 } }
    fn of_enum(x: &&Either<'_>) -> u8 { match **x { Either::Left(_) => 7, Either::Right(b) => b } }
    fn of_field(x: &Outer<'_>) -> u8 { x.held.count }
    fn of_field_behind_two(x: &&Outer<'_>) -> u8 { x.held.count }

    pub fn load_struct() -> u8 {
        let n = 3;
        let named = Named { count: 7, name: &n };
        of_struct(&&named)
    }
    pub fn load_option() -> u8 { let n = 3; let option = Some(&n); of_option(&&option) }
    pub fn load_enum() -> u8 { let n = 3; let either = Either::Left(&n); of_enum(&&either) }
    pub fn load_field() -> u8 {
        let n = 3;
        let named = Named { count: 7, name: &n };
        of_field(&Outer { held: &named, n: 1 })
    }
    pub fn load_field_behind_two() -> u8 {
        let n = 3;
        let named = Named { count: 7, name: &n };
        let outer = Outer { held: &named, n: 1 };
        of_field_behind_two(&&outer)
    }
";

/// The default machine follows such a reference. Tree Borrows has no rule for
/// the reference behind it, so it may not call the load undefined
/// (`derefRefHolderFaultTb`). It follows one that it reads from a field.
#[test]
fn loads_of_a_reference_to_a_holder_are_not_undefined() {
    let programs =
        ["load_struct", "load_option", "load_enum", "load_field", "load_field_behind_two"]
            .map(|name| (name, Some(7)));
    check_byte_programs("holder_loads", Machine::Default, LOADS, &programs);
    // One proof that runs all of them needs more memory than a CI runner has.
    for program in programs {
        let name = format!("holder_{}_tb", program.0);
        let machine = match program.0 {
            "load_field" => Machine::TreeBorrows,
            _ => Machine::TreeBorrowsRefused,
        };
        check_byte_programs(&name, machine, LOADS, &[program]);
    }
}

/// Functions that write through a `&mut` behind a shared reference, and safe
/// callers that hold a shared reference to the same place across the call.
const SHARED_WRITES: &str = r#"
    pub struct Holder<'a> { pub r: &'a u8 }
    pub struct Outer<'a, 'b> { pub m: &'a mut Holder<'b> }

    pub fn rewrite(p: &Outer<'_, '_>) {
        let q = &raw const p.m as *const *mut u8;
        unsafe {
            let m = *q as *mut *const u8;
            let old = *m;
            *m = old;
        }
    }

    pub fn rewrite_behind_mut(p: &mut &Outer<'_, '_>) {
        let q = &raw const p.m as *const *mut u8;
        unsafe {
            let m = *q as *mut *const u8;
            let old = *m;
            *m = old;
        }
    }

    pub fn miri_rewrite() -> u8 {
        let byte = 5;
        let mut holder = Holder { r: &byte };
        let outer = Outer { m: &mut holder };
        let held = &*outer.m;
        rewrite(&outer);
        *held.r
    }

    pub fn miri_rewrite_behind_mut() -> u8 {
        let byte = 5;
        let mut holder = Holder { r: &byte };
        let outer = Outer { m: &mut holder };
        let held = &*outer.m;
        rewrite_behind_mut(&mut &outer);
        *held.r
    }
"#;

/// Under Tree Borrows, `held` above dies when `rewrite` writes, so no claim may
/// hold about these safe functions. The machine refuses `rewrite` at the end of
/// the run (`tbReadOnlyKept`). In an entry state in which `p.m` leads back to
/// `*p`, the write itself is undefined. `rewrite_behind_mut` has such states
/// too, but the model already refuses it when it reads `*p`, in every state.
#[test]
fn writes_behind_shared_references_have_no_tree_borrows_claim_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-shared-write-")
        .tempdir()
        .expect("create shared write differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("shared_write_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");
    let src_path = cap_dir.join("shared_write_v3.rs");
    fs::write(&src_path, SHARED_WRITES).expect("write shared_write_v3.rs");
    let funcs = ["rewrite", "rewrite_behind_mut"];
    let compiled = env.capture_and_compile_v3_tb(&cap_dir, "shared_write_v3", &src_path, &funcs);

    let mut lean = String::from(
        "import Trusted.MirAst\n\
         import Trusted.MirModel\n\
         import Trusted.MirSemantics.Step\n\
         import Trusted.MirSemantics.Boundary\n\
         import Entries\n\n\
         open Trusted.MirAst Trusted.MirSemantics\n\
         attribute [local instance] watchedRuns\n\n\
         private def IsEntryState (p : Program) (q : Query) : Prop :=\n\
         \x20 match Trusted.MirSemantics.getElem? p.bodies p.entryDefId with\n\
         \x20 | some body => ValidEntryArgsTb body q\n\
         \x20 | none => False\n\n\
         private noncomputable def outcome (p : Program) (q : Query) : String :=\n\
         \x20 let rec go : Nat → StateTb → String\n\
         \x20   | 0, _ => \"no end\"\n\
         \x20   | n + 1, s =>\n\
         \x20     match evalStepTbWith p { bodyMeta := [] } 0 s with\n\
         \x20     | .step s' => go n s'\n\
         \x20     | .done _ => \"ends\"\n\
         \x20     | .fault .undefined => \"undefined\"\n\
         \x20     | .fault .unsupported => \"refused\"\n\
         \x20 match initStateTbWith p { bodyMeta := [] } q with\n\
         \x20 | .error _ => \"no entry state\"\n\
         \x20 | .ok s => go 64 s\n",
    );
    let slot = |id, target| alloc(id, 3, le_bytes_with_prov(&[0; 8], Some(target)));
    // Allocation 1 refers to the `Outer` 2, whose `m` leads to `target`, and
    // the `Holder` 3 refers to the byte 4.
    for (func, arg, target, outcome) in [
        ("rewrite", 2, 3, "refused"),
        ("rewrite", 2, 2, "undefined"),
        ("rewrite_behind_mut", 1, 3, "refused"),
        ("rewrite_behind_mut", 1, 2, "refused"),
        ("rewrite_behind_mut", 1, 1, "refused"),
    ] {
        let query = render_lean_query_literal(&LeanQuery {
            args: vec![ptr_arg(Some(arg), 0)],
            caller_mem: vec![
                slot(1, 2),
                slot(2, target),
                slot(3, 4),
                alloc(4, 0, le_bytes_with_prov(&[5], None)),
            ],
        });
        lean.push_str(&format!(
            "theorem state_{func}_{target} : IsEntryState prog_{func} {query} :=\n\
             \x20 ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩\n\
             theorem run_{func}_{target} :\n\
             \x20   (outcome prog_{func} {query} == {outcome:?}) = true := by decide +kernel\n"
        ));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "SharedWriteMatrix.lean", &lean);

    let miri_src_path = work_dir.join("shared_write_miri.rs");
    fs::write(&miri_src_path, SHARED_WRITES).expect("write Miri source");
    let miri_cases =
        funcs.map(|f| mk_miri_case(f, &miri_src_path, &format!("miri_{f}"), Expectation::Ub, None));
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for shared write probes");
    for func in funcs {
        let miri_leg = observed_to_leg(&miri_outcomes[func]);
        assert!(matches!(miri_leg, LegOutcome::Ub(_)), "{func}: miri={miri_leg:?}");
    }
}
