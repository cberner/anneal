// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Profile v2 differential canaries: exercises real `anneal-rustc-capture`
//! Profile v2 Rust capture, Lean `Trusted.MirSemantics` kernel proofs, and Miri
//! (`-Zmiri-tree-borrows`) on features already supported on `origin/main`.

use std::{env, fs};

use anneal_itree_diff::{
    lean_trace_runner::{CaptureAttempt, LeanTraceSession, build_lean_invocation_with_env},
    miri_runner::{MiriAvailability, MiriRunner},
    outcome::{IntKind, SpineCompareMode, TerminalOutcome, TraceVal},
    resolve_default_cache_root,
    rustc_runner::run_supervised_with_prefix,
    spec::{CaseCategory, ExpectedCaseClass, LeanProgramSpec, ReturnShape, TraceTestCase},
    trace_observer::EnvSchedule,
    workspace_anneal_root,
};

const PURE_V2_SRC: &str = r#"#![no_std]
pub unsafe fn v2_ptr_add(p: *const u8, off: usize) -> u8 { unsafe { *p.add(off) } }
pub unsafe fn v2_sub(bytes: &[u8], i: usize, d: usize) -> usize {
    unsafe { bytes.get_unchecked(i.unchecked_sub(d)..) }.len()
}
pub fn v2_len(bytes: &[u8]) -> usize { bytes.len() }
pub unsafe fn v2_rw(p: *mut u8, val: u8) -> u8 { unsafe { *p = val; *p } }
pub fn v2_pair(pair: (u32, u8)) -> u32 { pair.0 + ((pair.1 as u32) << 8) }
"#;

const MIRI_WRAPPER_SRC: &str = r#"
pub unsafe fn miri_ptr_read(off: usize) -> u8 { unsafe { v2_ptr_add([10, 42, 22].as_ptr(), off) } }
pub unsafe fn miri_slice_sub(i: usize, d: usize) -> usize { unsafe { v2_sub(&[10, 42, 22], i, d) } }
pub fn miri_slice_len() -> usize { v2_len(&[10u8, 42u8, 22u8]) }
pub unsafe fn miri_write_read(m: u8, v: u8) -> u8 {
    static R: u8 = 0; let mut c = 0u8;
    let p = match m { 0 => &mut c as *mut u8, 1 => core::ptr::null_mut(), _ => (&R as *const u8).cast_mut() };
    unsafe { v2_rw(p, v) }
}
pub fn miri_padded_mix(hi: u32, lo: u8) -> u32 { v2_pair((hi, lo)) }
"#;

const FNS: [&str; 5] = ["v2_ptr_add", "v2_sub", "v2_len", "v2_rw", "v2_pair"];

fn v2_case(id: &str, entry: &str, args: &[&str], kind: IntKind, ub: bool) -> TraceTestCase {
    let miri_fns = ["miri_ptr_read", "miri_slice_sub", "miri_slice_len", "miri_write_read"];
    let i = miri_fns.iter().position(|e| *e == entry).unwrap_or(4);
    let cat = if ub { CaseCategory::NegativeUbAndOverApprox } else { CaseCategory::ScalarBitwise };
    let exp = if ub { ExpectedCaseClass::UndefinedBehavior } else { ExpectedCaseClass::Agree };
    let spec = LeanProgramSpec::CapturedRust {
        crate_name: "v2_canaries".into(),
        select_fn: FNS[i].into(),
    };
    TraceTestCase {
        id: id.into(),
        category: cat,
        pure_rust_source: PURE_V2_SRC.into(),
        traced_rust_source: Some(format!("{PURE_V2_SRC}\n{MIRI_WRAPPER_SRC}")),
        entry_fn: entry.into(),
        rust_arg_exprs: args.iter().map(|s| (*s).to_owned()).collect(),
        lean_args: Vec::new(),
        ret_shape: ReturnShape::Scalar { kind },
        lean_program_spec: spec,
        metamorphic_inlined_twin: None,
        env_schedule: EnvSchedule::default(),
        fuel: 64,
        spine_mode: SpineCompareMode::OutcomeOnly,
        expected_class: exp,
        expected_ub: None,
        expected_conservative: None,
        disclosed_gap: None,
    }
}

#[test]
fn live_profile_v2_lean_and_miri_differential_canaries() {
    let root = workspace_anneal_root().expect("locate anneal root");
    let cache = resolve_default_cache_root(&root);
    let session = LeanTraceSession::prepare(&root, &cache).expect("prepare Lean");
    let fns = FNS.map(str::to_owned);
    let cap_res = session.capture_rust_source(&cache, "v2_canaries", PURE_V2_SRC, &fns);
    let CaptureAttempt::Captured(arts) = cap_res else { panic!("capture: {cap_res:?}") };
    let raw = fs::read_to_string(&arts.capture_json).unwrap();
    let v: serde_json::Value = serde_json::from_str(&raw).unwrap();
    assert_eq!(v["program"]["mir_profile_version"], 2);
    let b = |k| arts.body_ids_by_fn[k];
    let (bp, bs, bl, bw, bt) = (b(FNS[0]), b(FNS[1]), b(FNS[2]), b(FNS[3]), b(FNS[4]));
    let lean_src = format!(
        r#"import Trusted
import Trusted.MirAst
import Trusted.MirSemantics
import Anneal.MirWp
import Captured
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
set_option warningAsError true
def cmS : CallerMemory := {{ allocations := [{{ allocId := 1, alignLog2 := 0, mutability := .shared, live := true, bytes := [.init 10 none, .init 42 none, .init 22 none] }}] }}
def cmM : CallerMemory := {{ allocations := [{{ allocId := 1, alignLog2 := 0, mutability := .mut, live := true, bytes := [.init 0 none] }}] }}
def u8v (n : Nat) : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩
def usz (n : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩
def u32v (n : Nat) : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩
noncomputable def stepN (p : Program) : Nat → StepResult State TerminalOut → StepResult State TerminalOut
  | 0, r => r
  | n + 1, .step st => stepN p n (evalStepV2 p st)
  | _, r => r
private theorem beh_split (p : Program) (q : Query) (k m : Nat) (sMid : State) (ret : TerminalOut)
    (h1 : stepN p k (match initStateV2 p q with | .ok s => .step s | .error f => .fault f) = .step sMid)
    (h2 : execOutcomeStateV2 p (fun o => o = ret) (fun _ => False) m sMid) : BehaviorV2 p q ret := by
  refine (spec_and_behaviorV2_of_exec_eq (p := p) (q := q) (fuel := m + k) ?_).2.1
  unfold execProgV2
  cases hI : initStateV2 p q with
  | error f => rw [hI] at h1; cases k <;> cases h1
  | ok s0 =>
    rw [hI] at h1; clear hI
    induction k generalizing s0 with
    | zero => cases h1; exact h2
    | succ k ih =>
      change (match evalStepV2 p s0 with | .step st => execOutcomeStateV2 p _ _ (m + k) st | .done o => _ | .fault f => _)
      dsimp only [stepN] at h1
      cases hE : evalStepV2 p s0 with
      | step st => rw [hE] at h1; exact ih st h1
      | done _ | fault _ => rw [hE] at h1; cases k <;> cases h1
private theorem ub_of (p : Program) (q : Query) (s0 : State) (hI : initStateV2 p q = .ok s0)
    (hF : execOutcomeStateV2 p (fun _ => False) (fun k => k = .undefined) 32 s0) : ¬ WellFormedV2 p q := by
  let ⟨sE, r, hR, hT, hK⟩ := exists_terminal_of_execOutcomeStateV2 hF (fun h => by cases h)
  cases r with
  | step _ | done _ => cases hK
  | fault k => cases hK; exact fun h => h.2 .undefined (by unfold ReachesResultV2; rw [hI]; exact ⟨sE, hR, hT⟩)
noncomputable def s6p : State := ⟨[⟨{bp}, 1, 0, [.immediate none, .immediate (some (.ptr ⟨some 1, 0, .isize⟩)), .immediate (some (usz 1)), .immediate (some (.ptr ⟨some 1, UInt64.ofNat 1, .isize⟩)), .immediate none, .immediate none], none, none, none⟩], cmS, {{ entryMemoryWithCaller cmS with nextAllocId := 2 }}⟩
noncomputable def s8t : State := ⟨[⟨{bt}, 0, 8, [.immediate none, .immediate (some (.tuple [u32v 0x12340055, u8v 0x7f])), .immediate (some (u32v 0x12340055)), .immediate none, .immediate (some (u32v 0x7f)), .dead], none, none, none⟩], queryEmpty.callerMem, entryMemoryWithCaller queryEmpty.callerMem⟩
theorem ok_ptr : BehaviorV2 (entryProgForBody Captured.program {bp}) {{ args := [.ptr ⟨some 1, 0, .isize⟩, usz 1], callerMem := cmS }} (.returned ⟨u8v 42, cmS⟩) := beh_split _ _ 6 6 s6p _ rfl (by rfl)
theorem ok_sl : BehaviorV2 (entryProgForBody Captured.program {bl}) {{ args := [.slicePtr ⟨some 1, 0, .isize⟩ 3], callerMem := cmS }} (.returned ⟨usz 3, cmS⟩) := (spec_and_behaviorV2_of_exec_eq (p := entryProgForBody Captured.program {bl}) (q := {{ args := [.slicePtr ⟨some 1, 0, .isize⟩ 3], callerMem := cmS }}) (fuel := 16) rfl).2.1
theorem ok_wr : BehaviorV2 (entryProgForBody Captured.program {bw}) {{ args := [.ptr ⟨some 1, 0, .isize⟩, u8v 99], callerMem := cmM }} (.returned ⟨u8v 99, {{ allocations := [{{ allocId := 1, alignLog2 := 0, mutability := .mut, live := true, bytes := [.init 99 none] }}] }}⟩) := (spec_and_behaviorV2_of_exec_eq (p := entryProgForBody Captured.program {bw}) (q := {{ args := [.ptr ⟨some 1, 0, .isize⟩, u8v 99], callerMem := cmM }}) (fuel := 16) rfl).2.1
theorem ok_pair : BehaviorV2 (entryProgForBody Captured.program {bt}) {{ args := [.tuple [u32v 0x12340055, u8v 0x7f]] }} (.returned ⟨u32v 0x12347f55, queryEmpty.callerMem⟩) := beh_split _ _ 8 7 s8t _ rfl (by rfl)
theorem ub_ptr : ¬ WellFormedV2 (entryProgForBody Captured.program {bp}) {{ args := [.ptr ⟨some 1, 0, .isize⟩, usz 4], callerMem := cmS }} := ub_of _ _ _ rfl (by rfl)
theorem ub_sl : ¬ WellFormedV2 (entryProgForBody Captured.program {bs}) {{ args := [.slicePtr ⟨some 1, 0, .isize⟩ 3, usz 0, usz 1], callerMem := cmS }} := ub_of _ _ _ rfl (by rfl)
theorem ub_wr : ¬ WellFormedV2 (entryProgForBody Captured.program {bw}) {{ args := [.ptr ⟨none, 0, .isize⟩, u8v 99] }} := ub_of _ _ _ rfl (by rfl)
theorem ub_ro : ¬ WellFormedV2 (entryProgForBody Captured.program {bw}) {{ args := [.ptr ⟨some 1, 0, .isize⟩, u8v 99], callerMem := cmS }} := ub_of _ _ _ rfl (by rfl)
"#
    );
    let tmp = tempfile::tempdir().unwrap();
    let lean_file = tmp.path().join("CanaryChecks.lean");
    fs::write(&lean_file, lean_src).unwrap();
    let lp = session.lean_path_with(Some(&arts.olean_dir)).unwrap();
    let inv = build_lean_invocation_with_env(
        &session.lean_bin,
        &lp,
        &[lean_file.into_os_string()],
        Some(tmp.path()),
        |k| env::var_os(k),
    );
    let out = run_supervised_with_prefix("anneal-v2-canary-", &inv, Some(tmp.path()), 180).unwrap();
    let ok = matches!(out.termination, anneal_testkit::Termination::Exited(s) if s.success());
    let (so, se) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(ok, "Lean ({}): {so}{se}", out.termination.describe());

    let has = |k| env::var_os(k).is_some_and(|v| !v.is_empty());
    let dis = env::var("ANNEAL_ITREE_DISABLE_MIRI").ok().as_deref() == Some("1");
    let req = env::var("ANNEAL_ITREE_REQUIRE_MIRI").ok().as_deref() == Some("1")
        || (!dis && (has("ANNEAL_ITREE_MIRI_TOOLCHAIN") || has("ANNEAL_ITREE_MIRI_BIN")));
    if !req && dis {
        eprintln!("SKIP profile_v2_canaries Miri checks: disabled");
        return;
    }
    let miri = match MiriRunner::probe(&cache, Some(&session.rust_sysroot)) {
        MiriAvailability::Available(m) => m,
        MiriAvailability::InvalidConfig { reason } => panic!("invalid Miri: {reason}"),
        MiriAvailability::Unavailable { reason } => {
            assert!(!req, "Miri required: {reason}");
            eprintln!("SKIP profile_v2_canaries Miri checks: {reason}");
            return;
        }
    };
    type Check<'a> = (&'a str, &'a str, &'a [&'a str], IntKind, Result<TraceVal, &'a str>);
    let p32 = Ok(TraceVal::u32(0x1234_7f55));
    let checks: [Check<'_>; 8] = [
        ("ptr_ok", "miri_ptr_read", &["1usize"], IntKind::U8, Ok(TraceVal::u8(42))),
        ("slice_len", "miri_slice_len", &[], IntKind::Usize, Ok(TraceVal::usize_val(3))),
        ("write_ok", "miri_write_read", &["0u8", "99u8"], IntKind::U8, Ok(TraceVal::u8(99))),
        ("pair_ok", "miri_padded_mix", &["0x12340055u32", "0x7fu8"], IntKind::U32, p32),
        ("ptr_oob", "miri_ptr_read", &["4usize"], IntKind::U8, Err("in-bounds pointer arithmetic")),
        ("slice_ub", "miri_slice_sub", &["0usize", "1usize"], IntKind::Usize, Err("overflow")),
        ("write_null", "miri_write_read", &["1u8", "99u8"], IntKind::U8, Err("null")),
        ("write_ro", "miri_write_read", &["2u8", "99u8"], IntKind::U8, Err("read-only")),
    ];
    for (id, entry, args, kind, exp) in checks {
        let r = miri.run_case(&v2_case(id, entry, args, kind, exp.is_err()));
        match (r.tool_error.as_ref(), &r.outcome, exp) {
            (None, TerminalOutcome::Returned { ret, .. }, Ok(e)) if ret.semantically_eq(&e) => {}
            (None, TerminalOutcome::FaultUb { detail }, Err(m))
                if detail.to_ascii_lowercase().contains(m) => {}
            _ => panic!("{id}: {r:?}"),
        }
    }
}

/// Lean names for the captured body and the id of each function in `ids`, for
/// the proofs about inputs of any length.
fn body_aliases(ids: &std::collections::BTreeMap<String, usize>) -> String {
    let alias = |(path, id): (&String, &usize)| {
        let name = path.rsplit("::").next().unwrap();
        format!("\nabbrev {name}Body := Captured.body_{id}\nabbrev {name}Id : DefId := {id}\n")
    };
    ids.iter().map(alias).collect()
}

/// Check actual capture output with Lean's kernel. A successful execution
/// must return normally within the bound. A fault, panic or exhausted bound
/// cannot discharge the premise. The general proof uses the same captured
/// bodies and can establish termination for symbolic inputs without a fuel
/// bound.
fn check_iterator_termination(
    src: &str,
    cases: &[(&str, &str, &str)],
    queries: &str,
    general: impl FnOnce(&std::collections::BTreeMap<String, usize>) -> String,
    modules: &[(&str, &str)],
) {
    let root = workspace_anneal_root().unwrap();
    let cache = resolve_default_cache_root(&root);
    let session = LeanTraceSession::prepare(&root, &cache).unwrap();
    let names = cases.iter().map(|(name, _, _)| name.to_string());
    let names: Vec<_> = names.collect::<std::collections::BTreeSet<_>>().into_iter().collect();
    let capture = session.capture_rust_source(&cache, "iterators", src, &names);
    let CaptureAttempt::Captured(arts) = capture else { panic!("capture: {capture:?}") };
    let mut proof = String::from(
        r#"import Anneal.MirWp.Core
import Anneal.LoopInvV2.IntRange
import Anneal.LoopInvV2.Range
import Anneal.LoopInvV2.Slice
import Anneal.LoopInvV2.Items
import Captured
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def result (n : Nat) (out : Out) : Bool :=
  match out.ret with
  | .scalar v => v.bits.toNat == n
  | _ => false

def normal (post : Out → Bool) : TerminalOut → Prop
  | .returned out => post out = true
  | _ => False

def Terminates (post : Out → Bool) (p : Program) (q : Query) : Prop :=
  SatisfiesPostV2 p q (normal post) ∧ ¬ DivergesV2 p q ∧
    ∃ out, BehaviorV2 p q out ∧ normal post out

noncomputable def returnsWithin (post : Out → Bool) (p : Program) : Nat → State → Bool :=
  @Nat.rec (fun _ => State → Bool) (fun _ => false)
    (fun _ ih s =>
      match evalStepV2 p s with
      | .step next => ih next
      | .done (.returned out) => post out
      | _ => false)

theorem returnsWithin_sound (post : Out → Bool) (p : Program) (n : Nat) (s : State)
    (h : returnsWithin post p n s = true) : execStateV2 p n s (normal post) := by
  induction n generalizing s with
  | zero => cases h
  | succ n ih =>
    change (match evalStepV2 p s with
      | .step next => returnsWithin post p n next
      | .done (.returned out) => post out
      | _ => false) = true at h
    change (match evalStepV2 p s with
      | .step next => execStateV2 p n next (normal post)
      | .done out => normal post out
      | .fault _ => False)
    cases he : evalStepV2 p s with
    | fault _ => rw [he] at h; cases h
    | step next => rw [he] at h; exact ih next h
    | done out => rw [he] at h; cases out <;> first | exact h | cases h

noncomputable def checkReturns (post : Out → Bool) (p : Program) (q : Query) : Bool :=
  match initStateV2 p q with
  | .ok s => returnsWithin post p 512 s
  | .error _ => false

theorem terminates (post : Out → Bool) (p : Program) (q : Query)
    (h : checkReturns post p q = true) : Terminates post p q := by
  apply wellFormed_and_spec_of_execV2_base p q 512 (normal post)
  unfold checkReturns at h
  unfold execProgV2
  cases he : initStateV2 p q with
  | error _ => rw [he] at h; cases h
  | ok s => rw [he] at h; exact returnsWithin_sound post p 512 s h
"#,
    );
    proof.push_str(queries);
    for &(name, query, post) in cases {
        let id = arts.body_ids_by_fn[name];
        proof.push_str(&format!(
            "\nexample : Terminates ({post}) (entryProgForBody Captured.program {id}) {query} :=\n  terminates _ _ _ (by decide +kernel)\n"
        ));
    }
    proof.push_str(&general(&arts.body_ids_by_fn));
    let tmp = tempfile::tempdir().unwrap();
    // Compile the common definitions once. Give each symbolic proof module
    // the same resource limits and a fresh Lean process. Only this temporary
    // directory supplies IteratorChecks.olean.
    let lp = session.lean_path_with(Some(&arts.olean_dir)).unwrap();
    let paths = std::iter::once(tmp.path().to_path_buf()).chain(env::split_paths(&lp));
    let lp = env::join_paths(paths).unwrap().into_string().unwrap();
    let check = |name: &str, source: &str, emit_olean: bool| {
        let lean_file = tmp.path().join(format!("{name}.lean"));
        fs::write(&lean_file, source).unwrap();
        let mut args = Vec::new();
        if emit_olean {
            args.extend([
                "-R".into(),
                tmp.path().as_os_str().to_owned(),
                "-o".into(),
                lean_file.with_extension("olean").into_os_string(),
            ]);
        }
        args.push(lean_file.into_os_string());
        let inv =
            build_lean_invocation_with_env(&session.lean_bin, &lp, &args, Some(tmp.path()), |k| {
                env::var_os(k)
            });
        let out =
            run_supervised_with_prefix("anneal-iterator-", &inv, Some(tmp.path()), 300).unwrap();
        let ok = matches!(out.termination, anneal_testkit::Termination::Exited(s) if s.success());
        let (so, se) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(ok, "Lean {name} ({}): {so}{se}", out.termination.describe());
    };
    check("IteratorChecks", &proof, !modules.is_empty());
    for &(name, source) in modules {
        check(name, source, false);
    }
}

#[test]
fn captured_range_loops_terminate() {
    check_iterator_termination(
        r#"
        pub fn a(n: usize) -> usize { let mut s = 0; for i in 0..n { s ^= i; } s }
        pub fn b(n: usize) -> usize { let mut s = 0; for i in 0..=n { s ^= i; } s }
        // The last item distinguishes next_back from a forward step.
        pub fn c(n: usize) -> usize { let mut s = 9; for i in (0..n).rev() { s = i; } s }
        pub fn d(n: usize) -> usize { let mut s = 9; for i in (0..=n).rev() { s = i; } s }
        "#,
        &[
            ("a", "q", "result 1"),
            ("b", "q", "result 3"),
            ("c", "q", "result 0"),
            ("d", "q", "result 0"),
        ],
        "def q : Query := { args := [.scalar ⟨.isize, false, BitVec.ofNat 128 2⟩] }\n",
        |ids| {
            let id = ids["a"];
            format!(
                "\nnoncomputable abbrev xorProg := entryProgForBody Captured.program {id}\n\
                 abbrev xorBody := Captured.body_{id}\n{}",
                include_str!("RangeXor.lean.in"),
            )
        },
        &[],
    );
}

/// `Range<T>` and `RangeInclusive<T>` loops over the given integer types
/// (`T`, its width in Lean, and whether it is signed).
///
/// Run all four loop shapes on `2`, and prove that the two forward loops
/// return for every argument. `Range<usize>` has its own proof in
/// `captured_range_loops_terminate`. Pass at most five types: this harness
/// compiles only unsharded captures, and each type adds four bodies.
fn check_integer_range_loops(types: &[(&str, &str, bool)]) {
    let mut src = String::new();
    let mut cases = Vec::new();
    let mut queries = String::new();
    for (ty, width, signed) in types {
        src.push_str(&format!(
            "pub fn up_{ty}(n: {ty}) -> {ty} {{ let mut s = 0; for i in 0..n {{ s ^= i; }} s }}
             pub fn upto_{ty}(n: {ty}) -> {ty} {{ let mut s = 0; for i in 0..=n {{ s ^= i; }} s }}
             pub fn down_{ty}(n: {ty}) -> {ty} {{ let mut s = 9; for i in (0..n).rev() {{ s = i; }} s }}
             pub fn downto_{ty}(n: {ty}) -> {ty} {{
                 let mut s = 9; for i in (0..=n).rev() {{ s = i; }} s
             }}\n"
        ));
        queries.push_str(&format!(
            "def q_{ty} : Query := {{ args := [.scalar ⟨.{width}, {signed}, BitVec.ofNat 128 2⟩] }}\n"
        ));
        for (name, post) in
            [("up", "result 1"), ("upto", "result 3"), ("down", "result 0"), ("downto", "result 0")]
        {
            cases.push((format!("{name}_{ty}"), format!("q_{ty}"), post));
        }
    }
    let cases: Vec<_> = cases.iter().map(|(n, q, p)| (n.as_str(), q.as_str(), *p)).collect();
    check_iterator_termination(
        &src,
        &cases,
        &queries,
        |ids| {
            let mut proofs = String::new();
            for (ty, width, signed) in types {
                for (name, template) in [
                    ("up", include_str!("IntRangeXor.lean.in")),
                    ("upto", include_str!("IntRangeInclusiveXor.lean.in")),
                ] {
                    if (name, *ty) == ("up", "usize") {
                        continue;
                    }
                    proofs.push('\n');
                    proofs.push_str(
                        &template
                            .replace("@NAME@", &format!("{name}_{ty}"))
                            .replace("@WIDTH@", width)
                            .replace("@SIGNED@", &signed.to_string())
                            .replace("@BODY@", &ids[&format!("{name}_{ty}")].to_string()),
                    );
                }
            }
            proofs
        },
        &[],
    );
}

#[test]
fn captured_narrow_unsigned_range_loops_terminate() {
    check_integer_range_loops(&[("u8", "i8", false), ("u16", "i16", false), ("u32", "i32", false)]);
}

#[test]
fn captured_wide_unsigned_range_loops_terminate() {
    check_integer_range_loops(&[
        ("u64", "i64", false),
        ("u128", "i128", false),
        ("usize", "isize", false),
    ]);
}

#[test]
fn captured_narrow_signed_range_loops_terminate() {
    check_integer_range_loops(&[("i8", "i8", true), ("i16", "i16", true), ("i32", "i32", true)]);
}

#[test]
fn captured_wide_signed_range_loops_terminate() {
    check_integer_range_loops(&[
        ("i64", "i64", true),
        ("i128", "i128", true),
        ("isize", "isize", true),
    ]);
}

/// Methods on structs that hold references, called through `&self` and
/// `&mut self`: an indexed read of a stored slice, a write next to it, and both
/// states of an `Option<&[T]>` field, which has the null niche layout.
#[test]
fn captured_reference_holders_terminate() {
    check_iterator_termination(
        r#"
        pub struct Cursor<'a> { words: &'a [u64], at: usize }
        impl Cursor<'_> {
            pub fn current(&self) -> u64 { self.words[self.at] }
            pub fn seek(&mut self, at: usize) { self.at = at; }
        }
        pub struct Source<'a> { words: Option<&'a [u64]>, at: usize }
        impl<'a> Source<'a> {
            pub fn has(&self) -> bool { self.words.is_some() }
            pub fn refill(&mut self, words: &'a [u64]) { self.words = Some(words); self.at = 0; }
        }
        "#,
        &[
            ("Cursor::<'_>::current", "{ args := [me], callerMem := memory slice 1 }", "result 9"),
            (
                "Cursor::<'_>::seek",
                "{ args := [me, index 5], callerMem := memory slice 1 }",
                "holds slice 5",
            ),
            ("Source::<'a>::has", "{ args := [me], callerMem := memory slice 1 }", "answer true"),
            (
                "Source::<'a>::has",
                "{ args := [me], callerMem := memory noSlice 1 }",
                "answer false",
            ),
            (
                "Source::<'a>::refill",
                "{ args := [me, .slicePtr ⟨some 2, 0, .isize⟩ 2], callerMem := memory noSlice 1 }",
                "holds slice 0",
            ),
        ],
        r#"
def number (n : UInt8) : List AllocByte := .init n none :: List.replicate 7 (.init 0 none)
def slice : List AllocByte := List.replicate 8 (.init 0 (some 2)) ++ number 2
def noSlice : List AllocByte := List.replicate 8 (.init 0 none) ++ List.replicate 8 .uninit
def alloc (id : Nat) (bytes : List AllocByte) : Allocation :=
  { allocId := id, alignLog2 := 3, mutability := .mut, bytes := bytes }
def memory (words : List AllocByte) (at_ : UInt8) : CallerMemory :=
  ⟨[alloc 1 (words ++ number at_), alloc 2 (number 7 ++ number 9)]⟩
def me : Val := .ptr ⟨some 1, 0, .isize⟩
def index (n : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩
def answer (b : Bool) (out : Out) : Bool :=
  match out.ret with
  | .bool r => r == b
  | _ => false
def same : AllocByte → AllocByte → Bool
  | .init a p, .init b q => a == b && p == q
  | .uninit, .uninit => true
  | _, _ => false
def holds (words : List AllocByte) (at_ : UInt8) (out : Out) : Bool :=
  match out.callerMem.allocations with
  | [self, _] =>
    self.bytes.length == 24 && (self.bytes.zip (words ++ number at_)).all fun (a, b) => same a b
  | _ => false
"#,
        |ids| {
            body_aliases(ids)
                + include_str!("SliceSpan.lean.in")
                + include_str!("RefHolder.lean.in")
        },
        &[],
    );
}

/// A call may store a reference in memory that its caller keeps, but not one to
/// a buffer of the caller that it frees: a `Box` or `Vec` passed by value, a
/// `Vec` that moves when it grows, or a `Box` that an assignment replaces. The
/// borrow checker rejects that, so each function extends a lifetime by
/// `transmute`. Such a call does not fault, but `leavesCallerSafeV2` is false
/// for it, whether it returns or unwinds.
#[test]
fn captured_calls_leave_no_reference_to_memory_they_free() {
    let source = r#"
        use core::mem::transmute;
        pub struct Slot<'a> { pub bytes: &'a [u8], pub at: usize }
        pub fn boxed<'a>(v: Box<u8>, p: &mut &'a u8) {
            let r: &u8 = &*v;
            *p = unsafe { transmute::<&u8, &'a u8>(r) };
        }
        pub fn option<'a>(v: Box<u8>, p: &mut Option<&'a u8>) {
            let r: &u8 = &*v;
            *p = Some(unsafe { transmute::<&u8, &'a u8>(r) });
        }
        pub fn nested<'a>(v: Box<u8>, p: &mut &mut &'a u8) {
            let r: &u8 = &*v;
            **p = unsafe { transmute::<&u8, &'a u8>(r) };
        }
        pub fn vec<'a>(v: Vec<u8>, p: &mut &'a [u8]) {
            let r: &[u8] = &*v;
            *p = unsafe { transmute::<&[u8], &'a [u8]>(r) };
        }
        pub fn field<'a>(v: Vec<u8>, p: &mut Slot<'a>) {
            let r: &[u8] = &*v;
            p.bytes = unsafe { transmute::<&[u8], &'a [u8]>(r) };
        }
        pub fn local<'a>(p: &mut &'a u8) {
            let v = 1;
            *p = unsafe { transmute::<&u8, &'a u8>(&v) };
        }
        pub fn grown<'a>(v: &mut Vec<u8>, p: &mut &'a [u8]) {
            let r: &[u8] = &**v;
            *p = unsafe { transmute::<&[u8], &'a [u8]>(r) };
            v.push(1);
        }
        pub fn replaced<'a>(v: &mut Box<u8>, p: &mut &'a u8) {
            let r: &u8 = &**v;
            *p = unsafe { transmute::<&u8, &'a u8>(r) };
            *v = Box::new(3);
        }
        pub fn unwinds<'a>(v: Box<u8>, p: &mut &'a u8) {
            let r: &u8 = &*v;
            *p = unsafe { transmute::<&u8, &'a u8>(r) };
            if **p == 7 {
                panic!("the box is dropped");
            }
        }
        pub fn other<'a>(v: Vec<u8>, p: &mut &'a [u8], q: &'a [u8]) { *p = q; drop(v); }
        pub fn checked<'a>(p: &mut &'a u8, q: &'a u8, at: usize) {
            *p = q;
            assert!(at < 1, "no byte at {at}");
        }
    "#;
    let cases = [
        ("boxed", "returned false", "{ args := [box, slot], callerMem := thin }"),
        ("option", "returned false", "{ args := [box, slot], callerMem := thin }"),
        ("nested", "returned false", "{ args := [box, .ptr (start 5)], callerMem := thin }"),
        ("vec", "returned false", "{ args := [vec, slot], callerMem := wide 1 }"),
        ("field", "returned false", "{ args := [vec, slot], callerMem := wide 1 }"),
        ("local", "returned false", "{ args := [slot], callerMem := thin }"),
        ("grown", "returned false", "{ args := [owner, slot], callerMem := wide 1 }"),
        ("replaced", "returned false", "{ args := [owner, slot], callerMem := thin }"),
        ("unwinds", "unwound false", "{ args := [box, slot], callerMem := thin }"),
        // The `Vec` has room to grow in place, and the other references are to
        // memory that the call does not free.
        ("grown", "returned true", "{ args := [owner, slot], callerMem := wide 2 }"),
        (
            "other",
            "returned true",
            "{ args := [vec, slot, .slicePtr (start 3) 1], callerMem := wide 1 }",
        ),
        (
            "checked",
            "returned true",
            "{ args := [slot, .ptr (start 3), num 0], callerMem := thin }",
        ),
        ("checked", "unwound true", "{ args := [slot, .ptr (start 3), num 1], callerMem := thin }"),
    ];
    let mut checks = String::from(
        r#"import Anneal.MirWp.Core
import Captured
open Trusted.MirAst Trusted.MirSemantics

/-- How a call ends, and whether that leaves its caller safe. -/
inductive End | returned (safe : Bool) | unwound (safe : Bool) | other
def End.is : End → End → Bool
  | .returned a, .returned b | .unwound a, .unwound b => a == b
  | _, _ => false

noncomputable def endWithin (p : Program) (before : CallerMemory) : Nat → State → End :=
  @Nat.rec (fun _ => State → End) (fun _ => .other)
    (fun _ ih s =>
      match evalStepV2 p s with
      | .step next => ih next
      | .done out =>
        match out with
        | .returned _ => .returned (leavesCallerSafeV2 before out)
        | .unwound _ => .unwound (leavesCallerSafeV2 before out)
        | .aborted _ => .other
      | .fault _ => .other)

noncomputable def endOf (id : DefId) (q : Query) : End :=
  let p := entryProgForBody Captured.program id
  match Captured.program.bodies[id]?.map bodyStoresRefsV2, initStateV2 p q with
  | some true, .ok s => endWithin p q.callerMem 64 s
  | _, _ => .other

def start (id : Nat) : PtrVal := ⟨some id, 0, .isize⟩
def slot : Val := .ptr (start 1)
def owner : Val := .ptr (start 4)
def box : Val := .boxPtr (start 2) none
def vec : Val := .vec (start 2) 1 1
def num (n : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩
def pointer (id : Nat) : List AllocByte := List.replicate 8 (.init 0 (some id))
def number (n : UInt8) : List AllocByte := .init n none :: List.replicate 7 (.init 0 none)
def alloc (id alignLog2 : Nat) (bytes : List AllocByte) : Allocation :=
  { allocId := id, alignLog2 := alignLog2, mutability := .mut, bytes := bytes }
/-- Slot 1 refers to 3, and slot 5 to slot 1. The box in 4 owns 2. -/
def thin : CallerMemory :=
  ⟨[alloc 1 3 (pointer 3), alloc 2 0 [.init 7 none], alloc 3 0 [.init 5 none],
    alloc 4 3 (pointer 2), alloc 5 3 (pointer 1)]⟩
/-- As `thin`, with a slice in slot 1 and a `Vec` of capacity `cap` in 4. -/
noncomputable def wide (cap : Nat) : CallerMemory :=
  ⟨[alloc 1 3 (pointer 3 ++ number 1 ++ number 0),
    alloc 2 0 (.init 7 none :: List.replicate (cap - 1) .uninit),
    alloc 3 0 [.init 5 none],
    alloc 4 3 (encodeVecHandleV2 .little (start 2) (UInt64.ofNat cap) 1)]⟩
"#,
    );
    let root = workspace_anneal_root().unwrap();
    let cache = resolve_default_cache_root(&root);
    let session = LeanTraceSession::prepare(&root, &cache).unwrap();
    let names = cases.iter().map(|(name, ..)| (*name).to_owned());
    let names: Vec<_> = names.collect::<std::collections::BTreeSet<_>>().into_iter().collect();
    let capture = session.capture_rust_source(&cache, "stored_references", source, &names);
    let CaptureAttempt::Captured(arts) = capture else { panic!("capture: {capture:?}") };
    for (name, end, query) in cases {
        let id = arts.body_ids_by_fn[name];
        checks.push_str(&format!(
            "\n/-- `{name}` -/\n\
             example : (endOf {id} {query}).is (.{end}) = true := by decide +kernel\n"
        ));
    }
    let lean_path = session.lean_path_with(Some(&arts.olean_dir)).unwrap();
    compile_lean(&session, &lean_path, "StoredReferences", &checks);
}

/// Compile the Lean file `name` with the content `source`, which must have no
/// error.
fn compile_lean(session: &LeanTraceSession, lean_path: &str, name: &str, source: &str) {
    let tmp = tempfile::tempdir().unwrap();
    let lean_file = tmp.path().join(format!("{name}.lean"));
    fs::write(&lean_file, source).unwrap();
    let args = [lean_file.into_os_string()];
    let env_of = |k: &str| env::var_os(k);
    let inv = build_lean_invocation_with_env(
        &session.lean_bin,
        lean_path,
        &args,
        Some(tmp.path()),
        env_of,
    );
    let out = run_supervised_with_prefix("anneal-canary-", &inv, Some(tmp.path()), 300).unwrap();
    let ok = matches!(out.termination, anneal_testkit::Termination::Exited(s) if s.success());
    let (so, se) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(ok, "Lean {name} ({}): {so}{se}", out.termination.describe());
}

/// A theorem about a function holds for all of its valid arguments. If a type
/// of a parameter had none, it would hold for any body.
#[test]
fn admitted_parameters_have_valid_arguments() {
    let root = workspace_anneal_root().unwrap();
    let cache = resolve_default_cache_root(&root);
    let session = LeanTraceSession::prepare(&root, &cache).unwrap();
    let lean_path = session.lean_path_with(None).unwrap();
    compile_lean(&session, &lean_path, "EntryDomain", include_str!("EntryDomain.lean.in"));
}

/// The rules for stored references ask questions about types. An answer that
/// overlooks a part of an admitted type would skip a check, or call a step
/// undefined that only lacks a rule.
#[test]
fn the_rules_for_stored_references_overlook_no_admitted_type() {
    let root = workspace_anneal_root().unwrap();
    let cache = resolve_default_cache_root(&root);
    let session = LeanTraceSession::prepare(&root, &cache).unwrap();
    let lean_path = session.lean_path_with(None).unwrap();
    let source = include_str!("StoredRefTypes.lean.in");
    compile_lean(&session, &lean_path, "StoredRefTypes", source);
}

/// `Option` and `Result` helpers and conversions without a contract, whose
/// calls run the bodies that the sysroot ships: both variants of each value, an
/// `Option<Vec<u8>>` and an `Option<bool>` behind a reference, and the panics
/// of `expect` and `unwrap`. A `match` moves the fields of a payload one by
/// one.
#[test]
fn captured_library_bodies_terminate() {
    check_iterator_termination(
        r#"
        pub fn is_none(o: &Option<Vec<u8>>) -> bool { o.is_none() }
        pub fn as_ref(o: &Option<Vec<u8>>) -> bool { o.as_ref().is_some() }
        pub fn flag(o: &mut Option<bool>) -> bool {
            if let Some(b) = o.as_mut() { *b = !*b; }
            *o.as_ref().unwrap_or(&false)
        }
        pub fn map(o: Option<u32>) -> Option<u64> { o.map(u64::from) }
        pub fn expect(r: Result<u32, ()>) -> u32 { r.expect("x") }
        pub fn unwrap(r: Result<u32, u8>) -> u32 { r.unwrap() }
        pub fn from_bool(b: bool) -> u8 { u8::from(b) }
        fn convert<T: Into<u32>>(x: T) -> u32 { x.into() }
        pub fn into_self(x: u32) -> u32 { convert(x) }
        pub fn parts(o: Option<(u32, Vec<u8>)>) -> usize {
            match o { Some((n, v)) => n as usize ^ v.len(), None => 1 }
        }
        "#,
        &[
            ("is_none", "{ args := [place], callerMem := memory vec }", "answer false"),
            ("is_none", "{ args := [place], callerMem := memory noVec }", "answer true"),
            ("as_ref", "{ args := [place], callerMem := memory vec }", "answer true"),
            ("as_ref", "{ args := [place], callerMem := memory noVec }", "answer false"),
            ("flag", "{ args := [place], callerMem := memory (bytes [0]) }", "answer true"),
            ("flag", "{ args := [place], callerMem := memory (bytes [1]) }", "answer false"),
            ("flag", "{ args := [place], callerMem := memory (bytes [2]) }", "answer false"),
            ("map", "{ args := [.optionVal (some (u32 7))] }", "option (some 7)"),
            ("map", "{ args := [.optionVal none] }", "option none"),
            ("expect", "{ args := [.adtVal 0 (.tuple [u32 7])] }", "result 7"),
            ("unwrap", "{ args := [.adtVal 0 (.tuple [u32 7])] }", "result 7"),
            ("from_bool", "{ args := [.bool true] }", "result 1"),
            ("from_bool", "{ args := [.bool false] }", "result 0"),
            ("into_self", "{ args := [u32 7] }", "result 7"),
            (
                "parts",
                "{ args := [.adtVal 1 (.tuple [pair])], callerMem := memory vec }",
                "result 5",
            ),
            ("parts", "{ args := [.adtVal 0 (.tuple [])] }", "result 1"),
        ],
        r#"
def u32 (n : Nat) : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩
def place : Val := .ptr ⟨some 1, 0, .isize⟩
def bytes (l : List UInt8) (p : Option Nat := none) : List AllocByte := l.map fun b => .init b p
/-- A `Vec` with capacity 3 and the two elements of allocation 2. -/
def vec : List AllocByte :=
  bytes [3, 0, 0, 0, 0, 0, 0, 0] ++ bytes (List.replicate 8 0) (some 2) ++
    bytes [2, 0, 0, 0, 0, 0, 0, 0]
/-- `None`, which is a capacity that no `Vec` has. -/
def noVec : List AllocByte := bytes (List.replicate 8 255) ++ List.replicate 16 .uninit
def memory (o : List AllocByte) : CallerMemory :=
  ⟨[{ allocId := 1, alignLog2 := 3, mutability := .mut, bytes := o },
    { allocId := 2, alignLog2 := 0, mutability := .mut, bytes := bytes [7, 9] ++ [.uninit] }]⟩
def pair : Val := .tuple [u32 7, .vec ⟨some 2, 0, .isize⟩ 3 2]
def answer (b : Bool) (out : Out) : Bool :=
  match out.ret with
  | .bool r => r == b
  | _ => false
def option (n : Option Nat) (out : Out) : Bool :=
  match out.ret, n with
  | .optionVal (some v), some n => result n { out with ret := v }
  | .optionVal none, none => true
  | _, _ => false
/-- Whether the call `f(Err(e))` panics, which unwinds out of `f`. -/
noncomputable def panics (f : DefId) (e : Val) : Bool :=
  let p := entryProgForBody Captured.program f
  let run : Nat → State → Bool :=
    @Nat.rec (fun _ => State → Bool) (fun _ => false)
      (fun _ ih s =>
        match evalStepV2 p s with
        | .step next => ih next
        | .done (.unwound _) => true
        | _ => false)
  match initStateV2 p { args := [.adtVal 1 (.tuple [e])] } with
  | .ok s => run 64 s
  | .error _ => false
"#,
        |ids| {
            let check = |(name, error): (&str, &str)| {
                format!("\nexample : panics {} {error} = true := by decide +kernel\n", ids[name])
            };
            let u8 = "(.scalar ⟨.i8, false, BitVec.ofNat 128 9⟩)";
            [("expect", ".unit"), ("unwrap", u8)].map(check).concat()
        },
        &[],
    );
}

/// Closures that borrow their environment, and library functions that call or
/// inspect a closure: both variants of an `Option`, sorts by a whole element
/// and by a signed field, and searches that stop early or run out of items.
#[test]
fn captured_closures_terminate() {
    check_iterator_termination(
        r#"
        pub fn borrow(v: &[u32], k: u32) -> u32 { let f = |i: usize| v[i] ^ k; f(1) }
        pub fn borrow_mut(v: &mut [u32]) { let mut f = |i: usize| v[i] = 0; f(1); }
        pub fn table(o: Option<usize>) -> u32 {
            o.map_or(0, |i| { let t: &[u32; 3] = &[4, 5, 6]; t[i] })
        }
        pub fn map_or(o: Option<u32>) -> u32 { o.map_or(0, |x| x ^ 1) }
        pub fn unwrap_or_else(o: Option<u32>) -> u32 { o.unwrap_or_else(|| 7) }
        pub fn sort(v: &mut [u32]) { v.sort_unstable_by_key(|x| *x); }
        pub fn sort_pairs(v: &mut [(i8, u8)]) { v.sort_unstable_by_key(|x| x.0); }
        pub fn fold(v: &[u32]) -> u32 { v.iter().fold(0, |a, x| a ^ *x) }
        pub fn find(n: u32, k: u32) -> bool { (0..n).find(|x| *x == k).is_some() }
        pub fn position(v: &[u32], k: u32) -> Option<usize> { v.iter().position(|x| *x == k) }
        pub fn all(v: &[u32], k: u32) -> bool { v.iter().all(|x| *x != k) }
        "#,
        &[
            ("borrow", "(on [1, 2] [u32 4])", "result 6"),
            ("borrow_mut", "(on [1, 2] [])", "words [1, 0]"),
            ("table", "{ args := [.optionVal (some index)] }", "result 5"),
            ("map_or", "{ args := [.optionVal (some (u32 7))] }", "result 6"),
            ("map_or", "{ args := [.optionVal none] }", "result 0"),
            ("unwrap_or_else", "{ args := [.optionVal (some (u32 5))] }", "result 5"),
            ("unwrap_or_else", "{ args := [.optionVal none] }", "result 7"),
            ("sort", "(on [3, 1, 3, 2] [])", "words [1, 2, 3, 3]"),
            ("sort", "(on [] [])", "words []"),
            ("sort_pairs", "(pairs [5, 1, 255, 2, 0, 3])", "holds [255, 2, 0, 3, 5, 1]"),
            ("fold", "(on [1, 2, 4] [])", "result 7"),
            ("fold", "(on [] [])", "result 0"),
            ("find", "{ args := [u32 2, u32 1] }", "answer true"),
            ("find", "{ args := [u32 2, u32 4] }", "answer false"),
            ("position", "(on [1, 2] [u32 2])", "option (some 1)"),
            ("position", "(on [1, 2] [u32 4])", "option none"),
            ("all", "(on [1, 2] [u32 1])", "answer false"),
            ("all", "(on [1, 2] [u32 4])", "answer true"),
        ],
        r#"
def u32 (n : Nat) : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩
def index : Val := .scalar ⟨.isize, false, 1⟩
def bytes (l : List UInt8) : List AllocByte := l.map fun b => .init b none
def word (n : UInt8) : List UInt8 := [n, 0, 0, 0]
def slice (alignLog2 len : Nat) (l : List UInt8) (args : List Val) : Query :=
  { args := .slicePtr ⟨some 1, 0, .isize⟩ (UInt64.ofNat len) :: args
    callerMem := ⟨[{ allocId := 1, alignLog2 := alignLog2, mutability := .mut
                     bytes := bytes l }]⟩ }
def on (l : List UInt8) (args : List Val) : Query := slice 2 l.length (l.flatMap word) args
def pairs (l : List UInt8) : Query := slice 0 (l.length / 2) l []
def holds (l : List UInt8) (out : Out) : Bool :=
  match out.callerMem.allocations with
  | [a] => a.bytes.length == l.length && (a.bytes.zip l).all fun (x, n) =>
      match x with
      | .init b none => b == n
      | _ => false
  | _ => false
def words (l : List UInt8) : Out → Bool := holds (l.flatMap word)
def answer (b : Bool) (out : Out) : Bool :=
  match out.ret with
  | .bool r => r == b
  | _ => false
def option (n : Option Nat) (out : Out) : Bool :=
  match out.ret, n with
  | .optionVal (some v), some n => result n { out with ret := v }
  | .optionVal none, none => true
  | _, _ => false
"#,
        |_| String::new(),
        &[],
    );
}

/// A clone or a comparison of a slice calls the hand-written impls of the
/// elements. A comparison starts with the first element, stops at the first
/// difference, and calls `ne`, also for `==`. `cmp` of an `Option` calls the
/// hand-written impl of the payload, and `None` is the least.
#[test]
fn captured_element_impls_run() {
    check_iterator_termination(
        r#"
        pub struct P { pub b: u8 }
        impl Clone for P { fn clone(&self) -> P { P { b: self.b ^ 1 } } }
        impl PartialEq for P {
            fn eq(&self, other: &P) -> bool {
                assert!(self.b != 9);
                self.b | 1 == other.b | 1
            }
        }
        pub struct Q { pub b: u8 }
        impl PartialEq for Q {
            fn eq(&self, _: &Q) -> bool { true }
            fn ne(&self, _: &Q) -> bool { true }
        }
        impl PartialEq<Q> for P {
            fn eq(&self, other: &Q) -> bool { self.b == other.b }
            fn ne(&self, other: &Q) -> bool { self.b != other.b }
        }
        pub fn cloned(v: &[P]) -> Vec<P> { v.to_vec() }
        pub fn equal(v: &[P], w: &[P]) -> bool { v == w }
        pub fn unequal(v: &[P], w: &[P]) -> bool { v != w }
        pub fn unlike(v: &[Q], w: &[Q]) -> bool { v == w }
        pub fn mixed(v: &[P], w: &[Q]) -> bool { v == w }
        pub fn results(v: &[P], w: &[P]) -> bool {
            Ok::<P, u8>(P { b: v[0].b }) == Ok(P { b: w[0].b })
        }
        impl Eq for P {}
        impl PartialOrd for P {
            fn partial_cmp(&self, other: &P) -> Option<core::cmp::Ordering> { Some(self.cmp(other)) }
        }
        impl Ord for P {
            fn cmp(&self, other: &P) -> core::cmp::Ordering { other.b.cmp(&self.b) }
        }
        pub fn less(v: &[P], w: &[P]) -> bool {
            matches!(v.iter().next().cmp(&w.iter().next()), core::cmp::Ordering::Less)
        }
        "#,
        &[
            ("cloned", "(on [[1, 2, 4]])", "clones [0, 3, 5]"),
            ("cloned", "(on [[]])", "clones []"),
            ("equal", "(on [[2, 4], [3, 5]])", "truth true"),
            ("equal", "(on [[2, 4], [3, 7]])", "truth false"),
            ("equal", "(on [[2, 4], [3]])", "truth false"),
            ("equal", "(on [[], []])", "truth true"),
            ("equal", "(on [[2, 9], [7, 9]])", "truth false"),
            ("unequal", "(on [[2, 4], [3, 5]])", "truth false"),
            ("unequal", "(on [[2, 4], [0, 5]])", "truth true"),
            ("unequal", "(on [[2], [2, 4]])", "truth true"),
            ("unlike", "(on [[2], [2]])", "truth false"),
            ("mixed", "(on [[2, 4], [2, 4]])", "truth true"),
            ("mixed", "(on [[2, 4], [3, 4]])", "truth false"),
            ("results", "(on [[2], [3]])", "truth true"),
            ("results", "(on [[2], [4]])", "truth false"),
            ("less", "(on [[3], [2]])", "truth true"),
            ("less", "(on [[2], [3]])", "truth false"),
            ("less", "(on [[2], [2]])", "truth false"),
            ("less", "(on [[], [2]])", "truth true"),
            ("less", "(on [[2], []])", "truth false"),
            ("less", "(on [[], []])", "truth false"),
        ],
        r#"
/-- One argument for each list of bytes, a slice of them. -/
def on (slices : List (List UInt8)) : Query :=
  { args := slices.zipIdx.map fun (l, i) =>
      .slicePtr ⟨some (i + 1), 0, .isize⟩ (UInt64.ofNat l.length)
    callerMem := ⟨slices.zipIdx.map fun (l, i) =>
      { allocId := i + 1, alignLog2 := 0, mutability := .mut
        bytes := l.map fun b => .init b none }⟩ }
def truth (b : Bool) (out : Out) : Bool :=
  match out.ret with
  | .bool c => b == c
  | _ => false
/-- The returned `Vec` is full and has the elements `l`. -/
def clones (l : List UInt8) (out : Out) : Bool :=
  match out.ret with
  | .vec p cap n =>
    cap.toNat == l.length && n.toNat == l.length &&
      match p.allocId with
      | none => l.isEmpty
      | some id => out.callerMem.allocations.any fun a =>
        a.allocId == id && a.live && a.bytes.length == l.length &&
          (a.bytes.zip l).all fun (x, n) =>
            match x with
            | .init b none => b == n
            | _ => false
  | _ => false
"#,
        |_| String::new(),
        &[],
    );
}

/// The model has a stand-in for `BTreeSet`, so nothing may read the bytes of a
/// set. A caller without regard for the rules can pass a function that takes an
/// array as one that takes a set. The model refuses the call.
#[test]
fn a_function_pointer_of_another_type_reads_no_set() {
    check_iterator_termination(
        r#"
        use std::collections::BTreeSet;
        pub fn word(words: &[usize; 3]) -> usize { words[0] }
        pub fn read(f: fn(&BTreeSet<u8>) -> usize, set: &BTreeSet<u8>, call: bool) -> usize {
            if call { f(set) } else { set.len() }
        }
        "#,
        &[
            ("word", "{ empty 0 false with args := [.ptr ⟨some 1, 0, .isize⟩] }", "result 0"),
            ("read", "(empty 0 false)", "result 0"),
        ],
        r#"
/-- The function `f`, the empty set, and `call`. -/
def empty (f : DefId) (call : Bool) : Query :=
  { args := [.ptr ⟨some 0, .ofNat (f + 1), .isize⟩, .ptr ⟨some 1, 0, .isize⟩,
      .bool call]
    callerMem := ⟨[{ allocId := 1, alignLog2 := 3, mutability := .mut
                     bytes := [0, 1, 0].flatMap fun word =>
                       .init word none :: List.replicate 7 (.init 0 none) }]⟩ }
/-- Whether `f` stops at something that the model does not have. -/
noncomputable def refused (f : DefId) (q : Query) : Bool :=
  let p := entryProgForBody Captured.program f
  let run : Nat → State → Bool :=
    @Nat.rec (fun _ => State → Bool) (fun _ => false)
      (fun _ ih s =>
        match evalStepV2 p s with
        | .step next => ih next
        | .fault .unsupported => true
        | _ => false)
  match initStateV2 p q with
  | .ok s => run 64 s
  | .error _ => false
"#,
        |ids| {
            let (read, word) = (ids["read"], ids["word"]);
            format!("\nexample : refused {read} (empty {word} true) = true := by decide +kernel\n")
        },
        &[],
    );
}

/// Loops and methods over iterators of any element type, over the adapters of
/// `core` that wrap one, and over a `Vec` by value. `IteratorRev.lean.in` and
/// `IteratorStructs.lean.in` prove two of the loops for slices of any length.
#[test]
fn captured_iterators_terminate() {
    check_iterator_termination(
        r#"
        pub struct P { pub w: usize }
        pub fn tuple(v: &[(u32, u32)]) -> u32 { let mut s = 0; for (a, _) in v.iter() { s ^= *a; } s }
        pub fn structs(v: &[P]) -> usize { let mut s = 0; for x in v { s ^= x.w; } s }
        pub fn vecs(v: &Vec<Vec<u8>>) -> usize { let mut s = 0; for x in v.iter() { s ^= x.len(); } s }
        pub fn vec(v: &Vec<u32>) -> u32 { let mut s = 0; for x in v { s ^= *x; } s }
        pub fn owned(v: Vec<u8>) -> u8 { let mut s = 0; for x in v { s ^= x; } s }
        // Capture leaves out the blocks that format the message.
        pub fn message(v: Vec<u8>) -> u8 {
            let mut s = 0;
            for x in v { assert!(x < 9, "{x}"); s ^= x; }
            s
        }
        pub fn array(a: u8, b: u8) -> u8 { let mut s = 0; for x in [a, b] { s = s * 4 + x; } s }
        pub fn rev(v: &[u8]) -> u8 { let mut s = 0; for x in v.iter().rev() { s = s * 4 + *x; } s }
        pub fn rev_words(v: &[u64]) -> u64 { let mut s = 0; for x in v.iter().rev() { s ^= *x; } s }
        pub fn skip(v: &[u8]) -> u8 { let mut s = 0; for x in v.iter().skip(1) { s = s * 4 + *x; } s }
        pub fn take(v: &[u8]) -> u8 { let mut s = 0; for x in v.iter().take(2) { s = s * 4 + *x; } s }
        pub fn chain(a: &[u8], b: &[u8]) -> u8 {
            let mut s = 0;
            for x in a.iter().chain(b.iter()) { s = s * 4 + *x; }
            s
        }
        pub fn filter(v: &[u8]) -> usize { v.iter().filter(|x| **x != 0).count() }
        pub fn collect(v: &[u16]) -> Vec<usize> { v.iter().map(|x| *x as usize).collect() }
        pub fn drain(v: &mut Vec<Vec<u8>>, n: usize) -> usize {
            for x in v.drain(0..n) { return x.len(); }
            0
        }
        "#,
        &[
            ("tuple", "(on 2 2 [1, 0, 0, 0, 9, 0, 0, 0, 2, 0, 0, 0, 9, 0, 0, 0])", "result 3"),
            ("tuple", "(on 2 0 [])", "result 0"),
            ("structs", "(on 3 2 (number 1 ++ number 2))", "result 3"),
            ("vecs", "vecs", "result 1"),
            ("vec", "vec", "result 3"),
            ("owned", "(owned 2 [1, 2, 9])", "result 3"),
            ("owned", "(owned 0 [])", "result 0"),
            ("message", "(owned 2 [1, 2, 9])", "result 3"),
            ("array", "(args [1, 2])", "result 6"),
            ("rev", "(on 0 3 [1, 2, 3])", "result 57"),
            ("rev_words", "(on 3 2 (number 1 ++ number 2))", "result 3"),
            ("skip", "(on 0 3 [1, 2, 3])", "result 11"),
            ("skip", "(on 0 0 [])", "result 0"),
            ("take", "(on 0 3 [1, 2, 3])", "result 6"),
            ("take", "(on 0 1 [1, 2, 3])", "result 1"),
            ("chain", "(two [1] [3])", "result 7"),
            ("chain", "(two [] [])", "result 0"),
            ("filter", "(on 0 2 [0, 3])", "result 1"),
            ("collect", "(on 1 2 [1, 0, 2, 0])", "collected 2 2 (number 1 ++ number 2)"),
            ("collect", "(on 1 0 [])", "collected 0 0 []"),
            ("drain", "(rows 2)", "drained 3 1 5 [3, 4]"),
            ("drain", "(rows 0)", "drained 0 3 3 []"),
        ],
        r#"
def number (n : UInt8) : List UInt8 := [n, 0, 0, 0, 0, 0, 0, 0]
def bytes (l : List UInt8) : List AllocByte := l.map fun b => .init b none
def alloc (id alignLog2 : Nat) (l : List AllocByte) : Allocation :=
  { allocId := id, alignLog2 := alignLog2, mutability := .mut, bytes := l }
def slice (id len : Nat) : Val := .slicePtr ⟨some id, 0, .isize⟩ (UInt64.ofNat len)
/-- A slice with `len` elements and the bytes `l`. -/
def on (alignLog2 len : Nat) (l : List UInt8) : Query :=
  { args := [slice 1 len], callerMem := ⟨[alloc 1 alignLog2 (bytes l)]⟩ }
def two (a b : List UInt8) : Query :=
  { args := [slice 1 a.length, slice 2 b.length]
    callerMem := ⟨[alloc 1 0 (bytes a), alloc 2 0 (bytes b)]⟩ }
def args (l : List Nat) : Query :=
  { args := l.map fun n => .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩ }
/-- The handle of a `Vec` whose buffer is allocation `id`. -/
def handleOf (cap : UInt8) (id : Nat) (len : UInt8) : List AllocByte :=
  bytes (number cap) ++ List.replicate 8 (.init 0 (some id)) ++ bytes (number len)
def handle (id : Nat) (len : UInt8) : List AllocByte := handleOf len id len
def place : Val := .ptr ⟨some 1, 0, .isize⟩
def vec : Query :=
  { args := [place]
    callerMem := ⟨[alloc 1 3 (handle 2 2), alloc 2 2 (bytes [1, 0, 0, 0, 2, 0, 0, 0])]⟩ }
def vecs : Query :=
  { args := [place]
    callerMem := ⟨[alloc 1 3 (handle 2 2), alloc 2 3 (handle 3 3 ++ handle 4 2),
      alloc 3 0 (bytes [7, 7, 7]), alloc 4 0 (bytes [7, 7])]⟩ }
/-- A `Vec` with three elements, which own the allocations 3, 4, and 5. -/
def rows (n : Nat) : Query :=
  { args := [place, .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩]
    callerMem := ⟨[alloc 1 3 (handle 2 3), alloc 2 3 (handle 3 3 ++ handle 4 2 ++ handle 5 1),
      alloc 3 0 (bytes [7, 7, 7]), alloc 4 0 (bytes [7, 7]), alloc 5 0 (bytes [7])]⟩ }
/-- The call returned `n`, and the `Vec` that it drained has `len` elements left,
the first of which owns allocation `first`. Of the elements' own allocations,
only `freed` are gone. -/
def drained (n : Nat) (len : UInt8) (first : Nat) (freed : List Nat) (out : Out) : Bool :=
  let same : List AllocByte → List AllocByte → Bool := fun xs ys =>
    xs.length == ys.length && (xs.zip ys).all fun
      | (.init a p, .init b q) => a == b && p == q
      | _ => false
  result n out && out.callerMem.allocations.all fun a =>
    if a.allocId == 1 then same a.bytes (handleOf 3 2 len)
    else if a.allocId == 2 then same (a.bytes.take 24) (handle first (UInt8.ofNat (6 - first)))
    else a.live == !freed.contains a.allocId
/-- A `Vec<u8>` with length `len` and capacity `l.length`. -/
def owned (len : Nat) (l : List UInt8) : Query :=
  match l with
  | [] => { args := [.vec ⟨none, 1, .isize⟩ 0 0] }
  | _ =>
    { args := [.vec ⟨some 1, 0, .isize⟩ (UInt64.ofNat l.length) (UInt64.ofNat len)]
      callerMem := ⟨[alloc 1 0 (bytes l)]⟩ }
/-- The returned `Vec` has the capacity `room` and `len` elements, whose bytes are
`l`. -/
def collected (room len : Nat) (l : List UInt8) (out : Out) : Bool :=
  match out.ret with
  | .vec p cap n =>
    cap.toNat == room && n.toNat == len &&
      match p.allocId with
      | none => l.isEmpty
      | some id =>
        match out.callerMem.allocations.find? (fun a => a.allocId == id) with
        | some a => a.live && a.bytes.length * len == l.length * room &&
          (a.bytes.zip l).all fun (x, n) =>
            match x with
            | .init b none => b == n
            | _ => false
        | none => false
  | _ => false
"#,
        |ids| {
            body_aliases(ids)
                + include_str!("SliceSpan.lean.in")
                + include_str!("IteratorLoops.lean.in")
        },
        &[
            ("IteratorRev", include_str!("IteratorRev.lean.in")),
            ("IteratorStructs", include_str!("IteratorStructs.lean.in")),
        ],
    );
}

#[test]
fn captured_slice_loops_terminate() {
    check_iterator_termination(
        r#"
        pub fn a(d: &[u64]) -> u64 { let mut s = 0; for x in d { s ^= *x; } s }
        pub fn b(d: &[u64]) -> u64 {
            let mut s = 0;
            for (i, x) in d.iter().enumerate() { s ^= *x ^ (i as u64); }
            s
        }
        pub fn c(d: &mut [u64]) { for x in d.iter_mut() { *x ^= 1; } }
        pub fn e(d: &mut [u64]) { for (i, x) in d.iter_mut().enumerate() { *x ^= i as u64; } }
        pub fn f(a: &mut [u64], b: &[u64]) { for (x, y) in a.iter_mut().zip(b) { *x ^= *y; } }
        pub fn g(d: &[u8]) -> usize {
            let mut n = 0;
            for c in d.chunks_exact(8) { n ^= c.len(); }
            n
        }
        "#,
        &[
            ("a", "q", "result 3"),
            ("b", "q", "result 2"),
            ("c", "q", "written 0 3"),
            ("e", "q", "written 1 3"),
            ("f", "zipped", "written 0 2"),
            ("g", "chunks", "result 8"),
        ],
        r#"
def bytes (id : Nat) : Allocation :=
  { allocId := id, alignLog2 := 3, mutability := .mut,
    bytes := [.init 1 none] ++ List.replicate 7 (.init 0 none) ++
             [.init 2 none] ++ List.replicate 7 (.init 0 none) }
def written (lo hi : UInt8) (out : Out) : Bool :=
  match out.callerMem.allocations.find? (fun a => a.allocId == 1) with
  | some a =>
    match a.bytes, a.bytes.drop 8 with
    | AllocByte.init x _ :: _, AllocByte.init y _ :: _ => x == lo && y == hi
    | _, _ => false
  | none => false
def slice (id : Nat) (n : UInt64) : Val := .slicePtr ⟨some id, 0, .isize⟩ n
def q : Query := { args := [slice 1 2], callerMem := ⟨[bytes 1]⟩ }
def zipped : Query :=
  { args := [slice 1 2, slice 2 1], callerMem := ⟨[bytes 1, bytes 2]⟩ }
def chunks : Query := { args := [slice 1 11], callerMem := ⟨[bytes 1]⟩ }
"#,
        |ids| {
            let mut aliases = String::new();
            for name in ["a", "b", "c", "e", "f", "g"] {
                let id = ids[name];
                aliases.push_str(&format!(
                    "\nabbrev {name}Body := Captured.body_{id}\nabbrev {name}Id : DefId := {id}\n"
                ));
            }
            aliases + include_str!("SliceLoops.lean.in") + include_str!("SliceMemory.lean.in")
        },
        &[
            ("SliceIter", include_str!("SliceIter.lean.in")),
            ("SliceEnumerate", include_str!("SliceEnumerate.lean.in")),
            ("SliceZip", include_str!("SliceZip.lean.in")),
            ("SliceChunks", include_str!("SliceChunks.lean.in")),
        ],
    );
}
