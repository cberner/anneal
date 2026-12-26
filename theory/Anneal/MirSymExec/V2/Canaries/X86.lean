-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module

prelude
public import Anneal.MirWp.V2StepShield

@[expose] public section

namespace Anneal.MirSymExec.V2.Canaries.X86
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

def wordTy : MirTy := .int .i64 false

/-- Runtime MIR for a safe AVX2 identity function. -/
def identityBody : Body where
  argumentCount := 1
  locals := [wordTy, wordTy]
  basicBlocks := [{
    statements := [.assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]
    terminator := .return_ }]
  identity := "rust-path-v1::f"
  targetFeature := .avx2

def identityProgram : Program where
  bodies := [identityBody]
  pointerWidthBits := 64
  mirProfileVersion := 2
  scope := .crate
  hasLocalPanicHandler := false

/-- The hardware contract does not license an arbitrary safety precondition. -/
theorem identity_verified (pre : Query → Prop) :
    BodyVerifiedV2 identityProgram 0 identityBody pre := by
  refine ⟨rfl, rfl, ?_⟩
  intro q hv _
  let ⟨x, ha, hx⟩ := checkArgsMatchV2_singleton_inv (t0 := wordTy) hv.2.1
  let ctx : BodyCtx := ⟨identityProgram, 0, identityBody⟩
  have init := ctx.initStateV2_ok_frameV2 rfl rfl hv
  rw [ha] at init
  have run : RunsV2 ctx.entryProg (fun _ => True)
      (stateV2 (frameV2 0 0 0 [.immediate none, .immediate (some x)])
        q.callerMem (entryMemoryWithCaller q.callerMem)) := by
    refine runsV2_step (s' := stateV2
      (frameV2 0 0 1 [.immediate (some x), .immediate (some x)])
      q.callerMem (entryMemoryWithCaller q.callerMem)) ?_ ?_
    · exact evalStepV2_assign_local (body := identityBody) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok hx rfl rfl)
    exact runsV2_done (out := .returned ⟨x, q.callerMem⟩)
      (evalStepV2_return_entry_ok (body := identityBody) hv.1
        rfl rfl rfl rfl rfl rfl rfl rfl (by cases x <;> rfl)
        (by cases x <;> rfl) (by cases x <;> rfl)) trivial
  let ⟨fuel, h⟩ := execProgV2_of_runsV2 init run
  exact (wellFormed_and_spec_of_execV2_base _ _ fuel _ h).1.1

/-- Discharge the crate root without an unsafe precondition. The entry
requirement on the sole body is AVX2. -/
theorem identity_crate :
    CrateTheoremV2 { program := identityProgram } := by
  refine ⟨rfl, ?_⟩
  change ProgramVerifiedV2 identityProgram ⟨fun _ _ => True, fun _ => True⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, trivial⟩
  intro id body h
  cases id with
  | zero =>
    change some identityBody = some body at h
    cases h
    exact identity_verified (fun _ => True)
  | succ n =>
    change (none : Option Body) = some body at h
    cases h

def caller (feature : X86Requirement) : Body :=
  { identityBody with
    targetFeature := feature
    identity := "rust-path-v1::caller"
    basicBlocks := [
      { statements := []
        terminator := .call 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := [], terminator := .return_ }] }

theorem unguarded_refused :
    BodyStaticAdmittedV2 identityProgram (caller .baseline) = false := rfl

theorem implied_accepted :
    BodyStaticAdmittedV2 identityProgram (caller .avx512f) = true := rfl

/-- `identityProgram` compiled with one feature enabled for every body. -/
def built (feature : X86Requirement) : Program :=
  { identityProgram with targetFeature := feature }

/-- The feature of the build supplies what the caller does not declare. -/
theorem build_accepted :
    BodyStaticAdmittedV2 (built .avx2) (caller .baseline) = true ∧
    BodyStaticAdmittedV2 (built .avx512f) (caller .baseline) = true :=
  ⟨rfl, rfl⟩

/-- An AVX2 build does not license an AVX-512F callee. -/
theorem narrow_build_refused :
    BodyStaticAdmittedV2
      { built .avx2 with
        bodies := [{ identityBody with targetFeature := .avx512f }] }
      (caller .baseline) = false := rfl

/-- The callee of an indirect call is unknown, so only the build feature or
the caller's own can license it. -/
def indirect : Body :=
  { caller .baseline with
    basicBlocks := [
      { statements := []
        terminator := .callIndirect .rust (.copy ⟨1, []⟩) [] ⟨0, []⟩
          (some 1) .continue_ },
      { statements := [], terminator := .return_ }] }

theorem indirect_calls :
    targetCallsAdmittedV2 (built .baseline) indirect = false ∧
    targetCallsAdmittedV2 (built .avx2) indirect = true := ⟨rfl, rfl⟩

end Anneal.MirSymExec.V2.Canaries.X86

namespace Anneal.MirSymExec.V2.Canaries.Detection
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

def testBlock (wide answer : Bool) (next : Nat) : BasicBlock where
  statements := []
  terminator := .coreCall (.x86Detect wide answer) [] ⟨2, []⟩ (some next) .continue_

def dispatch (wide answer : Bool) (extra : List BasicBlock := []) : Body :=
  { X86.identityBody with
    identity := "rust-path-v1::dispatch"
    locals := [X86.wordTy, X86.wordTy, .bool]
    targetFeature := .baseline
    basicBlocks := [
      testBlock wide answer 1,
      { statements := []
        terminator := .switchInt (.move ⟨2, []⟩) ⟨[(0, 3)], 2⟩ },
      { statements := []
        terminator := .call 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 4) .continue_ },
      { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]
        terminator := .goto 4 },
      { statements := [], terminator := .return_ }] ++ extra }

theorem guarded (a : Bool) :
    targetCallsAdmittedV2 X86.identityProgram (dispatch false a) = true := rfl

theorem wrong_feature :
    targetCallsAdmittedV2 X86.identityProgram (dispatch true false) = false := rfl

theorem bypass :
    targetCallsAdmittedV2 X86.identityProgram
      (dispatch false false [{ statements := [], terminator := .goto 2 }]) =
      false := rfl

theorem bypass_switch :
    targetCallsAdmittedV2 X86.identityProgram
      (dispatch false false [{ statements := [], terminator := .goto 1 }]) =
      false := rfl

/-- Model the short-circuit join produced by a block around the macro.
Even an unreachable true arm becomes unsafe with a second way in. -/
def joined (known : BitVec 128) (extra : List BasicBlock := []) : Body :=
  { dispatch false false with
    locals := [X86.wordTy, X86.wordTy, .bool, .bool]
    basicBlocks := [
      { statements := [.assign ⟨3, []⟩ (.use (.constant ⟨.bool, .scalar known⟩))]
        terminator := .switchInt (.move ⟨3, []⟩) ⟨[(0, 2)], 1⟩ },
      { statements := [.assign ⟨2, []⟩ (.use (.constant ⟨.bool, .scalar 1⟩))]
        terminator := .goto 3 },
      testBlock false false 3,
      { statements := [.storageDead 3]
        terminator := .switchInt (.move ⟨2, []⟩) ⟨[(0, 5)], 4⟩ },
      { statements := []
        terminator := .call 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 6) .continue_ },
      { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]
        terminator := .goto 6 },
      { statements := [], terminator := .return_ }] ++ extra }

theorem join_guarded :
    targetCallsAdmittedV2 X86.identityProgram (joined 0) = true := rfl

theorem join_forged :
    targetCallsAdmittedV2 X86.identityProgram (joined 1) = false := rfl

theorem join_bypass :
    targetCallsAdmittedV2 X86.identityProgram
      (joined 0 [{ statements := [], terminator := .goto 1 }]) = false := rfl

/-- A compile-time `cfg!` leaves the constant true arm. Only a build that
enables the feature may contain it. -/
theorem join_built :
    targetCallsAdmittedV2 (X86.built .avx2) (joined 1) = true := rfl

/-- Detector answers do not change what the build enables. -/
theorem machine_keeps_build (p : Program) (a b : Bool) :
    (onX86Machine p a b).targetFeature = p.targetFeature := rfl

def twice (a b : Bool) : Program :=
  { X86.identityProgram with
    entryDefId := 1
    bodies := [X86.identityBody,
      dispatch false a [testBlock false a 3, testBlock true b 3]] }

/-- Execute the normal call and fallback with the same input. -/
theorem dispatch_runs (a b : Bool) :
    let v := Val.scalar ⟨.i64, false, BitVec.ofNat 128 17⟩
    let q : Query := ⟨[v], ⟨[]⟩⟩
    let out := TerminalOut.returned ⟨v, ⟨[]⟩⟩
    WellFormedV2 (twice a b) q ∧ BehaviorV2 (twice a b) q out := by
  intro v q out
  have h := spec_and_behaviorV2_of_exec_eq (p := twice a b)
    (q := q) (fuel := 16) (out := out) (by cases a <;> rfl)
  exact ⟨h.1, h.2.1⟩

theorem fixed_answers (x y a b : Bool) :
    onX86Machine (twice x y) a b = twice a b := rfl

theorem both_cases {claim : Program → Prop}
    (h : everyX86Machine (twice false false) claim) :
    claim (twice true false) ∧ claim (twice false true) :=
  ⟨h.2 true false, h.2 false true⟩

theorem detector_returns (m : MemoryState) (wide result : Bool) :
    execCoreCallWithMemOutcome m (.x86Detect wide result) [] .bool =
      .ok (.bool result) m := rfl

/-! ## The target of a program -/

/-- The same bodies, claimed for an `aarch64` machine. -/
def onAArch64 (p : Program) : Program :=
  { p with target := .aarch64UnknownLinuxGnu }

def plainBody : Body := { X86.identityBody with targetFeature := .baseline }

def plainProgram : Program := { X86.identityProgram with bodies := [plainBody] }

/-- A claim about one target is never a claim about the other, even if both
compile to the same bodies. -/
theorem targets_differ : onAArch64 plainProgram ≠ plainProgram := by
  intro h
  have := congrArg Program.target h
  cases this

/-- Both targets admit a body without machine-specific parts. Only `x86_64`
admits an `x86` entry feature or CPU feature detector. -/
theorem admitted_per_target :
    BodyStaticAdmittedV2 plainProgram plainBody = true ∧
    BodyStaticAdmittedV2 (onAArch64 plainProgram) plainBody = true ∧
    BodyStaticAdmittedV2 X86.identityProgram X86.identityBody = true ∧
    BodyStaticAdmittedV2 (onAArch64 X86.identityProgram) X86.identityBody =
      false ∧
    BodyStaticAdmittedV2 (twice true true)
      (dispatch false true [testBlock false true 3, testBlock true true 3]) =
        true ∧
    BodyStaticAdmittedV2 (onAArch64 (twice true true))
      (dispatch false true [testBlock false true 3, testBlock true true 3]) =
        false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem unwind_ignores_target (p : Program) (t : CaptureTarget)
    (m : MemoryState) (cm : CallerMemory) (fs : List FrameState) :
    propagateUnwindV2 { p with target := t } m cm fs =
      propagateUnwindV2 p m cm fs := by
  induction fs generalizing m with
  | nil => rfl
  | cons f fs ih =>
    unfold propagateUnwindV2
    simp only [ih]
    rfl

private theorem eval_ignores_target (p : Program) (t : CaptureTarget)
    (s : State) : evalStepV2 { p with target := t } s = evalStepV2 p s := by
  unfold evalStepV2 evalUnwindResumeV2 evalUnwindableTermWithCallersV2
    evalUnwindPanicV2
  simp only [unwind_ignores_target]
  rfl

private theorem step_ignores_target (p : Program) (t : CaptureTarget) :
    StepV2 { p with target := t } = StepV2 p := by
  funext s r
  unfold StepV2 evalStepV2Choice evalFmtWriteStrStepV2 evalUnwindPanicV2
  simp only [eval_ignores_target, unwind_ignores_target]
  rfl

private theorem reaches_on_target {p : Program} {a b : State}
    (t : CaptureTarget) (h : ReachesV2 p a b) :
    ReachesV2 { p with target := t } a b := by
  induction h with
  | refl => exact .refl _
  | tail _ step ih =>
    exact .tail ih (by rw [step_ignores_target]; exact step)

/-- Replacing the target twice gives `p` back, so the converse holds too. -/
private theorem reaches_ignores_target (p : Program) (t : CaptureTarget)
    (a b : State) : ReachesV2 { p with target := t } a b ↔ ReachesV2 p a b :=
  ⟨reaches_on_target p.target, reaches_on_target t⟩

/-- On one machine, no step, no final result, and no fault depends on the
target. If two targets of the same byte order compile a crate to the same
bodies, every query therefore has the same results on both, and it is
well-formed on both or on neither. -/
theorem execution_ignores_target (p : Program) (t : CaptureTarget) :
    StepV2 { p with target := t } = StepV2 p ∧
    (∀ q r, ReachesResultV2 { p with target := t } q r ↔
      ReachesResultV2 p q r) ∧
    (∀ q, WellFormedV2 { p with target := t } q ↔ WellFormedV2 p q) := by
  have init (q) : initStateV2 { p with target := t } q = initStateV2 p q := rfl
  have result (q r) : ReachesResultV2 { p with target := t } q r ↔
      ReachesResultV2 p q r := by
    unfold ReachesResultV2
    rw [init, step_ignores_target]
    simp only [reaches_ignores_target]
  refine ⟨step_ignores_target p t, result, fun q => ?_⟩
  unfold WellFormedV2
  simp only [result, init, reaches_ignores_target]
  exact Iff.rfl

end Anneal.MirSymExec.V2.Canaries.Detection
end
