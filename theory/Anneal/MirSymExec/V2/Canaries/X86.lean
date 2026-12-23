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

/-- The features of the caller together with everything that they imply cover
those of the callee. -/
theorem implied_accepted :
    BodyStaticAdmittedV2 identityProgram (caller [.avx512f]) = true ∧
    BodyStaticAdmittedV2 identityProgram (caller [.bmi1, .avx512bw]) = true ∧
    BodyStaticAdmittedV2 identityProgram (caller [.bmi1, .avx]) = false :=
  ⟨rfl, rfl, rfl⟩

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
      { built [.avx2] with
        bodies := [{ identityBody with targetFeature := [.avx512f] }] }
      (caller []) = false := rfl

/-- The build and the caller can each supply a part of what the callee needs. -/
theorem combined :
    let p := { built [.avx2] with
      bodies := [{ identityBody with targetFeature := [.avx2, .bmi1] }] }
    BodyStaticAdmittedV2 p (caller [.bmi1]) = true ∧
    BodyStaticAdmittedV2 p (caller []) = false ∧
    BodyStaticAdmittedV2 { p with targetFeature := [] } (caller [.bmi1]) =
      false := ⟨rfl, rfl, rfl⟩

/-- Every CPU of the target has SSE2, so a body needs nothing to call a
function that requires only that. Not every such CPU has SSE3. -/
theorem baseline_covered :
    let needs := fun f => { identityProgram with
      bodies := [{ identityBody with targetFeature := [f] }] }
    BodyStaticAdmittedV2 (needs .sse2) (caller []) = true ∧
    BodyStaticAdmittedV2 (needs .sse3) (caller []) = false := ⟨rfl, rfl⟩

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

/-- Ask the detector for `f` and continue in block `next` with the answer in
local `l`. -/
def ask (f : X86Feature) (answer : Bool) (next : Nat) (l : Nat := 2)
    (u : UnwindAction := .continue_) : BasicBlock where
  statements := []
  terminator := .coreCall (.x86Detect f answer) [] ⟨l, []⟩ (some next) u

/-- Continue in block `yes` if local `l` holds `true`, else in block `no`. -/
def test (no yes : Nat) (l : Nat := 2) (stmts : List StatementKind := []) :
    BasicBlock where
  statements := stmts
  terminator := .switchInt (.move ⟨l, []⟩) ⟨[(0, no)], yes⟩

/-- Call body 0, the only one that can need a feature. -/
def enter (next : Nat) : BasicBlock where
  statements := []
  terminator := .call 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some next) .continue_

def skip (next : Nat) (stmts : List StatementKind := []) : BasicBlock where
  statements := stmts
  terminator := .goto next

def leave : BasicBlock where
  statements := []
  terminator := .return_

def setFlag (l : Nat) (bits : BitVec 128) : StatementKind :=
  .assign ⟨l, []⟩ (.use (.constant ⟨.bool, .scalar bits⟩))

def copyArg : StatementKind := .assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))

def caller (blocks : List BasicBlock) : Body :=
  { X86.identityBody with
    identity := "rust-path-v1::dispatch"
    locals := [X86.wordTy, X86.wordTy, .bool, .bool, .bool,
      .ref .mut .bool]
    targetFeature := []
    basicBlocks := blocks }

/-- Whether `caller blocks` may call a function that needs `fs`. -/
noncomputable def admits (fs : X86Requirement) (blocks : List BasicBlock) :
    Bool :=
  targetCallsAdmittedV2
    { X86.identityProgram with
      bodies := [{ X86.identityBody with targetFeature := fs }] }
    (caller blocks)

/-- `if is_x86_feature_detected!(f) { fast(x) } else { x }` -/
def guard (f : X86Feature) (answer : Bool := false)
    (extra : List BasicBlock := []) : List BasicBlock :=
  [ask f answer 1, test 3 2, enter 4, skip 4 [copyArg], leave] ++ extra

/-- The capture does not decide which answer a detector gives. -/
theorem guarded (a : Bool) : admits [.avx2] (guard .avx2 a) = true := rfl

/-- The detector for a feature that the callee does not need does not count,
although `avx512f` implies `avx2`. -/
theorem wrong_feature : admits [.avx2] (guard .avx512f) = false := rfl

/-- The detector for a feature that the callee needs also reports what that
feature implies, and nothing else. -/
theorem report_closure :
    admits [.avx512bw] (guard .avx512bw) = true ∧
    admits [.avx2, .avx512f, .avx512bw] (guard .avx512bw) = true ∧
    admits [.avx512f] (guard .avx512bw) = false ∧
    admits [.avx512bw] (guard .avx512f) = false ∧
    admits [.avx2] (guard .ssse3) = false ∧
    admits [.ssse3] (guard .avx2) = false ∧
    admits [.avx2, .bmi1] (guard .avx2) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Some detectors do not check everything that their feature implies, so the
program has to ask for the rest. -/
theorem unchecked_refused :
    admits [.f16c] (guard .f16c) = false ∧
    admits [.vpclmulqdq] (guard .vpclmulqdq) = false ∧
    admits [.vaes] (guard .vaes) = false ∧
    admits [.xop] (guard .xop) = false ∧
    admits [.avx10_2] (guard .avx10_2) = false ∧
    admits [.widekl] (guard .widekl) = false ∧
    admits [.kl] (guard .widekl) = false ∧
    admits [.f16c]
      [ask .avx false 1, test 5 2, ask .f16c false 3, test 5 4, enter 6,
        skip 6, leave] = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `if is_x86_feature_detected!("avx2") && is_x86_feature_detected!("bmi1")`.
Going to the call after only one of the reports is a disjunction. -/
def both (missing : Nat) : List BasicBlock :=
  [ask .avx2 false 1, test missing 2, ask .bmi1 false 3, test 5 4, enter 6,
    skip 6, leave]

theorem conjunction :
    admits [.avx2, .bmi1] (both 5) = true ∧
    admits [.avx2, .bmi1] (both 4) = false ∧
    admits [.avx2] (both 4) = false ∧
    admits [.bmi1] (both 4) = false := ⟨rfl, rfl, rfl, rfl⟩

/-- `let both = a && b; if both { fast(x) }`. The flag must be false on every
path without the two reports. -/
def remembered (other : BitVec 128) : List BasicBlock :=
  [ask .avx2 false 1, test 4 2, ask .bmi1 false 3 3, test 4 5 3,
    skip 6 [setFlag 4 other], skip 6 [setFlag 4 1], test 8 7 4, enter 9,
    skip 9, leave]

theorem let_bound :
    admits [.avx2, .bmi1] (remembered 0) = true ∧
    admits [.avx2, .bmi1] (remembered 1) = false := ⟨rfl, rfl⟩

/-- A call in a loop stays guarded by a report from before the loop. The loop
must not be entered in another way. -/
def looped (missing : Nat) : List BasicBlock :=
  [ask .avx2 false 1, test missing 2, enter 3,
    { statements := []
      terminator := .switchInt (.copy ⟨1, []⟩) ⟨[(0, 4)], 2⟩ },
    leave]

theorem in_loop :
    admits [.avx2] (looped 4) = true ∧ admits [.avx2] (looped 3) = false :=
  ⟨rfl, rfl⟩

/-- Every way into the call block counts, also the entry of the function, an
unwind edge, any arm of a switch, and a jump to the switch on the answer. A
block that nothing enters does not. -/
theorem bypass :
    admits [.avx2] [enter 1, leave] = false ∧
    admits [.avx2]
      [skip 1, ask .avx2 false 2 2 (.cleanup 3), test 4 3, enter 4, leave] =
        false ∧
    admits [.avx2]
      [{ statements := []
         terminator := .assert (.copy ⟨2, []⟩) true .divByZero 1 (.cleanup 3) },
        ask .avx2 false 2, test 4 3, enter 4, leave] = false ∧
    admits [.avx2]
      [{ statements := [], terminator := .drop ⟨1, []⟩ 1 (.cleanup 3) },
        ask .avx2 false 2, test 4 3, enter 4, leave] = false ∧
    admits [.avx2]
      [{ statements := []
         terminator := .switchInt (.copy ⟨1, []⟩) ⟨[(0, 3), (1, 4)], 1⟩ },
        ask .avx2 false 2, test 4 3, enter 4, leave] = false ∧
    admits [.avx2]
      [ask .bmi1 false 1 3, test 2 3 3, ask .avx2 false 3, test 5 4, enter 5,
        leave] = false ∧
    admits [.avx2] (guard .avx2 false [skip 2]) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An answer counts only until its local changes. If the local is borrowed, any
write through a pointer can change it, also one by another function. -/
theorem changed_flag :
    admits [.avx2]
      [ask .avx2 false 1, test 3 2 2 [setFlag 2 1], enter 3, leave] = false ∧
    admits [.avx2]
      [ask .avx2 false 1, test 3 2 2 [setFlag 3 1], enter 3, leave] = true ∧
    admits [.avx2]
      [ask .avx2 false 1, ask .bmi1 false 2, test 4 3, enter 4, leave] =
        false ∧
    admits [.avx2]
      [ask .avx2 false 1,
        test 3 2 2 [.assign ⟨5, []⟩ (.ref .mut ⟨2, []⟩),
          .assign ⟨5, [.deref]⟩ (.use (.constant ⟨.bool, .scalar 1⟩))],
        enter 3, leave] = false ∧
    admits [.avx2]
      [ask .avx2 false 1,
        { statements := [.assign ⟨5, []⟩ (.addressOf .mut ⟨2, []⟩)]
          terminator := .coreCall (.memSwap .bool)
            [.copy ⟨5, []⟩, .copy ⟨1, []⟩] ⟨0, []⟩ (some 2) .continue_ },
        test 4 3, enter 4, leave] = false ∧
    admits [.avx2]
      [ask .avx2 false 1,
        test 3 2 2 [.assign ⟨5, []⟩ (.addressOf .mut ⟨2, []⟩)], enter 3,
        leave] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Two paths join before the switch. The flag is known only if it is false on
both, in whichever order the search finds them. -/
def merged (first second : BitVec 128) : List BasicBlock :=
  [{ statements := []
     terminator := .switchInt (.copy ⟨1, []⟩) ⟨[(0, 1)], 2⟩ },
    skip 3 [setFlag 2 first], skip 3 [setFlag 2 second], test 5 4, enter 5,
    leave]

theorem merge :
    admits [.avx2] (merged 0 0) = true ∧
    admits [.avx2] (merged 0 1) = false ∧
    admits [.avx2] (merged 1 0) = false := ⟨rfl, rfl, rfl⟩

/-- The search fails closed if it meets a block that does not exist or runs out
of steps. -/
theorem unfinished :
    admits [.avx2] [ask .avx2 false 1, test 9 2, enter 3, leave] = false ∧
    reachWithout [.avx2] (caller (guard .avx2)) [] 2 [(0, [])] [] = none :=
  ⟨rfl, rfl⟩

/-- Every detector reports its own feature. The table of implied features is
followed to its end, so the closure implies nothing that it does not contain. -/
theorem table_sound (f : X86Feature) :
    x86Reports f f = true ∧
    (x86Closure [f]).all (fun g =>
      g.implied.all (x86Has (x86Closure [f]))) = true := by
  cases f <;> exact ⟨rfl, rfl⟩

/-- Model the short-circuit join produced by a block around the macro.
Even an unreachable true arm becomes unsafe with a second way in. -/
def joined (known : BitVec 128) (second : Nat := 5) : List BasicBlock :=
  [{ statements := [setFlag 3 known]
     terminator := .switchInt (.move ⟨3, []⟩) ⟨[(0, 2)], 1⟩ },
    skip 3 [setFlag 2 1],
    ask .avx2 false 3,
    test second 4 2 [.storageDead 3],
    enter 6,
    skip 6 [copyArg],
    leave]

theorem join_guarded : admits [.avx2] (joined 0) = true := rfl

theorem join_forged : admits [.avx2] (joined 1) = false := rfl

theorem join_bypass : admits [.avx2] (joined 0 1) = false := rfl

/-- A compile-time `cfg!` leaves the constant true arm. Only a build that
enables the feature may contain it. -/
theorem join_built :
    targetCallsAdmittedV2 (X86.built [.avx2]) (caller (joined 1)) = true := rfl

/-- Detector answers do not change what the build enables. -/
theorem machine_keeps_build (p : Program) (has : X86Feature → Bool) :
    (onX86Machine p has).targetFeature = p.targetFeature := rfl

def twice (a b : Bool) : Program :=
  { X86.identityProgram with
    entryDefId := 1
    bodies := [X86.identityBody,
      caller (guard .avx2 a [ask .avx2 a 3, ask .avx512f b 3])] }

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

/-- Each detector gives the answer of the machine for its own feature. -/
theorem fixed_answers (x y : Bool) (has : X86Feature → Bool) :
    onX86Machine (twice x y) has = twice (has .avx2) (has .avx512f) := rfl

theorem both_cases {claim : Program → Prop}
    (h : everyX86Machine (twice false false) claim) :
    claim (twice true false) ∧ claim (twice false true) :=
  ⟨h.2 (X86Feature.beq .avx2), h.2 (X86Feature.beq .avx512f)⟩

theorem detector_returns (m : MemoryState) (f : X86Feature) (result : Bool) :
    execCoreCallWithMemOutcome m (.x86Detect f result) [] .bool =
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
    BodyStaticAdmittedV2 (twice true true) (caller (guard .avx2 true)) =
      true ∧
    BodyStaticAdmittedV2 (onAArch64 (twice true true))
      (caller (guard .avx2 true)) = false :=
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
