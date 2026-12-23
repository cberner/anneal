-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.Equivalence
public import Anneal.MirWp.V2StepShield
public import Anneal.MirWp.V2ReturnMem
public import Anneal.MirWp.CanariesV2
public import Anneal.Simd.X86

@[expose] public section
namespace Anneal.MirWp.EquivalenceCanaries

open Trusted.MirAst Trusted.MirSemantics

/-!
Handwritten Profile v2 fixtures exercise both proof styles. The SIMD
pair shares a deterministic specification. The Boolean pair uses a
relational postcondition across control-flow paths of different lengths.
-/

namespace Simd

open Anneal.Simd.X86 Anneal.Core

def word : MirTy := .int .i64 true
def vec : MirTy := .simd (.int .i64 true) 4 5
def arr : MirTy := .array word 4

noncomputable def broadcast (x : BitVec 64) : Val := pack [x, x, x, x]

theorem lane_inv {v : Val} (h : checkValV2 v word = true) :
    ∃ x : BitVec 64, v = lane x := by
  let ⟨bits, hv, ht⟩ := checkValV2_int_iff.mp h
  subst v
  let sv : ScalarVal := ⟨.i64, true, bits⟩
  have hw : sv.wf = true := by
    change (truncateBits .i64 bits == bits) = true
    rw [ht]
    exact beq_self_eq_true bits
  exact ⟨scalarToBv sv, congrArg Val.scalar (bvToScalar_scalarToBv_of_wf hw).symm⟩

theorem valid_vec (x : BitVec 64) : checkValV2 (broadcast x) vec = true :=
  packValid (wide := false) (xs := [x, x, x, x]) rfl

theorem valid_arr (x : BitVec 64) : checkValV2 (broadcast x) arr = true := by
  have h :
      (true && (checkVal (lane x) word && (checkVal (lane x) word &&
        (checkVal (lane x) word && (checkVal (lane x) word && true))))) = true := by
    unfold word lane
    rw [checkVal_bvToScalar .i64 true x]
    rfl
  exact h

theorem splat_ok (m : MemoryState) (x : BitVec 64) :
    execCoreCallOpWithMemOutcome m (.simdSplat vec) [(word, lane x)] vec =
      .ok (broadcast x) m := by
  have h : execCoreCallOp m (.simdSplat vec) [(word, lane x)] vec =
      .ok (broadcast x) := by
    change (if false || !checkVal (lane x) word then .error .unsupported
      else .ok (broadcast x)) = (Except.ok (broadcast x) : Except FaultKind Val)
    unfold lane word
    rw [checkVal_bvToScalar .i64 true x]
    rfl
  exact congrArg (fun r => match r with
    | Except.ok v => CoreCallOutcome.ok v m
    | .error k => .fault k) h

theorem xor_ok (m : MemoryState) (x y : BitVec 64) :
    execCoreCallOpWithMemOutcome m (.simdXor vec)
      [(vec, broadcast x), (vec, broadcast y)] vec =
      .ok (broadcast (Anneal.BitVec.xor x y)) m := by
  let z := Anneal.BitVec.xor x y
  have laneEq : simdLaneBinOpV2 .bitXor .i64 true (lane x) (lane y) =
      .ok (lane z) := by
    unfold simdLaneBinOpV2 lane
    rw [evalBinOp_bitXor_eq_xor .i64 true x y]
    rfl
  have h :
      (if false || !checkValV2 (broadcast x) vec || !checkValV2 (broadcast y) vec then
        Except.error FaultKind.unsupported
      else
        match simdZipLanesV2 (simdLaneBinOpV2 .bitXor .i64 true)
            [lane x, lane x, lane x, lane x] [lane y, lane y, lane y, lane y] with
        | .error k => .error k
        | .ok vs => .ok (Val.array vs)) = Except.ok (broadcast z) := by
    rw [valid_vec, valid_vec]
    dsimp only [simdZipLanesV2]
    rw [laneEq]
    rfl
  exact congrArg (fun r => match r with
    | Except.ok v => CoreCallOutcome.ok v m
    | .error k => .fault k) h

theorem toArray_ok (m : MemoryState) (x : BitVec 64) :
    execCoreCallOpWithMemOutcome m (.simdToArray vec) [(vec, broadcast x)] arr =
      .ok (broadcast x) m := by
  have h : execCoreCallOp m (.simdToArray vec) [(vec, broadcast x)] arr =
      .ok (broadcast x) := by
    change (if false || !checkValV2 (broadcast x) vec then .error .unsupported
      else .ok (broadcast x)) = (Except.ok (broadcast x) : Except FaultKind Val)
    rw [valid_vec]
    rfl
  exact congrArg (fun r => match r with
    | Except.ok v => CoreCallOutcome.ok v m
    | .error k => .fault k) h

def fast : Body where
  identity := "broadcast_xor"
  targetFeature := [.avx2]
  argumentCount := 2
  locals := [arr, word, word, vec, vec, vec]
  basicBlocks := [
    { statements := []
      terminator := .coreCall (.simdSplat vec) [.copy ⟨1, []⟩]
        ⟨3, []⟩ (some 1) .continue_ },
    { statements := []
      terminator := .coreCall (.simdSplat vec) [.copy ⟨2, []⟩]
        ⟨4, []⟩ (some 2) .continue_ },
    { statements := []
      terminator := .coreCall (.simdXor vec) [.copy ⟨3, []⟩, .copy ⟨4, []⟩]
        ⟨5, []⟩ (some 3) .continue_ },
    { statements := []
      terminator := .coreCall (.simdToArray vec) [.copy ⟨5, []⟩]
        ⟨0, []⟩ (some 4) .continue_ },
    { statements := [], terminator := .return_ }]

def scalar : Body where
  identity := "repeat_xor"
  argumentCount := 2
  locals := [arr, word, word, word]
  basicBlocks := [{
    statements := [
      .assign ⟨3, []⟩ (.binaryOp .bitXor (.copy ⟨1, []⟩) (.copy ⟨2, []⟩)),
      .assign ⟨0, []⟩ (.repeat_ (.copy ⟨3, []⟩) word 4)]
    terminator := .return_ }]

def program : Program where
  bodies := [fast, scalar]
  pointerWidthBits := 64
  mirProfileVersion := 2
  scope := .unit

theorem pair : AdmittedPairV2 program [.avx2] 0 1 fast scalar :=
  ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def slot (val : Val) : LocalSlot := .immediate (some val)

theorem simd_runs (x y : BitVec 64) (cm : CallerMemory)
    (hv : validCallerMemory cm = true) :
    RunsV2 (entryProgForBody program 0)
      (fun t => t = .returned ⟨broadcast (Anneal.BitVec.xor x y), cm⟩)
      (stateV2 (frameV2 0 0 0 [.immediate none, slot (lane x), slot (lane y),
        .immediate none, .immediate none, .immediate none]) cm
        (entryMemoryWithCaller cm)) := by
  let z := Anneal.BitVec.xor x y
  let m := entryMemoryWithCaller cm
  let s := fun b out a c d => stateV2 (frameV2 0 b 0
    [out, slot (lane x), slot (lane y), a, c, d]) cm m
  refine runsV2_step (s' := s 1 (.immediate none) (slot (broadcast x))
    (.immediate none) (.immediate none)) ?_ ?_
  · exact evalStepV2_coreCall_ok (body := fast) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl rfl (splat_ok m x)
      (writePlaceV2_immediate_ok (valid_vec x) rfl rfl)
  refine runsV2_step (s' := s 2 (.immediate none) (slot (broadcast x))
    (slot (broadcast y)) (.immediate none)) ?_ ?_
  · exact evalStepV2_coreCall_ok (body := fast) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl rfl (splat_ok m y)
      (writePlaceV2_immediate_ok (valid_vec y) rfl rfl)
  refine runsV2_step (s' := s 3 (.immediate none) (slot (broadcast x))
    (slot (broadcast y)) (slot (broadcast z))) ?_ ?_
  · exact evalStepV2_coreCall_ok (body := fast) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl rfl (xor_ok m x y)
      (writePlaceV2_immediate_ok (valid_vec z) rfl rfl)
  refine runsV2_step (s' := s 4 (slot (broadcast z)) (slot (broadcast x))
    (slot (broadcast y)) (slot (broadcast z))) ?_ ?_
  · exact evalStepV2_coreCall_ok (body := fast) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl rfl (toArray_ok m z)
      (writePlaceV2_immediate_ok (valid_arr z) rfl rfl)
  exact runsV2_done (out := .returned ⟨broadcast z, cm⟩)
    (evalStepV2_return_entry_ok (body := fast) hv
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl

theorem scalar_runs (x y : BitVec 64) (cm : CallerMemory)
    (hv : validCallerMemory cm = true) :
    RunsV2 (entryProgForBody program 1)
      (fun t => t = .returned ⟨broadcast (Anneal.BitVec.xor x y), cm⟩)
      (stateV2 (frameV2 1 0 0 [.immediate none, slot (lane x), slot (lane y),
        .immediate none]) cm (entryMemoryWithCaller cm)) := by
  let z := Anneal.BitVec.xor x y
  let m := entryMemoryWithCaller cm
  let ls := fun out last => [out, slot (lane x), slot (lane y), last]
  let start := ls (.immediate none) (.immediate none)
  let mid := ls (.immediate none) (slot (lane z))
  let last := ls (slot (broadcast z)) (slot (lane z))
  have check : checkValV2 (lane z) word = true := checkVal_bvToScalar .i64 true z
  have binary :
      evalRvalueV2 scalar.locals start m word
        (.binaryOp .bitXor (.copy ⟨1, []⟩) (.copy ⟨2, []⟩)) scalar.vtables =
      .ok (lane z, start, m) :=
    congrArg (fun r => match r with
      | Except.ok v => Except.ok (v, start, m)
      | .error k => .error k) (evalBinOp_bitXor_eq_xor .i64 true x y)
  have rep :
      evalRvalueV2 scalar.locals mid m arr
        (.repeat_ (.copy ⟨3, []⟩) word 4) scalar.vtables =
      .ok (broadcast z, mid, m) := by
    change (if !checkValV2 (lane z) word then Except.error FaultKind.unsupported
      else .ok (broadcast z, mid, m)) = .ok (broadcast z, mid, m)
    rw [check]
    rfl
  refine runsV2_step (s' := stateV2 (frameV2 1 0 1 mid) cm m) ?_ ?_
  · exact evalStepV2_assign_local (body := scalar) rfl rfl rfl rfl binary
      (writePlaceDestV2_immediate_ok check rfl rfl)
  refine runsV2_step (s' := stateV2 (frameV2 1 0 2 last) cm m) ?_ ?_
  · exact evalStepV2_assign_local (body := scalar) rfl rfl rfl rfl rep
      (writePlaceDestV2_immediate_ok (valid_arr z) rfl rfl)
  exact runsV2_done (out := .returned ⟨broadcast z, cm⟩)
    (evalStepV2_return_entry_ok (body := scalar) hv
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl

/-- Broadcasting before XOR agrees with repeating a scalar XOR for every
pair of signed 64-bit inputs and every valid caller memory. Both return a
four-lane array and preserve caller memory. -/
theorem all_inputs : EquivalentBodiesV2 program [.avx2] 0 1 := by
  change EquivalentOnV2 program [.avx2] 0 1 (fun _ => True)
  refine ⟨fast, scalar, pair, ⟨{ args := [lane 1, lane 2] },
    ⟨rfl, rfl, rfl, rfl, rfl⟩, trivial⟩, ?_⟩
  intro q hv _
  let ⟨a, b, hArgs, ha, hb⟩ :=
    checkArgsMatchV2_pair_inv (t0 := word) (t1 := word) hv.2.1
  let ⟨x, hx⟩ := lane_inv ha
  let ⟨y, hy⟩ := lane_inv hb
  subst a
  subst b
  have hl := BodyCtx.initStateV2_ok_frameV2 ⟨program, 0, fast⟩ rfl rfl
    ((pair.valid_iff q).mpr hv)
  have hr := BodyCtx.initStateV2_ok_frameV2 ⟨program, 1, scalar⟩ rfl rfl hv
  rw [hArgs] at hl hr
  let ⟨_, l⟩ := execProgV2_of_runsV2 hl (simd_runs x y _ hv.1)
  let ⟨_, r⟩ := execProgV2_of_runsV2 hr (scalar_runs x y _ hv.1)
  exact EquivalentAtV2.of_spec
    (post := fun t => t = .returned ⟨broadcast (Anneal.BitVec.xor x y), q.callerMem⟩)
    (fun _ _ ht hu => ⟨_, ht, hu⟩)
    (wellFormed_and_spec_of_execV2_base _ _ _ _ l)
    (wellFormed_and_spec_of_execV2_base _ _ _ _ r)

end Simd

def xorBody : Body where
  identity := "xor"
  targetFeature := [.avx2]
  argumentCount := 2
  locals := [.bool, .bool, .bool]
  basicBlocks := [{
    statements := [.assign ⟨0, []⟩ (.binaryOp .bitXor (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))]
    terminator := .return_ }]

def branchBody : Body where
  identity := "branch"
  argumentCount := 2
  locals := [.bool, .bool, .bool]
  basicBlocks := [
    { statements := []
      terminator := .switchInt (.copy ⟨1, []⟩) ⟨[(0, 1)], 2⟩ },
    { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨2, []⟩))]
      terminator := .return_ },
    { statements := [.assign ⟨0, []⟩ (.unaryOp .not (.copy ⟨2, []⟩))]
      terminator := .return_ }]

def program : Program where
  bodies := [xorBody, branchBody]
  pointerWidthBits := 64
  mirProfileVersion := 2
  scope := .unit

theorem pair : AdmittedPairV2 program [.avx2] 0 1 xorBody branchBody :=
  ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A direct XOR and a branch implementing the same Boolean function agree
for all arguments and every valid initial caller memory. -/
theorem all_inputs : EquivalentBodiesV2 program [.avx2] 0 1 := by
  change EquivalentOnV2 program [.avx2] 0 1 (fun _ => True)
  refine ⟨xorBody, branchBody, pair, ⟨{ args := [.bool true, .bool false] },
    ⟨rfl, rfl, rfl, rfl, rfl⟩, trivial⟩, ?_⟩
  intro q hv _
  let ⟨x, y, hArgs, hx, hy⟩ :=
    checkArgsMatchV2_pair_inv (t0 := .bool) (t1 := .bool) hv.2.1
  let ⟨a, ha⟩ := checkValV2_bool_iff.mp hx
  let ⟨b, hb⟩ := checkValV2_bool_iff.mp hy
  subst x
  subst y
  have hl := BodyCtx.initStateV2_ok_frameV2 ⟨program, 0, xorBody⟩ rfl rfl
    ((pair.valid_iff q).mpr hv)
  have hr := BodyCtx.initStateV2_ok_frameV2 ⟨program, 1, branchBody⟩ rfl rfl hv
  rw [hArgs] at hl hr
  change initStateV2 (entryProgForBody program 0) q = _ at hl
  change initStateV2 (entryProgForBody program 1) q = _ at hr
  have hMem := extractReturnMemoryV2_entry_eq
    [.immediate (some (.bool (bne a b))), .immediate (some (.bool a)),
     .immediate (some (.bool b))] hv.1
  have h := congrArg
    (fun cm => TerminalOut.returned ⟨.bool (bne a b), cm⟩) hMem
  refine EquivalentAtV2.of_relational_exec (m := 2) (n := 3) ?_
  unfold execProgV2
  rw [hl, hr]
  cases a <;> cases b <;> exact ⟨_, h, h⟩

theorem missing_target : ¬ EquivalentBodiesV2 program [] 0 1 := by
  intro h
  let ⟨_, _, bad, _, _⟩ := h.base
  cases Option.some.inj (pair.leftBody.symm.trans bad.leftBody)
  cases bad.leftTarget

theorem empty_domain :
    ¬ EquivalentBodiesV2 program [.avx2] 0 1 (fun _ => False) := by
  intro h
  let ⟨_, _, _, ⟨_, _, impossible⟩, _⟩ := h.base
  exact impossible

theorem divergence :
    ¬ EquivalentAtV2 progV2Spin progV2Spin queryEmpty := by
  intro h
  let ⟨_, l, _⟩ := h
  exact l.2.1 canary_v2_diverges_spin.2.2.1

theorem fault :
    ¬ EquivalentAtV2 progV2LoadU8 progV2LoadU8 queryV2LoadNull := by
  intro h
  let ⟨_, _, r⟩ := h
  exact canary_v2_negative_null_load.2.1 r.1.1

def store (name : String) (byte : BitVec 128) : Body where
  identity := name
  argumentCount := 1
  locals := [.unit, .ref .mut (.int .i8 false)]
  basicBlocks := [{
    statements := [
      .assign ⟨1, [.deref]⟩ (.use (.constant ⟨.int .i8 false, .scalar byte⟩)),
      .assign ⟨0, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩))]
    terminator := .return_ }]

def stores : Program := {program with bodies := [store "one" 1, store "two" 2]}

def mem (x : UInt8) : CallerMemory :=
  ⟨[{ allocId := 1, alignLog2 := 0, mutability := .mut, bytes := [.init x none] }]⟩

def query : Query := ⟨[.ptr ⟨some 1, 0, .isize⟩], mem 0⟩

/-- Both bodies terminate normally with unit. A single differing output
byte refutes equivalence. -/
theorem different_writes : ¬ EquivalentBodiesV2 stores [] 0 1 := by
  intro h
  have hv : ValidEntryArgsV2 (store "two" 2) query :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have l := ReturnsExactlyV2.of_exec (p := entryProgForBody stores 0)
    (q := query) (out := ⟨.unit, mem 1⟩) (fuel := 3) rfl
  have r := ReturnsExactlyV2.of_exec (p := entryProgForBody stores 1)
    (q := query) (out := ⟨.unit, mem 2⟩) (fuel := 3) rfl
  let ⟨_, a, b⟩ := (h.base.atQuery rfl hv trivial).same_return l.2.2 r.2.2
  cases a.trans b.symm

end Anneal.MirWp.EquivalenceCanaries

end
