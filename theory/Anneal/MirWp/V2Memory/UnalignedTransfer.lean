-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.V2Memory.Unaligned
public import Anneal.MirWp.CallSafety
public import Anneal.MirWp.ProofErgonomics
public import Anneal.MirWp.V2ReturnMem

public section

namespace Anneal.MirWp.Unaligned

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The full bodies of the four-block load and store helpers. Keeping
the identity and target requirement as parameters lets a capture prove
body equality without discarding either field. The extra statements are
reserved for testing rejection of competing accesses. -/
@[expose] noncomputable def transfer (name : String)
    (feature : X86Requirement) (m : Mutability) (w : IntWidth)
    (n : Nat) (word : MirTy) (extra : List StatementKind := []) : Body :=
  let elem := MirTy.int w false
  let array := MirTy.ref m (.array elem n)
  let slice := MirTy.ref m (.slice elem)
  let write := Mutability.beq m .mut
  let p := if write then 3 else 2
  let ptr := if write then CoreCallOp.sliceAsMutPtr elem else .sliceAsPtr elem
  let args := if write then [MirTy.unit, array, word] else [word, array]
  let temps := [MirTy.rawPtr m word, .rawPtr m elem, slice, array]
  let moved := fun i => Operand.move ⟨i, []⟩
  let call := fun op xs dst bb =>
    TerminatorKind.coreCall op xs ⟨dst, []⟩ (some bb) .continue_
  { argumentCount := if write then 2 else 1
    identity := name
    targetFeature := feature
    locals := args ++ temps ++ (if write then [word] else [])
    basicBlocks := [
      { statements := [
          .storageLive p, .storageLive (p + 1), .storageLive (p + 2),
          .storageLive (p + 3),
          .assign ⟨p + 3, []⟩ (.ref m ⟨1, [.deref]⟩),
          .assign ⟨p + 2, []⟩ (.cast .unsize (moved (p + 3)) slice),
          .storageDead (p + 3)]
        terminator := call ptr [moved (p + 2)] (p + 1) 1 },
      { statements := extra ++ [.storageDead (p + 2)]
        terminator := call (.ptrCast m) [moved (p + 1)] p 2 },
      { statements := .storageDead (p + 1) :: (if write then
          [.storageLive 7, .assign ⟨7, []⟩ (.use (.copy ⟨2, []⟩))] else [])
        terminator := if write then
          call (.ptrWriteUnaligned word) [moved p, moved 7] 0 3
        else call (.ptrReadUnaligned .shared word) [moved p] 0 3 },
      { statements := if write then [.storageDead 7, .storageDead 3]
          else [.storageDead 2]
        terminator := .return_ }] }

/-- The full bodies of the three-block NEON helpers. Their intrinsics take the
element pointer, so no block casts it. The aarch64 target always has NEON, so
a body records no requirement. The extra statements are reserved for testing
rejection of competing accesses. -/
@[expose] noncomputable def neonTransfer (name : String) (m : Mutability)
    (w : IntWidth) (n : Nat) (word : MirTy)
    (extra : List StatementKind := []) : Body :=
  let elem := MirTy.int w false
  let array := MirTy.ref m (.array elem n)
  let slice := MirTy.ref m (.slice elem)
  let write := Mutability.beq m .mut
  let p := if write then 3 else 2
  let ptr := if write then CoreCallOp.sliceAsMutPtr elem else .sliceAsPtr elem
  let args := if write then [MirTy.unit, array, word] else [word, array]
  let moved := fun i => Operand.move ⟨i, []⟩
  let call := fun op xs dst bb =>
    TerminatorKind.coreCall op xs ⟨dst, []⟩ (some bb) .continue_
  { argumentCount := if write then 2 else 1
    identity := name
    locals := args ++ [MirTy.rawPtr m elem, slice, array] ++
      (if write then [word] else [])
    basicBlocks := [
      { statements := [
          .storageLive p, .storageLive (p + 1), .storageLive (p + 2),
          .assign ⟨p + 2, []⟩ (.ref m ⟨1, [.deref]⟩),
          .assign ⟨p + 1, []⟩ (.cast .unsize (moved (p + 2)) slice),
          .storageDead (p + 2)]
        terminator := call ptr [moved (p + 1)] p 1 },
      { statements := extra ++ .storageDead (p + 1) :: (if write then
          [.storageLive 6, .assign ⟨6, []⟩ (.use (.copy ⟨2, []⟩))] else [])
        terminator := if write then
          call (.neonSt1 word) [moved p, moved 6] 0 2
        else call (.neonLd1 word) [moved p] 0 2 },
      { statements := if write then [.storageDead 6, .storageDead 3]
          else [.storageDead 2]
        terminator := .return_ }] }

private theorem unsize {locals : List MirTy} {l l' : List LocalSlot}
    {m : MemoryState} {req : Mutability} {w : IntWidth} {k : Nat}
    {p : PtrVal} {op : Operand} {vt : List VTableDesc}
    (hLen : Nat.blt k (Nat.pow 2 64) = true)
    (hArray : refValidInMem m req (.array (.int w false) k) (.ptr p) = .ok ())
    (hSlice : refValidInMem m req (.slice (.int w false))
      (.slicePtr p (UInt64.ofNat k)) = .ok ())
    (hOp : evalOperandToSlotV2 locals l m op =
      .ok (.ref req (.array (.int w false) k), some (.ptr p), l', m)) :
    let slice := MirTy.ref req (.slice (.int w false))
    evalRvalueV2 locals l m slice (.cast .unsize op slice) vt =
      .ok (.slicePtr p (UInt64.ofNat k), l', m) := by
  dsimp only [evalRvalueV2]
  rw [mirTy_beq_refl, hOp]
  dsimp only
  rw [mirTy_beq_refl, hLen, hArray]
  dsimp only
  rw [hSlice]
  cases req <;> rfl

private theorem slice_ptr {m : MemoryState} {w : IntWidth} {p : PtrVal}
    {req : Mutability} {len : UInt64} (hWidth : p.width = .isize)
    (hSlice : refValidInMem m req (.slice (.int w false))
      (.slicePtr p len) = .ok ()) :
    let elem := MirTy.int w false
    let op := match req with
      | .shared => CoreCallOp.sliceAsPtr elem
      | .mut => CoreCallOp.sliceAsMutPtr elem
    execCoreCallOpWithMemOutcome m op
      [(.ref req (.slice elem), .slicePtr p len)] (.rawPtr req elem) =
      .ok (.ptr p) m := by
  cases req <;>
    dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
      execCoreCallWithMemOutcome, execCoreCallOp] <;>
    rw [mirTy_beq_refl, mirTy_beq_refl, hWidth, hSlice] <;> rfl

private theorem move_arg {locals : List MirTy} {l l' l'' : List LocalSlot}
    {m : MemoryState} {op : Operand} {ty : MirTy} {x : Val}
    {args : List Operand} {typed : List (MirTy × Val)}
    (hOp : evalOperandToSlotV2 locals l m op = .ok (ty, some x, l', m))
    (hArgs : evalArgOperandsV2 locals l' m args = .ok (typed, l'', m)) :
    evalArgOperandsV2 locals l m (op :: args) =
      .ok ((ty, x) :: typed, l'', m) := by
  unfold evalArgOperandsV2
  rw [hOp]
  dsimp only
  rw [hArgs]

namespace BitsTy

variable {ty : MirTy} {size : Nat}

private theorem raw_local (h : BitsTy ty size) (req : Mutability) :
    isSupportedV2LocalTy (.rawPtr req ty) = true := by
  have hp := h.pointee
  cases h <;> exact hp

private theorem is_local (h : BitsTy ty size) :
    isSupportedV2LocalTy ty = true := by
  cases h with
  | int => rfl
  | simd h => exact h

private theorem uninit (h : BitsTy ty size) :
    liveUninitSlot ty = .immediate none := by
  cases h <;> rfl

private theorem cast_ptr (h : BitsTy ty size) (m : MemoryState)
    (req : Mutability) (w : IntWidth) (p : PtrVal) :
    execCoreCallOpWithMemOutcome m (.ptrCast req)
      [(.rawPtr req (.int w false), .ptr p)] (.rawPtr req ty) =
      .ok (.ptr p) m := by
  cases h <;> cases req <;> rfl

private theorem raw_value (h : BitsTy ty size) (req : Mutability)
    (aid : Nat) (off : UInt64) :
    checkValV2 (.ptr ⟨some aid, off, .isize⟩) (.rawPtr req ty) = true := by
  cases h <;> rfl

private theorem entry_memory (h : BitsTy ty size) (cm : CallerMemory)
    (req : Mutability) (w : IntWidth) (k : Nat) (args : List Val) :
    entryMemoryForArgsV2 cm [.ref req (.array (.int w false) k), ty] args =
      entryMemoryWithCaller cm := by
  cases h <;> rfl

/-- Returning a transferred value exposes no reference or pointer. -/
private theorem returns (h : BitsTy ty size) {v : Val}
    (hv : checkValV2 v ty = true) (cm : CallerMemory) (m : MemoryState) :
    refsStayInCallerMem cm ty v = true ∧ refsValidInMem m ty v = true ∧
      spansPairwiseDisjoint (valueAccessSpans m ty v) = true ∧
      tyHasRawPtrV2 ty = false ∧ tyHasDynV2 ty = false := by
  cases h with
  | int =>
    let ⟨_, hx, _⟩ := checkValV2_int_iff.mp hv
    subst hx
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | simd h =>
    cases v with
    | array vs => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | optionVal o => cases o <;> cases hv
    | boxPtr _ l => cases l <;> cases hv
    | _ => cases hv

end BitsTy

/-- Total correctness of the helper on one query. No calls push a frame,
so the conclusion also covers programs with other unsafe callees. -/
structure Result (p : Program) (q : Query) (out : TerminalOut) : Prop where
  wellFormed : WellFormedV2 p q
  behavior : BehaviorV2 p q out
  exactResult : SatisfiesPostV2 p q (fun o => o = out)
  terminates : ¬ DivergesV2 p q
  callSafe : ∀ safety, CallSiteSafetyV2 p safety q

private theorem result_of_run {p : Program} {q : Query} {s : State}
    {out : TerminalOut}
    (hInit : initStateV2 p q = .ok s)
    (hRun : ∀ safety, SafeRunsV2 p safety (fun o => o = out) s) :
    Result p q out := by
  let ⟨hw, hs, ht, ⟨v, hb, hv⟩, _⟩ :=
    wellFormed_and_callSiteSafetyV2_of_safeRunsV2 hInit
      (hRun (fun _ _ => True))
  exact ⟨hw, by rw [← hv]; exact hb, hs, ht,
    fun safety => callSiteSafetyV2_of_safeRunsV2 hInit (hRun safety)⟩

private theorem load_run {p : Program} {cm : CallerMemory}
    {name : String} {feature : X86Requirement} {w : IntWidth}
    {k size aid : Nat} {off : UInt64} {word : MirTy} {v : Val}
    (hBits : BitsTy word size) (hv : checkValV2 v word = true)
    (hBody : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some
      (transfer name feature .shared w k word))
    (hLen : Nat.blt k (Nat.pow 2 64) = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared
      (.array (.int w false) k) (.ptr ⟨some aid, off, .isize⟩) = .ok ())
    (hSlice : refValidInMem (entryMemoryWithCaller cm) .shared
      (.slice (.int w false))
      (.slicePtr ⟨some aid, off, .isize⟩ (UInt64.ofNat k)) = .ok ())
    (hCall : execCoreCallOpInBodyOutcome
      (transfer name feature .shared w k word) (entryMemoryWithCaller cm)
      (.ptrReadUnaligned .shared word)
      [(.rawPtr .shared word, .ptr ⟨some aid, off, .isize⟩)] word =
        .ok v (entryMemoryWithCaller cm))
    (hValid : ValidEntryArgsV2 (transfer name feature .shared w k word)
      ⟨[.ptr ⟨some aid, off, .isize⟩], cm⟩)
    (hAdm : BodyStaticAdmittedV2 p
      (transfer name feature .shared w k word) = true) :
    let q : Query := ⟨[.ptr ⟨some aid, off, .isize⟩], cm⟩
    Result p q (.returned ⟨v, cm⟩) := by
  intro q
  let ⟨hStay, hRefs, hDisj, hNoRaw, hNoDyn⟩ :=
    hBits.returns hv cm (entryMemoryWithCaller cm)
  refine result_of_run
    (initStateV2_ok_of_admitted hBody hAdm hValid) ?_
  intro safety
  change SafeRunsV2 p safety _ (stateV2 (frameV2 p.entryDefId 0 0
    [liveUninitSlot word, .immediate (some (.ptr ⟨some aid, off, .isize⟩)),
     .dead, .dead, .dead, .dead]) cm (entryMemoryWithCaller cm))
  rw [hBits.uninit]
  refine safeRunsV2_step_le_len
    (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_assign_local hBody rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hRef) rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_assign_local hBody rfl rfl rfl
    (unsize hLen hRef hSlice rfl) rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_coreCall_ok hBody rfl rfl rfl rfl rfl rfl
      rfl (slice_ptr rfl hSlice) rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_coreCall_ok hBody rfl rfl rfl rfl rfl rfl
      rfl (hBits.cast_ptr _ .shared w _)
      (writePlaceV2_immediate_ok (hBits.raw_value .shared aid off) rfl rfl)) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_coreCall_inBody_ok hBody rfl rfl rfl rfl rfl rfl
      (move_arg (evalOperandToSlotV2_move_local_immediate_none
        rfl rfl (hBits.raw_local .shared) rfl) rfl)
      hCall (writePlaceV2_immediate_ok hv rfl rfl)) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  exact safeRunsV2_done (evalStepV2_return_entry_ok hValid.1 hBody
    rfl rfl rfl rfl rfl rfl rfl hStay hRefs hDisj hNoRaw hNoDyn) rfl

private theorem store_run {p : Program} {cm : CallerMemory}
    {name : String} {feature : X86Requirement} {w : IntWidth}
    {k size aid : Nat} {off : UInt64} {word : MirTy} {v : Val}
    {out : MemoryState}
    (hBits : BitsTy word size) (hv : checkValV2 v word = true)
    (hBody : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some
      (transfer name feature .mut w k word))
    (hLen : Nat.blt k (Nat.pow 2 64) = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .mut
      (.array (.int w false) k) (.ptr ⟨some aid, off, .isize⟩) = .ok ())
    (hSlice : refValidInMem (entryMemoryWithCaller cm) .mut
      (.slice (.int w false))
      (.slicePtr ⟨some aid, off, .isize⟩ (UInt64.ofNat k)) = .ok ())
    (hCall : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      (.ptrWriteUnaligned word)
      [(.rawPtr .mut word, .ptr ⟨some aid, off, .isize⟩), (word, v)] .unit =
        .ok .unit out)
    (hIds : ∀ b, b ∈ out.allocations → b.allocId ∈ allocIdsOf cm.allocations)
    (hValid : ValidEntryArgsV2 (transfer name feature .mut w k word)
      ⟨[.ptr ⟨some aid, off, .isize⟩, v], cm⟩)
    (hAdm : BodyStaticAdmittedV2 p
      (transfer name feature .mut w k word) = true) :
    let q : Query := ⟨[.ptr ⟨some aid, off, .isize⟩, v], cm⟩
    Result p q (.returned ⟨.unit, extractCallerMemory cm out⟩) := by
  intro q
  refine result_of_run
    (initStateV2_ok_of_admitted hBody hAdm hValid) ?_
  intro safety
  change SafeRunsV2 p safety _ (stateV2 (frameV2 p.entryDefId 0 0
    [.immediate (some .unit), .immediate (some (.ptr ⟨some aid, off, .isize⟩)),
     .immediate (some v), .dead, .dead, .dead, .dead, .dead])
      cm (entryMemoryForArgsV2 cm [.ref .mut (.array (.int w false) k), word]
        [.ptr ⟨some aid, off, .isize⟩, v]))
  rw [hBits.entry_memory]
  refine safeRunsV2_step_le_len
    (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_assign_local hBody rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hRef) rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_assign_local hBody rfl rfl rfl
    (unsize hLen hRef hSlice rfl) rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_coreCall_ok hBody rfl rfl rfl rfl rfl rfl
      rfl (slice_ptr rfl hSlice) rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_coreCall_ok hBody rfl rfl rfl rfl rfl rfl
      rfl (hBits.cast_ptr _ .mut w _)
      (writePlaceV2_immediate_ok (hBits.raw_value .mut aid off) rfl rfl)) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_assign_local hBody rfl rfl rfl
    (evalRvalueV2_use_copy_ok rfl rfl hBits.is_local)
    (writePlaceDestV2_immediate_ok hv (congrArg some hBits.uninit) rfl)
    (by cases hBits <;> rfl)) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_coreCall_ok hBody rfl rfl rfl rfl rfl rfl
      (move_arg (evalOperandToSlotV2_move_local_immediate_none
        rfl rfl (hBits.raw_local .mut) rfl)
        (move_arg (evalOperandToSlotV2_move_local_immediate_none
          rfl rfl hBits.is_local rfl hBits.uninit) rfl)) hCall rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_done (evalStepV2_return_ok hBody
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
  rw [extractReturnMemoryV2_of_sub _ hIds]

private theorem neon_load_run {p : Program} {cm : CallerMemory}
    {name : String} {w : IntWidth} {k aid : Nat} {off : UInt64}
    {word : MirTy} {v : Val} (h : NeonTy .shared w k word)
    (hv : checkValV2 v word = true)
    (hBody : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some
      (neonTransfer name .shared w k word))
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared
      (.array (.int w false) k) (.ptr ⟨some aid, off, .isize⟩) = .ok ())
    (hSlice : refValidInMem (entryMemoryWithCaller cm) .shared
      (.slice (.int w false))
      (.slicePtr ⟨some aid, off, .isize⟩ (UInt64.ofNat k)) = .ok ())
    (hCall : execCoreCallOpInBodyOutcome (neonTransfer name .shared w k word)
      (entryMemoryWithCaller cm) (.neonLd1 word)
      [(.rawPtr .shared (.int w false), .ptr ⟨some aid, off, .isize⟩)] word =
        .ok v (entryMemoryWithCaller cm))
    (hValid : ValidEntryArgsV2 (neonTransfer name .shared w k word)
      ⟨[.ptr ⟨some aid, off, .isize⟩], cm⟩)
    (hAdm : BodyStaticAdmittedV2 p
      (neonTransfer name .shared w k word) = true) :
    let q : Query := ⟨[.ptr ⟨some aid, off, .isize⟩], cm⟩
    Result p q (.returned ⟨v, cm⟩) := by
  intro q
  let ⟨hStay, hRefs, hDisj, hNoRaw, hNoDyn⟩ :=
    h.bits.returns hv cm (entryMemoryWithCaller cm)
  refine result_of_run
    (initStateV2_ok_of_admitted hBody hAdm hValid) ?_
  intro safety
  change SafeRunsV2 p safety _ (stateV2 (frameV2 p.entryDefId 0 0
    [liveUninitSlot word, .immediate (some (.ptr ⟨some aid, off, .isize⟩)),
     .dead, .dead, .dead]) cm (entryMemoryWithCaller cm))
  rw [h.bits.uninit]
  refine safeRunsV2_step_le_len
    (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_assign_local hBody rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hRef) rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_assign_local hBody rfl rfl rfl
    (unsize h.span.1 hRef hSlice rfl) rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_coreCall_ok hBody rfl rfl rfl rfl rfl rfl
      rfl (slice_ptr rfl hSlice) rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_coreCall_inBody_ok hBody rfl rfl rfl rfl rfl rfl
      rfl hCall (writePlaceV2_immediate_ok hv rfl rfl)) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  exact safeRunsV2_done (evalStepV2_return_entry_ok hValid.1 hBody
    rfl rfl rfl rfl rfl rfl rfl hStay hRefs hDisj hNoRaw hNoDyn) rfl

private theorem neon_store_run {p : Program} {cm : CallerMemory}
    {name : String} {aid : Nat} {off : UInt64} {xs : List (BitVec 64)}
    {out : MemoryState}
    (hLen : xs.length = 2)
    (hBody : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some
      (neonTransfer name .mut .i64 2 (.simd (.int .i64 false) 2 4)))
    (hRef : refValidInMem (entryMemoryWithCaller cm) .mut
      (.array (.int .i64 false) 2) (.ptr ⟨some aid, off, .isize⟩) = .ok ())
    (hSlice : refValidInMem (entryMemoryWithCaller cm) .mut
      (.slice (.int .i64 false))
      (.slicePtr ⟨some aid, off, .isize⟩ 2) = .ok ())
    (hWrite : writeBytes (entryMemoryWithCaller cm) ⟨aid, off.toNat⟩ 0
      (plain (pack xs)) = .ok out)
    (hIds : ∀ b, b ∈ out.allocations → b.allocId ∈ allocIdsOf cm.allocations)
    (hValid : ValidEntryArgsV2
      (neonTransfer name .mut .i64 2 (.simd (.int .i64 false) 2 4))
      ⟨[.ptr ⟨some aid, off, .isize⟩, vectorOf false xs], cm⟩)
    (hAdm : BodyStaticAdmittedV2 p
      (neonTransfer name .mut .i64 2 (.simd (.int .i64 false) 2 4)) = true) :
    let q : Query := ⟨[.ptr ⟨some aid, off, .isize⟩, vectorOf false xs], cm⟩
    Result p q (.returned ⟨.unit, extractCallerMemory cm out⟩) := by
  intro q
  have hv := valid_vectorOf (s := false) (n := 2) (a := 4) rfl hLen
  refine result_of_run
    (initStateV2_ok_of_admitted hBody hAdm hValid) ?_
  intro safety
  change SafeRunsV2 p safety _ (stateV2 (frameV2 p.entryDefId 0 0
    [.immediate (some .unit), .immediate (some (.ptr ⟨some aid, off, .isize⟩)),
     .immediate (some (vectorOf false xs)), .dead, .dead, .dead, .dead])
      cm (entryMemoryWithCaller cm))
  refine safeRunsV2_step_le_len
    (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_assign_local hBody rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hRef) rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_assign_local hBody rfl rfl rfl
    (unsize rfl hRef hSlice rfl) rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_coreCall_ok hBody rfl rfl rfl rfl rfl rfl
      rfl (slice_ptr rfl hSlice) rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_assign_local hBody rfl rfl rfl
    (evalRvalueV2_use_copy_ok rfl rfl rfl)
    (writePlaceDestV2_immediate_ok hv rfl rfl)) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_coreCall_ok hBody rfl rfl rfl rfl rfl rfl
      rfl (neon_store hLen hWrite) rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len
    (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_done (evalStepV2_return_ok hBody
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
  rw [extractReturnMemoryV2_of_sub _ hIds]

private theorem arguments {body : Body} {cm : CallerMemory}
    {args : List Val} {req : Mutability} {w : IntWidth}
    {k size : Nat} {word : MirTy} {other : List MirTy}
    (hBits : BitsTy word size)
    (hLen : Nat.blt k (Nat.pow 2 64) = true)
    (hSize : k * (intLayout w).size = size)
    (hParams : (body.locals.drop 1).take body.argumentCount =
      .ref req (.array (.int w false) k) :: other)
    (hValid : ValidEntryArgsV2 body ⟨args, cm⟩) :
    let mem := entryMemoryWithCaller cm
    ∃ aid off rest alloc,
      let ptr : PtrVal := ⟨some aid, off, .isize⟩
      args = Val.ptr ptr :: rest ∧ checkArgsMatchV2 rest other = true ∧
      findAllocation aid mem.allocations = some alloc ∧ alloc.live = true ∧
      isInBounds alloc off.toNat size = true ∧
      (req = .mut → alloc.mutability = .mut) ∧
      isSliceAllInit ((alloc.bytes.drop off.toNat).take size) = true ∧
      refValidInMem mem req (.array (.int w false) k) (.ptr ptr) = .ok () ∧
      refValidInMem mem req (.slice (.int w false))
        (.slicePtr ptr (UInt64.ofNat k)) = .ok () := by
  let ⟨_, hArgs, hRefs, _⟩ := hValid
  rw [hParams] at hArgs hRefs
  let ⟨v, rest, hVs, hv, hRest⟩ := checkArgsMatchV2_cons_iff.mp hArgs
  let ⟨ptr, hp, hw⟩ := (checkValV2_ref_sized_iff rfl rfl).mp hv
  rw [hVs, hp] at hRefs
  dsimp only [refsValidInMemList, refsValidInMem] at hRefs
  cases hRef : refValidInMem (entryMemoryWithCaller cm) req
      (.array (.int w false) k) (.ptr ptr) with
  | error _ => rw [hRef] at hRefs; cases hRefs
  | ok u =>
    cases u
    let ⟨aid, alloc, ha, hf, hl, hb, hm, hi, hs⟩ :=
      array_span_of_bits hBits hLen hSize hRef
    have he : ptr = ⟨some aid, ptr.offsetBytes, .isize⟩ := by
      rw [← ha, ← hw]
    refine ⟨aid, ptr.offsetBytes, rest, alloc, ?_, hRest, hf, hl, hb, hm,
      hi, ?_, ?_⟩
    · rw [← he, ← hp]
      exact hVs
    · rw [← he]
      exact hRef
    · rw [← he]
      exact hs

/-- The transfer contains a reference and a real raw pointer. Static
admission therefore establishes the single-access check used at runtime. -/
theorem load_access {p : Program} {name : String} {feature : X86Requirement}
    {w : IntWidth} {k size : Nat} {word : MirTy} (hBits : BitsTy word size)
    (hAdm : BodyStaticAdmittedV2 p
      (transfer name feature .shared w k word) = true) :
    singleArrayAccessV2 (transfer name feature .shared w k word) = true := by
  unfold BodyStaticAdmittedV2 at hAdm
  have h := V2Memory.Internal.bool_and_right (V2Memory.Internal.bool_and_left
    (V2Memory.Internal.bool_and_left (V2Memory.Internal.bool_and_left
      (V2Memory.Internal.bool_and_left (V2Memory.Internal.bool_and_left
        hAdm)))))
  have h : (!!singleArrayAccessV2
      (transfer name feature .shared w k word)) = true := by
    cases hBits <;> exact h
  cases he : singleArrayAccessV2 (transfer name feature .shared w k word) with
  | false => rw [he] at h; cases h
  | true => rfl

/-! ## Transfers of any integer or integer vector

The two theorems below hold for every valid entry. The array reference alone
makes the pointer valid for the whole transfer, at alignment one
(`readBytes _ _ _ 0`, `writeBytes _ _ 0 _`). -/

/-- Every valid array, at any offset and with any provenance marks, yields
its decoded span. Caller memory is unchanged. -/
theorem load_bits_body {p : Program} {id : DefId} {q : Query}
    {name : String} {feature : X86Requirement} {w : IntWidth}
    {k size : Nat} {word : MirTy}
    (hBody : Trusted.MirSemantics.getElem? p.bodies id = some
      (transfer name feature .shared w k word))
    (hAdm : BodyStaticAdmittedV2 p
      (transfer name feature .shared w k word) = true)
    (hBits : BitsTy word size)
    (hLen : Nat.blt k (Nat.pow 2 64) = true)
    (hSize : k * (intLayout w).size = size)
    (hValid : ValidEntryArgsV2 (transfer name feature .shared w k word) q) :
    ∃ (aid : Nat) (off : UInt64) (alloc : Allocation) (bs : List UInt8)
      (v : Val),
      let bytes := (alloc.bytes.drop off.toNat).take size
      q.args = [.ptr ⟨some aid, off, .isize⟩] ∧
      findAllocation aid q.callerMem.allocations = some alloc ∧
      readBytes (entryMemoryWithCaller q.callerMem) ⟨aid, off.toNat⟩ size 0 =
        .ok bytes ∧
      initBytes? bytes = some bs ∧ bs.length = size ∧
      decodeValV2 .little word bytes = .ok (some v) ∧
      Result (entryProgForBody p id) q (.returned ⟨v, q.callerMem⟩) := by
  cases q with
  | mk args cm =>
    let ⟨aid, off, rest, alloc, hv, hr, hf, hl, hb, _, hi, hRef, hs⟩ :=
      arguments (req := .shared) (other := []) hBits hLen hSize rfl hValid
    rw [checkArgsMatchV2_nil_iff.mp hr] at hv
    let ⟨bs, hBytes⟩ := payload_of_init _ hi
    have hBs : bs.length = size :=
      (LeBytesBridge.initBytes?_length hBytes).trans
        (list_drop_take_len _ _ _ (Nat.le_of_ble_eq_true hb))
    have hRead := readBytes_ok_of_alloc (m := entryMemoryWithCaller cm)
      (place := ⟨aid, off.toNat⟩) hf hl hb (isAligned_zero alloc _)
    let ⟨v, hDec, hCheck⟩ := hBits.decode hBytes hBs
    refine ⟨aid, off, alloc, bs, v, hv, hf, hRead, hBytes, hBs, hDec, ?_⟩
    rw [hv] at hValid
    rw [hv]
    exact load_run hBits hCheck hBody hLen hRef hs
      (load_bits hBits (load_access hBits hAdm) hRead hDec) hValid hAdm

/-- Every checked value and every valid destination array are covered.
There is no provenance or prior-content restriction on the store. -/
theorem store_bits_body {p : Program} {id : DefId} {q : Query}
    {name : String} {feature : X86Requirement} {w : IntWidth}
    {k size : Nat} {word : MirTy}
    (hBody : Trusted.MirSemantics.getElem? p.bodies id = some
      (transfer name feature .mut w k word))
    (hAdm : BodyStaticAdmittedV2 p
      (transfer name feature .mut w k word) = true)
    (hBits : BitsTy word size)
    (hLen : Nat.blt k (Nat.pow 2 64) = true)
    (hSize : k * (intLayout w).size = size)
    (hValid : ValidEntryArgsV2 (transfer name feature .mut w k word) q) :
    ∃ (aid : Nat) (off : UInt64) (alloc : Allocation) (v : Val)
      (bytes : List AllocByte),
      let mem := entryMemoryWithCaller q.callerMem
      let out := overwrite mem alloc off.toNat bytes
      q.args = [.ptr ⟨some aid, off, .isize⟩, v] ∧
      checkValV2 v word = true ∧
      findAllocation aid q.callerMem.allocations = some alloc ∧
      encodeValV2 .little word v = .ok bytes ∧ bytes.length = size ∧
      writeBytes mem ⟨aid, off.toNat⟩ 0 bytes = .ok out ∧
      Result (entryProgForBody p id) q
        (.returned ⟨.unit, extractCallerMemory q.callerMem out⟩) := by
  cases q with
  | mk args cm =>
    let ⟨aid, off, rest, alloc, hv, hr, hf, hl, hb, hm, _, hRef, hs⟩ :=
      arguments (req := .mut) (other := [word]) hBits hLen hSize rfl hValid
    let ⟨v, hRest, hValue⟩ := checkArgsMatchV2_singleton_inv hr
    let ⟨bytes, hEnc, hBytes⟩ := hBits.encode hValue
    rw [hRest] at hv
    have hWrite := write_span (off := off.toNat) hBits.nonempty hBytes hf hl
      (hm rfl) hb
    refine ⟨aid, off, alloc, v, bytes, hv, hValue, hf, hEnc, hBytes, hWrite,
      ?_⟩
    rw [hv] at hValid
    rw [hv]
    exact store_run hBits hValue hBody hLen hRef hs
      (store_bits hBits hValue hEnc hWrite)
      (mem_replaceAllocation_ids (fun _ hb => mem_allocIdsOf hb)) hValid hAdm

/-- Full per-body verification, including the call-site obligation in
programs that contain calls to unsafe functions. No precondition from
the specification is needed. -/
private theorem verified_of_results {p : Program} {id : DefId} {body : Body}
    (specs : SpecsV2)
    (hBody : Trusted.MirSemantics.getElem? p.bodies id = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hRun : ∀ q, ValidEntryArgsV2 body q →
      ∃ out, Result (entryProgForBody p id) q out) :
    BodyVerifiedWithCallSafetyV2 p id body specs := by
  have hVerified : BodyVerifiedV2 p id body (specs.safety body.identity) :=
    ⟨hBody, hAdm, fun q hValid _ =>
      let ⟨_, result⟩ := hRun q hValid
      result.wellFormed⟩
  unfold BodyVerifiedWithCallSafetyV2
  cases programHasUnsafeCallV2 p with
  | false => exact hVerified
  | true => exact ⟨hVerified, fun q hValid _ =>
      let ⟨_, result⟩ := hRun q hValid
      result.callSafe specs.safety⟩

/-- `load_bits_body` as a per-body verification. -/
theorem load_bits_verified {p : Program} {id : DefId} (specs : SpecsV2)
    {name : String} {feature : X86Requirement} {w : IntWidth}
    {k size : Nat} {word : MirTy} (hBits : BitsTy word size)
    (hBody : Trusted.MirSemantics.getElem? p.bodies id = some
      (transfer name feature .shared w k word))
    (hAdm : BodyStaticAdmittedV2 p
      (transfer name feature .shared w k word) = true)
    (hLen : Nat.blt k (Nat.pow 2 64) = true)
    (hSize : k * (intLayout w).size = size) :
    BodyVerifiedWithCallSafetyV2 p id
      (transfer name feature .shared w k word) specs :=
  verified_of_results specs hBody hAdm fun _ hValid =>
    let ⟨_, _, _, _, _, _, _, _, _, _, _, result⟩ :=
      load_bits_body hBody hAdm hBits hLen hSize hValid
    ⟨_, result⟩

/-- `store_bits_body` as a per-body verification. -/
theorem store_bits_verified {p : Program} {id : DefId} (specs : SpecsV2)
    {name : String} {feature : X86Requirement} {w : IntWidth}
    {k size : Nat} {word : MirTy} (hBits : BitsTy word size)
    (hBody : Trusted.MirSemantics.getElem? p.bodies id = some
      (transfer name feature .mut w k word))
    (hAdm : BodyStaticAdmittedV2 p
      (transfer name feature .mut w k word) = true)
    (hLen : Nat.blt k (Nat.pow 2 64) = true)
    (hSize : k * (intLayout w).size = size) :
    BodyVerifiedWithCallSafetyV2 p id
      (transfer name feature .mut w k word) specs :=
  verified_of_results specs hBody hAdm fun _ hValid =>
    let ⟨_, _, _, _, _, _, _, _, _, _, _, result⟩ :=
      store_bits_body hBody hAdm hBits hLen hSize hValid
    ⟨_, result⟩

/-! ## The NEON helpers

Every valid entry of the three helper bodies runs to a return. The pointer is
valid for all 16 bytes, at alignment one.
-/

/-- The body checks itself, whatever its name. -/
theorem neon_access {name : String} {m : Mutability} {w : IntWidth} {k : Nat}
    {word : MirTy} (h : NeonTy m w k word) :
    singleArrayAccessV2 (neonTransfer name m w k word) = true := by
  cases h with
  | bytes => rfl
  | words => cases m <;> rfl

/-- Every valid array yields the integers it holds, as one vector. Caller
memory, including all provenance marks, is unchanged. -/
theorem neon_load_body {p : Program} {id : DefId} {q : Query}
    {name : String} {w : IntWidth} {k : Nat} {word : MirTy}
    (h : NeonTy .shared w k word)
    (hBody : Trusted.MirSemantics.getElem? p.bodies id = some
      (neonTransfer name .shared w k word))
    (hAdm : BodyStaticAdmittedV2 p
      (neonTransfer name .shared w k word) = true)
    (hValid : ValidEntryArgsV2 (neonTransfer name .shared w k word) q) :
    ∃ (aid : Nat) (off : UInt64) (alloc : Allocation) (bs : List UInt8),
      let bytes := (alloc.bytes.drop off.toNat).take 16
      q.args = [.ptr ⟨some aid, off, .isize⟩] ∧
      findAllocation aid q.callerMem.allocations = some alloc ∧
      readBytes (entryMemoryWithCaller q.callerMem) ⟨aid, off.toNat⟩ 16 0 =
        .ok bytes ∧
      initBytes? bytes = some bs ∧ bs.length = 16 ∧
      Result (entryProgForBody p id) q
        (.returned ⟨.array (integers w false k bs), q.callerMem⟩) := by
  cases q with
  | mk args cm =>
    let ⟨aid, off, rest, alloc, hv, hr, hf, hl, hb, _, hi, hRef, hs⟩ :=
      arguments (req := .shared) (other := []) h.bits h.span.1 h.span.2 rfl
        hValid
    rw [checkArgsMatchV2_nil_iff.mp hr] at hv
    let ⟨bs, hBytes⟩ := payload_of_init _ hi
    have hBs : bs.length = 16 :=
      (LeBytesBridge.initBytes?_length hBytes).trans
        (list_drop_take_len _ _ _ (Nat.le_of_ble_eq_true hb))
    have hRead := readBytes_ok_of_alloc (m := entryMemoryWithCaller cm)
      (place := ⟨aid, off.toNat⟩) hf hl hb (isAligned_zero alloc _)
    refine ⟨aid, off, alloc, bs, hv, hf, hRead, hBytes, hBs, ?_⟩
    rw [hv] at hValid
    rw [hv]
    let ⟨hCall, hCheck⟩ :=
      neon_load h (neon_access (name := name) h) hRead hBytes hBs
    exact neon_load_run h hCheck hBody hRef hs hCall hValid hAdm

/-- Every checked vector and every valid destination array are covered.
There is no provenance or prior-content restriction on the store. -/
theorem neon_store_body {p : Program} {id : DefId} {q : Query}
    {name : String}
    (hBody : Trusted.MirSemantics.getElem? p.bodies id = some
      (neonTransfer name .mut .i64 2 (.simd (.int .i64 false) 2 4)))
    (hAdm : BodyStaticAdmittedV2 p
      (neonTransfer name .mut .i64 2 (.simd (.int .i64 false) 2 4)) = true)
    (hValid : ValidEntryArgsV2
      (neonTransfer name .mut .i64 2 (.simd (.int .i64 false) 2 4)) q) :
    ∃ (aid : Nat) (off : UInt64) (alloc : Allocation) (xs : List (BitVec 64)),
      let mem := entryMemoryWithCaller q.callerMem
      let out := written mem alloc off.toNat xs
      q.args = [.ptr ⟨some aid, off, .isize⟩, vectorOf false xs] ∧
      xs.length = 2 ∧
      findAllocation aid q.callerMem.allocations = some alloc ∧
      writeBytes mem ⟨aid, off.toNat⟩ 0 (plain (pack xs)) = .ok out ∧
      Result (entryProgForBody p id) q
        (.returned ⟨.unit, extractCallerMemory q.callerMem out⟩) := by
  cases q with
  | mk args cm =>
    have h := NeonTy.words .mut
    let ⟨aid, off, rest, alloc, hv, hr, hf, hl, hb, hm, _, hRef, hs⟩ :=
      arguments (req := .mut) (other := [.simd (.int .i64 false) 2 4])
        h.bits h.span.1 h.span.2 rfl hValid
    let ⟨v, hRest, hValue⟩ := checkArgsMatchV2_singleton_inv hr
    let ⟨xs, hx, hXs⟩ := vectorOf_of_valid hValue
    rw [hRest, hx] at hv
    have hWrite := write_span (off := off.toNat) h.bits.nonempty
      (by rw [packed_length, hXs]) hf hl (hm rfl) hb
    rw [overwrite_vector] at hWrite
    refine ⟨aid, off, alloc, xs, hv, hXs, hf, hWrite, ?_⟩
    rw [hv] at hValid
    rw [hv]
    exact neon_store_run hXs hBody hRef hs hWrite
      (mem_replaceAllocation_ids (fun _ hb => mem_allocIdsOf hb)) hValid hAdm

/-- `neon_load_body` as a per-body verification. -/
theorem neon_load_verified {p : Program} {id : DefId} (specs : SpecsV2)
    {name : String} {w : IntWidth} {k : Nat} {word : MirTy}
    (h : NeonTy .shared w k word)
    (hBody : Trusted.MirSemantics.getElem? p.bodies id = some
      (neonTransfer name .shared w k word))
    (hAdm : BodyStaticAdmittedV2 p
      (neonTransfer name .shared w k word) = true) :
    BodyVerifiedWithCallSafetyV2 p id
      (neonTransfer name .shared w k word) specs :=
  verified_of_results specs hBody hAdm fun _ hValid =>
    let ⟨_, _, _, _, _, _, _, _, _, result⟩ :=
      neon_load_body h hBody hAdm hValid
    ⟨_, result⟩

/-- `neon_store_body` as a per-body verification. -/
theorem neon_store_verified {p : Program} {id : DefId} (specs : SpecsV2)
    {name : String}
    (hBody : Trusted.MirSemantics.getElem? p.bodies id = some
      (neonTransfer name .mut .i64 2 (.simd (.int .i64 false) 2 4)))
    (hAdm : BodyStaticAdmittedV2 p
      (neonTransfer name .mut .i64 2 (.simd (.int .i64 false) 2 4)) = true) :
    BodyVerifiedWithCallSafetyV2 p id
      (neonTransfer name .mut .i64 2 (.simd (.int .i64 false) 2 4)) specs :=
  verified_of_results specs hBody hAdm fun _ hValid =>
    let ⟨_, _, _, _, _, _, _, _, result⟩ :=
      neon_store_body hBody hAdm hValid
    ⟨_, result⟩

/-! ## Transfers of one integer -/

/-- Every valid array yields its payload as one little-endian integer.
Caller memory, including all provenance marks, is unchanged. -/
theorem load_int_body {p : Program} {id : DefId} {q : Query}
    {name : String} {feature : X86Requirement} {w t : IntWidth}
    {s : Bool} {k : Nat}
    (hBody : Trusted.MirSemantics.getElem? p.bodies id = some
      (transfer name feature .shared w k (.int t s)))
    (hAdm : BodyStaticAdmittedV2 p
      (transfer name feature .shared w k (.int t s)) = true)
    (hLen : Nat.blt k (Nat.pow 2 64) = true)
    (hSize : k * (intLayout w).size = (intLayout t).size)
    (hValid : ValidEntryArgsV2
      (transfer name feature .shared w k (.int t s)) q) :
    ∃ (aid : Nat) (off : UInt64) (alloc : Allocation) (bs : List UInt8),
      let size := (intLayout t).size
      let bytes := (alloc.bytes.drop off.toNat).take size
      q.args = [.ptr ⟨some aid, off, .isize⟩] ∧
      findAllocation aid q.callerMem.allocations = some alloc ∧
      readBytes (entryMemoryWithCaller q.callerMem) ⟨aid, off.toNat⟩ size 0 =
        .ok bytes ∧
      initBytes? bytes = some bs ∧
      Result (entryProgForBody p id) q
        (.returned ⟨integer t s bs, q.callerMem⟩) := by
  let ⟨aid, off, alloc, bs, _, hv, hf, hRead, hBytes, hBs, hDec, result⟩ :=
    load_bits_body hBody hAdm (.int t s) hLen hSize hValid
  have he := (decode_int s hBytes hBs).1.symm.trans hDec
  injection he with he
  injection he with he
  exact ⟨aid, off, alloc, bs, hv, hf, hRead, hBytes,
    by rw [he]; exact result⟩

/-- Every integer and every valid destination array are covered. The store
writes the little-endian bytes of the integer. -/
theorem store_int_body {p : Program} {id : DefId} {q : Query}
    {name : String} {feature : X86Requirement} {w t : IntWidth}
    {s : Bool} {k : Nat}
    (hBody : Trusted.MirSemantics.getElem? p.bodies id = some
      (transfer name feature .mut w k (.int t s)))
    (hAdm : BodyStaticAdmittedV2 p
      (transfer name feature .mut w k (.int t s)) = true)
    (hLen : Nat.blt k (Nat.pow 2 64) = true)
    (hSize : k * (intLayout w).size = (intLayout t).size)
    (hValid : ValidEntryArgsV2
      (transfer name feature .mut w k (.int t s)) q) :
    ∃ (aid : Nat) (off : UInt64) (alloc : Allocation) (x : BitVec 128),
      let bytes := plain (encodeUInt .little t.byteSize x.toNat)
      let mem := entryMemoryWithCaller q.callerMem
      let out := overwrite mem alloc off.toNat bytes
      q.args = [.ptr ⟨some aid, off, .isize⟩, .scalar ⟨t, s, x⟩] ∧
      findAllocation aid q.callerMem.allocations = some alloc ∧
      writeBytes mem ⟨aid, off.toNat⟩ 0 bytes = .ok out ∧
      Result (entryProgForBody p id) q
        (.returned ⟨.unit, extractCallerMemory q.callerMem out⟩) := by
  let ⟨aid, off, alloc, _, _, hv, hCheck, hf, hEnc, _, hWrite, result⟩ :=
    store_bits_body hBody hAdm (.int t s) hLen hSize hValid
  let ⟨x, hx, _⟩ := checkValV2_int_iff.mp hCheck
  rw [hx] at hv hEnc hCheck
  injection (encode_int hCheck).symm.trans hEnc with he
  rw [← he] at hWrite result
  exact ⟨aid, off, alloc, x, hv, hf, hWrite, result⟩

/-! ## Transfers of signed 64-bit lanes -/

/-- Every valid array yields exactly its byte payload in lane order.
The return preserves caller memory, including all provenance marks. -/
theorem load_body {p : Program} {id : DefId} {q : Query}
    {name : String} {feature : X86Requirement} {w : IntWidth}
    {k n a : Nat}
    (hBody : Trusted.MirSemantics.getElem? p.bodies id = some
      (transfer name feature .shared w k (.simd (.int .i64 true) n a)))
    (hAdm : BodyStaticAdmittedV2 p
      (transfer name feature .shared w k (.simd (.int .i64 true) n a)) = true)
    (h : simdAdmitted (.int .i64 true) n a = true)
    (hLen : Nat.blt k (Nat.pow 2 64) = true)
    (hSize : k * (intLayout w).size = n * 8)
    (hValid : ValidEntryArgsV2
      (transfer name feature .shared w k (.simd (.int .i64 true) n a)) q) :
    ∃ (aid : Nat) (off : UInt64) (alloc : Allocation) (bs : List UInt8),
      let bytes := (alloc.bytes.drop off.toNat).take (n * 8)
      q.args = [.ptr ⟨some aid, off, .isize⟩] ∧
      findAllocation aid q.callerMem.allocations = some alloc ∧
      readBytes (entryMemoryWithCaller q.callerMem) ⟨aid, off.toNat⟩ (n * 8)
        0 = .ok bytes ∧
      initBytes? bytes = some bs ∧
      pack (unpack n bs) = bs ∧
      Result (entryProgForBody p id) q
        (.returned ⟨vector (unpack n bs), q.callerMem⟩) := by
  let ⟨aid, off, alloc, bs, _, hv, hf, hRead, hBytes, hBs, hDec, result⟩ :=
    load_bits_body hBody hAdm (.simd h) hLen hSize hValid
  have he := (decode_initialized h hBytes hBs).symm.trans hDec
  injection he with he
  injection he with he
  exact ⟨aid, off, alloc, bs, hv, hf, hRead, hBytes, pack_unpack n bs hBs,
    by rw [he]; exact result⟩

/-- Every checked vector and every valid destination array are covered.
There is no provenance or prior-content restriction on the store. -/
theorem store_body {p : Program} {id : DefId} {q : Query}
    {name : String} {feature : X86Requirement} {w : IntWidth}
    {k n a : Nat}
    (hBody : Trusted.MirSemantics.getElem? p.bodies id = some
      (transfer name feature .mut w k (.simd (.int .i64 true) n a)))
    (hAdm : BodyStaticAdmittedV2 p
      (transfer name feature .mut w k (.simd (.int .i64 true) n a)) = true)
    (h : simdAdmitted (.int .i64 true) n a = true)
    (hLen : Nat.blt k (Nat.pow 2 64) = true)
    (hSize : k * (intLayout w).size = n * 8)
    (hValid : ValidEntryArgsV2
      (transfer name feature .mut w k (.simd (.int .i64 true) n a)) q) :
    ∃ (aid : Nat) (off : UInt64) (alloc : Allocation) (xs : List (BitVec 64)),
      let mem := entryMemoryWithCaller q.callerMem
      let out := written mem alloc off.toNat xs
      q.args = [.ptr ⟨some aid, off, .isize⟩, vector xs] ∧ xs.length = n ∧
      findAllocation aid q.callerMem.allocations = some alloc ∧
      writeBytes mem ⟨aid, off.toNat⟩ 0 (plain (pack xs)) = .ok out ∧
      Result (entryProgForBody p id) q
        (.returned ⟨.unit, extractCallerMemory q.callerMem out⟩) := by
  let ⟨aid, off, alloc, _, _, hv, hCheck, hf, hEnc, _, hWrite, result⟩ :=
    store_bits_body hBody hAdm (.simd h) hLen hSize hValid
  let ⟨xs, hx, hXs⟩ := vector_of_valid hCheck
  rw [hx] at hv hEnc
  injection (encode_vector h hXs).symm.trans hEnc with he
  rw [← he, overwrite_vector] at hWrite result
  exact ⟨aid, off, alloc, xs, hv, hXs, hf, hWrite, result⟩

/-- `load_bits_verified` for a vector of signed 64-bit lanes. -/
theorem load_verified {p : Program} {id : DefId} (specs : SpecsV2)
    {name : String} {feature : X86Requirement} {w : IntWidth}
    {k n a : Nat}
    (hBody : Trusted.MirSemantics.getElem? p.bodies id = some
      (transfer name feature .shared w k (.simd (.int .i64 true) n a)))
    (hAdm : BodyStaticAdmittedV2 p
      (transfer name feature .shared w k (.simd (.int .i64 true) n a)) = true)
    (h : simdAdmitted (.int .i64 true) n a = true)
    (hLen : Nat.blt k (Nat.pow 2 64) = true)
    (hSize : k * (intLayout w).size = n * 8) :
    BodyVerifiedWithCallSafetyV2 p id
      (transfer name feature .shared w k (.simd (.int .i64 true) n a)) specs :=
  load_bits_verified specs (.simd h) hBody hAdm hLen hSize

/-- `store_bits_verified` for a vector of signed 64-bit lanes. -/
theorem store_verified {p : Program} {id : DefId} (specs : SpecsV2)
    {name : String} {feature : X86Requirement} {w : IntWidth}
    {k n a : Nat}
    (hBody : Trusted.MirSemantics.getElem? p.bodies id = some
      (transfer name feature .mut w k (.simd (.int .i64 true) n a)))
    (hAdm : BodyStaticAdmittedV2 p
      (transfer name feature .mut w k (.simd (.int .i64 true) n a)) = true)
    (h : simdAdmitted (.int .i64 true) n a = true)
    (hLen : Nat.blt k (Nat.pow 2 64) = true)
    (hSize : k * (intLayout w).size = n * 8) :
    BodyVerifiedWithCallSafetyV2 p id
      (transfer name feature .mut w k (.simd (.int .i64 true) n a)) specs :=
  store_bits_verified specs (.simd h) hBody hAdm hLen hSize

end Anneal.MirWp.Unaligned

end
