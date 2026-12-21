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

private theorem raw_local {n a : Nat} (req : Mutability)
    (h : simdAdmitted (.int .i64 true) n a = true) :
    isSupportedV2LocalTy (.rawPtr req (.simd (.int .i64 true) n a)) =
      true := by
  change (simdAdmitted (.int .i64 true) n a ||
    simdAdmitted (.int .i64 true) n a) = true
  rw [h]
  rfl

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

private noncomputable abbrev before_load (id aid : Nat) (off : UInt64) (cm : CallerMemory) :=
  stateV2 (frameV2 id 2 1
    [.immediate none, .immediate (some (.ptr ⟨some aid, off, .isize⟩)),
     .immediate (some (.ptr ⟨some aid, off, .isize⟩)), .dead, .dead, .dead])
    cm (entryMemoryWithCaller cm)

private theorem load_prefix {p : Program} {cm : CallerMemory}
    {name : String} {feature : X86Requirement} {w : IntWidth}
    {k n a aid : Nat} {off : UInt64} (safety : String → Query → Prop)
    (hBody : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some
      (transfer name feature .shared w k (.simd (.int .i64 true) n a)))
    (hLen : Nat.blt k (Nat.pow 2 64) = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared
      (.array (.int w false) k) (.ptr ⟨some aid, off, .isize⟩) = .ok ())
    (hSlice : refValidInMem (entryMemoryWithCaller cm) .shared
      (.slice (.int w false))
      (.slicePtr ⟨some aid, off, .isize⟩ (UInt64.ofNat k)) = .ok ()) :
    SafeRunsToV2 p safety
      (stateV2 (frameV2 p.entryDefId 0 0
        [.immediate none, .immediate (some (.ptr ⟨some aid, off, .isize⟩)),
         .dead, .dead, .dead, .dead]) cm (entryMemoryWithCaller cm))
      (before_load p.entryDefId aid off cm) := by
  refine safeRunsToV2_step_le_len (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsToV2_step_le_len (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsToV2_step_le_len (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsToV2_step_le_len (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsToV2_step_le_len (evalStepV2_assign_local hBody rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hRef) rfl) ?_
  refine safeRunsToV2_step_le_len (evalStepV2_assign_local hBody rfl rfl rfl
    (unsize hLen hRef hSlice rfl) rfl) ?_
  refine safeRunsToV2_step_le_len (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsToV2_step_le_len (evalStepV2_coreCall_ok hBody rfl rfl rfl rfl rfl rfl
    rfl (slice_ptr rfl hSlice) rfl) ?_
  refine safeRunsToV2_step_le_len (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsToV2_step_le_len (evalStepV2_coreCall_ok hBody rfl rfl rfl rfl rfl rfl
    rfl rfl rfl) ?_
  refine safeRunsToV2_step_le_len (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  exact .refl _

private theorem load_run {p : Program} {cm : CallerMemory}
    {name : String} {feature : X86Requirement} {w : IntWidth}
    {k n a aid : Nat} {off : UInt64} {bs : List UInt8}
    (hBody : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some
      (transfer name feature .shared w k (.simd (.int .i64 true) n a)))
    (hLen : Nat.blt k (Nat.pow 2 64) = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared
      (.array (.int w false) k) (.ptr ⟨some aid, off, .isize⟩) = .ok ())
    (hSlice : refValidInMem (entryMemoryWithCaller cm) .shared
      (.slice (.int w false))
      (.slicePtr ⟨some aid, off, .isize⟩ (UInt64.ofNat k)) = .ok ())
    (h : simdAdmitted (.int .i64 true) n a = true)
    (hCall :
      let ty := MirTy.simd (.int .i64 true) n a
      execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
        (.ptrReadUnaligned .shared ty)
        [(.rawPtr .shared ty, .ptr ⟨some aid, off, .isize⟩)] ty =
        .ok (vector (unpack n bs)) (entryMemoryWithCaller cm))
    (hValid : ValidEntryArgsV2
      (transfer name feature .shared w k (.simd (.int .i64 true) n a))
      ⟨[.ptr ⟨some aid, off, .isize⟩], cm⟩)
    (hAdm : BodyStaticAdmittedV2 p
      (transfer name feature .shared w k (.simd (.int .i64 true) n a)) = true) :
    let q : Query := ⟨[.ptr ⟨some aid, off, .isize⟩], cm⟩
    Result p q (.returned ⟨vector (unpack n bs), cm⟩) := by
  intro q
  refine result_of_run
    (initStateV2_ok_of_admitted hBody hAdm hValid) ?_
  intro safety
  refine safeRunsToV2_safeRunsV2 (load_prefix safety hBody hLen hRef hSlice) ?_
  refine safeRunsV2_step_le_len (evalStepV2_coreCall_ok hBody rfl rfl rfl rfl rfl rfl
    (move_arg (evalOperandToSlotV2_move_local_immediate_none
      rfl rfl (raw_local .shared h) rfl) rfl)
    hCall (writePlaceV2_immediate_ok (valid_vector h (unpack_length n bs))
      rfl rfl)) ?_
  refine safeRunsV2_step_le_len (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  exact safeRunsV2_done (evalStepV2_return_entry_ok hValid.1 hBody
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl

private theorem store_run {p : Program} {cm : CallerMemory}
    {name : String} {feature : X86Requirement} {w : IntWidth}
    {k n a aid : Nat} {off : UInt64} {xs : List (BitVec 64)}
    {alloc : Allocation} (hXs : xs.length = n)
    (hBody : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some
      (transfer name feature .mut w k (.simd (.int .i64 true) n a)))
    (hLen : Nat.blt k (Nat.pow 2 64) = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .mut
      (.array (.int w false) k) (.ptr ⟨some aid, off, .isize⟩) = .ok ())
    (hSlice : refValidInMem (entryMemoryWithCaller cm) .mut
      (.slice (.int w false))
      (.slicePtr ⟨some aid, off, .isize⟩ (UInt64.ofNat k)) = .ok ())
    (h : simdAdmitted (.int .i64 true) n a = true)
    (hCall :
      let ty := MirTy.simd (.int .i64 true) n a
      execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
        (.ptrWriteUnaligned ty)
        [(.rawPtr .mut ty, .ptr ⟨some aid, off, .isize⟩), (ty, vector xs)] .unit =
        .ok .unit (written (entryMemoryWithCaller cm) alloc off.toNat xs))
    (hValid : ValidEntryArgsV2
      (transfer name feature .mut w k (.simd (.int .i64 true) n a))
      ⟨[.ptr ⟨some aid, off, .isize⟩, vector xs], cm⟩)
    (hAdm : BodyStaticAdmittedV2 p
      (transfer name feature .mut w k (.simd (.int .i64 true) n a)) = true) :
    let q : Query := ⟨[.ptr ⟨some aid, off, .isize⟩, vector xs], cm⟩
    Result p q (.returned ⟨.unit, extractCallerMemory cm
        (written (entryMemoryWithCaller cm) alloc off.toNat xs)⟩) := by
  intro q
  refine result_of_run
    (initStateV2_ok_of_admitted hBody hAdm hValid) ?_
  intro safety
  change SafeRunsV2 p safety _ (stateV2 (frameV2 p.entryDefId 0 0
    [.immediate (some .unit), .immediate (some (.ptr ⟨some aid, off, .isize⟩)),
     .immediate (some (vector xs)), .dead, .dead, .dead, .dead, .dead])
      cm (entryMemoryWithCaller cm))
  refine safeRunsV2_step_le_len (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_assign_local hBody rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hRef) rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_assign_local hBody rfl rfl rfl
    (unsize hLen hRef hSlice rfl) rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_coreCall_ok hBody rfl rfl rfl rfl rfl rfl
    rfl (slice_ptr rfl hSlice) rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_coreCall_ok hBody rfl rfl rfl rfl rfl rfl
    rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_storageLive hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_assign_local hBody rfl rfl rfl
    (evalRvalueV2_use_copy_ok rfl rfl h)
    (writePlaceDestV2_immediate_ok (valid_vector h hXs) rfl rfl)) ?_
  refine safeRunsV2_step_le_len (evalStepV2_coreCall_ok hBody rfl rfl rfl rfl rfl rfl
    (move_arg (evalOperandToSlotV2_move_local_immediate_none
      rfl rfl (raw_local .mut h) rfl)
      (move_arg (evalOperandToSlotV2_move_local_immediate_none
        rfl rfl h rfl) rfl)) hCall rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_step_le_len (evalStepV2_storageDead hBody rfl rfl rfl rfl rfl rfl) ?_
  refine safeRunsV2_done (evalStepV2_return_ok hBody
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
  rw [extractReturnMemoryV2_of_sub _
    (mem_replaceAllocation_ids (fun _ hb => mem_allocIdsOf hb))]

private theorem arguments {body : Body} {cm : CallerMemory}
    {args : List Val} {req : Mutability} {w : IntWidth}
    {k n a : Nat} {other : List MirTy}
    (h : simdAdmitted (.int .i64 true) n a = true)
    (hLen : Nat.blt k (Nat.pow 2 64) = true)
    (hSize : k * (intLayout w).size = n * 8)
    (hParams : (body.locals.drop 1).take body.argumentCount =
      .ref req (.array (.int w false) k) :: other)
    (hValid : ValidEntryArgsV2 body ⟨args, cm⟩) :
    let mem := entryMemoryWithCaller cm
    ∃ aid off rest alloc,
      let ptr : PtrVal := ⟨some aid, off, .isize⟩
      args = Val.ptr ptr :: rest ∧ checkArgsMatchV2 rest other = true ∧
      findAllocation aid mem.allocations = some alloc ∧ alloc.live = true ∧
      isInBounds alloc off.toNat (n * 8) = true ∧
      (req = .mut → alloc.mutability = .mut) ∧
      isSliceAllInit ((alloc.bytes.drop off.toNat).take (n * 8)) = true ∧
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
      array_span h hLen hSize hRef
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

/-- The only condition beyond validity needed for loads. It concerns
just the designated bytes, leaving unrelated allocations and the rest
of the same allocation unrestricted. -/
@[expose] def noProvenance (q : Query) (size : Nat) : Prop :=
  ∀ (aid : Nat) (off : UInt64) (alloc : Allocation),
    q.args = [.ptr ⟨some aid, off, .isize⟩] →
    findAllocation aid q.callerMem.allocations = some alloc →
    anyByteHasProv ((alloc.bytes.drop off.toNat).take size) = false

/-- Total correctness of a captured integer-vector load for every
valid argument whose addressed bytes carry no pointer provenance. -/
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
      (transfer name feature .shared w k (.simd (.int .i64 true) n a)) q)
    (hPlain : noProvenance q (n * 8)) :
    ∃ (aid : Nat) (off : UInt64) (alloc : Allocation) (bs : List UInt8),
      q.args = [.ptr ⟨some aid, off, .isize⟩] ∧
      findAllocation aid q.callerMem.allocations = some alloc ∧
      (alloc.bytes.drop off.toNat).take (n * 8) = plain bs ∧
      pack (unpack n bs) = bs ∧
      Result (entryProgForBody p id) q
        (.returned ⟨vector (unpack n bs), q.callerMem⟩) := by
  cases q with
  | mk args cm =>
    let ⟨aid, off, rest, alloc, hv, hr, hf, hl, hb, _, hi, hRef, hs⟩ :=
      arguments (req := .shared) (other := []) h hLen hSize rfl hValid
    rw [checkArgsMatchV2_nil_iff.mp hr] at hv
    let ⟨bs, hBytes⟩ := plain_of_init _ hi (hPlain aid off alloc hv hf)
    have hBs : bs.length = n * 8 := by
      rw [← LeBytesBridge.list_length_map
        (fun b : UInt8 => AllocByte.init b none) bs]
      change (plain bs).length = _
      rw [← hBytes]
      exact list_drop_take_len _ _ _ (Nat.le_of_ble_eq_true hb)
    refine ⟨aid, off, alloc, bs, hv, hf, hBytes, pack_unpack n bs hBs, ?_⟩
    rw [hv] at hValid
    rw [hv]
    exact load_run hBody hLen hRef hs h (load h hf hl hb hBytes) hValid hAdm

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
      q.args = [.ptr ⟨some aid, off, .isize⟩, vector xs] ∧ xs.length = n ∧
      findAllocation aid q.callerMem.allocations = some alloc ∧
      Result (entryProgForBody p id) q
        (.returned ⟨.unit, extractCallerMemory q.callerMem
          (written (entryMemoryWithCaller q.callerMem) alloc off.toNat xs)⟩) := by
  cases q with
  | mk args cm =>
    let ⟨aid, off, rest, alloc, hv, hr, hf, hl, hb, hm, _, hRef, hs⟩ :=
      arguments (req := .mut) (other := [.simd (.int .i64 true) n a])
        h hLen hSize rfl hValid
    let ⟨v, hRest, hValue⟩ := checkArgsMatchV2_singleton_inv hr
    let ⟨xs, hx, hXs⟩ := vector_of_valid hValue
    rw [hRest, hx] at hv
    refine ⟨aid, off, alloc, xs, hv, hXs, hf, ?_⟩
    rw [hv] at hValid
    rw [hv]
    exact store_run hXs hBody hLen hRef hs h
      (store h hXs hf hl (hm rfl) hb) hValid hAdm

/-- Full per-body verification, including the call-site obligation in
programs that contain calls to unsafe functions. No precondition from
the specification is needed. -/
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
      (transfer name feature .mut w k (.simd (.int .i64 true) n a)) specs := by
  have hVerified : BodyVerifiedV2 p id
      (transfer name feature .mut w k (.simd (.int .i64 true) n a))
      (specs.safety name) := by
    refine ⟨hBody, hAdm, fun _ hValid _ => ?_⟩
    let ⟨_, _, _, _, _, _, _, result⟩ :=
      store_body hBody hAdm h hLen hSize hValid
    exact result.wellFormed
  unfold BodyVerifiedWithCallSafetyV2
  cases programHasUnsafeCallV2 p with
  | false => exact hVerified
  | true =>
    refine ⟨hVerified, fun _ hValid _ => ?_⟩
    let ⟨_, _, _, _, _, _, _, result⟩ :=
      store_body hBody hAdm h hLen hSize hValid
    exact result.callSafe specs.safety

private theorem reachable_prefix {p : Program} {safety : String → Query → Prop}
    {s t : State} (hRun : SafeRunsToV2 p safety s t) : ReachesV2 p s t := by
  induction hRun with
  | refl s => exact .refl s
  | step h _ _ ih =>
    exact ReachesV2.head ⟨0, validChoiceV2_zero _ _, by
      rw [evalStepV2Choice_eq_of_ne_unsupported 0
        (by rw [h]; intro he; cases he), h]⟩ ih

private theorem load_fault {p : Program} {cm : CallerMemory}
    {name : String} {feature : X86Requirement} {w : IntWidth}
    {k n a aid : Nat} {off : UInt64}
    (hBody : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some
      (transfer name feature .shared w k (.simd (.int .i64 true) n a)))
    (h : simdAdmitted (.int .i64 true) n a = true)
    (hCall :
      let ty := MirTy.simd (.int .i64 true) n a
      execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
        (.ptrReadUnaligned .shared ty)
        [(.rawPtr .shared ty, .ptr ⟨some aid, off, .isize⟩)] ty =
        .fault .unsupported) :
    StepV2 p (before_load p.entryDefId aid off cm) (.fault .unsupported) := by
  let ty := MirTy.simd (.int .i64 true) n a
  let b := transfer name feature .shared w k ty
  let ptr := Val.ptr ⟨some aid, off, .isize⟩
  let ls : List LocalSlot := [.immediate none, .immediate (some ptr),
    .immediate (some ptr), .dead, .dead, .dead]
  let ls' : List LocalSlot := [.immediate none, .immediate (some ptr),
    .immediate none, .dead, .dead, .dead]
  let mem := entryMemoryWithCaller cm
  have hArgs : evalArgOperandsV2 b.locals ls mem [.move ⟨2, []⟩] =
      .ok ([(.rawPtr .shared ty, ptr)], ls', mem) :=
    move_arg (evalOperandToSlotV2_move_local_immediate_none rfl rfl
      (raw_local .shared h) rfl) rfl
  have hStep : evalStepV2 p (before_load p.entryDefId aid off cm) =
      .fault .unsupported := by
    rw [evalStepV2_term hBody rfl rfl rfl]
    change (match evalArgOperandsV2 b.locals ls mem [.move ⟨2, []⟩] with
      | .error k => StepResult.fault k
      | .ok (args, locals, m) =>
        match Trusted.MirSemantics.getElem? locals 0 with
        | none => .fault .unsupported
        | some .dead => .fault .undefined
        | some _ =>
          match execCoreCallOpWithMemOutcome m
              (.ptrReadUnaligned .shared ty) args ty with
          | .fault k => .fault k
          | .panicked =>
            evalSingleFrameUnwindPanicV2 b
              (frameV2 p.entryDefId 2 1 locals) m cm p.panicStrategy
              .continue_ p.hasLocalPanicHandler
          | .ok v m' =>
            match writePlaceV2 b.locals locals m' ⟨0, []⟩ ty v with
            | .error k => .fault k
            | .ok (locals', m'') =>
              jumpToBlock (frameV2 p.entryDefId 2 1 locals') m'' cm 3) = _
    rw [hArgs]
    dsimp only [ls', Trusted.MirSemantics.getElem?]
    dsimp only at hCall
    rw [hCall]
  refine ⟨0, validChoiceV2_zero _ _, ?_⟩
  unfold evalStepV2Choice
  rw [hStep]
  dsimp only [before_load, stateV2, frameV2, activeFrameBody]
  rw [hBody]
  rfl

/-- The load only fails on a valid input if the addressed bytes carry
provenance. In that case the unaligned read faults as unsupported. -/
theorem load_wellFormed_iff {p : Program} {id : DefId} {q : Query}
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
    WellFormedV2 (entryProgForBody p id) q ↔ noProvenance q (n * 8) := by
  constructor
  · intro hw aid off alloc hArgs hFind
    cases q with
    | mk args cm =>
      let ⟨aid', off', rest, alloc', hv, hr, hf, hl, hb, _, _, hRef, hs⟩ :=
        arguments (req := .shared) (other := []) h hLen hSize rfl hValid
      dsimp only at hArgs hFind
      rw [checkArgsMatchV2_nil_iff.mp hr] at hv
      rw [hArgs] at hv hValid hw
      injection hv with hp _
      injection hp with hptr
      injection hptr with ha ho _
      injection ha with ha'
      subst ha'
      subst ho
      change findAllocation aid cm.allocations = some alloc' at hf
      rw [hFind] at hf
      injection hf with halloc
      subst halloc
      cases hProv : anyByteHasProv
          ((alloc.bytes.drop off.toNat).take (n * 8)) with
      | false => rfl
      | true =>
        have hInit := initStateV2_ok_of_admitted (p := entryProgForBody p id)
          hBody hAdm hValid
        have hPrefix := load_prefix (p := entryProgForBody p id)
          (fun _ _ => True) hBody hLen hRef hs
        have hRead := load_unsupported (m := entryMemoryWithCaller cm)
          (off := off) h hFind hl hb hProv
        exact False.elim (hw.2 .unsupported (by
          unfold ReachesResultV2
          rw [hInit]
          exact ⟨_, reachable_prefix hPrefix, load_fault hBody h hRead⟩))
  · intro hp
    let ⟨_, _, _, _, _, _, _, _, result⟩ :=
      load_body hBody hAdm h hLen hSize hValid hp
    exact result.wellFormed

end Anneal.MirWp.Unaligned

end
