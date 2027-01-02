-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Generic.MemFrameExt
public import Anneal.MiriTreeBorrows.Entry
public import Anneal.MiriTreeBorrows.Steps
public import Anneal.MirWp.V2StepShield

public section

/-! Panics that abort. -/

namespace Anneal.MiriTreeBorrows.Panic

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Generic
open Anneal.MiriTreeBorrows Anneal.MiriTreeBorrows.Script
open Anneal.MiriTreeBorrows.Steps

private theorem miri_find (aid : AllocId) : ∀ allocs : List Allocation,
    miriFindAllocation aid allocs = findAllocation aid allocs
  | [] => rfl
  | _ :: allocs => by
    unfold miriFindAllocation findAllocation
    rw [miri_find aid allocs]

/-- A panic with a message, which is a constant with an allocation of its own,
aborts if the run did nothing before that its caller did not allow. It changes
no tree of the other allocations. For a run that is not watched, the machine
does not ask `hkept`. It is easy to prove then: `mayBreakRefs` is `false`. -/
theorem aborts [runs : RunWatch] {p : Program} {progMeta : TbProgramMeta}
    {body : Body} {bb : BasicBlock} {f : FrameTb} {rest : List FrameTb}
    {s : StateTb}
    {spans : List Span} {root : AllocId → Nat} {tags : Nat → Nat}
    {F : List MiriFrameProtectors} {ops : List Op} {bytes : List RodataByte}
    {align off len : Nat} {d : LocalId} {old : Option Val}
    {unwind : UnwindAction} (h : Cursor p s f rest body bb)
    (hruns : Runs spans root tags s.tbState F ops)
    (hfid : miriFindFrame? s.nextFrameId F = none)
    (hroot : root s.mem.nextAllocId = 0) (hid : s.mem.nextAllocId ≠ 0)
    (hend : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx = none)
    (hlen : Nat.beq f.frame.stmtIdx bb.statements.length = true)
    (hterm : bb.terminator = .coreCall .panicAbort
      [.constant ⟨.ref .shared .str, .rodataRef bytes align off (some len)⟩]
      ⟨d, []⟩ none unwind)
    (hty : Trusted.MirSemantics.getElem? body.locals d = some .never)
    (hslot : Trusted.MirSemantics.getElem? f.frame.locals d =
      some (.immediate old))
    (hfacts : (lookupBodyTbMeta f.frame.defId body.tbMeta
      progMeta.bodyMeta).localFacts.isEmpty = true)
    (hhandler : p.hasLocalPanicHandler = false)
    (hstrategy : p.panicStrategy = .abort)
    (hunwind : (match unwind with
      | .cleanup _ => false
      | .continue_ | .unreachable | .terminate => true) = true)
    (hkept : ∀ s' : StateTb, s'.run = s.run → s'.callerMem = s.callerMem →
      (∀ id t, miriFindAllocTree? id s.tbState.allocTrees = some t →
        miriFindAllocTree? id s'.tbState.allocTrees = some t) →
      tbUsesKept p.vtables s' = true)
    (hconst : (!Nat.blt bytes.length isizeMaxBytes || !Nat.ble align 29 ||
      !Nat.blt off (Nat.pow 2 64)) = false := by rfl)
    (hlenlt : Nat.blt len (Nat.pow 2 64) = true := by rfl)
    (htotal : Nat.blt ((UInt64.ofNat len).toNat * 1) isizeMaxBytes = true :=
      by rfl)
    (hin : Nat.ble ((UInt64.ofNat off).toNat + (UInt64.ofNat len).toNat * 1)
      (bytes.map rodataByteToAllocByte).length = true := by rfl)
    (hinit : isSliceAllInit (((bytes.map rodataByteToAllocByte).drop
      (UInt64.ofNat off).toNat).take ((UInt64.ofNat len).toNat * 1)) = true :=
      by rfl)
    (hutf8 : (if Nat.beq (UInt64.ofNat len).toNat 0 then true else
      let sl := ((bytes.map rodataByteToAllocByte).drop
        (UInt64.ofNat off).toNat).take (UInt64.ofNat len).toNat
      if !Nat.beq sl.length (UInt64.ofNat len).toNat then false
      else match initBytes? sl with
        | none => false
        | some raw => validUtf8Bytes raw) = true := by rfl) :
    evalStepTbWith p progMeta 0 s =
      .done (.aborted (extractCallerMemory s.callerMem
        (allocRodataMemory s.mem (bytes.map rodataByteToAllocByte)
          align).1)) := by
  let aid := s.mem.nextAllocId
  let ro : Allocation := {
    allocId := aid, bytes := bytes.map rodataByteToAllocByte, alignLog2 := align
    mutability := .shared, live := true }
  let m1 : MemoryState :=
    { s.mem with
      nextAllocId := aid + 1, allocations := ro :: s.mem.allocations }
  let ptr : PtrVal := ⟨some aid, UInt64.ofNat off, .isize⟩
  let len64 : UInt64 := UInt64.ofNat len
  -- The message is a valid `&str`.
  have hfind : findAllocation aid m1.allocations = some ro := by
    change (if Nat.beq aid aid = true then some ro
      else findAllocation aid s.mem.allocations) = some ro
    rw [nat_beq_refl]
    rfl
  have halign : isAligned ro (UInt64.ofNat off).toNat 0 = true := by
    unfold isAligned
    have hmod : Nat.mod (UInt64.ofNat off).toNat (Nat.pow 2 0) = 0 :=
      Nat.mod_one _
    rw [hmod]
    rfl
  have hvalid : refValidInMem m1 .shared .str (.slicePtr ptr len64) =
      .ok () := by
    have hin : isInBounds ro (UInt64.ofNat off).toNat (len64.toNat * 1) =
        true := hin
    unfold refValidInMem sliceFromRawPartsCheck sliceRefRawCheck
    dsimp only [ptr, len64]
    rw [ite_bool_false (by rw [htotal]; rfl), hfind]
    dsimp only
    rw [ite_bool_false (by rw [hin, halign]; rfl),
      ite_bool_false (b := Mutability.beq .shared .mut &&
        Nat.blt 0 (len64.toNat * 1) &&
          !Mutability.beq ro.mutability .mut) rfl]
    dsimp only
    rw [ite_bool_false (by rw [hinit]; rfl)]
  have hutf8 : strSliceUtf8InMem m1 ptr len64 = true := by
    unfold strSliceUtf8InMem
    dsimp only [ptr, len64]
    cases hz : Nat.beq (UInt64.ofNat len).toNat 0 with
    | true => rfl
    | false =>
      rw [ite_bool_false rfl, hfind]
      rw [hz, ite_bool_false rfl] at hutf8
      exact hutf8
  have hop : evalOperandToSlotV2 body.locals f.frame.locals s.mem
      (.constant ⟨.ref .shared .str, .rodataRef bytes align off (some len)⟩) =
      .ok (.ref .shared .str, some (.slicePtr ptr len64), f.frame.locals,
        m1) := by
    unfold evalOperandToSlotV2 evalRodataRefConstV2
    dsimp only
    rw [ite_bool_false hconst]
    dsimp only [allocRodataMemory, MemoryState.reserveAllocId]
    rw [ite_bool_false (by rw [hlenlt]; rfl)]
    change (match refValidInMem m1 .shared .str (.slicePtr ptr len64) with
      | .error k => Except.error k
      | .ok () =>
        if !strSliceUtf8InMem m1 ptr len64 then
          Except.error FaultKind.unsupported
        else
          Except.ok (MirTy.ref Mutability.shared MirTy.str,
            some (Val.slicePtr ptr len64), f.frame.locals, m1)) = _
    rw [hvalid]
    dsimp only
    rw [ite_bool_false (by rw [hutf8]; rfl)]
  have hmessage : validatePanicAbortArgs m1
      [(.ref .shared .str, .slicePtr ptr len64)] = .ok () := by
    unfold validatePanicAbortArgs
    dsimp only
    rw [ite_bool_false (b := !IntWidth.beq ptr.width .isize) rfl, hvalid]
    dsimp only
    rw [ite_bool_false (by rw [hutf8]; rfl)]
  -- Its allocation gets a tree, and the panic reads it through a reborrow.
  let st1 := tbRegisterMissingAllocs { s with mem := m1 } m1.allocations
  have hst1 : st1 = { s with
      mem := m1
      nextTag := st1.nextTag
      tbState := ⟨s.tbState.frames, st1.tbState.allocTrees⟩
      allocRootTags := st1.allocRootTags } :=
    Entry.registered_state m1.allocations { s with mem := m1 }
  let ⟨r, hr, hlt, htree⟩ := Entry.registered (st := { s with mem := m1 })
    m1.allocations hfind (hruns.unknown aid hroot)
  have hmem1 : st1.mem = m1 := by rw [hst1]
  have hfid1 : st1.nextFrameId = s.nextFrameId := by rw [hst1]
  let tmeta := lookupBodyTbMeta f.frame.defId body.tbMeta progMeta.bodyMeta
  let ⟨tb1, tb2, tb3, tb4, h1, h2, h3, h4, hsame⟩ := hruns.constant
    (s := ⟨aid, (UInt64.ofNat off).toNat, len64.toNat⟩) (st' := st1.tbState)
    (n := st1.nextTag) (fid := s.nextFrameId)
    (implicit := tmeta.implicitWrites) (mem := m1) hid
    hroot (by rw [hst1]) hlt htree
    (by
      have h := Nat.le_of_ble_eq_true hin
      rw [Nat.mul_one] at h
      exact h) hfid ((miri_find _ _).trans hfind) rfl
  have hargs : evalArgOperandsTb body.locals f.frame.locals f.localTags s
      [.constant ⟨.ref .shared .str, .rodataRef bytes align off (some len)⟩] =
      .ok ([(.ref .shared .str, .slicePtr ptr len64)], [.ptrTag (some r)],
        f.frame.locals, f.localTags, st1) := by
    have htag : tbStampValFromRoots st1.allocRootTags (.slicePtr ptr len64) =
        .ptrTag (some r) := congrArg TbTagVal.ptrTag hr
    unfold evalArgOperandsTb evalOperandToSlotTb
    dsimp only
    rw [hop]
    dsimp only
    rw [show tbStampValFromRoots (tbRegisterMissingAllocs { s with mem := m1 }
      m1.allocations).allocRootTags (.slicePtr ptr len64) = .ptrTag (some r)
        from htag]
    rfl
  have hrecv : tbCoreRecvFacts tmeta
      [.constant ⟨.ref .shared .str, .rodataRef bytes align off (some len)⟩]
      [(.ref .shared .str, .slicePtr ptr len64)] =
        .ok { isFreeze := true } := by
    unfold tbCoreRecvFacts
    dsimp only
    rw [hfacts]
    rfl
  have hcall : tbBeginTransientSliceCall tmeta { isFreeze := true } st1
      (.ref .shared .str) (.slicePtr ptr len64) (.ptrTag (some r)) =
      .ok (st1.nextFrameId, { st1 with
        nextFrameId := st1.nextFrameId + 1
        nextTag := st1.nextTag + 1
        tbState := tb2 }, .ptrTag (some st1.nextTag)) := by
    rw [← hfid1] at h1 h2
    refine begin_call h1 (reborrow_ref (prot := some st1.nextFrameId)
      (st := { st1 with nextFrameId := st1.nextFrameId + 1, tbState := tb1 })
      (req := .shared) (s := ⟨aid, (UInt64.ofNat off).toNat, len64.toNat⟩)
      ⟨ptr, rfl, rfl, .inr ⟨len64, rfl, rfl⟩⟩ ?_)
    dsimp only
    rw [hmem1]
    exact h2
  have hread : tbAccessMem { st1 with
        nextFrameId := st1.nextFrameId + 1
        nextTag := st1.nextTag + 1
        tbState := tb2 } ptr.allocId
      (tbExtractPtrTag? (.ptrTag (some st1.nextTag))) ptr.offsetBytes.toNat
      len64.toNat .read = .ok { st1 with
        nextFrameId := st1.nextFrameId + 1
        nextTag := st1.nextTag + 1
        tbState := tb3 } := by
    dsimp only [ptr, tbExtractPtrTag?, tbAccessMem]
    rw [show miriPerformRangedAccess tb2 aid st1.nextTag
      (UInt64.ofNat off).toNat len64.toNat .read .visitChildrenOfAccessed =
        .ok tb3 from h3]
  -- The panic aborts.
  have hstep : evalStepTbWithState p progMeta 0 s = evalTerminatorTb p tmeta
      body bb f rest s p.panicStrategy p.hasLocalPanicHandler
      p.overflowChecks := by
    unfold evalStepTbWithState
    rw [h.frames]
    dsimp only
    rw [h.active]
    dsimp only
    rw [h.block]
    dsimp only
    rw [hend, hlen, hterm]
    rfl
  unfold evalStepTbWith
  rw [hstep]
  unfold evalTerminatorTb
  dsimp only
  rw [hterm]
  dsimp only
  rw [ite_false_of (by exact fun h => nomatch h), hty, hslot]
  dsimp only
  rw [hargs]
  dsimp only
  rw [hrecv]
  dsimp only
  rw [hcall]
  dsimp only
  rw [hread]
  dsimp only
  rw [hmem1, hfid1, h4]
  dsimp only
  rw [hmessage]
  dsimp only
  have hkept : tbUsesKept p.vtables { st1 with
      nextFrameId := s.nextFrameId + 1
      nextTag := st1.nextTag + 1
      tbState := tb4
      mem := m1 } = true := by
    refine hkept _ ?_ ?_ fun id t ht => ?_
    · rw [hst1]
    · rw [hst1]
    · refine (hsame id fun he => ?_).trans
        (Entry.registered_keep (st := { s with mem := m1 }) m1.allocations ht)
      have he : id = aid := he
      have hnone := hruns.unknown aid hroot
      rw [← he, ht] at hnone
      cases hnone
  unfold evalUnwindPanicTb tbEndRun
  rw [hhandler, hstrategy]
  cases unwind with
  | cleanup _ => cases hunwind
  | continue_ | unreachable | terminate =>
    cases runs with
    | mk watched => cases watched with
      | false =>
        rw [hst1]
        rfl
      | true =>
        dsimp only
        rw [hkept, hst1]
        rfl

/-- The allocations of a run have new ids. -/
theorem new_id {cm : CallerMemory} {id : AllocId}
    (h : (entryMemoryWithCaller cm).nextAllocId ≤ id) :
    Entry.rootOf (Entry.allocated cm (entryMemoryWithCaller cm)) id = 0 ∧
      id ≠ 0 := by
  refine ⟨Entry.no_root ?_, fun h0 => ?_⟩
  · cases hf : findAllocation id cm.allocations with
    | none => exact hf
    | some a =>
      exact absurd (Nat.le_trans (entryMemoryWithCaller_nextAllocId_ge_succ hf)
        h) (Nat.not_succ_le_self _)
  · have h2 : 2 ≤ Nat.max 2 (maxAllocAndProvId cm.allocations + 1) := by
      change 2 ≤ if 2 ≤ maxAllocAndProvId cm.allocations + 1 then _ else 2
      cases Nat.decLe 2 (maxAllocAndProvId cm.allocations + 1) with
      | isTrue h => exact h
      | isFalse _ => exact Nat.le_refl 2
    have h : Nat.max 2 (maxAllocAndProvId cm.allocations + 1) ≤ id := h
    rw [h0] at h
    cases Nat.le_trans h2 h

/-- The caller gets its memory back from a run that only creates
allocations. -/
theorem memory_same {cm : CallerMemory} {m : MemoryState}
    (h : validCallerMemory cm = true)
    (hm : MemFrameExt keepAll (entryMemoryWithCaller cm) m) :
    extractCallerMemory cm m = cm :=
  congrArg CallerMemory.mk (extractCallerAllocations_of_found _ _ fun a ha =>
    hm.frameEq _ _ rfl (find_of_valid h a ha))

/-- This also holds if it panics with a constant message. -/
theorem memory_kept {cm : CallerMemory} {m : MemoryState}
    {bytes : List AllocByte} {align : Nat} (h : validCallerMemory cm = true)
    (hm : MemFrameExt keepAll (entryMemoryWithCaller cm) m) :
    extractCallerMemory cm (allocRodataMemory m bytes align).1 = cm := by
  refine congrArg CallerMemory.mk
    (extractCallerAllocations_of_found _ _ fun a ha => ?_)
  have hne : m.nextAllocId ≠ a.allocId :=
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (entry_allocId_lt cm a ha) hm.nextLe)
  exact (findAllocation_cons_ne hne).trans
    (hm.frameEq _ _ rfl (find_of_valid h a ha))

end Anneal.MiriTreeBorrows.Panic

end
