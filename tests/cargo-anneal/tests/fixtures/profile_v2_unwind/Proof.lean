-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec
import Expected
import Lemmas
import Anneal.MirWp.V2UnwindShield

/-! For each function, a theorem follows its run step by step (`at_runs`,
`checked_runs`, and `pick_runs`). An assertion splits the run into two cases. If
it fails, a lemma of `Anneal.MirWp.V2UnwindShield` ends the run. If it holds,
the rest of the run can use the condition, as `pick` does for its unsafe
call. -/

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Lemmas

noncomputable abbrev prog (id : DefId) : Program :=
  entryProgForBody Captured.program id

/-- The state before statement `i` of block `b` of body `id`. -/
abbrev st (id : DefId) (b i : Nat) (l : List LocalSlot) (cm : CallerMemory)
    (m : MemoryState) : State :=
  stateV2 (frameV2 id b i l) cm m

/-- A run to an outcome that satisfies the contract verifies it. -/
theorem satisfies {p : Program} {q : Query} {c : SafeContractV2} {s : State}
    (hInit : initStateV2 p q = .ok s) (hRuns : RunsV2 p (c.post q) s) :
    SatisfiesPostV2 p q (c.post q) := by
  let ⟨_, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  exact (wellFormed_and_spec_of_execV2_base _ _ _ _ hExec).1

/-! ## `at` -/

/-- `_0 = copy (*_1)[_3]`. -/
theorem read_element {l : List LocalSlot} {m : MemoryState} {p : PtrVal}
    {len : UInt64} {i : BitVec 128} {aid : AllocId} {a : Allocation} {v : Val}
    (hSlot : Trusted.MirSemantics.getElem? l 1 = some (im (.slicePtr p len)))
    (hIndex : Trusted.MirSemantics.getElem? l 3 = some (im (usize i)))
    (hLt : i.toNat < len.toNat) (hAid : p.allocId = some aid)
    (hFind : findAllocation aid m.allocations = some a) (hLive : a.live = true)
    (hIn : p.offsetBytes.toNat + i.toNat < a.bytes.length)
    (hLoad : loadIndirectV2 m (.int .i8 false)
      ⟨aid, p.offsetBytes.toNat + i.toNat⟩ = .ok (some v)) :
    evalRvalueV2 Captured.body_0.locals l m (.int .i8 false)
        (.use (.copy ⟨1, [.deref, .index 3]⟩)) = .ok (v, l, m) := by
  have hRes : resolveIndexProjsV2 Captured.body_0.locals l m [.index 3] =
      .ok [.constantIndex i.toNat (i.toNat + 1) false] := by
    unfold resolveIndexProjsV2 readIndexLocalV2
    rw [hIndex]
    rfl
  have hBlt : Nat.ble (i.toNat + 1) len.toNat = true :=
    Nat.ble_eq_true_of_le hLt
  have hOff : constantIndexOffset len.toNat i.toNat (i.toNat + 1) false =
      .ok i.toNat := by
    change (if (!Nat.ble (i.toNat + 1) len.toNat) = true then
        Except.error FaultKind.undefined
      else if (!Nat.ble (i.toNat + 1) len.toNat) = true then
        Except.error FaultKind.undefined
      else Except.ok i.toNat) = _
    rw [hBlt]
    rfl
  have hAddr : sliceElemAddrV2 m (.int .i8 false) p len.toNat
      [.constantIndex i.toNat (i.toNat + 1) false] =
      .ok (.int .i8 false, aid, p.offsetBytes.toNat + i.toNat) := by
    change (match constantIndexOffset len.toNat i.toNat (i.toNat + 1) false with
      | .error k => Except.error k
      | .ok idx =>
        match p.allocId with
        | none => Except.error FaultKind.unsupported
        | some aid =>
          match findAllocation aid m.allocations with
          | none => Except.error FaultKind.undefined
          | some a =>
            if (!a.live || !isInBounds a (p.offsetBytes.toNat + idx * 1) 1 ||
                !isAligned a (p.offsetBytes.toNat + idx * 1) 0) = true then
              Except.error FaultKind.undefined
            else
              Except.ok (MirTy.int .i8 false, aid,
                p.offsetBytes.toNat + idx * 1 + 0)) = _
    rw [hOff]
    dsimp only
    rw [hAid]
    dsimp only
    rw [hFind]
    dsimp only
    rw [Nat.mul_one, hLive, in_bounds hIn, aligned_zero]
    rfl
  have hOp : evalOperandToSlotV2 Captured.body_0.locals l m
      (.copy ⟨1, [.deref, .index 3]⟩) =
      .ok (.int .i8 false, some v, l, m) := by
    unfold evalOperandToSlotV2 readPlaceV2
    dsimp only
    rw [hSlot]
    change (match resolveIndexProjsV2 Captured.body_0.locals l m
        [.index 3] with
      | .error k => Except.error k
      | .ok rest => readDerefProjectedV2 l m true (.slice (.int .i8 false))
          (im (.slicePtr p len)) rest) = _
    rw [hRes]
    change (match sliceElemAddrV2 m (.int .i8 false) p len.toNat
        [.constantIndex i.toNat (i.toNat + 1) false] with
      | .error k => Except.error k
      | .ok (leafTy, aid, off) =>
        match loadIndirectV2 m leafTy ⟨aid, off⟩ with
        | .error k => Except.error k
        | .ok optVal => Except.ok (leafTy, optVal, l, m)) = _
    rw [hAddr]
    dsimp only
    rw [hLoad]
  unfold evalRvalueV2
  dsimp only
  rw [hOp]
  rfl

theorem at_runs (cm : CallerMemory) (p : PtrVal) (len : UInt64)
    (i : BitVec 128) (hCM : validCallerMemory cm = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared
      (.slice (.int .i8 false)) (.slicePtr p len) = .ok ())
    (hT : truncateBits .isize i = i) :
    RunsV2 (prog 0)
      ((Spec.panicsUnless Spec.atOk).post ⟨[.slicePtr p len, usize i], cm⟩)
      (st 0 0 0 [N, im (.slicePtr p len), im (usize i), D, N, N] cm
        (entryMemoryWithCaller cm)) := by
  let v := im (.slicePtr p len)
  let x := im (usize i)
  let n := im (usize (lenBits len))
  let b := decide (Int.ofNat i.toNat < Int.ofNat (lenBits len).toNat)
  have hN : truncateBits .isize (lenBits len) = lenBits len :=
    truncateBits_idem _ _
  refine runsV2_step (s' := st 0 0 1 [N, v, x, N, N, N] cm _) rfl <|
    runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (check_usize hT) rfl rfl)) <|
    runsV2_step (s' := st 0 0 3 [N, v, x, x, n, N] cm _)
      (evalStepV2_assign_local rfl rfl rfl rfl (read_len rfl rfl hRef)
        (writePlaceDestV2_immediate_ok (check_usize hN) rfl rfl)) <|
    runsV2_step (s' := st 0 0 4 [N, v, x, x, n, im (.bool b)] cm _)
      (evalStepV2_assign_local rfl rfl rfl rfl
        (by
          change (match evalBinOp .lt (usize i) (usize (lenBits len)) with
            | .error k => Except.error k
            | .ok res => Except.ok (res, [N, v, x, x, n, N], _)) = _
          rw [lt_usize hT hN])
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
  cases hb : b with
  | true =>
    have hLt : i.toNat < len.toNat := by
      rw [← lenBits_toNat]
      exact Int.ofNat_lt.mp (of_decide_eq_true hb)
    let ⟨aid, a, byte, hAid, hFind, hLive, hIn, hC, hLoad⟩ := element hRef hLt
    exact runsV2_step (s' := st 0 1 0 [N, v, x, x, n, N] cm _)
        (evalStepV2_assert_ok rfl rfl rfl rfl rfl rfl) <|
      runsV2_step (s' := st 0 1 1 [im (u8 byte), v, x, x, n, N] cm _)
        (evalStepV2_assign_local rfl rfl rfl rfl
          (read_element rfl rfl hLt hAid hFind hLive hIn (hLoad _ hFind))
          (writePlaceDestV2_immediate_ok hC rfl rfl)) <|
      runsV2_step (s' := st 0 1 2 [im (u8 byte), v, x, D, n, N] cm _) rfl <|
      runsV2_done (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl) ⟨hLt, rfl⟩
  | false =>
    have hNot : ¬ i.toNat < len.toNat := by
      rw [← lenBits_toNat]
      exact fun h => absurd (Int.ofNat_lt.mpr h) (of_decide_eq_false hb)
    exact runsV2_done (out := .unwound cm)
      (((evalStepV2_assert_panic rfl rfl rfl rfl rfl rfl rfl).trans
        (evalUnwindPanicV2_root rfl rfl
          (deallocateFrameLocalsV2_of_noMemory rfl))).trans
        (by rw [extractReturnMemoryV2_entry_eq _ hCM])) ⟨rfl, hNot, rfl⟩

/-! ## `checked` -/

theorem checked_runs (cm : CallerMemory) (n : BitVec 128)
    (hCM : validCallerMemory cm = true) (hT : truncateBits .isize n = n) :
    RunsV2 (prog 1) ((Spec.panicsUnless Spec.checkedOk).post ⟨[usize n], cm⟩)
      (st 1 0 0 [U, im (usize n), D, D, D, D] cm
        (entryMemoryWithCaller cm)) := by
  have hC := check_usize hT
  let x := im (usize n)
  let b := decide (Int.ofNat n.toNat < Int.ofNat 8192)
  refine runsV2_step (s' := st 1 0 1 [U, x, U, D, D, D] cm _) rfl <|
    runsV2_step (s' := st 1 0 2 [U, x, U, N, D, D] cm _) rfl <|
    runsV2_step (s' := st 1 0 3 [U, x, U, N, N, D] cm _) rfl <|
    runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok hC rfl rfl)) <|
    runsV2_step (s' := st 1 0 5 [U, x, U, im (.bool b), N, D] cm _)
      (evalStepV2_assign_local rfl rfl rfl rfl
        (by
          change (match evalBinOp .lt (usize n) (usize 8192#128) with
            | .error k => Except.error k
            | .ok res => Except.ok (res, [U, x, U, N, N, D], _)) = _
          rw [lt_usize hT rfl])
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
  cases hb : b with
  | true =>
    have hLt : n.toNat < 8192 := Int.ofNat_lt.mp (of_decide_eq_true hb)
    exact runsV2_step (s' := st 1 1 0 [U, x, U, N, N, D] cm _) rfl <|
      runsV2_step (s' := st 1 1 1 [U, x, U, N, D, D] cm _) rfl <|
      runsV2_step (s' := st 1 1 2 [U, x, U, N, D, D] cm _) rfl <|
      runsV2_step (s' := st 1 1 3 [U, x, U, D, D, D] cm _) rfl <|
      runsV2_step (s' := st 1 1 4 [U, x, D, D, D, D] cm _) rfl <|
      runsV2_step (s' := st 1 1 5 [U, x, D, D, D, D] cm _) rfl <|
      runsV2_done (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl) ⟨hLt, rfl⟩
  | false =>
    have hNot : ¬ n.toNat < 8192 :=
      fun h => absurd (Int.ofNat_lt.mpr h) (of_decide_eq_false hb)
    exact runsV2_step (s' := st 1 2 0 [U, x, U, N, N, D] cm _) rfl <|
      runsV2_step (s' := st 1 2 1 [U, x, U, N, D, D] cm _) rfl <|
      runsV2_step (s' := st 1 2 2 [U, x, U, N, D, N] cm _) rfl <|
      runsV2_done (evalStepV2_panicMessage_entry_ok hCM rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl) ⟨rfl, hNot, rfl⟩

/-! ## `pick` -/

/-- The first allocation of a run. -/
noncomputable abbrev new (cm : CallerMemory) : AllocId :=
  (entryMemoryWithCaller cm).nextAllocId

/-- The memory of `pick` with the bytes `x` and `y` of `i` and `other`. -/
noncomputable abbrev mem (cm : CallerMemory) (x y : List AllocByte) :
    MemoryState :=
  { entryMemoryWithCaller cm with
    nextAllocId := new cm + 1 + 1
    allocations := (cm.allocations ++ [cell (new cm) x]) ++
      [cell (new cm + 1) y] }

/-- The locals of `pick`: `a` has the ones from 4 to 12, `b` from 23 to 27,
`c` from 31 to 33, and `d` the last two. -/
abbrev slots (r v i o : LocalSlot) (a b c d : List LocalSlot) :
    List LocalSlot :=
  r :: v :: i :: o :: (a ++ N :: U :: N :: U :: U :: U :: U :: U :: U :: U ::
    (b ++ N :: N :: U :: (c ++ d)))

abbrev D3 : List LocalSlot := [D, D, D]
abbrev D5 : List LocalSlot := [D, D, D, D, D]

theorem pick_borrows (cm : CallerMemory) (v : LocalSlot)
    (i o : BitVec 128) (x y : List AllocByte) (hx : Encodes i x)
    (hy : Encodes o y) (post : TerminalOut → Prop)
    (hRest : RunsV2 (prog 2) post (st 2 0 6 (slots N v
      (.indirect ⟨new cm, 0⟩) (.indirect ⟨new cm + 1, 0⟩)
      [U, N, im (ref (new cm)), im (ref (new cm + 1)), D, D, D, D, D] D5 D3
      [N, N]) cm (mem cm x y))) :
    RunsV2 (prog 2) post (st 2 0 0 (slots N v (im (usize i)) (im (usize o))
      [D, D, D, D, D, D, D, D, D] D5 D3 [N, N]) cm
      (entryMemoryWithCaller cm)) := by
  have hNew : ∀ a, a ∈ (cm.allocations ++ [cell (new cm) x]) →
      a.allocId < new cm + 1 := by
    intro a ha
    cases List.mem_append.mp ha with
    | inl h => exact Nat.lt_succ_of_lt (entry_allocId_lt cm a h)
    | inr h =>
      cases h with
      | head _ => exact Nat.lt_succ_self _
      | tail _ h => cases h
  refine runsV2_step (s' := st 2 0 1 (slots N v (im (usize i)) (im (usize o))
      [U, D, D, D, D, D, D, D, D] D5 D3 [N, N]) cm _) rfl <|
    runsV2_step (s' := st 2 0 2 (slots N v (im (usize i)) (im (usize o))
      [U, N, D, D, D, D, D, D, D] D5 D3 [N, N]) cm _) rfl <|
    runsV2_step (s' := st 2 0 3 (slots N v (im (usize i)) (im (usize o))
      [U, N, N, D, D, D, D, D, D] D5 D3 [N, N]) cm _) rfl <|
    runsV2_step (s' := st 2 0 4 (slots N v (.indirect ⟨new cm, 0⟩)
      (im (usize o)) [U, N, im (ref (new cm)), D, D, D, D, D, D] D5 D3
      [N, N]) cm _)
      (evalStepV2_assign_local rfl rfl rfl rfl
        (borrow hx (entry_allocId_lt cm) rfl rfl rfl)
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
    runsV2_step (s' := st 2 0 5 (slots N v (.indirect ⟨new cm, 0⟩)
      (im (usize o)) [U, N, im (ref (new cm)), N, D, D, D, D, D] D5 D3
      [N, N]) cm _) rfl <|
    runsV2_step
      (evalStepV2_assign_local rfl rfl rfl rfl (borrow hy hNew rfl rfl rfl)
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) hRest

theorem find_i (cm : CallerMemory) (x y : List AllocByte) :
    findAllocation (new cm) (mem cm x y).allocations =
      some (cell (new cm) x) :=
  findAllocation_append_left
    (find_middle (x := cell (new cm) x)
      (fun a ha => Nat.ne_of_lt (entry_allocId_lt cm a ha)))

theorem find_other (cm : CallerMemory) (x y : List AllocByte) :
    findAllocation (new cm + 1) (mem cm x y).allocations =
      some (cell (new cm + 1) y) := by
  refine find_middle (x := cell (new cm + 1) y) (fun a ha => ?_)
  cases List.mem_append.mp ha with
  | inl h => exact Nat.ne_of_lt (Nat.lt_succ_of_lt (entry_allocId_lt cm a h))
  | inr h =>
    cases h with
    | head _ => exact Nat.ne_of_lt (Nat.lt_succ_self _)
    | tail _ h => cases h

/-- A panic of `pick` frees `i` and `other`, and the caller does not see its
message. -/
theorem pick_unwinds {cm : CallerMemory} (hCM : validCallerMemory cm = true)
    {x y : List AllocByte} {b k : Nat} {l : List LocalSlot}
    {bytes : List RodataByte} {align : Nat}
    (hFree : ∀ m, deallocateFrameLocalsV2 m l =
      (match deallocateStack m ⟨new cm, 0⟩ with
        | .error e => .error e
        | .ok m1 =>
          match deallocateStack m1 ⟨new cm + 1, 0⟩ with
          | .error e => .error e
          | .ok m2 => .ok m2)) :
    evalUnwindPanicV2 (prog 2) Captured.body_2 (frameV2 2 b k l) []
      (messageMemoryV2 (mem cm x y) bytes align) cm .continue_ =
      .done (.unwound cm) := by
  let dead (c : Allocation) : Allocation := { c with live := false }
  let msg : Allocation := {
    allocId := new cm + 1 + 1, bytes := bytes.map rodataByteToAllocByte
    alignLog2 := align, mutability := .shared, live := true }
  have hOld : ∀ a, a ∈ msg :: cm.allocations →
      a.allocId ≠ new cm ∧ a.allocId ≠ new cm + 1 := by
    intro a ha
    cases ha with
    | head _ =>
      exact ⟨Nat.ne_of_gt (Nat.lt_succ_of_lt (Nat.lt_succ_self _)),
        Nat.ne_of_gt (Nat.lt_succ_self _)⟩
    | tail _ h =>
      have hLt := entry_allocId_lt cm a h
      exact ⟨Nat.ne_of_lt hLt, Nat.ne_of_lt (Nat.lt_succ_of_lt hLt)⟩
  have h1 := free (m := messageMemoryV2 (mem cm x y) bytes align)
    (id := new cm) (bytes := x) (before := msg :: cm.allocations)
    (after := [cell (new cm + 1) y])
    (congrArg (msg :: ·) (List.append_assoc _ _ _)) (fun a ha => (hOld a ha).1)
  have h2 := free (m := { messageMemoryV2 (mem cm x y) bytes align with
      allocations := (msg :: cm.allocations) ++
        dead (cell (new cm) x) :: [cell (new cm + 1) y] })
    (id := new cm + 1) (bytes := y)
    (before := (msg :: cm.allocations) ++ [dead (cell (new cm) x)])
    (after := [])
    (List.append_assoc (msg :: cm.allocations) [dead (cell (new cm) x)] _).symm
    (fun a ha => by
      cases List.mem_append.mp ha with
      | inl h => exact (hOld a h).2
      | inr h =>
        cases h with
        | head _ => exact Nat.ne_of_lt (Nat.lt_succ_self _)
        | tail _ h => cases h)
  rw [evalUnwindPanicV2_root rfl rfl (by
    rw [hFree, h1]
    dsimp only
    rw [h2])]
  have hSame := extractReturnMemoryV2_message (m := { mem cm x y with
      allocations := cm.allocations ++
        [dead (cell (new cm) x), dead (cell (new cm + 1) y)] })
    (bytes := bytes) (align := align) hCM
    (fun a ha => Nat.lt_succ_of_lt (Nat.lt_succ_of_lt
      (entry_allocId_lt cm a ha))) rfl rfl
  rw [List.append_assoc]
  exact congrArg (fun m => StepResult.done (TerminalOut.unwound m)) hSame

theorem slice_in_mem {cm : CallerMemory} {x y : List AllocByte} {p : PtrVal}
    {len : UInt64}
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared
      (.slice (.int .i8 false)) (.slicePtr p len) = .ok ()) :
    refValidInMem (mem cm x y) .shared (.slice (.int .i8 false))
      (.slicePtr p len) = .ok () := by
  have hCheck := sliceCheck_of_refValidInMem hRef
  have hSame : sliceFromRawPartsCheck (mem cm x y) false 1 0 p len =
      sliceFromRawPartsCheck (entryMemoryWithCaller cm) false 1 0 p len := by
    unfold sliceFromRawPartsCheck sliceRefRawCheck
    cases hAid : p.allocId with
    | none => rfl
    | some aid =>
      let ⟨a, hFind, _⟩ :=
        (sliceFromRawPartsCheck_u8_inv hCheck).2.2.2 aid hAid
      dsimp only
      rw [show findAllocation aid (mem cm x y).allocations = some a from
        findAllocation_append_left (findAllocation_append_left hFind), hFind]
  exact refValidInMem_of_sliceCheck (hSame.trans hCheck)

/-- The caller does not see `i` and `other` when `pick` returns. -/
theorem pick_returns {cm : CallerMemory} (hCM : validCallerMemory cm = true)
    {x y : List AllocByte} {l : List LocalSlot}
    (hOwned : frameLocalAllocIds l = [new cm, new cm + 1]) :
    extractReturnMemoryV2 cm (mem cm x y) l = cm := by
  have hMem : mem cm x y = ⟨new cm + 1 + 1, cm.allocations ++
      [cell (new cm) x, cell (new cm + 1) y], []⟩ :=
    congrArg (fun a => MemoryState.mk (new cm + 1 + 1) a [])
      (List.append_assoc _ _ _)
  rw [hMem, extractReturnMemoryV2_append hCM, hOwned,
    calleeLiveAllocations_nil_of_sub_or_frame (fun a ha => .inr (by
      cases ha with
      | head _ => exact .head _
      | tail _ h =>
        cases h with
        | head _ => exact .tail _ (.head _)
        | tail _ h => cases h)), List.append_nil]

theorem pick_runs (cm : CallerMemory) (p : PtrVal) (len : UInt64)
    (i o : BitVec 128) (hCM : validCallerMemory cm = true)
    (hW : p.width = .isize)
    (hEntry : refValidInMem (entryMemoryWithCaller cm) .shared
      (.slice (.int .i8 false)) (.slicePtr p len) = .ok ())
    (hi : truncateBits .isize i = i) (ho : truncateBits .isize o = o) :
    RunsV2 (prog 2) ((Spec.panicsUnless Spec.pickOk).post
        ⟨[.slicePtr p len, usize i, usize o], cm⟩)
      (st 2 0 0 (slots N (im (.slicePtr p len)) (im (usize i)) (im (usize o))
        [D, D, D, D, D, D, D, D, D] D5 D3 [N, N]) cm
        (entryMemoryWithCaller cm)) := by
  have hV : checkValV2 (.slicePtr p len)
      (.ref .shared (.slice (.int .i8 false))) = true := by
    cases p; cases hW; rfl
  let ⟨x, hx⟩ := encodes hi
  let ⟨y, hy⟩ := encodes ho
  refine pick_borrows cm _ i o x y hx hy _ ?_
  have hRef : refValidInMem (mem cm x y) .shared (.slice (.int .i8 false))
      (.slicePtr p len) = .ok () := slice_in_mem hEntry
  have hLoadI := load_cell hx (find_i cm x y)
  have hLoadO := load_cell hy (find_other cm x y)
  -- The state before statement `k` of block `b`.
  let s (b k : Nat) (r : LocalSlot) (l4 l23 l31 last : List LocalSlot) :=
    st 2 b k (slots r (im (.slicePtr p len)) (.indirect ⟨new cm, 0⟩)
      (.indirect ⟨new cm + 1, 0⟩) l4 l23 l31 last) cm (mem cm x y)
  let ri := im (ref (new cm))
  let ro := im (ref (new cm + 1))
  let t := im (.tuple [ref (new cm), ref (new cm + 1)])
  let xi := im (usize i)
  let xo := im (usize o)
  let same := decide (Int.ofNat i.toNat = Int.ofNat o.toNat)
  refine runsV2_step (s' := s 0 7 N [U, t, N, N, D, D, D, D, D] D5 D3 [N, N])
      rfl <|
    runsV2_step (s' := s 0 8 N [U, t, N, D, D, D, D, D, D] D5 D3 [N, N])
      rfl <|
    runsV2_step (s' := s 0 9 N [U, t, D, D, D, D, D, D, D] D5 D3 [N, N])
      rfl <|
    runsV2_step (s' := s 0 10 N [U, t, D, D, D, D, D, D, D] D5 D3 [N, N])
      rfl <|
    runsV2_step (s' := s 0 11 N [U, t, D, D, N, D, D, D, D] D5 D3 [N, N])
      rfl <|
    runsV2_step (s' := s 0 12 N [U, t, D, D, ri, D, D, D, D] D5 D3 [N, N])
      (evalStepV2_assign_local rfl rfl rfl rfl
        (by
          change (if (!refsValidInMem (mem cm x y)
              (.ref .shared (.int .isize false)) (ref (new cm))) = true then
            Except.error FaultKind.undefined else Except.ok _) = _
          rw [refsValidInMem_of_refValid (ref_valid hx (find_i cm x y))]
          rfl)
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
    runsV2_step (s' := s 0 13 N [U, t, D, D, ri, N, D, D, D] D5 D3 [N, N])
      rfl <|
    runsV2_step (s' := s 0 14 N [U, t, D, D, ri, ro, D, D, D] D5 D3 [N, N])
      (evalStepV2_assign_local rfl rfl rfl rfl
        (by
          change (if (!refsValidInMem (mem cm x y)
              (.ref .shared (.int .isize false)) (ref (new cm + 1))) = true then
            Except.error FaultKind.undefined else Except.ok _) = _
          rw [refsValidInMem_of_refValid (ref_valid hy (find_other cm x y))]
          rfl)
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
    runsV2_step (s' := s 0 15 N [U, t, D, D, ri, ro, N, D, D] D5 D3 [N, N])
      rfl <|
    runsV2_step (s' := s 0 16 N [U, t, D, D, ri, ro, N, N, D] D5 D3 [N, N])
      rfl <|
    runsV2_step (s' := s 0 17 N [U, t, D, D, ri, ro, N, xi, D] D5 D3 [N, N])
      (evalStepV2_assign_local rfl rfl rfl rfl (read_ref rfl rfl hLoadI)
        (writePlaceDestV2_immediate_ok (check_usize hi) rfl rfl)) <|
    runsV2_step (s' := s 0 18 N [U, t, D, D, ri, ro, N, xi, N] D5 D3 [N, N])
      rfl <|
    runsV2_step (s' := s 0 19 N [U, t, D, D, ri, ro, N, xi, xo] D5 D3 [N, N])
      (evalStepV2_assign_local rfl rfl rfl rfl (read_ref rfl rfl hLoadO)
        (writePlaceDestV2_immediate_ok (check_usize ho) rfl rfl)) <|
    runsV2_step (s' := s 0 20 N [U, t, D, D, ri, ro, im (.bool same), N, N]
      D5 D3 [N, N])
      (evalStepV2_assign_local rfl rfl rfl rfl
        (by
          change (match evalBinOp .eq (usize i) (usize o) with
            | .error e => Except.error e
            | .ok v => Except.ok (v, _, _)) = _
          rw [eq_usize hi ho])
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
  cases hSame : same with
  | true =>
    have hEq : i.toNat = o.toNat := Int.ofNat.inj (of_decide_eq_true hSame)
    exact runsV2_step (s' := s 1 0 N [U, t, D, D, ri, ro, N, N, N] D5 D3
        [N, N]) rfl <|
      runsV2_step (s' := s 1 1 N [U, t, D, D, ri, ro, N, N, D] D5 D3 [N, N])
        rfl <|
      runsV2_step (s' := s 1 2 N [U, t, D, D, ri, ro, N, D, D] D5 D3 [N, N])
        rfl <|
      runsV2_step (s' := s 1 3 N [U, t, D, D, ri, ro, N, D, D] D5 D3 [xi, N])
        (evalStepV2_assign_local rfl rfl rfl rfl (read_ref rfl rfl hLoadI)
          (writePlaceDestV2_immediate_ok (check_usize hi) rfl rfl)) <|
      runsV2_step (s' := s 1 4 N [U, t, D, D, ri, ro, N, D, D] D5 D3 [xi, xo])
        (evalStepV2_assign_local rfl rfl rfl rfl (read_ref rfl rfl hLoadO)
          (writePlaceDestV2_immediate_ok (check_usize ho) rfl rfl)) <|
      runsV2_done (out := .unwound cm)
        ((evalStepV2_panicMessage_panic rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl).trans (pick_unwinds hCM (fun _ => rfl)))
        ⟨rfl, fun h => h.1 hEq, rfl⟩
  | false =>
    have hNe : i.toNat ≠ o.toNat :=
      fun h => of_decide_eq_false hSame (congrArg Int.ofNat h)
    let v := im (.slicePtr p len)
    let n := im (usize (lenBits len))
    let less := decide (Int.ofNat i.toNat < Int.ofNat (lenBits len).toNat)
    have hN : truncateBits .isize (lenBits len) = lenBits len :=
      truncateBits_idem _ _
    -- The locals of the first assertion are gone.
    let D9 : List LocalSlot := [D, D, D, D, D, D, D, D, D]
    refine runsV2_step (s' := s 3 0 N [U, t, D, D, ri, ro, N, N, N] D5 D3
        [N, N]) rfl <|
      runsV2_step (s' := s 3 1 N [U, t, D, D, ri, ro, N, N, D] D5 D3 [N, N])
        rfl <|
      runsV2_step (s' := s 3 2 N [U, t, D, D, ri, ro, N, D, D] D5 D3 [N, N])
        rfl <|
      runsV2_step (s' := s 3 3 N [U, t, D, D, ri, ro, N, D, D] D5 D3 [N, N])
        rfl <|
      runsV2_step (s' := s 3 4 N [U, t, D, D, ri, ro, D, D, D] D5 D3 [N, N])
        rfl <|
      runsV2_step (s' := s 3 5 N [U, t, D, D, ri, D, D, D, D] D5 D3 [N, N])
        rfl <|
      runsV2_step (s' := s 3 6 N [U, t, D, D, D, D, D, D, D] D5 D3 [N, N])
        rfl <|
      runsV2_step (s' := s 3 7 N [U, D, D, D, D, D, D, D, D] D5 D3 [N, N])
        rfl <|
      runsV2_step (s' := s 3 8 N D9 D5 D3 [N, N]) rfl <|
      runsV2_step (s' := s 3 9 N D9 [U, D, D, D, D] D3 [N, N]) rfl <|
      runsV2_step (s' := s 3 10 N D9 [U, N, D, D, D] D3 [N, N]) rfl <|
      runsV2_step (s' := s 3 11 N D9 [U, N, N, D, D] D3 [N, N]) rfl <|
      runsV2_step (s' := s 3 12 N D9 [U, N, xi, D, D] D3 [N, N])
        (evalStepV2_assign_local rfl rfl rfl rfl (read_cell rfl rfl hLoadI)
          (writePlaceDestV2_immediate_ok (check_usize hi) rfl rfl)) <|
      runsV2_step (s' := s 3 13 N D9 [U, N, xi, N, D] D3 [N, N]) rfl <|
      runsV2_step (s' := s 3 14 N D9 [U, N, xi, N, N] D3 [N, N]) rfl <|
      runsV2_step (s' := s 3 15 N D9 [U, N, xi, N, v] D3 [N, N])
        (evalStepV2_assign_local rfl rfl rfl rfl
          (evalRvalueV2_ref_deref_ok rfl rfl rfl hRef)
          (writePlaceDestV2_immediate_ok hV rfl rfl)) <|
      runsV2_step (s' := s 4 0 N D9 [U, N, xi, n, N] D3 [N, N])
        (evalStepV2_coreCall_contract_ok rfl rfl rfl rfl rfl rfl rfl rfl
          (call_len hRef)
          (writePlaceV2_immediate_ok (check_usize hN) rfl rfl)) <|
      runsV2_step (s' := s 4 1 N D9 [U, N, xi, n, D] D3 [N, N]) rfl <|
      runsV2_step (s' := s 4 2 N D9 [U, im (.bool less), N, N, D] D3 [N, N])
        (evalStepV2_assign_local rfl rfl rfl rfl
          (by
            change (match evalBinOp .lt (usize i) (usize (lenBits len)) with
              | .error e => Except.error e
              | .ok v => Except.ok (v, _, _)) = _
            rw [lt_usize hi hN])
          (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    cases hLess : less with
    | false =>
      have hNot : ¬ i.toNat < len.toNat := by
        rw [← lenBits_toNat]
        exact fun h => absurd (Int.ofNat_lt.mpr h) (of_decide_eq_false hLess)
      exact runsV2_step (s' := s 6 0 N D9 [U, N, N, N, D] D3 [N, N]) rfl <|
        runsV2_done (out := .unwound cm)
          ((evalStepV2_panicMessage_panic rfl rfl rfl rfl rfl rfl rfl rfl rfl
            rfl).trans (pick_unwinds hCM (fun _ => rfl)))
          ⟨rfl, fun h => hNot h.2, rfl⟩
    | true =>
      have hLt : i.toNat < len.toNat := by
        rw [← lenBits_toNat]
        exact Int.ofNat_lt.mp (of_decide_eq_true hLess)
      let ⟨aid, a, byte, hAid, hEntryFind, hLive, hIn, hC, hLoad⟩ :=
        element hEntry hLt
      have hFind : findAllocation aid (mem cm x y).allocations = some a :=
        findAllocation_append_left (findAllocation_append_left hEntryFind)
      have hOffset : (UInt64.ofNat
          (p.offsetBytes.toNat + i.toNat)).toNat =
          p.offsetBytes.toNat + i.toNat :=
        Nat.mod_eq_of_lt (Nat.lt_trans hIn
          (entryMemoryWithCaller_bytes_lt cm hCM hEntryFind))
      let q : PtrVal := { p with
        offsetBytes := UInt64.ofNat (p.offsetBytes.toNat + i.toNat) }
      let e := im (.ptr q)
      have hQ : q = ⟨some aid, UInt64.ofNat (p.offsetBytes.toNat + i.toNat),
          .isize⟩ := by
        cases p; cases hW; cases hAid; rfl
      have hE : checkValV2 (.ptr q) (.ref .shared (.int .i8 false)) = true := by
        rw [hQ]; rfl
      refine runsV2_step (s' := s 5 0 N D9 [U, N, N, N, D] D3 [N, N]) rfl <|
        runsV2_step (s' := s 5 1 N D9 [U, N, N, D, D] D3 [N, N]) rfl <|
        runsV2_step (s' := s 5 2 N D9 [U, N, D, D, D] D3 [N, N]) rfl <|
        runsV2_step (s' := s 5 3 N D9 [U, N, D, D, D] D3 [N, N]) rfl <|
        runsV2_step (s' := s 5 4 N D9 [U, D, D, D, D] D3 [N, N]) rfl <|
        runsV2_step (s' := s 5 5 N D9 D5 D3 [N, N]) rfl <|
        runsV2_step (s' := s 5 6 N D9 D5 [N, D, D] [N, N]) rfl <|
        runsV2_step (s' := s 5 7 N D9 D5 [N, N, D] [N, N]) rfl <|
        runsV2_step (s' := s 5 8 N D9 D5 [N, v, D] [N, N])
          (evalStepV2_assign_local rfl rfl rfl rfl
            (evalRvalueV2_ref_deref_ok rfl rfl rfl hRef)
            (writePlaceDestV2_immediate_ok hV rfl rfl)) <|
        runsV2_step (s' := s 5 9 N D9 D5 [N, v, N] [N, N]) rfl <|
        runsV2_step (s' := s 5 10 N D9 D5 [N, v, xi] [N, N])
          (evalStepV2_assign_local rfl rfl rfl rfl (read_cell rfl rfl hLoadI)
            (writePlaceDestV2_immediate_ok (check_usize hi) rfl rfl)) <|
        runsV2_step (s' := s 8 0 N D9 D5 [e, N, N] [N, N])
          (evalStepV2_coreCall_contract_ok rfl rfl rfl rfl rfl rfl rfl rfl
            (call_get hRef hi hLt hAid hFind hLive hIn)
            (writePlaceV2_immediate_ok hE rfl rfl)) <|
        runsV2_step (s' := s 8 1 N D9 D5 [e, N, D] [N, N]) rfl <|
        runsV2_step (s' := s 8 2 N D9 D5 [e, D, D] [N, N]) rfl <|
        runsV2_step (s' := s 8 3 (im (u8 byte)) D9 D5 [e, D, D] [N, N])
          (evalStepV2_assign_local rfl rfl rfl rfl
            (read_ref rfl (congrArg (fun q => some (im (.ptr q))) hQ)
              (by rw [hOffset]; exact hLoad _ hFind))
            (writePlaceDestV2_immediate_ok hC rfl rfl)) <|
        runsV2_step (s' := s 8 4 (im (u8 byte)) D9 D5 D3 [N, N]) rfl <|
        runsV2_done
          (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
          ⟨⟨hNe, hLt⟩, pick_returns hCM rfl⟩

/-! ## The claim -/

theorem usize_arg {v : Val} (h : checkValV2 v (.int .isize false) = true) :
    ∃ bits, v = usize bits ∧ truncateBits .isize bits = bits := by
  let ⟨bits, hv, _⟩ := checkValV2_isize_inv h
  subst hv
  let ⟨_, hEq, hT⟩ := checkVal_int_iff.mp h
  cases hEq
  exact ⟨bits, rfl, hT⟩

/-- The first argument of a valid query is a valid `&[u8]`. -/
theorem slice_arg {m : MemoryState} {p : PtrVal} {len : UInt64}
    {tys : List MirTy} {vs : List Val}
    (h : refsValidInMemList m (.ref .shared (.slice (.int .i8 false)) :: tys)
      (.slicePtr p len :: vs) = true) :
    refValidInMem m .shared (.slice (.int .i8 false)) (.slicePtr p len) =
      .ok () := by
  have h1 : refsValidInMem m (.ref .shared (.slice (.int .i8 false)))
      (.slicePtr p len) = true := V2Memory.Internal.bool_and_left h
  change (match refValidInMem m .shared (.slice (.int .i8 false))
      (.slicePtr p len) with
    | .ok () => true
    | .error _ => false) = true at h1
  cases hR : refValidInMem m .shared (.slice (.int .i8 false))
      (.slicePtr p len) with
  | error _ => rw [hR] at h1; cases h1
  | ok _ => rfl

theorem init {id : DefId} {body : Body} {q : Query}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies id =
      some body)
    (hAdm : BodyStaticAdmittedV2 Captured.program body = true)
    (hValid : ValidEntryArgsV2 body q)
    (hNoRaw : tyListHasRawPtrV2
      ((body.locals.drop 1).take body.argumentCount) = false) :
    initStateV2 (prog id) q = .ok (st id 0 0
      (initLocalsLoop body q.args 0 body.locals) q.callerMem
      (entryMemoryWithCaller q.callerMem)) :=
  BodyCtx.initStateV2_ok_frameV2
    { program := Captured.program, defId := id, body := body } hBody hAdm
    hValid hNoRaw

theorem at_correct : BodySatisfiesSafeContractV2 Captured.program 0
    Captured.body_0 (Spec.panicsUnless Spec.atOk) := by
  refine ⟨rfl, by rfl, fun q hValid _ => ?_⟩
  let ⟨v, vs, hArgs, hv, hvs⟩ := checkArgsMatchV2_cons_iff.mp hValid.2.1
  let ⟨w, hArgs1, hw⟩ := checkArgsMatchV2_singleton_inv hvs
  let ⟨p, len, hP, _⟩ := checkValV2_slice_u8_inv hv
  let ⟨i, hI, hi⟩ := usize_arg hw
  cases q with
  | mk args cm =>
    dsimp only at hArgs
    subst hI hP hArgs1 hArgs
    exact satisfies (init rfl (by rfl) hValid rfl)
      (at_runs cm p len i hValid.1 (slice_arg hValid.2.2.1) hi)

theorem checked_correct : BodySatisfiesSafeContractV2 Captured.program 1
    Captured.body_1 (Spec.panicsUnless Spec.checkedOk) := by
  refine ⟨rfl, by rfl, fun q hValid _ => ?_⟩
  let ⟨w, hArgs, hw⟩ := checkArgsMatchV2_singleton_inv hValid.2.1
  let ⟨n, hN, hn⟩ := usize_arg hw
  cases q with
  | mk args cm =>
    dsimp only at hArgs
    subst hN hArgs
    exact satisfies (init rfl (by rfl) hValid rfl)
      (checked_runs cm n hValid.1 hn)

theorem pick_correct : BodySatisfiesSafeContractV2 Captured.program 2
    Captured.body_2 (Spec.panicsUnless Spec.pickOk) := by
  refine ⟨rfl, by rfl, fun q hValid _ => ?_⟩
  let ⟨v, vs, hArgs, hv, hvs⟩ := checkArgsMatchV2_cons_iff.mp hValid.2.1
  let ⟨w1, w2, hArgs1, hw1, hw2⟩ := checkArgsMatchV2_pair_inv hvs
  let ⟨p, len, hP, hW⟩ := checkValV2_slice_u8_inv hv
  let ⟨i, hI, hi⟩ := usize_arg hw1
  let ⟨o, hO, ho⟩ := usize_arg hw2
  cases q with
  | mk args cm =>
    dsimp only at hArgs
    subst hI hO hP hArgs1 hArgs
    exact satisfies (init rfl (by rfl) hValid rfl)
      (pick_runs cm p len i o hValid.1 hW (slice_arg hValid.2.2.1) hi ho)

/-- `checked` panics for 8192, which is a valid argument. So it satisfies no
contract that rules this out. -/
theorem checked_refutes {c : SafeContractV2} (hPre : ∀ q, c.behaviorPre q)
    (hNo : ∀ q cm, ¬ Spec.checkedOk q.args → ¬ c.post q (.unwound cm)) :
    ¬ BodySatisfiesSafeContractV2 Captured.program 1 Captured.body_1 c := by
  intro hClaim
  have hValid : ValidEntryArgsV2 Captured.body_1
      ⟨[usize 8192#128], ⟨[]⟩⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  let ⟨_, hExec⟩ := execProgV2_of_runsV2 (init rfl (by rfl) hValid rfl)
    (checked_runs ⟨[]⟩ 8192#128 rfl rfl)
  let ⟨_, _, out, hOut, hPost⟩ :=
    wellFormed_and_spec_of_execV2_base _ _ _ _ hExec
  have hBad := (hClaim.2.2 _ hValid (hPre _)).2 out hOut
  cases out with
  | returned _ => exact Nat.lt_irrefl _ hPost.1
  | unwound cm => exact hNo _ cm hPost.2.1 hBad
  | aborted _ => cases hPost.1

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, rfl, at_correct,
    checked_correct, pick_correct,
    checked_refutes (fun _ => trivial) (fun _ _ _ h => nomatch h.1),
    checked_refutes (fun _ => trivial) (fun _ _ hNot h => hNot h.2)⟩
  intro id body hBody
  cases id with
  | zero =>
    cases hBody
    exact ⟨rfl, by rfl, fun q hValid _ => (at_correct.2.2 q hValid trivial).1⟩
  | succ id =>
    cases id with
    | zero =>
      cases hBody
      exact ⟨rfl, by rfl, fun q hValid _ =>
        (checked_correct.2.2 q hValid trivial).1⟩
    | succ id =>
      cases id with
      | zero =>
        cases hBody
        exact ⟨rfl, by rfl, fun q hValid _ =>
          (pick_correct.2.2 q hValid trivial).1⟩
      | succ _ => cases hBody

end Proof
