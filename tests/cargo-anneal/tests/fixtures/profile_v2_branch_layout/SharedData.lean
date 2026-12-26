-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedFrame
import CountReceiver
import CountSpec

namespace SharedData
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open Anneal.MirWp TbTrace
open ReadMir

private abbrev sliceRef := MirTy.ref .shared (.slice (.int .i8 false))
private abbrev field : Place := ⟨1, [.deref, .field 0 sliceRef]⟩

variable {xs : Spec.Bytes} {kw vw : Option Nat} {n : Nat} {bs : List AllocByte}
  {m : MemoryState} {s : StateTb} {x y : Loans} {t i : Nat} {tys : List MirTy}
  {ls : Slots} {ts : TbTrace.Tags}

-- Field 0 starts at byte 32 of allocation 2. Its stored reference points
-- to allocation 1, which receives root tag 2 during registration.
theorem seed (mem : m = entryMemoryWithCaller (Count.receiver xs bs).callerMem)
    (f : CountReceiver.Fields xs kw vw n bs) :
    tbSeedEntryMemTags [(1, 2), (2, 1)] m [.ref .shared ty_2]
      [.ptr Count.ptr] [] [] = [⟨2, 32, 2⟩] := by
  subst m
  let m := entryMemoryWithCaller (Count.receiver xs bs).callerMem
  let roots := [(1, 2), (2, 1)]
  change (match decodeValV2 profileV2TargetEndian ty_2 (bs.take 56) with
    | .ok (some v) => tbSeedPointeePtrTags roots
        (tbSeedDecodedPointeeAt roots m 3 [(2, 0)]) 2 0 v ty_2 []
    | _ => []) = _
  rw [List.take_of_length_le (Nat.le_of_eq f.length), f.decoded]
  cases kw <;> cases vw <;> rfl

theorem seedIndex
    (mem : m = entryMemoryWithCaller (Count.receiver xs bs).callerMem)
    (f : CountReceiver.Fields xs kw vw n bs) (j : Nat) :
    tbSeedEntryMemTags [(1, 2), (2, 1)] m
      [.ref .shared ty_2, .int .isize false]
      [.ptr Count.ptr, Spec.word j] [] [] = [⟨2, 32, 2⟩] :=
  seed mem f

private theorem projectedRead
    (mem : m = entryMemoryWithCaller (Count.receiver xs bs).callerMem)
    (f : CountReceiver.Fields xs kw vw n bs)
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr Count.ptr))) :
    readPlaceV2 tys ls m false field =
      .ok (sliceRef, some (PageInput.view xs), ls, m) := by
  let a : Allocation := ⟨2, 3, .shared, bs, true⟩
  have find : findAllocation 2 m.allocations = some a := by rw [mem]; rfl
  have room : isInBounds a 0 56 = true := by
    change Nat.ble 56 bs.length = true
    rw [f.length]
    rfl
  have bytes : readBytes m ⟨2, 32⟩ 16 3 = .ok ((bs.drop 32).take 16) :=
    readBytes_ok_of_alloc (place := ⟨2, 32⟩) (size := 16) (a := a) find rfl
      (by change Nat.ble 48 bs.length = true; rw [f.length]; rfl) rfl
  have load : loadPlaceLeafAtV2 m (.rawPtr .shared ty_2)
      [.deref, .field 0 sliceRef] sliceRef ⟨2, 32⟩ =
        .ok (some (PageInput.view xs)) := by
    change (match readBytes m ⟨2, 32⟩ 16 3 with
      | .error k => Except.error k
      | .ok b => decodeValV2 profileV2TargetEndian sliceRef b) = _
    rw [bytes]
    exact f.data
  unfold readPlaceV2
  dsimp only [field]
  rw [ty, val]
  change readDerefProjectedV2 ls m true ty_2
    (slot (.ptr Count.ptr)) [.field 0 sliceRef] = _
  simp only [readDerefProjectedV2, slot, Count.ptr,
    show isUnsizedTy ty_2 = false from rfl,
    show layoutOfTyV2 ty_2 = some ⟨56, 3⟩ from rfl,
    show projectMemoryLayoutV2 ty_2 [.field 0 sliceRef] =
      .ok (sliceRef, 32) from rfl,
    show layoutOfTyV2 sliceRef = some ⟨16, 3⟩ from rfl,
    show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add, find, room, load]
  rfl

private theorem readField
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr Count.ptr)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t))
    (load : readPlaceV2 tys ls s.mem false field =
      .ok (sliceRef, some (PageInput.view xs), ls, s.mem))
    (access : tbAccessMem (x.apply s) (some 2) (some t) 32 16 .read =
      .ok (y.apply s))
    (prov : tbCheckMemProvOk s.mem 2 32 16 sliceRef (PageInput.view xs) = true)
    (stored : s.memTags = [⟨2, 32, 2⟩]) :
    readPlaceTb tys ls ts (x.apply s) false field =
      .ok (sliceRef, some (PageInput.view xs), tag 2, ls, ts, y.apply s) := by
  have commit : tbCommitMemRead (x.apply s) s.mem sliceRef 2 32 (some t)
      (some (PageInput.view xs)) false =
      .ok (tag 2, y.apply s) := by
    unfold tbCommitMemRead
    rw [show layoutOfTyV2 sliceRef = some ⟨16, 3⟩ from rfl]
    dsimp only
    rw [access]
    dsimp only
    rw [show (y.apply s).mem = s.mem from rfl, prov]
    have tags : tbReadValTags 2 32 sliceRef (PageInput.view xs)
        (y.apply s).memTags = tag 2 := by
      rw [show (y.apply s).memTags = s.memTags from rfl, stored]
      rfl
    rw [tags]
    rfl
  unfold readPlaceTb
  dsimp only [field]
  rw [ty, val, tv]
  simp only [readSlotValTb, tbTouchIndexProjs, resolveIndexProjsV2,
    consResolvedProjV2, tbCheckDowncastProjs, projsHaveDowncastV2,
    Bool.not_false, ite_prop_true True.intro, ite_bool_false (b := false) rfl,
    show (x.apply s).mem = s.mem from rfl, load, Count.ptr, List.isEmpty,
    show projectMemoryLayoutV2 ty_2 [.field 0 sliceRef] =
      .ok (sliceRef, 32) from rfl]
  dsimp only [Option.getD, tbExtractPtrTag?, tag]
  rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add, commit]

/-- Copying a decoded slice checks the provenance of its length word.
The receiver tag authorizes the read. The value carries the page's tag. -/
theorem copy (rules : Rules) (valid : Valid s.mem x) (known : x.known 2 t)
    (mem : s.mem = entryMemoryWithCaller (Count.receiver xs bs).callerMem)
    (small : xs.length < 9223372036854775808)
    (f : CountReceiver.Fields xs kw vw n bs)
    (stored : s.memTags = [⟨2, 32, 2⟩])
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr Count.ptr)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    ∃ y, evalRvalueTb {} (some i) tys ls ts (x.apply s)
        (.ref .shared (.slice (.int .i8 false)))
        (.use (.copy ⟨1, [.deref,
          .field 0 (.ref .shared (.slice (.int .i8 false)))]⟩)) [] =
        .ok (PageInput.view xs, tag 2, ls, ts, y.apply s) ∧
        Valid s.mem y ∧ Extends x y := by
  have found : Found s.mem 2 56 := by
    rw [mem]
    exact ⟨⟨2, 3, .shared, bs, true⟩, rfl, rfl, f.length⟩
  let ⟨y, access, ok, grows⟩ := SharedUse.read (off := 32) (len := 16)
    rules valid found known (by decide)
  have prov : tbCheckMemProvOk s.mem 2 32 16 sliceRef (PageInput.view xs) =
      true := by
    rw [mem]
    exact f.lengthClean
  have read := readField ty val tv (projectedRead mem f ty val) access prov
    stored
  have slice : refsValidInMemTb (y.apply s).mem sliceRef (PageInput.view xs)
      (lookupLocalFacts i []) (lookupPointeeSize i []) [] [] = .ok () := by
    rw [show (y.apply s).mem = s.mem from rfl, mem]
    exact (PageInput.supply .shared small).2.1
  refine ⟨y, ?_, ok, grows⟩
  unfold evalRvalueTb
  dsimp only [evalOperandToSlotTb]
  rw [read]
  dsimp only
  rw [slice]
  rfl

end SharedData
