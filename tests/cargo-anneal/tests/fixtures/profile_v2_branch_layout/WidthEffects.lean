-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WidthRead
import SharedFrame
import SharedRules
import CountReceiver

namespace WidthEffects
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open SharedUse SharedSteps TbTrace ReadMir

variable {m : MemoryState} {x : Loans} {t k off i : Nat} {xs : Spec.Bytes}
  {bs : List AllocByte} {tys : List MirTy} {ls : Slots} {ts : TbTrace.Tags}

-- Discriminant reads and downcasts fetch the full option. Tree Borrows
-- checks only the tag, so the absent payload can be uninitialized.
private theorem readTag {st : StateTb} {data : List AllocByte} {b : Bool}
    (valid : Valid st.mem x) (known : x.known 2 t)
    (found : Found st.mem 2 56) (room : off + 8 ≤ 56)
    (bytes : readBytes st.mem ⟨2, off⟩ 16 3 = .ok data)
    (code : data.take 8 = (encodeUInt profileV2TargetEndian 8 b.toNat).map
      (fun v => AllocByte.init v none)) :
    ∃ y, Valid st.mem y ∧ Extends x y ∧
      tbReadMemDiscriminant (x.apply st) 2 off (some t) opt (.int .isize true) =
        .ok (.scalar ⟨.isize, true, BitVec.ofNat 128 b.toNat⟩, y.apply st) ∧
      (b = true → tbDowncastOptionTag (x.apply st) 2 off (some t) usize 8 =
        .ok (y.apply st)) := by
  let ⟨y, access, ok, grows⟩ :=
    SharedUse.read SharedRules.shared valid found known room
  have load : readBytes (x.apply st).mem ⟨2, off⟩ 16 3 = .ok data := bytes
  have layout : layoutOfTyV2 opt = some ⟨16, 3⟩ := rfl
  refine ⟨y, ok, grows, ?_, ?_⟩
  · dsimp only [tbReadMemDiscriminant, usize]
    simp only [show optionSomeOffsetV2 usize = some 8 from rfl,
      layout, load, Nat.add_zero, access, List.drop_zero, code]
    cases b <;> rfl
  · intro active
    subst b
    dsimp only [tbDowncastOptionTag, usize]
    simp only [layout, load, Nat.add_zero, access]
    rw [List.drop_zero, code]
    rfl

/-- A discriminant read through the receiver yields a signed 0 or 1. -/
theorem discriminant {w : Option Nat}
    (valid : Valid m x) (known : x.known 2 t)
    (mem : m = entryMemoryWithCaller (Count.receiver xs bs).callerMem)
    (len : bs.length = 56) (fits : PageInput.fits w)
    (field : off = 0 ∨ off = 16) (index : i = if off = 0 then 1 else 2)
    (enc : encodeValV2 profileV2TargetEndian opt
      (PageInput.width w) = .ok ((bs.drop off).take 16))
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr Count.ptr)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x m {} k tys ls ts (.int .isize true)
      (.discriminant ⟨1, [.deref, .field i opt]⟩)
      (.scalar ⟨.isize, true, BitVec.ofNat 128 w.isSome.toNat⟩)
      .none (fun _ => True) := by
  intro st he
  subst he
  let a : Allocation := ⟨2, 3, .shared, bs, true⟩
  have found : Found st.mem 2 56 := by
    rw [mem]
    exact ⟨a, rfl, rfl, len⟩
  have find : findAllocation 2 (x.apply st).mem.allocations = some a := by
    change findAllocation 2 st.mem.allocations = _
    rw [mem]
    rfl
  have room : isInBounds a 0 56 = true := by
    change Nat.ble 56 bs.length = true
    rw [len]
    rfl
  have facts :
      projectMemoryPlaceTb (x.apply st) 2 (some t) 0 ty_2 [] [.field i opt] =
        .ok (opt, off, x.apply st) ∧
      Nat.blt off (Nat.pow 2 64) = true ∧ off + 8 ≤ 56 := by
    rw [index]
    cases field with
    | inl h | inr h =>
      rw [h]
      exact ⟨rfl, rfl, by decide⟩
  let ⟨proj, small, bound⟩ := facts
  let ⟨bytes, code, _, _⟩ := WidthRead.readWidth xs bs len w fits off field enc
  rw [← mem] at bytes
  let ⟨y, ok, grows, disc, _⟩ := readTag valid known found bound bytes code
  refine ⟨y, ?_, ok, grows, trivial⟩
  dsimp only [evalRvalueTb]
  rw [ty, val, tv]
  simp only [Option.getD, tag,
    readSlotValTb, tbTouchIndexProjs, resolveIndexProjsV2,
    consResolvedProjV2, tbExtractPtrTag?,
    show layoutOfTyV2 ty_2 = some ⟨56, 3⟩ from rfl,
    show Count.ptr.allocId = some 2 from rfl,
    show Count.ptr.offsetBytes.toNat = 0 from rfl, proj,
    show layoutOfTyV2 opt = some ⟨16, 3⟩ from rfl, find, room, small, disc]
  rfl

private theorem projectPayload {st next : StateTb}
    (layout : projectMemoryLayoutV2 ty_2 [.field i opt] = .ok (opt, off))
    (active : tbDowncastOptionTag st 2 off (some t) usize 8 = .ok next) :
    projectMemoryPlaceTb st 2 (some t) 0 ty_2 []
        [.field i opt, .downcast 1, .field 0 usize] =
      .ok (usize, off + 8, next) := by
  change projectMemoryPlaceTb st 2 (some t) 0 ty_2 [.field i opt]
    [.downcast 1, .field 0 usize] = _
  rw [projectMemoryPlaceTb, layout]
  dsimp only
  rw [Nat.zero_add, show optionSomeOffsetV2 usize = some 8 from rfl]
  dsimp only
  rw [active]
  rfl

/-- The receiver's tag remains usable after checking the variant, so the
copy can read the following eight bytes and preserve all known tags. -/
theorem payload {j : Nat}
    (valid : Valid m x) (known : x.known 2 t)
    (mem : m = entryMemoryWithCaller (Count.receiver xs bs).callerMem)
    (len : bs.length = 56) (fits : PageInput.fits (some j))
    (field : off = 0 ∨ off = 16) (index : i = if off = 0 then 1 else 2)
    (enc : encodeValV2 profileV2TargetEndian opt
      (PageInput.width (some j)) = .ok ((bs.drop off).take 16))
    (ty : Trusted.MirSemantics.getElem? tys 1 = some (.ref .shared ty_2))
    (val : Trusted.MirSemantics.getElem? ls 1 = some (slot (.ptr Count.ptr)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag t)) :
    Reads x m {} k tys ls ts usize
      (.use (.copy ⟨1, [.deref, .field i opt, .downcast 1, .field 0 usize]⟩))
      (Spec.word j) .none (fun _ => True) := by
  intro st he
  subst he
  have found : Found st.mem 2 56 := by
    rw [mem]
    exact ⟨⟨2, 3, .shared, bs, true⟩, rfl, rfl, len⟩
  have facts :
      projectMemoryLayoutV2 ty_2 [.field i opt] = .ok (opt, off) ∧
      projectMemoryLayoutV2 ty_2 [.field i opt, .downcast 1, .field 0 usize] =
        .error .unsupported ∧ off + 8 ≤ 56 ∧ off + 8 + 8 ≤ 56 := by
    rw [index]
    cases field with
    | inl h | inr h =>
      rw [h]
      exact ⟨rfl, rfl, by decide, by decide⟩
  let ⟨layout, dynamic, tagBound, valueBound⟩ := facts
  let ⟨bytes, code, _, _⟩ :=
    WidthRead.readWidth xs bs len (some j) fits off field enc
  rw [← mem] at bytes
  let ⟨y, ok, grows, _, active⟩ :=
    readTag valid known found tagBound bytes code
  have first := projectPayload layout (active rfl)
  have kept := grows.keep 2 t known
  -- The static layout ends at the downcast. To recover the address,
  -- readPlaceTb repeats the projection and keeps only its offset.
  -- tbCommitMemRead uses the state from the first projection.
  let ⟨_, _, _, _, again⟩ := readTag ok kept found tagBound bytes code
  have second := projectPayload layout (again rfl)
  let ⟨z, access, validZ, more⟩ :=
    SharedUse.read SharedRules.shared ok found kept valueBound
  have load : readPlaceV2 tys ls (y.apply st).mem false
      ⟨1, [.deref, .field i opt, .downcast 1, .field 0 usize]⟩ =
        .ok (usize, some (Spec.word j), ls, st.mem) := by
    dsimp only [readPlaceV2]
    rw [ty, val]
    change readDerefProjectedV2 ls st.mem true ty_2 (slot (.ptr Count.ptr))
      [.field i opt, .downcast 1, .field 0 usize] = _
    rw [mem, index]
    exact (WidthRead.downcast xs bs len j fits off field enc).2 ls
  have clean : tbCheckMemProvOk (z.apply st).mem 2 (off + 8) 8 usize
      (Spec.word j) = true := by
    change tbCheckMemProvOk st.mem 2 (off + 8) 8 usize (Spec.word j) = true
    rw [mem]
    exact (WidthRead.payload xs bs len j fits off field enc).1
  have commit : tbCommitMemRead (y.apply st) st.mem usize 2 (off + 8)
      (some t) (some (Spec.word j)) false = .ok (.none, z.apply st) := by
    dsimp only [tbCommitMemRead]
    rw [show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl]
    dsimp only
    rw [access]
    dsimp only
    rw [clean]
    rfl
  have copied : readPlaceTb tys ls ts (x.apply st) false
      ⟨1, [.deref, .field i opt, .downcast 1, .field 0 usize]⟩ =
        .ok (usize, some (Spec.word j), .none, ls, ts, z.apply st) := by
    dsimp only [readPlaceTb]
    rw [ty, val, tv]
    simp only [Option.getD, tag,
      readSlotValTb, tbTouchIndexProjs, resolveIndexProjsV2,
      consResolvedProjV2, tbExtractPtrTag?, tbCheckDowncastProjs,
      projsHaveDowncastV2, List.isEmpty, Bool.not_true,
      Anneal.MirWp.ite_bool_false (b := false) rfl,
      show Count.ptr.allocId = some 2 from rfl,
      show Count.ptr.offsetBytes.toNat = 0 from rfl, first, load,
      dynamic, second, commit]
  refine ⟨z, ?_, validZ, grows.trans more, trivial⟩
  dsimp only [evalRvalueTb, evalOperandToSlotTb]
  rw [copied]
  rfl

end WidthEffects
