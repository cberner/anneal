-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MiriTreeBorrows.Locals
public import Anneal.MiriTreeBorrows.Usize

public section

/-!
A loop over a range of `usize`. The range is a local that the loop borrows, so
it has an allocation of its own.
-/

namespace Anneal.MiriTreeBorrows.Ranges

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.V2Memory.Internal Anneal.Generic
open Anneal.MiriTreeBorrows Anneal.MiriTreeBorrows.Script
open Anneal.MiriTreeBorrows.Steps

noncomputable abbrev usizeTy : MirTy := .int .isize false

noncomputable abbrev rangeTy : MirTy := .range usizeTy

/-- The value `lo..hi`. -/
@[expose] noncomputable def range (lo hi : Nat) : Val :=
  .range (UInt64.ofNat lo) (UInt64.ofNat hi)

@[expose] noncomputable def rangeBytes (lo hi : Nat) : List AllocByte :=
  usizeBytes lo ++ usizeBytes hi

theorem rangeBytes_length (lo hi : Nat) : (rangeBytes lo hi).length = 16 := rfl

theorem range_encodes {lo hi : Nat} (hlo : lo < Nat.pow 2 64)
    (hhi : hi < Nat.pow 2 64) : encodeValV2 profileV2TargetEndian rangeTy
    (range lo hi) = .ok (rangeBytes lo hi) := by
  let word := encodeUInt profileV2TargetEndian (intLayout .isize).size
  change Except.ok ((word (UInt64.ofNat lo).toNat ++
    word (UInt64.ofNat hi).toNat).map (fun b => AllocByte.init b none)) = _
  rw [toNat_uint64_ofNat_lt hlo, toNat_uint64_ofNat_lt hhi]
  rfl

theorem range_decodes {lo hi : Nat} (hlo : lo < Nat.pow 2 64)
    (hhi : hi < Nat.pow 2 64) : decodeValV2 profileV2TargetEndian rangeTy
    (rangeBytes lo hi) = .ok (some (range lo hi)) := by
  let word := encodeUInt profileV2TargetEndian (intLayout .isize).size
  have hdec : ∀ {n : Nat}, n < Nat.pow 2 64 →
      decodeUInt profileV2TargetEndian (word n) = n := fun hn =>
    (LeBytesBridge.decodeUInt_encodeUInt _ _ _).trans (Nat.mod_eq_of_lt hn)
  change Except.ok (some (Val.range
      (UInt64.ofNat (decodeUInt profileV2TargetEndian (word lo)))
      (UInt64.ofNat (decodeUInt profileV2TargetEndian (word hi))))) = _
  rw [hdec hlo, hdec hhi]
  rfl

/-- Allocation `aid` is the local range `lo..hi`. -/
structure IsRange (m : MemoryState) (aid : AllocId) (a : Allocation)
    (lo hi : Nat) : Prop where
  find : findAllocation aid m.allocations = some a
  live : a.live = true
  writable : a.mutability = .mut
  align : a.alignLog2 = 3
  bytes : a.bytes = rangeBytes lo hi
  start : lo < Nat.pow 2 64
  end_ : hi < Nat.pow 2 64

namespace IsRange

variable {m : MemoryState} {aid : AllocId} {a : Allocation} {lo hi : Nat}

theorem aligned (h : IsRange m aid a lo hi) : isAligned a 0 3 = true := by
  unfold isAligned
  rw [h.align]
  rfl

theorem stored (h : IsRange m aid a lo hi) :
    Stored m aid a 0 ⟨16, 3⟩ rangeTy (range lo hi) where
  layout := rfl
  find := h.find
  live := h.live
  writable := h.writable
  bounds := by
    unfold isInBounds
    rw [h.bytes, rangeBytes_length]
    rfl
  aligned := h.aligned
  decodes := by
    rw [h.bytes]
    exact range_decodes h.start h.end_

/-- A reference to the range is valid. -/
theorem valid (h : IsRange m aid a lo hi) (req : Mutability) :
    refValidInMem m req rangeTy (.ptr ⟨some aid, 0, .isize⟩) = .ok () :=
  h.stored.valid (off := 0) rfl rfl rfl rfl rfl rfl rfl rfl

theorem live_ (h : IsRange m aid a lo hi) (req : Mutability) :
    Live m req ⟨aid, 0, 16⟩ :=
  ⟨a, h.find, h.live, fun _ _ => h.writable⟩

/-- The memory after `next` returned an item. -/
@[expose] noncomputable def after (m : MemoryState) (a : Allocation)
    (lo : Nat) : MemoryState :=
  spliced m a 0 (usizeBytes (lo + 1))

private theorem store (h : IsRange m aid a lo hi)
    (hlt : lo + 1 < Nat.pow 2 64) :
    storeIndirectV2 m usizeTy ⟨aid, 0⟩ (usize (lo + 1)) =
      .ok (after m a lo) := by
  unfold storeIndirectV2
  rw [show layoutOfTyV2 usizeTy = some ⟨8, 3⟩ from rfl]
  dsimp only
  rw [usize_encodes hlt]
  exact writeBytes_nonempty_ok_of_alloc (m := m) (place := ⟨aid, 0⟩)
    (by rw [usizeBytes_length]; rfl) h.find h.live h.writable
    (by
      unfold isInBounds
      rw [h.bytes, rangeBytes_length, usizeBytes_length]
      rfl) h.aligned

/-- The result of `next` and the memory after it. -/
theorem next_value (h : IsRange m aid a lo hi) :
    execCoreCallOpWithMemOutcome m .rangeNext
        [(.ref .mut rangeTy, .ptr ⟨some aid, 0, .isize⟩)] (.option usizeTy) =
      if lo < hi then .ok (.optionVal (some (usize lo))) (after m a lo)
      else .ok (.optionVal none) m := by
  have hload : loadMutSwapEndpointV2 m rangeTy ⟨16, 3⟩ ⟨some aid, 0, .isize⟩ =
      .ok (some ⟨aid, 0⟩, range lo hi) := by
    unfold loadMutSwapEndpointV2
    dsimp only
    rw [h.find]
    dsimp only
    rw [h.live, h.writable]
    change (match loadIndirectV2 m rangeTy ⟨aid, 0⟩ with
      | .error k => (.error k : Except FaultKind (Option MemPlace × Val))
      | .ok none => .error .undefined
      | .ok (some v) => .ok (some ⟨aid, 0⟩, v)) = _
    rw [h.stored.load]
  have hiter : execIteratorNext m rangeTy ⟨some aid, 0, .isize⟩
      rangeIteratorNextValue (storeRangeProgress m rangeTy) =
        if lo < hi then .ok (.optionVal (some (usize lo)), after m a lo)
        else .ok (.optionVal none, m) := by
    unfold execIteratorNext
    rw [h.valid .mut, show layoutOfTyV2 rangeTy = some ⟨16, 3⟩ from rfl]
    dsimp only
    rw [hload]
    dsimp only [range, rangeIteratorNextValue, rangeNextValue]
    rw [toNat_uint64_ofNat_lt h.start, toNat_uint64_ofNat_lt h.end_]
    cases Nat.decLt lo hi with
    | isFalse hge =>
      have hb : Nat.blt lo hi = false :=
        bool_eq_false_of_ne_true fun hb => hge ((nat_blt_iff _ _).mp hb)
      rw [ite_eq_right hge]
      unfold rangeIteratorStep
      rw [hb]
      rfl
    | isTrue hlt =>
      have hsucc : lo + 1 < Nat.pow 2 64 := Nat.lt_of_le_of_lt hlt h.end_
      rw [ite_eq_left hlt]
      unfold rangeIteratorStep
      rw [(nat_blt_iff _ _).mpr hlt]
      change (match storeIndirectV2 m usizeTy ⟨aid, 0⟩
          (iteratorUsize (UInt64.ofNat (lo + 1)).toNat) with
        | .error k => (.error k : Except FaultKind (Val × MemoryState))
        | .ok m1 => .ok (.optionVal (some (iteratorUsize lo)), m1)) = _
      rw [toNat_uint64_ofNat_lt hsucc]
      have hs := h.store hsucc
      unfold usize at hs
      unfold iteratorUsize
      rw [hs]
      rfl
  have hcall : execCoreCallOpWithMemOutcome m .rangeNext
      [(.ref .mut rangeTy, .ptr ⟨some aid, 0, .isize⟩)] (.option usizeTy) =
        CoreCallOutcome.ofExcept (execIteratorNext m rangeTy
          ⟨some aid, 0, .isize⟩ rangeIteratorNextValue
          (storeRangeProgress m rangeTy)) := rfl
  rw [hcall, hiter]
  cases Nat.decLt lo hi with
  | isTrue hlt => rw [ite_eq_left hlt, ite_eq_left hlt]; rfl
  | isFalse hge => rw [ite_eq_right hge, ite_eq_right hge]; rfl

end IsRange

/-! ## The call -/

section

variable {spans : List Span} {root : AllocId → Nat} {tags : Nat → Nat}
  {F : List MiriFrameProtectors} {ops : List Op} {st : StateTb}
  {i parent new : Nat} {aid : AllocId} {a : Allocation} {lo hi : Nat}
  {tmeta : TbTypeMeta} {d : LocalId} {vtables : List VTableDesc}

/-- `next` reads the whole range. -/
private theorem read (hr : IsRange st.mem aid a lo hi) {tag : Nat}
    {tb : MiriTbState} (h : miriPerformRangedAccess st.tbState aid tag 0 16
      .read .visitChildrenOfAccessed = .ok tb) :
    tbReadIntegerBytes st ⟨some aid, 0, .isize⟩ (.ptrTag (some tag)) 16 =
      .ok { st with tbState := tb } := by
  unfold tbReadIntegerBytes
  dsimp only [tbAccessMem, tbExtractPtrTag?]
  rw [show miriPerformRangedAccess st.tbState aid tag
      (UInt64.toNat 0) 16 .read .visitChildrenOfAccessed = .ok tb from h]
  dsimp only
  rw [hr.find]
  dsimp only
  rw [hr.bytes]
  rfl

/-- `next` that ends the loop. -/
theorem next_none (hr : IsRange st.mem aid a lo hi) (hge : ¬ lo < hi)
    (h : Runs spans root tags st.tbState F (callOps .mut tmeta.implicitWrites
      st.nextFrameId i parent new [.access i new .read] ops))
    (hi : Nat.blt i spans.length = true) (hspan : spanAt spans i = ⟨aid, 0, 16⟩)
    (hF : Nests F st.nextFrameId i new)
    (hnew : tagsFrom (root aid) tags new = st.nextTag) :
    ∃ tb, execCoreCallTb tmeta d { isFreeze := true } st .rangeNext
        [(.ref .mut rangeTy, .ptr ⟨some aid, 0, .isize⟩)]
        [.ptrTag (some (tagsFrom (root aid) tags parent))] (.option usizeTy)
        vtables =
          (.ok (.optionVal none) st.mem, .none, { st with
            nextFrameId := st.nextFrameId + 1
            nextTag := st.nextTag + 1
            tbState := tb }) ∧
      Runs spans root tags tb F ops := by
  let ⟨tb1, F', h1, hr1, hend⟩ := in_call (pt := rangeTy) (vtables := vtables)
    (v := .ptr ⟨some aid, 0, .isize⟩) h hi hF
    (by rw [hspan]; exact ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩)
    (by rw [hspan]; exact hr.live_ .mut) (by rw [hspan]; exact hnew)
  let ⟨tb2, h2, hr2⟩ := hr1.access hi
  let ⟨tb3, h3, hr3⟩ := hend (m := st.mem) hr2
    (by rw [hspan]; exact hr.live_ .shared)
  rw [hspan] at h1 h2
  dsimp only at h2
  rw [hnew] at h2
  have hv := hr.next_value
  rw [ite_eq_right hge] at hv
  refine ⟨tb3, ?_, hr3⟩
  dsimp only [execCoreCallTb]
  rw [h1]
  dsimp only
  rw [ite_false_of (fun h => nomatch h), read (st := { st with
    nextFrameId := st.nextFrameId + 1, nextTag := st.nextTag + 1
    tbState := tb1 }) hr h2]
  dsimp only
  rw [hv]
  exact end_call h3

/-- `next` that returns an item. It writes the first field of the range, which
is the place `j`. -/
theorem next_some {m : MemoryState} {j : Nat} (hr : IsRange st.mem aid a lo hi)
    (hlt : lo < hi) (hm : IsRange.after st.mem a lo = m)
    (htags : tbClearMemTagsRange aid 0 8 st.memTags = st.memTags)
    (h : Runs spans root tags st.tbState F (callOps .mut tmeta.implicitWrites
      st.nextFrameId i parent new [.access i new .read, .access j new .write]
        ops))
    (hi : Nat.blt i spans.length = true) (hspan : spanAt spans i = ⟨aid, 0, 16⟩)
    (hj : Nat.blt j spans.length = true) (hstart : spanAt spans j = ⟨aid, 0, 8⟩)
    (hF : Nests F st.nextFrameId i new)
    (hnew : tagsFrom (root aid) tags new = st.nextTag) :
    ∃ tb, execCoreCallTb tmeta d { isFreeze := true } st .rangeNext
        [(.ref .mut rangeTy, .ptr ⟨some aid, 0, .isize⟩)]
        [.ptrTag (some (tagsFrom (root aid) tags parent))] (.option usizeTy)
        vtables =
          (.ok (.optionVal (some (usize lo))) m, .none, { st with
            nextFrameId := st.nextFrameId + 1
            nextTag := st.nextTag + 1
            tbState := tb
            mem := m }) ∧
      Runs spans root tags tb F ops := by
  subst hm
  let ⟨tb1, F', h1, hr1, hend⟩ := in_call (pt := rangeTy) (vtables := vtables)
    (v := .ptr ⟨some aid, 0, .isize⟩) h hi hF
    (by rw [hspan]; exact ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩)
    (by rw [hspan]; exact hr.live_ .mut) (by rw [hspan]; exact hnew)
  let ⟨tb2, h2, hr2⟩ := hr1.access hi
  let ⟨tb3, h3, hr3⟩ := hr2.access hj
  let ⟨tb4, h4, hr4⟩ := hend (m := IsRange.after st.mem a lo) hr3
    (by rw [hspan]; exact (hr.live_ .shared).overwrite hr.find hr.live)
  rw [hspan] at h1 h2
  rw [hstart] at h3
  dsimp only at h2 h3
  rw [hnew] at h2 h3
  have hv := hr.next_value
  rw [ite_eq_left hlt] at hv
  refine ⟨tb4, ?_, hr4⟩
  dsimp only [execCoreCallTb]
  rw [h1]
  dsimp only
  rw [ite_false_of (fun h => nomatch h), read (st := { st with
    nextFrameId := st.nextFrameId + 1, nextTag := st.nextTag + 1
    tbState := tb1 }) hr h2]
  dsimp only
  rw [hv]
  dsimp only [tbAccessMem, tbExtractPtrTag?]
  -- This receiver is a forward range, so the write is at its start.
  rw [ite_false_of (fun h => nomatch h), ite_false_of (fun h => nomatch h)]
  rw [show miriPerformRangedAccess tb2 aid st.nextTag (UInt64.toNat 0) 8 .write
    .visitChildrenOfAccessed = .ok tb3 from h3]
  dsimp only
  rw [show tbClearMemTagsRange aid (UInt64.toNat 0) 8 st.memTags = st.memTags
    from htags]
  exact end_call h4

end

end Anneal.MiriTreeBorrows.Ranges

end
