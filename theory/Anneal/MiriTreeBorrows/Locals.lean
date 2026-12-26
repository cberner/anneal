-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MiriTreeBorrows.Entry
public import Anneal.MiriTreeBorrows.Memory
public import Anneal.MiriTreeBorrows.Steps

public section

/-!
Steps that borrow locals, and that use these references. A local that is
borrowed moves to an allocation of its own.
-/

namespace Anneal.MiriTreeBorrows.Locals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.V2Memory.Internal Anneal.Generic
open Anneal.MiriTreeBorrows Anneal.MiriTreeBorrows.Prune
open Anneal.MiriTreeBorrows.Script Anneal.MiriTreeBorrows.Steps

/-- `skip` leaves out the number `k`. -/
theorem skip_other {tags : Nat → Nat} (h : Rename.Injective tags)
    (k i : Nat) : Nat.beq (tags k) (skip k 1 tags i) = false := by
  unfold skip
  cases hi : Nat.blt i k with
  | true =>
    rw [ite_true_of rfl, h]
    exact bool_eq_false_of_ne_true fun he => by
      rw [nat_eq_of_beq he] at hi
      exact absurd ((nat_blt_iff _ _).mp hi) (Nat.lt_irrefl _)
  | false =>
    rw [ite_false_of (fun h => nomatch h), h]
    refine bool_eq_false_of_ne_true fun he => ?_
    have hle : k ≤ i := Nat.le_of_not_lt fun hlt => by
      rw [(nat_blt_iff _ _).mpr hlt] at hi
      cases hi
    rw [nat_eq_of_beq he] at hle
    exact absurd hle (Nat.not_succ_le_self i)

section

variable {spans : List Span} {root : AllocId → Nat} {tags : Nat → Nat}
  {F : List MiriFrameProtectors} {ops : List Op} {tmeta : TbTypeMeta}
  {tys : List MirTy} {ls ls' : List LocalSlot} {ts ts' : List TbTagVal}
  {st : StateTb} {vtables : List VTableDesc} {d src : LocalId}
  {req : Mutability} {ty : MirTy} {v : Val} {lay : LayoutData}

/-- The first borrow of a local. The local moves to an allocation of its own,
which is the next range of the script. The root tag of the allocation gets the
number that the next tag would have. -/
theorem borrow {k : Nat} {bytes : List AllocByte} {old : TbTagVal}
    (h : Runs spans root tags st.tbState F
      (.forget k 1 :: .access spans.length 0 .write ::
        .reborrow spans.length 0 (k + 1) (kindOf req) none false :: ops))
    (hk : tags k = st.nextTag) (hk' : tags (k + 1) = st.nextTag + 1)
    (hcan : CanonicalMem st.mem) (hnew : root st.mem.nextAllocId = 0)
    (hpos : st.nextTag ≠ 0)
    (hty : Trusted.MirSemantics.getElem? tys src = some ty)
    (hslot : Trusted.MirSemantics.getElem? ls src =
      some (.immediate (some v)))
    (hold : (Trusted.MirSemantics.getElem? ts src).getD .none = old)
    (hlay : layoutOfTyV2 ty = some lay) (hsize : lay.size < isizeMaxBytes)
    (halign : lay.alignLog2 ≤ 29)
    (henc : encodeValV2 profileV2TargetEndian ty v = .ok bytes)
    (hlen : bytes.length = lay.size)
    (hls : Trusted.MirSemantics.setElem? ls src
      (.indirect ⟨st.mem.nextAllocId, 0⟩) = some ls')
    (hts : Trusted.MirSemantics.setElem? ts src .none = some ts')
    (hmem : tbRecordValTags st.mem.nextAllocId 0 ty v old (tbClearMemTagsRange
      st.mem.nextAllocId 0 lay.size st.memTags) = st.memTags)
    (hpoint : tbPointeeSize ty none none = some lay.size)
    (hvalid : refValidInMemTb (withSlot st.mem lay.alignLog2 bytes) req ty
      (.ptr ⟨some st.mem.nextAllocId, 0, .isize⟩)
      (lookupLocalFacts d tmeta.localFacts)
      (lookupPointeeSize d tmeta.pointeeSizes) vtables = .ok ())
    (hfacts : lookupLocalFacts d tmeta.localFacts = { isFreeze := true })
    (hsizes : lookupPointeeSize d tmeta.pointeeSizes = none)
    (hF : F.all (fun f => f.protectedTags.all fun p => Nat.ble p.2 k) = true)
    (hF' : F.all (fun f => f.protectedTags.all fun p =>
      Nat.blt p.1 spans.length) = true)
    (hrun : ∀ b, run ((spans.map fun _ => false) ++ [true])
      ((spans.map fun _ => false) ++ [b])
      (.access spans.length 0 .write ::
        .reborrow spans.length 0 (k + 1) (kindOf req) none false :: ops) F
      rootTree rootEntries = true)
    (hnone : isOptionOfRefV2 ty = false := by rfl) :
    ∃ tb, evalRvalueTb tmeta (some d) tys ls ts st (.ref req ty)
        (.ref req ⟨src, []⟩) vtables =
          .ok (.ptr ⟨some st.mem.nextAllocId, 0, .isize⟩,
            .ptrTag (some (st.nextTag + 1)), ls', ts', { st with
              nextTag := st.nextTag + 2
              tbState := tb
              allocRootTags :=
                (st.mem.nextAllocId, st.nextTag) :: st.allocRootTags
              mem := withSlot st.mem lay.alignLog2 bytes }) ∧
      Runs (spans ++ [⟨st.mem.nextAllocId, 0, lay.size⟩])
        (withRoot root st.mem.nextAllocId st.nextTag) (skip k 1 tags) tb F
        ops := by
  let aid := st.mem.nextAllocId
  let s : Span := ⟨aid, 0, lay.size⟩
  let m := withSlot st.mem lay.alignLog2 bytes
  let roots := (aid, st.nextTag) :: st.allocRootTags
  have hid : aid ≠ 0 := Nat.ne_of_gt hcan.nextAllocPos
  have hlast : spanAt (spans ++ [s]) spans.length = s := spanAt_last s spans
  have hin := last_in_range s spans
  let ⟨htree, hsame⟩ := Entry.init_tree (tag := st.nextTag) (len := lay.size)
    (h.unknown aid hnew)
  have h1 : Runs (spans ++ [s]) (withRoot root aid st.nextTag) (skip k 1 tags)
      (miriInitAllocTree st.tbState aid st.nextTag lay.size) F
      (.access spans.length 0 .write ::
        .reborrow spans.length 0 (k + 1) (kindOf req) none false :: ops) :=
    (h.forget (fun _ => rfl) hF).alloc hid hnew hpos
      (by rw [← hk]; exact skip_other h.names k)
      (by rw [Nat.zero_add]; exact Nat.le_refl _) rfl htree hsame hF' hrun
  let ⟨tb1, h2, hr1⟩ := h1.access hin
  let st1 : StateTb :=
    { st with
      nextTag := st.nextTag + 1, tbState := tb1, allocRootTags := roots
      mem := m }
  have hroot : tagsFrom (withRoot root aid st.nextTag aid) (skip k 1 tags) 0 =
      st.nextTag := withRoot_self
  have htag : tagsFrom (withRoot root aid st.nextTag aid) (skip k 1 tags)
      (k + 1) = st1.nextTag := by
    change skip k 1 tags k = _
    unfold skip
    rw [show Nat.blt k k = false from bool_eq_false_of_ne_true fun hb =>
      Nat.lt_irrefl _ ((nat_blt_iff _ _).mp hb)]
    exact hk'
  let ⟨_, hfind⟩ := slot_frame (align := lay.alignLog2) (bytes := bytes) keepAll
    hcan (by rw [hlen]; exact hsize) halign
  let ⟨tb2, h3, hr2⟩ := reborrow (st := st1) (i := spans.length) (parent := 0)
    (new := k + 1) (req := req) (prot := none) (implicit := false) (pt := ty)
    (v := .ptr ⟨some aid, 0, .isize⟩) (vtables := vtables)
    (sff := []) hr1 hin rfl (by
      rw [hlast]
      exact ⟨_, rfl, rfl, .inl ⟨rfl, hpoint⟩⟩) (by
      rw [hlast]
      exact ⟨_, hfind, rfl, fun _ _ => rfl⟩) (by rw [hlast]; exact htag)
  refine ⟨tb2, ?_, hr2⟩
  rw [hlast, hroot] at h2 h3
  let st0 : StateTb :=
    { st with
      nextTag := st.nextTag + 1
      tbState := miriInitAllocTree st.tbState aid st.nextTag lay.size
      allocRootTags := roots, mem := (allocateStack st.mem lay).1 }
  have hstore : storeIndirectTb st0 ty ⟨aid, 0⟩ (some st.nextTag) v old =
      .ok st1 := by
    unfold storeIndirectTb
    rw [hlay]
    dsimp only [tbAccessMem]
    rw [h2]
    dsimp only
    rw [store_slot hcan hlay henc hlen]
    dsimp only
    rw [hmem]
  have hpromote : promoteLocalToMemoryTb tys ls ts st src =
      .ok (ty, ⟨aid, 0⟩, ls', ts', st1) := by
    unfold promoteLocalToMemoryTb
    rw [hty, hslot, hold]
    dsimp only
    rw [hnone, ite_false_of (fun h => nomatch h), hlay]
    change (match storeIndirectTb st0 ty ⟨aid, 0⟩ (some st.nextTag) v old with
      | .error k => Except.error k
      | .ok st2 => _) = _
    rw [hstore]
    dsimp only
    rw [show Trusted.MirSemantics.setElem? ls src
      (.indirect (allocateStack st.mem lay).2) = some ls' from hls, hts]
    rfl
  dsimp only [evalRvalueTb]
  unfold evalRefRvalueTb
  dsimp only
  rw [hpromote]
  dsimp only
  have hlookup : tbLookupRootTag aid roots = some st.nextTag := by
    dsimp only [roots, tbLookupRootTag]
    rw [nat_beq_refl]
    rfl
  rw [mirTy_beq_refl, ite_false_of (fun h => nomatch h)]
  dsimp only [st1]
  rw [hlookup]
  rw [show refValidInMemTb m req ty (.ptr ⟨some aid, UInt64.ofNat 0, .isize⟩)
    (lookupLocalFacts ((some d).getD 0) tmeta.localFacts)
    (lookupPointeeSize ((some d).getD 0) tmeta.pointeeSizes) vtables =
      .ok () from hvalid]
  dsimp only
  rw [show lookupLocalFacts ((some d).getD 0) tmeta.localFacts =
      { isFreeze := true } from hfacts,
    show lookupPointeeSize ((some d).getD 0) tmeta.pointeeSizes = none from
      hsizes]
  have h3 : tbReborrowVal st1 none .default_ false (.ref req ty)
      (.ptr ⟨some aid, UInt64.ofNat 0, .isize⟩) (.ptrTag (some st.nextTag))
      { isFreeze := true } none vtables =
        .ok ({ st1 with tbState := tb2, nextTag := st1.nextTag + 1 },
          .ptrTag (some st1.nextTag)) := h3
  dsimp only [st1] at h3
  rw [h3]
  rfl

/-- A later borrow of a local, which is range `i` of the script. -/
theorem borrow_again {i new : Nat} {aid : AllocId}
    (h : Runs spans root tags st.tbState F
      (.reborrow i 0 new (kindOf req) none false :: ops))
    (hi : Nat.blt i spans.length = true)
    (hspan : spanAt spans i = ⟨aid, 0, lay.size⟩)
    (hroot : tbLookupRootTag aid st.allocRootTags = some (root aid))
    (hnew : tagsFrom (root aid) tags new = st.nextTag)
    (hty : Trusted.MirSemantics.getElem? tys src = some ty)
    (hslot : Trusted.MirSemantics.getElem? ls src = some (.indirect ⟨aid, 0⟩))
    (hsized : isUnsizedTy ty = false)
    (hlive : Live st.mem req ⟨aid, 0, lay.size⟩)
    (hpoint : tbPointeeSize ty none none = some lay.size)
    (hvalid : refValidInMemTb st.mem req ty (.ptr ⟨some aid, 0, .isize⟩)
      (lookupLocalFacts d tmeta.localFacts)
      (lookupPointeeSize d tmeta.pointeeSizes) vtables = .ok ())
    (hfacts : lookupLocalFacts d tmeta.localFacts = { isFreeze := true })
    (hsizes : lookupPointeeSize d tmeta.pointeeSizes = none) :
    ∃ tb, evalRvalueTb tmeta (some d) tys ls ts st (.ref req ty)
        (.ref req ⟨src, []⟩) vtables =
          .ok (.ptr ⟨some aid, 0, .isize⟩, .ptrTag (some st.nextTag), ls, ts,
            { st with nextTag := st.nextTag + 1, tbState := tb }) ∧
      Runs spans root tags tb F ops := by
  let ⟨tb, h1, hr⟩ := reborrow (st := st) (i := i) (parent := 0) (new := new)
    (req := req) (prot := none) (implicit := false) (pt := ty)
    (v := .ptr ⟨some aid, 0, .isize⟩) (vtables := vtables) (sff := []) h hi rfl
    (by rw [hspan]; exact ⟨_, rfl, rfl, .inl ⟨rfl, hpoint⟩⟩)
    (by rw [hspan]; exact hlive) (by rw [hspan]; exact hnew)
  refine ⟨tb, ?_, hr⟩
  rw [hspan] at h1
  have h1 : tbReborrowVal st none .default_ false (.ref req ty)
      (.ptr ⟨some aid, UInt64.ofNat 0, .isize⟩) (.ptrTag (some (root aid)))
      { isFreeze := true } none vtables =
        .ok ({ st with tbState := tb, nextTag := st.nextTag + 1 },
          .ptrTag (some st.nextTag)) := h1
  have hpromote : promoteLocalToMemoryTb tys ls ts st src =
      .ok (ty, ⟨aid, 0⟩, ls, ts, st) := by
    unfold promoteLocalToMemoryTb
    rw [hty, hslot]
    dsimp only
    rw [hsized]
    rfl
  dsimp only [evalRvalueTb]
  unfold evalRefRvalueTb
  dsimp only
  rw [hpromote]
  dsimp only
  rw [mirTy_beq_refl, ite_false_of (fun h => nomatch h), hroot,
    show refValidInMemTb st.mem req ty (.ptr ⟨some aid, UInt64.ofNat 0, .isize⟩)
      (lookupLocalFacts ((some d).getD 0) tmeta.localFacts)
      (lookupPointeeSize ((some d).getD 0) tmeta.pointeeSizes) vtables =
        .ok () from hvalid]
  dsimp only
  rw [show lookupLocalFacts ((some d).getD 0) tmeta.localFacts =
      { isFreeze := true } from hfacts,
    show lookupPointeeSize ((some d).getD 0) tmeta.pointeeSizes = none from
      hsizes, h1]
  rfl

/-- `copy x` of a local in memory. It is a read with the root tag `rt` of the
allocation. -/
theorem load {aid : AllocId} {rt : Nat} {a : Allocation} {tag : TbTagVal}
    {tb : MiriTbState}
    (h : miriPerformRangedAccess st.tbState aid rt 0 lay.size .read
      .visitChildrenOfAccessed = .ok tb)
    (hroot : tbLookupRootTag aid st.allocRootTags = some rt)
    (hty : Trusted.MirSemantics.getElem? tys src = some ty)
    (hslot : Trusted.MirSemantics.getElem? ls src = some (.indirect ⟨aid, 0⟩))
    (hlocal : isSupportedTbLocalTy ty = true)
    (hv : Stored st.mem aid a 0 lay ty v)
    (hplain : tbValBytesProvOk ((a.bytes.drop 0).take lay.size) v ty = true)
    (htag : tbReadValTags aid 0 ty v st.memTags = tag) :
    evalOperandToSlotTb tys ls ts st (.copy ⟨src, []⟩) =
      .ok (ty, some v, tag, ls, ts, { st with tbState := tb }) := by
  have hprov : tbCheckMemProvOk st.mem aid 0 lay.size ty v = true := by
    unfold tbCheckMemProvOk
    rw [hv.find]
    exact hplain
  dsimp only [evalOperandToSlotTb]
  unfold readPlaceTb
  rw [hty, hslot]
  dsimp only
  rw [hlocal, ite_false_of (fun h => nomatch h), hroot]
  unfold loadIndirectTb
  rw [hv.layout]
  dsimp only [tbAccessMem]
  rw [h]
  dsimp only
  rw [hv.load]
  dsimp only
  rw [hprov, htag]
  rfl

/-- `copy *src` of a reference to range `i` of the script. -/
theorem load_ref {i tag : Nat} {from_ : Mutability} {aid : AllocId}
    {off : UInt64} {a : Allocation} {tag' : TbTagVal}
    (h : Runs spans root tags st.tbState F (.access i tag .read :: ops))
    (hi : Nat.blt i spans.length = true)
    (hspan : spanAt spans i = ⟨aid, off.toNat, lay.size⟩)
    (hty : Trusted.MirSemantics.getElem? tys src = some (.ref from_ ty))
    (hslot : Trusted.MirSemantics.getElem? ls src =
      some (.immediate (some (.ptr ⟨some aid, off, .isize⟩))))
    (htag : (Trusted.MirSemantics.getElem? ts src).getD .none =
      .ptrTag (some (tagsFrom (root aid) tags tag)))
    (hsized : isUnsizedTy ty = false) (hplainTy : isRefOrStrTy ty = false)
    (hv : Stored st.mem aid a off.toNat lay ty v)
    (hplain : tbValBytesProvOk ((a.bytes.drop off.toNat).take lay.size) v ty =
      true)
    (htag' : tbReadValTags aid off.toNat ty v st.memTags = tag') :
    ∃ tb, evalOperandToSlotTb tys ls ts st (.copy ⟨src, [.deref]⟩) =
          .ok (ty, some v, tag', ls, ts, { st with tbState := tb }) ∧
      Runs spans root tags tb F ops := by
  let ⟨tb, h1, hr⟩ := h.access hi
  refine ⟨tb, ?_, hr⟩
  rw [hspan] at h1
  have h1 : miriPerformRangedAccess st.tbState aid
    (tagsFrom (root aid) tags tag) off.toNat lay.size .read
    .visitChildrenOfAccessed = .ok tb := h1
  have hprov : tbCheckMemProvOk st.mem aid off.toNat lay.size ty v = true := by
    unfold tbCheckMemProvOk
    rw [hv.find]
    exact hplain
  have hread : readPlaceV2 tys ls st.mem false ⟨src, [.deref]⟩ =
      .ok (ty, some v, ls, st.mem) := by
    unfold readPlaceV2
    rw [hty, hslot]
    dsimp only [List.isEmpty, Bool.not]
    rw [ite_false_of (fun h => nomatch h), ite_false_of (fun h => nomatch h),
      hsized, ite_false_of (fun h => nomatch h), hv.layout]
    dsimp only
    rw [hv.load]
    cases ty <;> first | rfl | cases hplainTy
  have hholder : derefReadsRefHolderTb [.deref] ty = false := by
    cases ty <;> first | rfl | cases hplainTy
  dsimp only [evalOperandToSlotTb]
  unfold readPlaceTb
  rw [hty, hslot, htag]
  dsimp only [readSlotValTb, tbTouchIndexProjs, resolveIndexProjsV2,
    tbExtractPtrTag?, tbCheckDowncastProjs]
  rw [show projsHaveDowncastV2 [.deref] = false from rfl]
  dsimp only [Bool.not]
  rw [ite_false_of (fun h => nomatch h), ite_true_of rfl]
  dsimp only
  rw [hread]
  dsimp only [List.isEmpty]
  rw [hholder, ite_false_of (fun h => nomatch h), ite_true_of rfl]
  unfold tbCommitMemRead
  rw [hv.layout]
  dsimp only [tbAccessMem]
  rw [h1]
  dsimp only
  rw [hprov, htag']
  rfl

/-- `m` after the end of the live allocation `a`. -/
@[expose] noncomputable def ended (m : MemoryState) (a : Allocation) :
    MemoryState :=
  { m with allocations :=
      replaceAllocation { a with live := false } m.allocations }

private theorem any_none {α : Type} {f : α → Bool} (h : ∀ x, f x = false) :
    ∀ xs : List α, xs.any f = false
  | [] => rfl
  | x :: xs => by
    dsimp only [List.any]
    rw [h x, any_none h xs]
    rfl

/-- The end of a local in memory, which is range `i` of the script, in every
state with these borrow trees and this memory. No reference to it is an argument
of a function that still runs. -/
theorem free {i : Nat} {aid : AllocId} {a : Allocation} {m m' : MemoryState}
    {trees : MiriTbState}
    (h : Runs spans root tags trees F (.access i 0 .write :: ops))
    (hi : Nat.blt i spans.length = true)
    (hspan : spanAt spans i = ⟨aid, 0, a.bytes.length⟩)
    (hfind : findAllocation aid m.allocations = some a)
    (hlive : a.live = true) (hmut : a.mutability = .mut)
    (hm : ended m a = m') (haid : aid ≠ 0)
    (hF : ∀ f, f ∈ F → ∀ p, p ∈ f.protectedTags →
      (spanAt spans p.1).aid ≠ aid) :
    ∃ tb, (∀ st : StateTb, st.tbState = trees → st.mem = m →
        tbLookupRootTag aid st.allocRootTags = some (root aid) →
        tbClearAllocTags aid st.memTags = st.memTags →
          deallocateLocalTb st (.indirect ⟨aid, 0⟩) =
            .ok { st with tbState := tb, mem := m' }) ∧
      Runs spans root tags tb F ops := by
  subst hm
  let ⟨tb, h1, hr⟩ := h.access hi
  refine ⟨tb, fun st htrees hmem hroot htags => ?_, hr⟩
  subst htrees hmem
  rw [hspan] at h1
  have h1 : miriPerformRangedAccess st.tbState aid (root aid) 0 a.bytes.length
    .write .visitChildrenOfAccessed = .ok tb := h1
  let ⟨t, htree⟩ := hr.has_tree hi
  rw [hspan] at htree
  unfold deallocateLocalTb
  dsimp only
  rw [hfind, hroot]
  dsimp only
  unfold tbDeallocationAccess
  dsimp only [tbAccessMem]
  rw [h1]
  dsimp only
  rw [htree]
  dsimp only
  rw [hr.unprotected haid hF, any_none fun _ => any_none (fun e => by
    change (e.loc.accessed && false && _) = false
    rw [Bool.and_false]
    rfl) _, ite_false_of (fun h => nomatch h)]
  dsimp only
  unfold deallocateStack
  dsimp only
  rw [ite_false_of (fun h => nomatch h), hfind]
  dsimp only
  rw [hlive, ite_false_of (fun h => nomatch h), hmut]
  dsimp only
  rw [htags]
  unfold ended
  rw [hmut]

/-- The end of such a local in a state without stored pointers. -/
theorem drop {i : Nat} {aid : AllocId} {a : Allocation} {m : MemoryState}
    (h : Runs spans root tags st.tbState F (.access i 0 .write :: ops))
    (hi : Nat.blt i spans.length = true)
    (hspan : spanAt spans i = ⟨aid, 0, a.bytes.length⟩)
    (hroot : tbLookupRootTag aid st.allocRootTags = some (root aid))
    (hfind : findAllocation aid st.mem.allocations = some a)
    (hlive : a.live = true) (hmut : a.mutability = .mut)
    (htags : st.memTags = []) (hm : ended st.mem a = m) (haid : aid ≠ 0)
    (hF : ∀ f, f ∈ F → ∀ p, p ∈ f.protectedTags →
      (spanAt spans p.1).aid ≠ aid) :
    ∃ tb, deallocateLocalTb st (.indirect ⟨aid, 0⟩) =
          .ok { st with tbState := tb, mem := m } ∧
      Runs spans root tags tb F ops :=
  let ⟨tb, h1, hr⟩ := free h hi hspan hfind hlive hmut hm haid hF
  ⟨tb, h1 st rfl rfl hroot (by rw [htags]; rfl), hr⟩

/-- The end of a frame ends its locals one after the other. -/
theorem retire {st1 st2 : StateTb} {slot : LocalSlot} {slots : List LocalSlot}
    (h : deallocateLocalTb st slot = .ok st1)
    (hrest : tbRetireSlots st1 slots = .ok st2) :
    tbRetireSlots st (slot :: slots) = .ok st2 := by
  unfold tbRetireSlots
  rw [h]
  exact hrest

/-- `x = y` of a reference `y`, which is a reborrow. -/
theorem use_retag {opnd : Operand} {pt : MirTy} {tag tag' : TbTagVal}
    {st' st'' : StateTb}
    (hop : evalOperandToSlotTb tys ls ts st opnd =
      .ok (.ref req pt, some v, tag, ls', ts', st'))
    (hvalid : refValidInMemTb st'.mem req pt v { isFreeze := true } none
      vtables = .ok ())
    (hfacts : lookupLocalFacts d tmeta.localFacts = { isFreeze := true })
    (hsizes : lookupPointeeSize d tmeta.pointeeSizes = none)
    (hretag : tmeta.retagSafeUse = true)
    (hre : tbReborrowVal st' none .default_ false (.ref req pt) v tag
      { isFreeze := true } none vtables tmeta.structFieldFacts =
        .ok (st'', tag')) :
    evalRvalueTb tmeta (some d) tys ls ts st (.ref req pt) (.useRetag opnd)
        vtables = .ok (v, tag', ls', ts', st'') := by
  have hvalid : refsValidInMemTb st'.mem (.ref req pt) v { isFreeze := true }
      none vtables tmeta.structFieldFacts = .ok () := by
    refine Eq.trans ?_ hvalid
    cases v <;> rfl
  dsimp only [evalRvalueTb]
  rw [hop]
  dsimp only
  rw [mirTy_beq_refl, ite_false_of (fun h => nomatch h), hfacts, hsizes, hvalid,
    hretag]
  dsimp only
  rw [ite_false_of (fun h => nomatch h), hre]

end

end Anneal.MiriTreeBorrows.Locals

end
