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
public import Anneal.MirWp.V2Memory.RefValidCore
public import Anneal.MirWp.V2Memory.Refs

public section

/-!
What allocations hold. A local gets an allocation of its own if the function
takes a reference to it.
-/

namespace Anneal.MiriTreeBorrows

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.V2Memory.Internal Anneal.Generic

/-- Valid memory of a caller has one allocation for each number. -/
theorem find_of_valid {cm : CallerMemory} (h : validCallerMemory cm = true) :
    ∀ a, a ∈ cm.allocations →
      findAllocation a.allocId cm.allocations = some a :=
  findAllocation_in_allocIdsValid [] cm.allocations [] (fun _ h => nomatch h)
    (fun _ h => nomatch h) h

/-- Allocation `aid`, which is live, holds `v` of type `ty` at `off`. -/
structure Held (m : MemoryState) (aid : AllocId) (a : Allocation) (off : Nat)
    (lay : LayoutData) (ty : MirTy) (v : Val) : Prop where
  layout : layoutOfTyV2 ty = some lay
  find : findAllocation aid m.allocations = some a
  live : a.live = true
  bounds : isInBounds a off lay.size = true
  aligned : isAligned a off lay.alignLog2 = true
  decodes : decodeValV2 profileV2TargetEndian ty
    ((a.bytes.drop off).take lay.size) = .ok (some v)

theorem Held.load {m : MemoryState} {aid : AllocId} {a : Allocation} {off : Nat}
    {lay : LayoutData} {ty : MirTy} {v : Val} (h : Held m aid a off lay ty v) :
    loadIndirectV2 m ty ⟨aid, off⟩ = .ok (some v) := by
  unfold loadIndirectV2
  rw [h.layout]
  dsimp only
  rw [readBytes_ok_of_alloc (place := ⟨aid, off⟩) h.find h.live h.bounds
    h.aligned]
  exact h.decodes

/-- It can also be written. -/
structure Stored (m : MemoryState) (aid : AllocId) (a : Allocation) (off : Nat)
    (lay : LayoutData) (ty : MirTy) (v : Val) : Prop
    extends Held m aid a off lay ty v where
  writable : a.mutability = .mut

/-- `m` with `bytes` at `off` of its allocation `a`. -/
@[expose] noncomputable def spliced (m : MemoryState) (a : Allocation)
    (off : Nat) (bytes : List AllocByte) : MemoryState :=
  let bytes := a.bytes.take off ++ bytes ++ a.bytes.drop (off + bytes.length)
  { m with
    allocations := replaceAllocation { a with bytes } m.allocations }

/-- A plain sized pointee cannot be an optional cursor. Its populated
variant would need to contain a shared reference. -/
theorem not_cursor_option {ty : MirTy} (h : unsupportedSizedRefV2 ty = false) :
    isCursorOption ty = false := by
  induction ty using cursorOptionTargetV2.fun_cases with
  | case1 | case2 => cases h
  | case3 ty other => rw [isCursorOption, cursorOptionTargetV2.eq_2 _ other]; rfl

namespace Stored

variable {m : MemoryState} {aid : AllocId} {a : Allocation} {off : Nat}
  {lay : LayoutData} {ty : MirTy} {v : Val}

theorem load (h : Stored m aid a off lay ty v) :
    loadIndirectV2 m ty ⟨aid, off⟩ = .ok (some v) := h.toHeld.load

/-- A value stays in a memory that keeps its allocation. -/
theorem keep {m' : MemoryState} {keep : AllocId → Bool}
    (h : Stored m aid a off lay ty v) (hm : MemFrameExt keep m m')
    (hk : keep aid = true) : Stored m' aid a off lay ty v :=
  { h with find := hm.frameEq aid a hk h.find }

/-- A reference to a stored value without references is valid. -/
theorem valid {req : Mutability} {off : UInt64}
    (h : Stored m aid a off.toNat lay ty v) (hsized : isRefOrStrTy ty = false)
    (hfmt : MirTy.beq ty .fmtFormatter = false)
    (hdata : unsupportedSizedRefV2 ty = false)
    (hkey : isKeyEnumReceiverV2 ty = false)
    (hcell : tyContainsUnsafeCellOrAtomic ty = false)
    (hview : isByteViewV2 ty = false)
    (hloans : keyBufferLoansV2 m ty v = .ok [])
    (howned : recOwnedValidFromV2 m (Mutability.beq req .mut) [aid] ty v =
      .ok ()) :
    refValidInMem m req ty (.ptr ⟨some aid, off, .isize⟩) = .ok () := by
  have hw : ∀ b c : Bool,
      (b && c && !Mutability.beq a.mutability .mut) = false := fun b c => by
    rw [h.writable]
    exact Bool.and_false _
  rw [refValidInMem_ptr_eq m req ty _ hsized hfmt]
  unfold refPtrBody
  rw [ite_bool_false (not_cursor_option hdata), ite_bool_false hkey,
    ite_bool_false hdata, h.layout]
  dsimp only
  rw [h.find]
  dsimp only
  rw [ite_bool_false (by rw [h.live, h.bounds, h.aligned]; rfl),
    ite_bool_false (hw _ _), hcell, ite_bool_false rfl, h.decodes]
  dsimp only
  rw [hview, ite_bool_false rfl, hloans]
  exact howned

end Stored

/-! ## The allocation of a local -/

/-- The next allocation of `m`, with the contents `bytes`. -/
@[expose] def slotOf (m : MemoryState) (align : Nat) (bytes : List AllocByte) :
    Allocation :=
  { allocId := m.nextAllocId, alignLog2 := align, mutability := .mut
    bytes := bytes, live := true }

/-- `m` with this allocation. -/
@[expose] def withSlot (m : MemoryState) (align : Nat)
    (bytes : List AllocByte) : MemoryState :=
  { nextAllocId := m.nextAllocId + 1
    allocations := m.allocations ++ [slotOf m align bytes]
    exposedAllocs := m.exposedAllocs }

private theorem replace_last {a a' : Allocation}
    (hid : a'.allocId = a.allocId) : ∀ {xs : List Allocation},
      findAllocation a.allocId xs = none →
      replaceAllocation a' (xs ++ [a]) = xs ++ [a']
  | [], _ => by
    unfold replaceAllocation
    rw [List.nil_append]
    dsimp only
    rw [hid, nat_beq_refl]
    rfl
  | x :: xs, h => by
    unfold findAllocation at h
    cases hx : Nat.beq x.allocId a.allocId with
    | true => rw [hx] at h; cases h
    | false =>
      rw [hx] at h
      rw [List.cons_append]
      unfold replaceAllocation
      rw [hid, hx, replace_last hid h]
      rfl

section Slot

variable {m : MemoryState} {ty : MirTy} {v : Val} {lay : LayoutData}
  {bytes : List AllocByte}

private theorem take_all {α : Type} : ∀ (xs : List α), xs.take xs.length = xs
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (take_all xs)

private theorem slot_aligned (a : Allocation) {align : Nat}
    (h : a.alignLog2 = align) : isAligned a 0 align = true := by
  unfold isAligned
  rw [h, (nat_ble_iff align align).mpr (Nat.le_refl _),
    show Nat.mod 0 (Nat.pow 2 align) = 0 from Nat.zero_mod _]
  rfl

/-- The new allocation, and the others as before. -/
theorem slot_frame (keep : AllocId → Bool) {align : Nat} (h : CanonicalMem m)
    (hsize : bytes.length < isizeMaxBytes) (halign : align ≤ 29) :
    MemFrameExt keep m (withSlot m align bytes) ∧
      findAllocation m.nextAllocId (withSlot m align bytes).allocations =
        some (slotOf m align bytes) :=
  append_fresh_alloc_memFrameExt keep h hsize halign

/-- The value of a local moves to an allocation of its own. -/
theorem store_slot (h : CanonicalMem m) (hlay : layoutOfTyV2 ty = some lay)
    (henc : encodeValV2 profileV2TargetEndian ty v = .ok bytes)
    (hlen : bytes.length = lay.size) :
    storeIndirectV2 (allocateStack m lay).1 ty ⟨m.nextAllocId, 0⟩ v =
      .ok (withSlot m lay.alignLog2 bytes) := by
  let old := slotOf m lay.alignLog2 (List.replicate lay.size .uninit)
  have hnone : findAllocation old.allocId m.allocations = none :=
    findAllocation_none_of_canonicalMem_ge h (Nat.le_refl _)
  have hfind : findAllocation m.nextAllocId
      (withSlot m lay.alignLog2 (List.replicate lay.size .uninit)).allocations =
        some old := findAllocation_append_singleton_self hnone
  have hlen' : old.bytes.length = lay.size := list_replicate_length _ _
  unfold storeIndirectV2
  rw [hlay]
  dsimp only
  rw [henc]
  change writeBytes (withSlot m lay.alignLog2 (List.replicate lay.size .uninit))
    ⟨m.nextAllocId, 0⟩ lay.alignLog2 bytes = _
  unfold writeBytes
  dsimp only
  rw [hfind]
  dsimp only
  cases h0 : Nat.beq bytes.length 0 with
  | true =>
    have h0 : bytes.length = 0 := nat_eq_of_beq h0
    have hs : lay.size = 0 := hlen.symm.trans h0
    rw [ite_true_of rfl, slot_aligned old (align := lay.alignLog2) rfl,
      ite_false_of (fun h => nomatch h), hs]
    cases bytes with
    | nil => rfl
    | cons _ _ => cases h0
  | false =>
    have hb : isInBounds old 0 bytes.length = true := by
      unfold isInBounds
      rw [hlen', hlen, Nat.zero_add]
      exact (nat_ble_iff _ _).mpr (Nat.le_refl _)
    rw [ite_false_of (fun h => nomatch h),
      ite_bool_false (by
        rw [hb, slot_aligned old (align := lay.alignLog2) rfl]
        rfl)]
    have hdrop : old.bytes.drop (0 + bytes.length) = [] := by
      rw [Nat.zero_add]
      exact List.drop_eq_nil_of_le (by rw [hlen', hlen]; exact Nat.le_refl _)
    have hnew : { old with bytes := (old.bytes.take 0 ++ bytes ++
        old.bytes.drop (0 + bytes.length)) } =
          slotOf m lay.alignLog2 bytes := by
      rw [hdrop, List.append_nil]
      rfl
    dsimp only [old, slotOf] at hnew
    dsimp only [old, slotOf]
    rw [hnew]
    have hreplace : replaceAllocation (slotOf m lay.alignLog2 bytes)
        (m.allocations ++ [old]) =
          m.allocations ++ [slotOf m lay.alignLog2 bytes] :=
      replace_last (a := old) (a' := slotOf m lay.alignLog2 bytes) rfl hnone
    exact congrArg (fun allocs : List Allocation =>
      (Except.ok (MemoryState.mk (m.nextAllocId + 1) allocs m.exposedAllocs) :
        Except FaultKind MemoryState)) hreplace

/-- The value of a local that has moved to memory. -/
theorem slot_stored (h : CanonicalMem m) (hlay : layoutOfTyV2 ty = some lay)
    (hlen : bytes.length = lay.size) (hsize : lay.size < isizeMaxBytes)
    (halign : lay.alignLog2 ≤ 29)
    (hdec : decodeValV2 profileV2TargetEndian ty bytes = .ok (some v)) :
    Stored (withSlot m lay.alignLog2 bytes) m.nextAllocId
      (slotOf m lay.alignLog2 bytes) 0 lay ty v where
  layout := hlay
  find := (slot_frame keepAll h (by rw [hlen]; exact hsize) halign).2
  live := rfl
  writable := rfl
  bounds := by
    unfold isInBounds slotOf
    dsimp only
    rw [hlen, Nat.zero_add]
    exact (nat_ble_iff _ _).mpr (Nat.le_refl _)
  aligned := slot_aligned _ rfl
  decodes := by
    unfold slotOf
    dsimp only
    rw [List.drop_zero, ← hlen, take_all]
    exact hdec

end Slot

end Anneal.MiriTreeBorrows

end
