-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BulkInputSpec
import RemoveEntry

namespace BulkInput
open Trusted.MirAst Trusted.MirSemantics Spec EraseMir
open Anneal.MirWp PageInput SharedHeap EditShape

private theorem size (ids : List Nat) :
    (words ids).length = ids.length * 8 := by
  unfold words
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]
    rfl

private theorem wordCheck {m : MemoryState} {p : PtrVal} {n : UInt64}
    {v : Val} (ok : sliceFromRawPartsCheck m false 8 3 p n = .ok v) :
    refValidInMem m .shared (.slice (.int .isize false)) (.slicePtr p n) =
      .ok () := by
  unfold refValidInMem
  dsimp only
  rw [ite_bool_false (rfl : (!isSizedNoRefV2Ty (.int .isize false) &&
    !isOwnedDataTyV2 (.int .isize false)) = false),
    show layoutOfTyV2 (.int .isize false) = some ⟨8, 3⟩ from rfl]
  dsimp only
  rw [show Mutability.beq .shared .mut = false from rfl, ok]

private theorem slice {m : MemoryState} {ids : List Nat}
    (found : findAllocation 3 m.allocations =
      some ⟨3, 3, .shared, storage (words ids), true⟩)
    (small : ids.length < 65536) :
    refValidInMem m .shared (.slice (.int .isize false)) (indexSlice ids) =
      .ok () := by
  have init (ys : Bytes) : isSliceAllInit (storage ys) = true := by
    induction ys with
    | nil => rfl
    | cons _ _ ih => exact ih
  have fit : ids.length * 8 < isizeMaxBytes :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.le_of_lt small)) (by decide)
  have bound : isInBounds ⟨3, 3, .shared, storage (words ids), true⟩
      0 (ids.length * 8) = true := by
    change Nat.ble (0 + ids.length * 8) (storage (words ids)).length = true
    rw [Nat.zero_add, show (storage (words ids)).length = (words ids).length
      from List.length_map _, size]
    exact Nat.ble_eq_true_of_le (Nat.le_refl _)
  unfold indexSlice
  apply wordCheck (v := indexSlice ids)
  unfold sliceFromRawPartsCheck sliceRefRawCheck
  dsimp only
  rw [toNat_uint64_ofNat_lt (Nat.lt_trans small (by decide)),
    blt_true_of_lt fit, found]
  dsimp only
  rw [show (0 : UInt64).toNat = 0 from rfl, bound]
  change (if !isSliceAllInit ((storage (words ids)).take (ids.length * 8))
    then Except.error FaultKind.undefined else .ok (indexSlice ids)) = _
  rw [isSliceAllInit_take _ _ (init (words ids))]
  rfl

private theorem valid : BodyStaticAdmittedTb program body_1 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [CompactStart.types]
  decide

private theorem helper : BodyStaticAdmittedTb program body_16 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [CompactStart.types]
  decide

private abbrev params :=
  [MirTy.ref .mut EditMir.ty_3, .ref .shared (.slice (.int .isize false))]

private theorem refs {kw vw : Option Nat} {page : Bytes} {bs : List AllocByte}
    {ids : List Nat} (stored : Stored kw vw page bs) (small : ids.length < 65536) :
    entryRefsValidTb {} (entryMemoryWithCaller (memory page bs ids)) 1
      params (query page bs ids).args [] = true := by
  let m := entryMemoryWithCaller (memory page bs ids)
  let ⟨checked, load⟩ := EditRecord.receiverRef (m := m) .mut stored rfl
  have outer : refsValidInMemTb m (.ref .mut EditMir.ty_3)
      (.ptr LeafInput.builder) (lookupLocalFacts 1 []) (lookupPointeeSize 1 [])
        [] [] = .ok () := checked
  have inner := EditRecord.nested (mode := .mut) load
    (LeafTypes.sliceRef (m := m) (mode := .mut) (id := 1) rfl stored.small)
  have indices : refsValidInMemTb m (.ref .shared (.slice (.int .isize false)))
      (indexSlice ids) (lookupLocalFacts 2 []) (lookupPointeeSize 2 [])
        [] [] = .ok () := slice (m := m) rfl small
  dsimp only [entryRefsValidTb, params, query, tbRefsValidList]
  rw [outer, inner, indices]
  rfl

private theorem caller {kw vw : Option Nat} {page : Bytes} {bs : List AllocByte}
    {ids : List Nat} (stored : Stored kw vw page bs) (small : ids.length < 65536) :
    validCallerMemory (memory page bs ids) = true := by
  change (true && Nat.blt bs.length isizeMaxBytes && true &&
    (true && Nat.blt (storage page).length isizeMaxBytes && true &&
      (true && Nat.blt (storage (words ids)).length isizeMaxBytes && true &&
        true))) = true
  have limit := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.le_of_lt small))
    (by decide : 65536 * 8 < isizeMaxBytes)
  rw [stored.length, show (storage page).length = page.length from List.length_map _,
    show (storage (words ids)).length = (words ids).length from List.length_map _,
    size, blt_true_of_lt limit, blt_true_of_lt (show page.length < isizeMaxBytes from stored.small)]
  rfl

theorem admitted {c : Config} {page : Bytes} {ids : List Nat}
    (small : page.length < 2 ^ 63) (hk : fits c.keyWidth)
    (hv : fits c.valueWidth) (size : ids.length < 65536) :
    Admitted c page ids := by
  let ⟨bs, stored⟩ := EditRecord.pack _ _ page hk hv small
  refine ⟨⟨body_1, rfl, rfl, valid, bs, stored.encoded, ?_⟩,
    ⟨body_16, rfl, rfl, helper⟩⟩
  dsimp only [ValidEntryArgsTb, ValidEntryArgsTbWith]
  rw [show (body_1.locals.drop 1).take body_1.argumentCount = params from rfl]
  refine ⟨caller stored size, rfl, refs stored size, fun _ => ?_, rfl⟩
  change spansPairwiseDisjoint [(true, 2, 0, 48),
    (false, 3, 0, (UInt64.ofNat ids.length).toNat * 8)] = true
  simp only [spansPairwiseDisjoint, spanDisjointWith, spanDisjoint,
    show (!Nat.beq 2 3) = true from rfl, Bool.or_true]
  rfl

end BulkInput
