-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditShape

namespace EditRecord
open SharedHeap SharedUse Trusted.MirAst Trusted.MirSemantics
open Spec PageInput EditInput EditShape EditMir
open LeafInput (builder)
open LeafRecord (widthBytes widthLength widthField widthProv
  sliceBytes sliceField)
open Anneal.MirWp (ite_bool_false)

-- The encoder visits the page slice first, then fills the preceding
-- 32 bytes with the key and value widths.
theorem pack (kw vw : Option Nat) (page : Bytes) (k : fits kw) (v : fits vw)
    (small : page.length < 2 ^ 63) : ∃ bs, Stored kw vw page bs := by
  let bs := widthBytes kw ++ (widthBytes vw ++ sliceBytes page.length)
  have len : bs.length = 48 := by
    rw [List.length_append, List.length_append, widthLength, widthLength]
    rfl
  have key : (bs.drop 0).take 16 = widthBytes kw := by
    rw [List.drop_zero, ← widthLength kw, List.take_left]
  have rest : bs.drop 16 = widthBytes vw ++ sliceBytes page.length := by
    rw [← widthLength kw, List.drop_left]
  have value : (bs.drop 16).take 16 = widthBytes vw := by
    rw [rest, ← widthLength vw, List.take_left]
  have data : (bs.drop 32).take 16 = sliceBytes page.length := by
    have offset : 32 = 16 + (widthBytes vw).length := by rw [widthLength]
    rw [offset, ← List.drop_drop, rest, List.drop_left]
    rfl
  have checked : checkValV2 (record kw vw page) ty_3 = true :=
    Bool.and_eq_true_iff.mpr ⟨width_ok k,
      Bool.and_eq_true_iff.mpr ⟨width_ok v, rfl⟩⟩
  let slice := MirTy.ref .mut (.slice (.int .i8 false))
  let ⟨enc, dec⟩ := sliceField small
  refine ⟨bs, k, v, small, len, checked, ?_, ?_, data.symm ▸ dec, ?_,
    key.symm ▸ widthField k, value.symm ▸ widthField v⟩
  · let pad := fun n => List.replicate n AllocByte.uninit
    have putData : overwriteBytesAt (pad 48) 32 (sliceBytes page.length) =
        some (pad 32 ++ sliceBytes page.length) := rfl
    have putKey : overwriteBytesAt (pad 32 ++ sliceBytes page.length) 0
        (widthBytes kw) =
        some (widthBytes kw ++ (pad 16 ++ sliceBytes page.length)) := by
      unfold overwriteBytesAt
      rw [widthLength]
      rfl
    change (if !checkValV2 (record kw vw page) ty_3 then
        Except.error FaultKind.unsupported
      else encodeStructFieldsV2 profileV2TargetEndian
        (pad 48) [32, 0, 16] [slice, opt, opt]
        [view page, width kw, width vw]) = _
    rw [checked, ite_bool_false (b := !true) rfl]
    simp only [slice, encodeStructFieldsV2, enc, (widthField k).encoded,
      (widthField v).encoded, putData, putKey]
    cases kw <;> cases vw <;> rfl
  · change (if !Nat.beq bs.length 48 then Except.error FaultKind.unsupported
      else match decodeStructFieldsV2 profileV2TargetEndian bs
          [32, 0, 16] [slice, opt, opt] with
        | .error e => .error e
        | .ok none => .ok none
        | .ok (some vs) => .ok (some (Val.tuple vs))) = _
    rw [len, ite_bool_false (b := !Nat.beq 48 48) rfl]
    simp only [slice, decodeStructFieldsV2,
      show layoutOfTyV2 slice = some ⟨16, 3⟩ from rfl,
      show layoutOfTyV2 opt = some ⟨16, 3⟩ from rfl,
      key, value, data, dec, (widthField k).decoded, (widthField v).decoded,
      record]
  · rw [data]
    rfl

variable {kw vw : Option Nat} {page : Bytes} {bs : List AllocByte}
  {m : MemoryState}

-- Edits change the page contents while preserving the address and length
-- stored in the receiver.
theorem sameLength (h : Stored kw vw page bs) {other : Bytes}
    (eq : other.length = page.length) : Stored kw vw other bs := by
  have data : view other = view page := by
    unfold view
    rw [eq]
  have same : record kw vw other = record kw vw page := by
    unfold record
    rw [data]
  exact { h with
    small := eq.symm ▸ h.small
    checked := same.symm ▸ h.checked
    encoded := same.symm ▸ h.encoded
    decoded := same.symm ▸ h.decoded
    data := data.symm ▸ h.data }

theorem provenance (h : Stored kw vw page bs) :
    tbValBytesProvOk bs (record kw vw page) ty_3 = true :=
  Bool.and_eq_true_iff.mpr ⟨h.lengthClean,
    Bool.and_eq_true_iff.mpr ⟨widthProv h.key,
      Bool.and_eq_true_iff.mpr ⟨widthProv h.value, rfl⟩⟩⟩

theorem receiverRef (mode : Mutability) (h : Stored kw vw page bs)
    (found : findAllocation 2 m.allocations = some ⟨2, 3, .mut, bs, true⟩) :
    refValidInMemTb m mode ty_3 (.ptr builder) {} none = .ok () ∧
    tbLoadRefPointee m ty_3 (.ptr builder) =
      .ok (some (record kw vw page)) := by
  have bounds : checkRefAllocTb m 2 0 48 (some 3) mode =
      .ok ⟨2, 3, .mut, bs, true⟩ := by
    have size : isInBounds ⟨2, 3, .mut, bs, true⟩ 0 48 = true :=
      Nat.ble_eq_true_of_le (Nat.le_of_eq h.length.symm)
    simp only [checkRefAllocTb, found, size]
    cases mode <;> rfl
  have whole : decodeValV2 profileV2TargetEndian ty_3 (bs.take 48) =
      .ok (some (record kw vw page)) := by
    rw [List.take_of_length_le (Nat.le_of_eq h.length), h.decoded]
  constructor
  · have outer : refValidInMemTb m mode ty_3 (.ptr builder) {} none =
        (match checkRefAllocTb m 2 0 48 (some 3) mode with
        | .error e => Except.error e
        | .ok a => tbDecodeOwnedValid m (mode.beq .mut) [2] ty_3
            ((a.bytes.drop 0).take 48)) := by
      cases mode <;> rfl
    rw [outer, bounds]
    dsimp only [tbDecodeOwnedValid]
    rw [List.drop_zero, whole]
    cases kw <;> cases vw <;> rfl
  · unfold tbLoadRefPointee
    rw [show layoutOfTyV2 ty_3 = some ⟨48, 3⟩ from rfl]
    dsimp only [builder]
    rw [found]
    dsimp only
    rw [show (0 : UInt64).toNat = 0 from rfl, List.drop_zero, whole]

-- Entry follows the mutable page slice even for a shared receiver.
theorem nested {mode : Mutability}
    (load : tbLoadRefPointee m ty_3 (.ptr builder) =
      .ok (some (record kw vw page)))
    (slice : refValidInMemTb m .mut (.slice (.int .i8 false))
      (view page) {} none = .ok ()) :
    tbEntryNestedRefsValid m (.ref mode ty_3) (.ptr builder) = .ok () := by
  change (match tbLoadRefPointee m ty_3 (.ptr builder) with
    | .error e => Except.error e
    | .ok none => .ok ()
    | .ok (some dv) => tbNestedRefsValidAt m 2 ty_3 dv) = _
  rw [load]
  dsimp only [record, tbNestedRefsValidAt, tbNestedRefsWalk,
    tbNestedRefsWalkList]
  rw [tbNestedRefsWalk, slice]
  cases kw <;> cases vw <;> rfl

end EditRecord
