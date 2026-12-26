-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawShape

namespace RawRecord
open SharedHeap SharedUse Trusted.MirAst Trusted.MirSemantics
open Spec PageInput RawInput RawShape Anneal.MirWp
open LeafRecord (wordBytes widthBytes sliceBytes wordField widthField sliceField
  widthLength widthProv)

private abbrev slice := MirTy.ref .mut (.slice (.int .i8 false))

variable {page : Bytes} {w : Option Nat} {n i : Nat} {bs : List AllocByte}

private theorem prefixLength (w : Option Nat) (len n : Nat) :
    (widthBytes w ++ sliceBytes len ++ wordBytes n).length = 40 := by
  rw [List.length_append, List.length_append, widthLength]
  rfl

-- The encoder visits the slice before the width even though the width
-- comes first in memory. Both counts are full pointer-sized words.
private theorem encodeBranch (fit : fits w) (small : page.length < 2 ^ 63)
    (count : n < 2 ^ 64) (written : i < 2 ^ 64) :
    let v := (Kind.branch w n i).record page
    checkValV2 v RawMir.ty_2 = true ∧
    encodeValV2 profileV2TargetEndian RawMir.ty_2 v =
      .ok (widthBytes w ++ sliceBytes page.length ++ wordBytes n ++
        wordBytes i) := by
  intro v
  have checked : checkValV2 v RawMir.ty_2 = true :=
    Bool.and_eq_true_iff.mpr ⟨width_ok fit,
      Bool.and_eq_true_iff.mpr ⟨SharedArith.word_ok count,
        Bool.and_eq_true_iff.mpr ⟨SharedArith.word_ok written, rfl⟩⟩⟩
  refine ⟨checked, ?_⟩
  let pad := fun m => List.replicate m AllocByte.uninit
  let data := sliceBytes page.length
  let key := widthBytes w
  have len : (key ++ data).length = 32 := by
    rw [List.length_append, widthLength]
    rfl
  have putData : overwriteBytesAt (pad 48) 16 data =
      some (pad 16 ++ (data ++ pad 16)) :=
    CountReceiver.putField (pad 16) (pad 16) (pad 16) data rfl rfl
  have putWidth : overwriteBytesAt (pad 16 ++ (data ++ pad 16)) 0 key =
      some (key ++ (data ++ pad 16)) :=
    CountReceiver.putField [] (pad 16) (data ++ pad 16) key rfl (widthLength w)
  have putCount : overwriteBytesAt (key ++ data ++ pad 16) 32 (wordBytes n) =
      some (key ++ data ++ (wordBytes n ++ pad 8)) :=
    CountReceiver.putField _ (pad 8) (pad 8) _ len rfl
  have putWritten := CountReceiver.putField _ (pad 8) [] (wordBytes i)
    (prefixLength w page.length n) rfl
  dsimp only [key, data] at putData putWidth putCount
  simp only [List.append_assoc, List.append_nil] at putCount putWritten
  change (if !checkValV2 v RawMir.ty_2 then Except.error FaultKind.unsupported
    else encodeStructFieldsV2 profileV2TargetEndian (pad 48)
      [16, 0, 32, 40] [slice, opt, usize, usize]
      [view page, width w, word n, word i]) = _
  rw [checked, ite_bool_false (b := !true) rfl]
  simp only [encodeStructFieldsV2, (sliceField small).1,
    (widthField fit).encoded, (wordField count).encoded,
    (wordField written).encoded, putData, putWidth, putCount, putWritten,
    List.append_assoc]

private theorem pack (fit : fits w) (narrow : n < 65536) (bound : i ≤ n)
    (small : page.length < 2 ^ 63) :
    Stored (.branch w n i) page (widthBytes w ++ sliceBytes page.length ++
      wordBytes n ++ wordBytes i) := by
  have count : n < 2 ^ 64 := Nat.lt_trans narrow (by decide)
  have written := Nat.lt_of_le_of_lt bound count
  let ⟨checked, enc⟩ := encodeBranch fit small count written
  let bs := widthBytes w ++ sliceBytes page.length ++ wordBytes n ++ wordBytes i
  have len : bs.length = 48 := by
    rw [List.length_append, prefixLength]
    rfl
  have atWidth : (bs.drop 0).take 16 = widthBytes w := by
    simp only [bs, List.drop_zero, List.append_assoc]
    rw [← widthLength w, List.take_left]
  have rest : bs.drop 16 =
      sliceBytes page.length ++ (wordBytes n ++ wordBytes i) := by
    simp only [bs, List.append_assoc]
    rw [← widthLength w, List.drop_left]
  have atData : (bs.drop 16).take 16 = sliceBytes page.length := by
    rw [rest]
    rfl
  have atCount : (bs.drop 32).take 8 = wordBytes n := by
    rw [show 32 = 16 + 16 from rfl, ← List.drop_drop, rest]
    rfl
  have atWritten : (bs.drop 40).take 8 = wordBytes i := by
    rw [show 40 = 16 + 24 from rfl, ← List.drop_drop, rest]
    rfl
  have data := (sliceField small).2
  refine ⟨small, len, checked, enc, ?_, ?_, ?_, fit, narrow, bound,
    atWidth.symm ▸ widthField fit, atCount.symm ▸ wordField count,
    atWritten.symm ▸ wordField written⟩
  · change (if !Nat.beq bs.length 48 then Except.error FaultKind.unsupported
      else match decodeStructFieldsV2 profileV2TargetEndian bs
          [16, 0, 32, 40] [slice, opt, usize, usize] with
        | .error k => .error k
        | .ok none => .ok none
        | .ok (some vs) => .ok (some (Val.tuple vs))) = _
    rw [len, ite_bool_false (b := !Nat.beq 48 48) rfl]
    simp only [decodeStructFieldsV2,
      show layoutOfTyV2 slice = some ⟨16, 3⟩ from rfl,
      show layoutOfTyV2 opt = some ⟨16, 3⟩ from rfl,
      show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl,
      atWidth, atData, atCount, atWritten, data, (widthField fit).decoded,
      (wordField count).decoded, (wordField written).decoded, Kind.record]
  · rw [Kind.offset, atData]
    exact data
  · rw [Kind.offset, atData]
    rfl

theorem branch (page : Bytes) (w : Option Nat) (n i : Nat) (fit : fits w)
    (narrow : n < 65536) (bound : i ≤ n) (small : page.length < 2 ^ 63) :
    ∃ bs, Stored (.branch w n i) page bs :=
  ⟨_, pack fit narrow bound small⟩

theorem mutator (page : Bytes) (small : page.length < 2 ^ 63) :
    ∃ bs, Stored .mutator page bs := by
  let ⟨enc, dec⟩ := sliceField small
  refine ⟨sliceBytes page.length, small, rfl, rfl, ?_, ?_, dec, rfl, True.intro⟩
  · change encodeStructFieldsV2 profileV2TargetEndian
      (List.replicate 16 .uninit) [0] [slice] [view page] = _
    rw [encodeStructFieldsV2, enc]
    rfl
  · change (match decodeValV2 profileV2TargetEndian slice
        (sliceBytes page.length) with
      | .error k => Except.error k
      | .ok none => .ok none
      | .ok (some v) => .ok (some (Val.tuple [v]))) = _
    rw [dec]
    rfl

theorem update (h : Stored (.branch w n i) page bs) (j : Nat) (bound : j ≤ n) :
    Stored (.branch w n j) page (bs.take 40 ++ wordBytes j) := by
  let ⟨fit, narrow, oldBound, _⟩ := h.fields
  have old := pack fit narrow oldBound h.small
  rw [Except.ok.inj (h.encoded.symm.trans old.encoded),
    ← prefixLength w page.length n, List.take_left]
  exact pack fit narrow bound h.small

-- Neither receiver stores the page contents. A write to the backing
-- allocation preserves the receiver as long as the page length is unchanged.
theorem sameLength {kind : Kind} (h : Stored kind page bs) {page' : Bytes}
    (same : page'.length = page.length) : Stored kind page' bs := by
  have data : view page' = view page := by
    unfold view
    rw [same]
  have record : kind.record page' = kind.record page := by
    cases kind <;> simp only [Kind.record, data]
  exact { h with
    small := same.symm ▸ h.small
    checked := record.symm ▸ h.checked
    encoded := record.symm ▸ h.encoded
    decoded := record.symm ▸ h.decoded
    data := data.symm ▸ h.data }

theorem frame (h : Stored (.branch w n i) page bs) (page' : Bytes) (j : Nat)
    (same : page'.length = page.length) (bound : j ≤ n) :
    encodeValV2 profileV2TargetEndian RawMir.ty_2
      ((Kind.branch w n j).record page') = .ok (bs.take 40 ++ wordBytes j) :=
  (sameLength (update h j bound) same).encoded

-- Field 3 ends at the allocation boundary. The caller separately checks
-- the Tree Borrows write access to the receiver.
theorem storeWritten (h : Stored (.branch w n i) page bs) {m : MemoryState}
    {j : Nat}
    (found : findAllocation 2 m.allocations = some ⟨2, 3, .mut, bs, true⟩)
    (bound : j ≤ n) :
    storeIndirectV2 m usize ⟨2, 40⟩ (word j) =
      .ok { m with
        allocations := replaceAllocation
          ⟨2, 3, .mut, bs.take 40 ++ wordBytes j, true⟩ m.allocations } := by
  have fit : j < 2 ^ 64 :=
    Nat.lt_of_le_of_lt bound (Nat.lt_trans h.fields.2.1 (by decide))
  have len : bs.length = 48 := h.length
  simp only [storeIndirectV2, show layoutOfTyV2 usize = some ⟨8, 3⟩ from rfl,
    (wordField fit).encoded, writeBytes, found, isInBounds, len,
    show (wordBytes j).length = 8 from rfl, show 40 + 8 = 48 from rfl,
    List.drop_of_length_le (Nat.le_of_eq len), List.append_nil]
  rfl

theorem provenance {kind : Kind} (h : Stored kind page bs) :
    tbValBytesProvOk bs (kind.record page) kind.ty = true := by
  cases kind with
  | branch w n i =>
    let ⟨_, _, _, key, count, written⟩ := h.fields
    exact Bool.and_eq_true_iff.mpr ⟨h.lengthClean,
      Bool.and_eq_true_iff.mpr ⟨widthProv key,
        Bool.and_eq_true_iff.mpr ⟨count.clean,
          Bool.and_eq_true_iff.mpr ⟨written.clean, rfl⟩⟩⟩⟩
  | mutator => exact Bool.and_eq_true_iff.mpr ⟨h.lengthClean, rfl⟩

end RawRecord
