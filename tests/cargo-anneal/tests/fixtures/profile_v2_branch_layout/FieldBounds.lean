-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FieldsSpec
import Tree
import Decode
import Init.Data.List.Lemmas
import Init.Data.List.Nat.TakeDrop
import Init.Data.List.TakeDrop

namespace Fields
open Spec

-- A field bound suffices for converting a slice to a fixed-size array.
theorem slice_length {page : Bytes} {pos size : Nat}
    (bound : pos + size ≤ page.length) :
    ((page.drop pos).take size).length = size := by
  apply List.length_take_of_le
  rw [List.length_drop]
  exact Nat.le_sub_of_add_le' bound

-- The accessor decodes a bounded array. The field predicates use the
-- entire suffix so that a lookup never depends on a separate slice proof.
theorem readNat_take (size : Nat) (bs : Bytes) :
    readNat size (bs.take size) = readNat size bs := by
  induction size generalizing bs with
  | zero => rfl
  | succ size ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      rw [List.take_succ_cons, readNat, readNat, ih]

theorem WordAt.read_slice {page : Bytes} {pos size value : Nat}
    (h : WordAt page pos size value) :
    readNat size ((page.drop pos).take size) = value :=
  (readNat_take _ _).trans h.read

theorem ChildAt.read_slice {page : Bytes} {n i : Nat} {q : Page}
    (h : ChildAt page n i q) :
    readNumber ((page.drop (childPos n i)).take 8) = q := by
  unfold readNumber
  rw [readNat_take]
  exact h.read

theorem Slice.start_le_stop {page data : Bytes} {start stop : Nat}
    (h : Slice page start stop data) : start ≤ stop := by
  rw [h.size]
  exact Nat.le_add_right _ _

-- An exact slice suffices for decoding. The rest of the page need not
-- be decomposed at the same place as the field.
private theorem word_at {page : Bytes} {pos size value : Nat}
    (bound : pos + size ≤ page.length) (fits : value < 256 ^ size)
    (bytes : (page.drop pos).take size = little size value) :
    WordAt page pos size value := by
  refine ⟨bound, fits, bytes, ?_⟩
  rw [← List.take_append_drop size (page.drop pos), bytes, Decode.number fits]

-- Checksum bytes have no prescribed value. Recover both the range of
-- their unsigned interpretation and the exact bytes it accounts for.
private theorem raw_word (size : Nat) (bs : Bytes) (full : size ≤ bs.length) :
    readNat size bs < 256 ^ size ∧
    bs.take size = little size (readNat size bs) := by
  induction size generalizing bs with
  | zero => exact ⟨Nat.zero_lt_succ 0, rfl⟩
  | succ size ih =>
    cases bs with
    | nil => exact False.elim (Nat.not_succ_le_zero size full)
    | cons b bs =>
      let ⟨small, bytes⟩ := ih bs (Nat.le_of_succ_le_succ full)
      have hb : b.toNat < 256 := b.isLt
      let ⟨lo, hi⟩ := Decode.split (y := readNat size bs) hb
      change Nat.div (b.toNat + 256 * readNat size bs) 256 = _ at hi
      have byte : BitVec.ofNat 8 (b.toNat + 256 * readNat size bs) = b :=
        congrArg BitVec.ofFin (Fin.ext lo)
      rw [readNat]
      constructor
      · have step := Nat.add_lt_add_left hb (256 * readNat size bs)
        rw [Nat.add_comm _ b.toNat, ← Nat.mul_succ] at step
        rw [Nat.pow_succ']
        exact Nat.lt_of_lt_of_le step (Nat.mul_le_mul_left 256 small)
      · rw [List.take_succ_cons, little, byte, hi, bytes]

theorem WordAt.of_read {page : Bytes} {pos size value : Nat}
    (bound : pos + size ≤ page.length)
    (read : readNat size (page.drop pos) = value) :
    WordAt page pos size value := by
  have full : size ≤ (page.drop pos).length := by
    rw [List.length_drop]
    exact Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ bound)
  subst value
  let ⟨fit, bytes⟩ := raw_word size _ full
  exact ⟨bound, fit, bytes, rfl⟩

theorem fieldPos_succ {xs : List Bytes} {i : Nat} (start : Nat)
    (hi : i < xs.length) :
    fieldPos start xs (i + 1) = fieldPos start xs i + (xs[i]'hi).length := by
  unfold fieldPos
  rw [List.take_succ_eq_append_getElem hi, List.flatten_append,
    List.flatten_singleton, List.length_append, Nat.add_assoc]

private theorem split_data (xs : List Bytes) (i : Nat) :
    xs.flatten = (xs.take i).flatten ++ (xs.drop i).flatten := by
  rw [← List.flatten_append, List.take_append_drop]

theorem fieldPos_le (start : Nat) (xs : List Bytes) (i : Nat) :
    fieldPos start xs i ≤ start + xs.flatten.length := by
  rw [split_data xs i, List.length_append]
  exact Nat.add_le_add_left (Nat.le_add_right _ _) _

-- The two absolute boundaries justify subtraction even for equal ends.
private theorem slice_at {page tail : Bytes} {xs : List Bytes} {start i : Nat}
    (room : start + xs.flatten.length ≤ page.length)
    (data : page.drop start = xs.flatten ++ tail) (hi : i < xs.length) :
    Slice page (fieldPos start xs i) (fieldPos start xs (i + 1))
      (xs[i]'hi) := by
  have size := fieldPos_succ start hi
  refine ⟨size, Nat.le_trans (fieldPos_le _ _ _) room, ?_⟩
  rw [size, Nat.add_sub_cancel_left, fieldPos, ← List.drop_drop, data,
    split_data xs i, List.append_assoc, List.drop_left,
    List.drop_eq_getElem_cons hi, List.flatten_cons, List.append_assoc,
    List.take_left]

theorem fieldPos_fixed {xs : List Bytes} {start w i : Nat}
    (fits : fitsColumn (some w) start xs) (hi : i ≤ xs.length) :
    fieldPos start xs i = start + w * i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [fieldPos_succ start hi, ih (Nat.le_of_lt hi),
      fits _ (List.getElem_mem hi), Nat.mul_succ, Nat.add_assoc]

-- Skipping i encoded ends advances the data cursor by exactly the
-- combined length of the first i fields. The table suffix is unrestricted.
private theorem drop_ends (start : Nat) (xs : List Bytes) (i : Nat)
    (hi : i ≤ xs.length) (tail : Bytes) :
    (ends start xs ++ tail).drop (4 * i) =
      ends (fieldPos start xs i) (xs.drop i) ++ tail := by
  induction i generalizing start xs with
  | zero => rfl
  | succ i ih =>
    cases xs with
    | nil => exact False.elim (Nat.not_succ_le_zero i hi)
    | cons x xs =>
      rw [ends, List.append_assoc, Nat.mul_succ, Nat.add_comm (4 * i),
        ← List.drop_drop, List.drop_left' (Tree.little_length _ _),
        ih _ xs (Nat.le_of_succ_le_succ hi), List.drop_succ_cons]
      unfold fieldPos
      rw [List.take_succ_cons, List.flatten_cons, List.length_append,
        Nat.add_assoc]

theorem slot_le {i n : Nat} (hi : i < n) (base size : Nat) :
    base + size * i + size ≤ base + size * n := by
  rw [Nat.add_assoc, ← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left size hi) _

private theorem offset_at {page rest : Bytes} {xs : List Bytes}
    {table start i : Nat} (fits : fitsColumn none start xs)
    (room : table + 4 * xs.length ≤ page.length)
    (data : page.drop table = ends start xs ++ rest) (hi : i < xs.length) :
    WordAt page (table + 4 * i) 4 (fieldPos start xs (i + 1)) := by
  apply word_at (Nat.le_trans (slot_le hi _ _) room)
    (Nat.lt_of_le_of_lt (fieldPos_le _ _ _) fits)
  rw [← List.drop_drop, data, drop_ends start xs i (Nat.le_of_lt hi),
    List.drop_eq_getElem_cons hi, ends, List.append_assoc,
    List.take_left' (Tree.little_length _ _), fieldPos_succ start hi]

-- The first field witnesses any fixed width, including zero. Bounding
-- that field by the page proves that the width fits in a 64-bit usize.
private theorem column {page tail rest : Bytes} {xs : List Bytes}
    {width : Option Nat} {table start : Nat}
    (small : page.length < 18446744073709551616) (ne : 0 < xs.length)
    (fits : fitsColumn width start xs)
    (tables : table + offsetBytes xs.length width.isSome ≤ start)
    (room : start + xs.flatten.length ≤ page.length)
    (slots : page.drop table = offsets width start xs ++ rest)
    (data : page.drop start = xs.flatten ++ tail) :
    Column page width table start xs := by
  have off : width = none → ∀ i, i < xs.length →
      WordAt page (table + 4 * i) 4 (fieldPos start xs (i + 1)) := by
    intro hw i hi
    subst width
    have top := Nat.le_trans (Nat.le_add_right _ _) room
    exact offset_at fits (Nat.le_trans tables top) slots hi
  have locate : ∀ i, i ≤ xs.length →
      boundary page width table start i = fieldPos start xs i := by
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      cases width with
      | none => exact (off rfl i hi).read
      | some w => exact (fieldPos_fixed fits hi).symm
  refine ⟨tables, room, ?_, off, locate, ?_⟩
  · intro w hw
    subst width
    have bound := Nat.le_trans (fieldPos_le start xs 1) room
    rw [fieldPos_fixed fits ne, Nat.mul_one] at bound
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) bound) small
  · intro i hi
    rw [locate i (Nat.le_of_lt hi), locate (i + 1) hi]
    exact slice_at room data hi

theorem Column.last {page : Bytes} {width : Option Nat} {table start : Nat}
    {xs : List Bytes} (h : Column page width table start xs) :
    boundary page width table start xs.length = start + xs.flatten.length := by
  rw [h.locate _ (Nat.le_refl _), fieldPos, List.take_length]

theorem Column.bound {page : Bytes} {width : Option Nat} {table start i : Nat}
    {xs : List Bytes} (h : Column page width table start xs)
    (hi : i ≤ xs.length) :
    boundary page width table start i ≤ page.length := by
  rw [h.locate _ hi]
  exact Nat.le_trans (fieldPos_le _ _ _) h.dataBound

theorem value_start_eq {c : Config} {page : Bytes} {xs : List Entry}
    (h : Column page c.keyWidth 4 (keyStart c xs.length) (xs.map Prod.fst)) :
    valueStart c page xs.length =
      keyStart c xs.length + (xs.map Prod.fst).flatten.length := by
  have last := h.last
  rw [List.length_map] at last
  exact last

private theorem header {page rest : Bytes} {tag pad : BitVec 8} {n : Nat}
    (small : page.length < 18446744073709551616)
    (positive : 0 < n) (count : n < 65536)
    (form : page = [tag, pad] ++ little 2 n ++ rest) :
    Header page tag n := by
  subst page
  refine ⟨small, rfl, positive, word_at ?_ count rfl⟩
  rw [List.length_append]
  exact Nat.le_add_right _ _

theorem leaf_field_law : LeafFieldLaw := by
  intro c s p xs placed ne count
  let ⟨hk, hv, pad, _, _, tail, stored, _, small⟩ := placed
  let n := xs.length
  let ks := xs.map Prod.fst
  let vs := xs.map Prod.snd
  let keyBase := keyStart c n
  let valueBase := keyBase + ks.flatten.length
  let kt := offsets c.keyWidth keyBase ks
  let vt := offsets c.valueWidth valueBase vs
  let page := image c pad xs ++ tail
  have positive : 0 < n := List.length_pos_iff.mpr ne
  have nk : ks.length = n := List.length_map _
  have nv : vs.length = n := List.length_map _
  have keyTableLen : kt.length = offsetBytes n c.keyWidth.isSome :=
    (Tree.offset_length _ _ _).trans (by rw [nk])
  have valueTableLen : vt.length = offsetBytes n c.valueWidth.isSome :=
    (Tree.offset_length _ _ _).trans (by rw [nv])
  have form : page = [1, pad] ++ little 2 n ++
      (kt ++ (vt ++ (ks.flatten ++ (vs.flatten ++ tail)))) := by
    unfold page image
    simp only [List.append_assoc]
    rfl
  have keySlots : page.drop 4 = kt ++ (vt ++ (ks.flatten ++
      (vs.flatten ++ tail))) := by rw [form]; rfl
  have valueSlots : page.drop (valueTable c n) =
      vt ++ (ks.flatten ++ (vs.flatten ++ tail)) := by
    rw [valueTable, ← List.drop_drop, keySlots, List.drop_left' keyTableLen]
  have keyData : page.drop keyBase = ks.flatten ++ (vs.flatten ++ tail) := by
    change page.drop (valueTable c n + offsetBytes n c.valueWidth.isSome) = _
    rw [← List.drop_drop, valueSlots, List.drop_left' valueTableLen]
  have valueData : page.drop valueBase = vs.flatten ++ tail := by
    unfold valueBase
    rw [← List.drop_drop, keyData, List.drop_left]
  have room : valueBase + vs.flatten.length ≤ page.length := by
    unfold page
    rw [List.length_append, Tree.image_length, leafSize, payload,
      ← Nat.add_assoc (keyStart _ _)]
    exact Nat.le_add_right _ _
  have keyCol : Column page c.keyWidth 4 keyBase ks :=
    column small (by rw [nk]; exact positive) hk
      (by rw [nk]; exact Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) room) keySlots keyData
  have last : valueStart c page n = valueBase := value_start_eq keyCol
  refine ⟨page, stored, header small positive count form, keyCol, ?_⟩
  change Column page c.valueWidth (valueTable c n) (valueStart c page n) vs
  rw [last]
  exact column small (by rw [nv]; exact positive) hv
    (by rw [nv]; exact Nat.le_add_right _ _) room valueSlots valueData

theorem leaf_fields {c : Config} {s : Store} {p : Page} {xs : List Entry}
    (h : Spec.leaf c s p xs) : ∃ page, s p = some page ∧ LeafFields c page xs :=
  leaf_field_law c s p xs h.2.2.2 h.1 h.2.1

-- Both slices belong to the same row, even if a column is entirely empty.
theorem LeafFields.entry {c : Config} {page : Bytes} {xs : List Entry}
    {i : Nat} (h : LeafFields c page xs) (hi : i < xs.length) :
    let n := xs.length
    let key := boundary page c.keyWidth 4 (keyStart c n)
    let value := boundary page c.valueWidth (valueTable c n)
      (valueStart c page n)
    Slice page (key i) (key (i + 1)) (xs[i]'hi).1 ∧
      Slice page (value i) (value (i + 1)) (xs[i]'hi).2 := by
  have k := h.keys.field i (by rw [List.length_map]; exact hi)
  have v := h.values.field i (by rw [List.length_map]; exact hi)
  rw [List.getElem_map] at k v
  exact ⟨k, v⟩

private theorem branch_table (n : Nat) :
    branchTable n = 8 + 16 * (n + 1) + 8 * (n + 1) := by
  rw [Nat.add_assoc 8, ← Nat.add_mul]
  rfl

-- Each child array stays within its own region up to and including
-- the final slot at index n, even when the key table is empty.
theorem child_bound {n i : Nat} (hi : i ≤ n) :
    childPos n i + 8 ≤ branchTable n := by
  rw [branch_table]
  exact slot_le (Nat.lt_succ_of_le hi) _ 8

theorem checksum_bound {n i : Nat} (hi : i ≤ n) :
    checksumPos i + 16 ≤ 8 + 16 * (n + 1) :=
  slot_le (Nat.lt_succ_of_le hi) 8 16

private theorem checksum_at {page sums rest : Bytes} {n i : Nat}
    (slots : page.drop 8 = sums ++ rest)
    (size : sums.length = 16 * (n + 1))
    (room : 8 + 16 * (n + 1) ≤ page.length) (hi : i ≤ n) :
    WordAt page (checksumPos i) 16 (readNat 16 (sums.drop (16 * i))) := by
  have bound : 16 * i + 16 ≤ sums.length := by
    rw [size, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left 16 (Nat.succ_le_succ hi)
  have full : 16 ≤ (sums.drop (16 * i)).length := by
    rw [List.length_drop]
    exact Nat.le_sub_of_add_le' bound
  let ⟨fits, bytes⟩ := raw_word 16 _ full
  apply word_at (Nat.le_trans (checksum_bound hi) room) fits
  have before : (sums.take (16 * i)).length = 16 * i :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) bound)
  have split := congrArg (fun xs => xs ++ rest)
    (List.take_append_drop (16 * i) sums).symm
  rw [← List.take_append_drop 16 (sums.drop (16 * i)), List.append_assoc,
    List.append_assoc _ _ rest] at split
  rw [checksumPos, ← List.drop_drop, slots, split, List.drop_left' before,
    List.take_left' (slice_length bound), bytes]

private theorem child_at {page rest : Bytes} {ps : List Page} {n i : Nat}
    (slots : page.drop (8 + 16 * (n + 1)) = ps.flatMap Page.encode ++ rest)
    (count : ps.length = n + 1) (ok : ∀ q, q ∈ ps → q.valid)
    (room : branchTable n ≤ page.length) (hi : i ≤ n) :
    ∃ q, ps[i]? = some q ∧ ChildAt page n i q := by
  have j : i < ps.length := Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le hi) count.symm
  let q := ps[i]'j
  have len : ((ps.take i).flatMap Page.encode).length = 8 * i := by
    rw [Tree.pages_length, List.length_take_of_le (Nat.le_of_lt j)]
  have form := congrArg (List.flatMap Page.encode)
    (List.take_append_drop i ps).symm
  rw [List.flatMap_append, List.drop_eq_getElem_cons j,
    List.flatMap_cons] at form
  have data : page.drop (childPos n i) =
      q.encode ++ ((ps.drop (i + 1)).flatMap Page.encode ++ rest) := by
    rw [childPos, ← List.drop_drop, slots, form, List.append_assoc,
      List.drop_left' len, List.append_assoc]
  refine ⟨q, List.getElem?_eq_getElem j, Nat.le_trans (child_bound hi) room,
    ?_, ?_⟩
  · rw [data, List.take_left' (show q.encode.length = 8 from
      Tree.little_length _ _)]
  · rw [data, Decode.page (ok q (List.getElem_mem j))]

theorem branch_field_law : BranchFieldLaw := by
  intro c s p ps ks used h ok
  have length := (Tree.branch_length h).1
  let ⟨ne, count, np, fits, store, pad, rest, sums, hr, hs, image⟩ := h
  let ⟨_, _, tail, stored, _, small⟩ := store
  let n := ks.length
  let keys := branchKeyStart c n
  let page := used ++ tail
  let head := [2, pad] ++ little 2 n ++ rest
  let table := offsets c.keyWidth keys ks
  have positive : 0 < n := List.length_pos_iff.mpr ne
  have hh : head.length = 8 := by
    unfold head
    rw [List.length_append, hr]
    rfl
  have sumLen : sums.length = 16 * (n + 1) := hs.trans (by rw [np])
  have ptrLen : (ps.flatMap Page.encode).length = 8 * (n + 1) :=
    (Tree.pages_length ps).trans (by rw [np])
  have room : keys + ks.flatten.length ≤ page.length := by
    unfold page
    rw [List.length_append, length]
    exact Nat.le_add_right _ _
  have tables : branchTable n ≤ page.length := Nat.le_trans
    (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) room)
  have pointers : 8 + 16 * (n + 1) ≤ page.length := by
    rw [branch_table] at tables
    exact Nat.le_trans (Nat.le_add_right _ _) tables
  have form : used =
      head ++ (sums ++ (ps.flatMap Page.encode ++ (table ++ ks.flatten))) := by
    rw [image]
    unfold head
    simp only [List.append_assoc]
    rfl
  have sumsEq : checksums used n = sums := by
    rw [checksums, form, List.drop_left' hh, List.take_left' sumLen]
  have sumsAt : page.drop 8 = sums ++ (ps.flatMap Page.encode ++
      (table ++ (ks.flatten ++ tail))) := by
    unfold page
    rw [form, List.append_assoc, List.drop_left' hh]
    simp only [List.append_assoc]
  have ptrAt : page.drop (8 + 16 * (n + 1)) =
      ps.flatMap Page.encode ++ (table ++ (ks.flatten ++ tail)) := by
    rw [← List.drop_drop, sumsAt, List.drop_left' sumLen]
  have slots : page.drop (branchTable n) =
      table ++ (ks.flatten ++ tail) := by
    rw [branch_table, ← List.drop_drop, ptrAt, List.drop_left' ptrLen]
  have data : page.drop keys = ks.flatten ++ tail := by
    unfold keys branchKeyStart
    rw [← List.drop_drop, slots, List.drop_left' (Tree.offset_length _ _ _)]
  refine ⟨page, stored, ?_, np,
    column small positive fits (Nat.le_refl _) room slots data, ?_, ?_, ?_⟩
  · have pageForm := congrArg (fun xs => xs ++ tail) form
    rw [List.append_assoc] at pageForm
    unfold head at pageForm
    rw [List.append_assoc] at pageForm
    exact header small positive count pageForm
  · rw [sumsEq]
    exact sumLen
  · intro i hi
    rw [sumsEq]
    exact checksum_at sumsAt sumLen pointers hi
  · exact fun _ hi => child_at ptrAt np ok tables hi

theorem branch_fields {c : Config} {s : Store} {p : Page} {ps : List Page}
    {ks : List Bytes} {used : Bytes} (h : Spec.branch c s p ps ks used)
    (ok : ∀ q, q ∈ ps → q.valid) :
    ∃ page, s p = some page ∧ BranchFields c page used ps ks :=
  branch_field_law c s p ps ks used h ok

end Fields
