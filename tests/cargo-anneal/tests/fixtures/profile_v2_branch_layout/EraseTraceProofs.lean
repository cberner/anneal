-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EraseTraceSpec
import RemoveProofs
import BulkProofs
import EraseBudget
import BulkArgs
import EditUpdate
import CompactProofs
import LeafHeaderSpec

namespace EraseTrace
open Trusted.MirAst Trusted.MirSemantics Spec PageInput LeafErase

theorem patch_step {page : Bytes} {s : Shift} (h : ShiftSafe page s) :
    EditExec.Signed (-Int.ofNat s.amount) ∧
    LeafEdit.updateEnd none s.pos (-Int.ofNat s.amount) page =
      some (shiftEnd page s) := by
  let x := readNat 4 (page.drop s.pos)
  let ⟨room, le, bound, _⟩ := h
  have sum : Int.ofNat x + -Int.ofNat s.amount = Int.ofNat (x - s.amount) :=
    (Int.sub_eq_add_neg.symm.trans (Int.ofNat_sub le).symm)
  have size : Int.ofNat s.amount < (2 ^ 63 : Int) :=
    (Int.ofNat_lt (m := 2 ^ 63)).mpr
      (Nat.lt_trans (Nat.lt_of_le_of_lt le bound) (by decide))
  have upper : Int.ofNat (x - s.amount) < (4294967296 : Int) :=
    (Int.ofNat_lt (m := 4294967296)).mpr
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) bound)
  refine ⟨⟨Int.neg_le_neg (Int.le_of_lt size), Int.lt_of_le_of_lt
    (Int.neg_le_neg (Int.natCast_nonneg s.amount)) (by decide : (0 : Int) < 2 ^ 63)⟩,
    ?_⟩
  unfold LeafEdit.updateEnd
  dsimp only
  rw [ite_eq_right (show ¬ (none : Option Nat).isSome = true from nofun)]
  dsimp only [x] at sum upper
  rw [sum, ite_eq_left ⟨room, Int.natCast_nonneg _, upper⟩]
  rfl

theorem offsets {one : Bool} {c : Config} {n limit : Nat} {ds : List Removal}
    {page : Bytes} (safe : Safe one c n limit ds page)
    (count : LeafEdit.count page = n) (small : page.length < 2 ^ 63)
    (hk : fits c.keyWidth) (hv : fits c.valueWidth) : Offsets c n page ds := by
  intro pre s post cut buf d
  let ⟨len, _, header, _⟩ := safe.patch_frame cut
  let ⟨checked, same⟩ := safe.slot_input cut
  let ⟨signed, step⟩ := patch_step checked
  have num : LeafEdit.count buf = n := header.trans count
  have lt : buf.length < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_of_eq len) small
  refine ⟨len, num, same, signed, ?_⟩
  have mem : s ∈ updates c n ds := by
    rw [cut]
    exact List.mem_append_right pre (.head _)
  unfold updates at mem
  let ⟨j, hj, side⟩ := scan_slot mem
  rw [Nat.zero_add] at hj
  have fit : j < 2 ^ 64 := Nat.lt_trans hj (Nat.lt_trans safe.2.1 (by decide))
  cases side with
  | inl key =>
    have pos : s.pos = EditExec.pos true c.keyWidth buf j := key.2
    refine ⟨true, j, hj, key.1, pos, ?_⟩
    exact (EditUpdate.key _ _ _ _ _ _ hk hv lt fit signed (by
      rw [← pos]
      change LeafEdit.updateEnd c.keyWidth _ _ _ = _
      rw [key.1]
      exact step)).2.2
  | inr value =>
    have pos : s.pos = EditExec.pos false c.keyWidth buf j := by
      rw [value.2, EditExec.pos, num, valueTable, slot_eq c.keyWidth]
      rfl
    refine ⟨false, j, hj, value.1, pos, ?_⟩
    exact (EditUpdate.value _ _ _ _ _ _ hk hv lt fit signed (by
      rw [← pos]
      change LeafEdit.updateEnd c.valueWidth _ _ _ = _
      rw [value.1]
      exact step)).2.2

-- The copy helper uses an explicit length. The model writes the bytes
-- read from a slice. The bound on the end equates the two lengths.
private theorem moved {a : Compact.Input} (ok : Compact.Bounded a) :
    Compact.moved a = move a.page a.src a.dst a.stop := by
  unfold move write
  rw [read_length (Nat.le_trans ok.limit ok.bound)]
  rfl

theorem runs {limit src dst : Nat} {page : Bytes} {hs : List Span}
    (safe : SweepSafe limit page src dst hs)
    (bound : limit ≤ page.length) (small : page.length < 2 ^ 63) :
    Runs limit page src dst hs (sweep limit page src dst hs) := by
  induction hs generalizing src dst page with
  | nil =>
    let a : Compact.Input := ⟨page, src, dst, limit, limit⟩
    have ok : Compact.Bounded a :=
      ⟨small, safe.1.1, safe.1.2.1, Nat.le_refl _, bound⟩
    refine ⟨CompactProof.prove .tail a ok, ?_⟩
    rw [moved ok]
    rfl
  | cons h hs ih =>
    let a : Compact.Input := ⟨page, src, dst, h.start, h.stop⟩
    let ⟨copy, order, endOk, rest⟩ := safe
    have ok : Compact.Bounded a :=
      ⟨small, copy.1.1, copy.1.2.1, order, Nat.le_trans endOk bound⟩
    refine ⟨CompactProof.prove .hole a ok, ?_⟩
    rw [moved ok]
    exact ih rest (by rw [copy.2.1]; exact bound)
      (by rw [copy.2.1]; exact small)

theorem ranges {c : Config} {xs : List Entry} {page : Bytes}
    {ids : List Nat} {bs : List AllocByte}
    (h : Reader.Leaf c page xs bs) (legal : Legal xs.length ids) :
    Ranges c page xs (plan c xs ids) := by
  refine ⟨bs, h, ?_⟩
  intro r hr
  unfold plan LeafErase.ranges at hr
  let ⟨i, mem, eq⟩ := SharedNodes.mapSource hr
  subst r
  have lt := legal.2 _ mem
  have k : i < (xs.map Prod.fst).length := by rw [List.length_map]; exact lt
  have v : i < (xs.map Prod.snd).length := by rw [List.length_map]; exact lt
  have first : Fields.valueStart c page xs.length = valueStart c xs := by
    have endKey := h.fields.keys.last
    rw [List.length_map] at endKey
    exact endKey
  have calls := h.row i lt
  dsimp only at calls
  rw [h.fields.keys.locate _ (Nat.le_of_lt k), h.fields.keys.locate _ k,
    h.fields.values.locate _ (Nat.le_of_lt v), h.fields.values.locate _ v,
    first] at calls
  exact calls

theorem fixed {one : Bool} {c : Config} {n limit : Nat} {ds : List Removal}
    {page : Bytes} (safe : Safe one c n limit ds page)
    (small : page.length < 2 ^ 63) (hk : fits c.keyWidth)
    (hv : fits c.valueWidth) : Fixed c n page ds := by
  have bound := Nat.lt_of_le_of_lt (safe.shift_bound (Nat.le_refl _)) small
  refine ⟨bound, ?_⟩
  intro pre post cut buf key i x hi hx width
  let ⟨len, _⟩ := safe.patch_frame cut
  have lt : buf.length < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_of_eq len) small
  have fit := Nat.lt_trans hi (Nat.lt_trans safe.2.1 (by decide : 65536 < 2 ^ 64))
  have signed : EditExec.Signed (-Int.ofNat x) :=
    ⟨Int.neg_le_neg (Int.le_of_lt
      ((Int.ofNat_lt (m := 2 ^ 63)).mpr (Nat.lt_of_le_of_lt hx bound))),
      Int.lt_of_le_of_lt (Int.neg_le_neg (Int.natCast_nonneg x))
        (by decide : (0 : Int) < 2 ^ 63)⟩
  have call : EditExec.UpdateLaw key := by
    cases key
    · exact EditUpdate.value
    · exact EditUpdate.key
  refine (call _ _ _ _ _ _ hk hv lt fit signed ?_).2.2
  cases h : (if key then c.keyWidth else c.valueWidth) with
  | none => exact False.elim (width h)
  | some _ => rfl

private theorem sameLength {limit src dst : Nat} {page : Bytes}
    {hs : List Span} (safe : SweepSafe limit page src dst hs) :
    (sweep limit page src dst hs).1.length = page.length := by
  induction hs generalizing src dst page with
  | nil => exact safe.2.1
  | cons h hs ih =>
    let ⟨copy, _, _, rest⟩ := safe
    exact (ih rest).trans copy.2.1

theorem result {prog : Program} (cache : Header.CachedLaw prog)
    (one : Bool) {c : Config} {s : Store} {p : Page} {xs : List Entry}
    {page : Bytes} {ids : List Nat} (h : leaf c s p xs) (hp : s p = some page)
    (small : page.length < 2 ^ 63) (hk : fits c.keyWidth)
    (hv : fits c.valueWidth) (legal : Legal xs.length ids) :
    Result one c p xs ids page := by
  let ⟨_, _, _, _, _, input⟩ := cache c s p xs page h hp small hk hv
  let ⟨safe, erased⟩ := erase one h hp legal
  refine ⟨⟨safe, erased⟩, ranges input legal,
    offsets safe (LeafEdit.positions h hp).1 small hk hv,
    fixed safe small hk hv, ?_, erased.layout, erased.empty_iff, ?_⟩
  · intro eq
    subst one
    let ⟨_, _, _, bound, _, sweep, _⟩ := safe
    have len := (safe.patch_frame
      (List.append_nil (updates c xs.length (plan c xs ids))).symm).1
    have count := Nat.lt_of_le_of_lt safe.1 safe.2.1
    rw [plan_length] at count
    refine ⟨BulkInput.admitted small hk hv count, EraseCalc.check safe small,
      runs sweep (Nat.le_trans bound (Nat.le_of_eq len.symm))
      (Nat.lt_of_le_of_lt (Nat.le_of_eq len) small), ?_⟩
    intro _ _ moved
    have same : moved.length = page.length := (sameLength sweep).trans len
    let ⟨bs, stored⟩ := EditRecord.pack _ _ moved hk hv
      (Nat.lt_of_le_of_lt (Nat.le_of_eq same) small)
    let input := EditContext.Data.mk c.keyWidth c.valueWidth moved bs
    have fits : 4 ≤ moved.length := Nat.le_trans safe.2.2.1
      (Nat.le_trans bound (Nat.le_of_eq same.symm))
    refine ⟨bs, stored.encoded, ?_⟩
    unfold removeRanges
    rw [plan_length]
    exact BulkTail.prove (d := input) stored safe.2.1 fits
  · intro fewer
    let out := removeRanges one c xs.length (leafSize c xs) (plan c xs ids) page
    let next : Store := fun _ => some out
    have live := (erased.live fewer (next := next) rfl).1
    let ⟨_, bs, _, _, _, output⟩ := cache c next p _ out live rfl
      (Nat.lt_of_le_of_lt (Nat.le_of_eq erased.2.1) small) hk hv
    exact ⟨bs, output⟩

theorem single {prog : Program} (cache : Header.CachedLaw prog) : SingleLaw := by
  intro c s p xs page i h hp small hk hv hi
  have done := result cache true h hp small hk hv (legal_single hi)
  let d : Removal := ⟨i, field (keyStart c xs.length) (xs.map Prod.fst) i,
    field (valueStart c xs) (xs.map Prod.snd) i⟩
  have safe : Safe true c xs.length (leafSize c xs) [d] page := done.1.1
  have begins : keyStart c xs.length ≤ d.key.start := Nat.le_add_right _ _
  have moves := single_moves safe
  have cursors := single_destinations safe begins
  refine ⟨done, single_updates c d hi, moves, cursors, ?_⟩
  intro _ mid
  let ⟨_, count, header, cap, _⟩ := safe
  let ⟨one, two, three, four, _⟩ := moves
  let a := RemoveTail.Plan.mk c xs.length (leafSize c xs) d
  have bounds : RemoveTail.Bounds a := by
    rw [keyStart_eq] at begins
    have gap := cursors.2.2.1
    rw [keyStart_eq] at gap
    exact ⟨hi, count, one.1.2.1, two.1.2.1, begins,
      bytePos_mono _ _ (Nat.le_succ i), three.1.2.1,
      bytePos_mono _ _ (Nat.le_succ i), four.1.2.1, gap,
      one.1.2.2.2, two.1.2.2.2, three.1.2.2.2,
      Nat.lt_of_le_of_lt cap (Nat.lt_trans small (by decide))⟩
  have eq : mid.length = page.length :=
    (safe.patch_frame (List.append_nil (updates c xs.length [d])).symm).1
  let ⟨bs, stored⟩ := EditRecord.pack _ _ mid hk hv
    (Nat.lt_of_le_of_lt (Nat.le_of_eq eq) small)
  let input := EditContext.Data.mk c.keyWidth c.valueWidth mid bs
  have fits : 4 ≤ mid.length := Nat.le_trans header
    (Nat.le_trans cap (Nat.le_of_eq eq.symm))
  exact ⟨bs, stored.encoded, RemoveTail.prove (d := input)
    bounds stored rfl fits moves⟩

theorem bulk {prog : Program} (cache : Header.CachedLaw prog) : BulkLaw :=
  fun _ _ _ _ _ _ => result cache false

end EraseTrace
