-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BranchBuildSpec
import Tree
import Decode
import Init.Data.List.Lemmas
import Init.Data.List.TakeDrop
import Init.Data.List.Nat.TakeDrop

namespace BranchBuild
open Spec

private theorem stride {i j : Nat} (h : i < j) (base step : Nat) :
    base + step * i + step ≤ base + step * j := by
  rw [Nat.add_assoc, ← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left step h) base

theorem pointers_end (n : Nat) : pointerAt n (n + 1) = endAt n 0 := by
  unfold pointerAt checksumAt endAt
  rw [Nat.add_assoc, ← Nat.add_mul]
  rfl

theorem child_bounds {i n : Nat} (hi : i ≤ n) : ChildBounds n i := by
  have h : i < n + 1 := Nat.succ_le_succ hi
  refine ⟨Nat.le_add_right _ _, stride h 8 16, Nat.le_add_right _ _, ?_⟩
  rw [← pointers_end]
  exact stride h _ _

private theorem pointers_before_table (n : Nat) :
    pointerAt n 0 ≤ endAt n 0 := by
  rw [← pointers_end]
  exact Nat.le_add_right _ _

private theorem pointers_length {ps : List Page} {n i : Nat}
    (hi : i ≤ ps.length) :
    pointerAt n 0 + ((ps.take i).flatMap Page.encode).length =
      pointerAt n i := by
  rw [Tree.pages_length, List.length_take_of_le hi]
  rfl

private theorem table_le (width : Option Nat) (n : Nat) :
    endAt n 0 ≤ dataStart width n := Nat.le_add_right _ _

private theorem data_le (width : Option Nat) (ks : List Bytes) :
    dataStart width ks.length ≤ size width ks := Nat.le_add_right _ _

-- Derive this split from take_append_drop to keep the same assumptions as
-- the reader. The library's take_add also pulls in choice and quotients.
private theorem take_add {α : Type} {xs : List α} {i j : Nat} :
    xs.take (i + j) = xs.take i ++ (xs.drop i).take j := by
  have eq := List.take_append_drop i (xs.take (i + j))
  rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _),
    ← List.take_drop] at eq
  exact eq.symm

private theorem key_mono {i j : Nat} (h : i ≤ j) (width : Option Nat)
    (ks : List Bytes) : keyAt width ks i ≤ keyAt width ks j := by
  let ⟨d, eq⟩ := Nat.le.dest h
  subst j
  unfold keyAt
  rw [take_add, List.flatten_append, List.length_append]
  exact Nat.add_le_add_left (Nat.le_add_right _ _) _

theorem keys_end (width : Option Nat) (ks : List Bytes) :
    keyAt width ks ks.length = size width ks := by
  unfold keyAt
  rw [List.take_length]
  rfl

private theorem take_step {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : xs.take (i + 1) = xs.take i ++ [x] := by
  rw [List.take_add_one, h]
  rfl

private theorem data_step {ks : List Bytes} {i : Nat} {key : Bytes}
    (h : ks[i]? = some key) :
    (ks.take (i + 1)).flatten = (ks.take i).flatten ++ key := by
  rw [take_step h, List.flatten_append, List.flatten_singleton]

private theorem fixed_length {w : Nat} {xs : List Bytes}
    (h : ∀ x, x ∈ xs → x.length = w) : xs.flatten.length = w * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatten_cons, List.length_append, h x (.head _),
      ih (fun y hy => h y (.tail _ hy)), List.length_cons, Nat.mul_succ,
      Nat.add_comm]

theorem fixed_key_at {ks : List Bytes} {i w : Nat} (hi : i ≤ ks.length)
    (h : ∀ x, x ∈ ks → x.length = w) :
    keyAt (some w) ks i = dataStart (some w) ks.length + w * i := by
  unfold keyAt
  have hk : ∀ x, x ∈ ks.take i → x.length = w :=
    fun x hx => h x (List.mem_of_mem_take hx)
  rw [fixed_length hk, List.length_take_of_le hi]

-- The cursor stays within the requested size even if the new absolute
-- position is too large for the four-byte table.
theorem key_range {ks : List Bytes} {i : Nat} {key : Bytes}
    (width : Option Nat) (h : ks[i]? = some key) :
    keyAt width ks i + key.length = keyAt width ks (i + 1) ∧
    keyAt width ks (i + 1) ≤ size width ks := by
  let ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
  have last := key_mono hi width ks
  rw [keys_end] at last
  refine ⟨?_, last⟩
  unfold keyAt
  rw [data_step h, List.length_append, Nat.add_assoc]

theorem key_bounds {ks : List Bytes} {width : Option Nat} {i : Nat}
    {key : Bytes} (fits : fitsColumn width (dataStart width ks.length) ks)
    (h : ks[i]? = some key) : KeyBounds width ks i key := by
  let ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
  let ⟨advance, last⟩ := key_range width h
  refine ⟨Nat.le_add_right _ _, advance, last, ?_⟩
  cases width with
  | some w =>
    exact ⟨fixed_key_at (Nat.le_of_lt hi) fits,
      fits key (List.mem_of_getElem? h)⟩
  | none =>
    exact ⟨Nat.le_add_right _ _, stride hi _ 4, Nat.lt_of_le_of_lt last fits⟩

theorem layout {c : Config} {p : Page} {page : Bytes} {ps : List Page}
    {ks : List Bytes} (h : Ready c p page ps ks) :
    Layout c.keyWidth ks page.length := by
  let ⟨_, _, _, small, room, ne, count, _, fits⟩ := h
  refine ⟨List.length_pos_iff.mpr ne, count, Nat.lt_of_le_of_lt count
    (by decide), table_le _ _, keys_end _ _, room, small,
    fun _ hi => child_bounds hi, fun _ _ atKey => key_bounds fits atKey, ?_⟩
  intro i j lt
  exact ⟨stride lt _ 16, stride lt _ 8, stride lt _ 4, key_mono lt _ _⟩

-- A bounded splice leaves both sides intact. State the frame for arbitrary
-- cuts so later writes can preserve a whole column with one equality.
private structure Patch (before after : Bytes) (pos : Nat) (data : Bytes) :
    Prop where
  capacity : after.length = before.length
  placed : holds after pos data
  left : ∀ j, j ≤ pos → after.take j = before.take j
  right : ∀ j, pos + data.length ≤ j → after.drop j = before.drop j

private theorem split_append {xs ys : Bytes} {i : Nat} (h : i ≤ xs.length) :
    (xs ++ ys).take i = xs.take i ∧ (xs ++ ys).drop i = xs.drop i ++ ys := by
  have split : xs ++ ys = xs.take i ++ (xs.drop i ++ ys) := by
    rw [← List.append_assoc, List.take_append_drop]
  have len := List.length_take_of_le h
  rw [split, List.take_left' len, List.drop_left' len]
  exact ⟨rfl, rfl⟩

private theorem patch {page data : Bytes} {pos : Nat}
    (h : pos + data.length ≤ page.length) :
    Patch page (write page pos data) pos data := by
  have hpos := Nat.le_trans (Nat.le_add_right _ _) h
  have len := List.length_take_of_le hpos
  have both : (page.take pos ++ data).length = pos + data.length := by
    rw [List.length_append, len]
  unfold write
  constructor
  · rw [List.length_append, both, List.length_drop, Nat.add_sub_of_le h]
  · unfold holds
    rw [List.append_assoc, List.drop_left' len, List.take_left]
  · intro j hj
    have enough : j ≤ (page.take pos).length := by rw [len]; exact hj
    rw [List.append_assoc, (split_append enough).1, List.take_take,
      Nat.min_eq_left hj]
  · intro j hj
    let ⟨d, eq⟩ := Nat.le.dest hj
    subst j
    rw [← List.drop_drop, List.drop_left' both, List.drop_drop]

private theorem Patch.outside {before after data : Bytes} {pos j : Nat}
    (step : Patch before after pos data) (h : j < pos ∨ pos + data.length ≤ j) :
    after[j]? = before[j]? := by
  cases h with
  | inl lt =>
    have same := congrArg (fun xs : Bytes => xs[j]?)
      (step.left pos (Nat.le_refl _))
    simp only [List.getElem?_take, ite_eq_left lt] at same
    exact same
  | inr ge =>
    have same := congrArg (fun xs : Bytes => xs[0]?) (step.right j ge)
    simp only [List.getElem?_drop, Nat.add_zero] at same
    exact same

private theorem holds.keep {before after data : Bytes} {pos limit : Nat}
    (h : holds before pos data)
    (same : ∀ j, j ≤ limit → after.take j = before.take j)
    (bound : pos + data.length ≤ limit) : holds after pos data := by
  unfold holds
  rw [List.take_drop, same _ bound, ← List.take_drop]
  exact h

private theorem Patch.before {before after data xs : Bytes} {pos j : Nat}
    (step : Patch before after pos data) (h : holds before j xs)
    (lt : j + xs.length ≤ pos) : holds after j xs := h.keep step.left lt

private theorem Patch.after {before after data xs : Bytes} {pos j : Nat}
    (step : Patch before after pos data) (h : holds before j xs)
    (ge : pos + data.length ≤ j) : holds after j xs := by
  unfold holds
  rw [step.right _ ge]
  exact h

private theorem holds.append {page xs ys : Bytes} {pos next : Nat}
    (hx : holds page pos xs) (hy : holds page next ys)
    (eq : pos + xs.length = next) : holds page pos (xs ++ ys) := by
  unfold holds
  rw [List.length_append, take_add, hx, List.drop_drop, eq, hy]

private theorem holds.split {page xs : Bytes} {pos : Nat}
    (h : holds page pos xs) :
    page.drop pos = xs ++ page.drop (pos + xs.length) := by
  have split := List.take_append_drop xs.length (page.drop pos)
  rw [h, List.drop_drop] at split
  exact split.symm

private theorem holds.suffix {page xs ys : Bytes} {pos : Nat}
    (h : holds page pos (xs ++ ys)) : holds page (pos + xs.length) ys := by
  unfold holds
  rw [← List.drop_drop, h.split, List.append_assoc, List.drop_left,
    List.take_left]

theorem holds.read {page : Bytes} {pos w n : Nat}
    (h : holds page pos (little w n)) (small : n < 256 ^ w) :
    readNat w (page.drop pos) = n := by
  rw [h.split, Decode.number small]

private theorem header_before_pointers (n : Nat) : 8 ≤ pointerAt n 0 :=
  Nat.le_add_right _ _

private theorem header_le (width : Option Nat) (n : Nat) :
    8 ≤ dataStart width n :=
  Nat.le_trans (Nat.le_add_right 8 (24 * (n + 1))) (table_le width n)

private theorem padding_length {page : Bytes} (room : 8 ≤ page.length) :
    ((page.drop 4).take 4).length = 4 := by
  apply List.length_take_of_le
  rw [List.length_drop]
  exact Nat.le_sub_of_add_le room

private theorem header_length {page : Bytes} (room : 8 ≤ page.length)
    (n : Nat) : (header page n).length = 8 := by
  unfold header
  rw [List.length_append, padding_length room]
  rfl

private theorem first_pad {page : Bytes} (room : 8 ≤ page.length) :
    holds page 1 [(page.drop 1).headD 0] := by
  have h : 1 ≤ (page.drop 1).length := by
    rw [List.length_drop]
    exact Nat.le_sub_of_add_le (Nat.le_trans (by decide : 2 ≤ 8) room)
  unfold holds
  cases eq : page.drop 1 with
  | nil => rw [eq] at h; exact False.elim (Nat.not_succ_le_zero 0 h)
  | cons _ _ => rfl

theorem poison_end (width : Option Nat) (n : Nat) :
    pointerAt n 0 + (8 * (n + 1) + offsetBytes n width.isSome) =
      dataStart width n := by
  rw [← Nat.add_assoc]
  change pointerAt n (n + 1) + _ = _
  rw [pointers_end]
  rfl

theorem new_page (debug : Bool) {width : Option Nat} {n : Nat} {page : Bytes}
    (room : dataStart width n ≤ page.length) :
    let out := newPage debug width n page
    out.length = page.length ∧ holds out 0 (header page n) ∧
      ∀ j, dataStart width n ≤ j → out.drop j = page.drop j := by
  have h8 := Nat.le_trans (header_le _ _) room
  have tag := patch (page := page) (pos := 0) (data := [2])
    (Nat.le_trans (by decide : 1 ≤ 8) h8)
  have count := patch (page := write page 0 [2]) (pos := 2)
    (data := little 2 n) (by
      rw [tag.capacity]
      exact Nat.le_trans (by decide : 4 ≤ 8) h8)
  let tagged := write (write page 0 [2]) 2 (little 2 n)
  have len : tagged.length = page.length := count.capacity.trans tag.capacity
  have head : holds tagged 0 (header page n) := by
    have pad := tag.after (first_pad h8) (Nat.le_refl _)
    have fst := count.before (tag.placed.append pad rfl) (Nat.le_refl _)
    have last : holds page 4 ((page.drop 4).take 4) := by
      unfold holds
      rw [padding_length h8]
    exact (fst.append count.placed rfl).append
      (count.after (tag.after last (by decide)) (Nat.le_refl _)) rfl
  have tail : ∀ j, dataStart width n ≤ j → tagged.drop j = page.drop j := by
    intro j hj
    have hj8 := Nat.le_trans (header_le _ _) hj
    exact (count.right j (Nat.le_trans (by decide : 4 ≤ 8) hj8)).trans
      (tag.right j (Nat.le_trans (by decide : 1 ≤ 8) hj8))
  cases debug with
  | false => exact ⟨len, head, tail⟩
  | true =>
    let poison : Bytes :=
      List.replicate (8 * (n + 1) + offsetBytes n width.isSome) 255
    have last : pointerAt n 0 + poison.length = dataStart width n := by
      unfold poison
      rw [List.length_replicate, poison_end]
    have fill := patch (page := tagged) (pos := pointerAt n 0)
      (data := poison) (by rw [last, len]; exact room)
    refine ⟨fill.capacity.trans len, fill.before head ?_, ?_⟩
    · rw [header_length h8, Nat.zero_add]
      exact header_before_pointers _
    · intro j hj
      exact (fill.right j (by rw [last]; exact hj)).trans (tail j hj)

private theorem child_patch {page : Bytes} {n i : Nat} (hi : i ≤ n)
    (room : endAt n 0 ≤ page.length) (p : Page) (sum : BitVec 128) :
    let mid := write page (checksumAt i) (little 16 sum.toNat)
    Patch page mid (checksumAt i) (little 16 sum.toNat) ∧
      Patch mid (writeChild page n i p sum) (pointerAt n i) p.encode := by
  let ⟨_, cs, _, last⟩ := child_bounds hi
  have first := patch (page := page) (pos := checksumAt i)
    (data := little 16 sum.toNat) (by
      rw [Tree.little_length]
      exact Nat.le_trans cs (Nat.le_trans (pointers_before_table _) room))
  refine ⟨first, patch ?_⟩
  rw [first.capacity, Page.encode, Tree.little_length]
  exact Nat.le_trans last room

theorem child_lengths {page : Bytes} {n i : Nat} (hi : i ≤ n)
    (room : endAt n 0 ≤ page.length) (p : Page) (sum : BitVec 128) :
    (write page (checksumAt i) (little 16 sum.toNat)).length = page.length ∧
      (writeChild page n i p sum).length = page.length :=
  let ⟨left, right⟩ := child_patch hi room p sum
  ⟨left.capacity, right.capacity.trans left.capacity⟩

-- Both write_first_page and write_nth_key extend the same two columns.
-- The suffix equality also protects the previous end used by keyOffset.
private theorem append_child {n i : Nat} {ps : List Page} {sums : Checksums}
    {page head : Bytes} {p : Page} (room : endAt n 0 ≤ page.length)
    (hi : i ≤ n) (atChild : ps[i]? = some p)
    (headLen : head.length = 8) (headerOnPage : holds page 0 head)
    (cs : ∀ j, j < i → holds page (checksumAt j) (little 16 (sums j).toNat))
    (ptrs : holds page (pointerAt n 0) ((ps.take i).flatMap Page.encode)) :
    let out := writeChild page n i p (sums i)
    out.length = page.length ∧ holds out 0 head ∧
    (∀ j, j ≤ i → holds out (checksumAt j) (little 16 (sums j).toNat)) ∧
    holds out (pointerAt n 0) ((ps.take (i + 1)).flatMap Page.encode) ∧
    ∀ j, endAt n 0 ≤ j → out.drop j = page.drop j := by
  let ⟨a, b⟩ := child_patch hi room p (sums i)
  let ⟨start, stop, low, high⟩ := child_bounds hi
  have between := Nat.le_trans stop low
  have next := Nat.le_trans (Nat.le_add_right _ _) between
  have endSum : checksumAt i + (little 16 (sums i).toNat).length ≤
      pointerAt n 0 := by rw [Tree.little_length]; exact stop
  let ⟨valid, _⟩ := List.getElem?_eq_some_iff.mp atChild
  have len := pointers_length (n := n) (Nat.le_of_lt valid)
  refine ⟨b.capacity.trans a.capacity, ?_, ?_, ?_, ?_⟩
  · have h : 0 + head.length ≤ checksumAt i := by
      rw [Nat.zero_add, headLen]; exact start
    exact b.before (a.before headerOnPage h) (Nat.le_trans h next)
  · intro j hj
    cases Nat.eq_or_lt_of_le hj with
    | inl eq => subst j; exact b.before a.placed (Nat.le_trans endSum low)
    | inr lt =>
      have prev : checksumAt j + (little 16 (sums j).toNat).length ≤
          checksumAt i := by rw [Tree.little_length]; exact stride lt _ _
      exact b.before (a.before (cs j lt) prev) (Nat.le_trans prev next)
  · rw [take_step atChild, List.flatMap_append, List.flatMap_singleton]
    have prev := b.before (a.after ptrs endSum) (Nat.le_of_eq len)
    exact prev.append b.placed len
  · intro j hj
    have last := Nat.le_trans high hj
    have same := b.right j (by rw [Page.encode, Tree.little_length]; exact last)
    have bound := Nat.le_trans (pointers_before_table _) hj
    exact same.trans (a.right j (Nat.le_trans endSum bound))

theorem write_first_page {width : Option Nat} {ps : List Page} {ks : List Bytes}
    {page : Bytes} {p : Page} (room : size width ks ≤ page.length)
    (first : ps[0]? = some p) (debug : Bool) (sums : Checksums) :
    let initial := newPage debug width ks.length page
    Prefix width ps ks sums page 0
      (writeChild initial ks.length 0 p (sums 0)) := by
  have space := Nat.le_trans (data_le _ _) room
  let ⟨len, head, tail⟩ := new_page debug space
  let ⟨outLen, outHead, cs, ptrs, suffix⟩ := append_child
    (sums := sums) (n := ks.length)
    (by rw [len]; exact Nat.le_trans (table_le _ _) space)
    (Nat.zero_le _) first (header_length (Nat.le_trans (header_le _ _) space) _)
    head (fun _ h => False.elim (Nat.not_lt_zero _ h)) rfl
  refine ⟨Nat.zero_le _, outLen.trans len, ?_, outHead, cs, ptrs, ?_, rfl⟩
  · have last := data_le width ks
    exact (suffix _ (Nat.le_trans (table_le _ _) last)).trans (tail _ last)
  · cases width <;> rfl

private theorem ends_next (ks : List Bytes) (key : Bytes) (pos : Nat) :
    ends pos (ks ++ [key]) =
      ends pos ks ++ little 4 (pos + ks.flatten.length + key.length) := by
  induction ks generalizing pos with
  | nil => rfl
  | cons k ks ih =>
    rw [List.cons_append, ends, ih, ends, List.flatten_cons,
      List.length_append, ← Nat.add_assoc pos k.length, List.append_assoc]

private theorem table_step {ks : List Bytes} {i : Nat} {key : Bytes}
    (h : ks[i]? = some key) :
    let start := dataStart none ks.length
    offsets none start (ks.take (i + 1)) =
      offsets none start (ks.take i) ++ little 4 (keyAt none ks (i + 1)) := by
  intro start
  change ends start _ = ends start _ ++ little 4 _
  unfold keyAt
  rw [take_step h, ends_next, List.flatten_append, List.flatten_singleton,
    List.length_append, Nat.add_assoc]

private theorem table_pos {ks : List Bytes} {i : Nat} (hi : i ≤ ks.length) :
    endAt ks.length 0 +
      (offsets none (dataStart none ks.length) (ks.take i)).length =
      endAt ks.length i := by
  rw [Tree.offset_length, List.length_take_of_le hi]
  rfl

private theorem fits_take {width : Option Nat} {ks : List Bytes} {i : Nat}
    (hi : i ≤ ks.length)
    (fits : fitsColumn width (dataStart width ks.length) ks) :
    fitsColumn width (dataStart width ks.length) (ks.take i) := by
  cases width with
  | some w => exact fun x hx => fits x (List.mem_of_mem_take hx)
  | none =>
    have bound := key_mono hi none ks
    rw [keys_end] at bound
    exact Nat.lt_of_le_of_lt bound fits

-- The preceding variable-width end is read from the page, including any
-- writes made since that key. Fixed widths never consult the table.
private theorem prefix_offset {width : Option Nat} {ks : List Bytes} {i : Nat}
    {page : Bytes} (hi : i ≤ ks.length)
    (fits : fitsColumn width (dataStart width ks.length) (ks.take i))
    (table : holds page (endAt ks.length 0)
      (offsets width (dataStart width ks.length) (ks.take i))) :
    keyOffset width ks.length page i = keyAt width ks i := by
  cases i with
  | zero => rfl
  | succ j =>
    cases width with
    | some w =>
      unfold keyAt
      rw [fixed_length fits, List.length_take_of_le hi]
      rfl
    | none =>
      have atKey := List.getElem?_eq_getElem (l := ks) (i := j) hi
      rw [table_step atKey] at table
      have prev := table.suffix
      rw [table_pos (Nat.le_of_lt hi)] at prev
      exact prev.read fits

theorem key_offset {width : Option Nat} {ks : List Bytes} {i : Nat}
    {page : Bytes} (hi : i ≤ ks.length)
    (fits : fitsColumn width (dataStart width ks.length) ks)
    (table : holds page (endAt ks.length 0)
      (offsets width (dataStart width ks.length) (ks.take i))) :
    keyOffset width ks.length page i = keyAt width ks i :=
  prefix_offset hi (fits_take hi fits) table

private theorem write_end {width : Option Nat} {ks : List Bytes} {i : Nat}
    {page key : Bytes} (atKey : ks[i]? = some key) :
    let out := match width with
      | none =>
        write page (endAt ks.length i) (little 4 (keyAt width ks (i + 1)))
      | some _ => page
    dataStart width ks.length ≤ page.length →
    holds page (endAt ks.length 0)
      (offsets width (dataStart width ks.length) (ks.take i)) →
    out.length = page.length ∧
    (∀ j, j ≤ endAt ks.length 0 → out.take j = page.take j) ∧
    (∀ j, dataStart width ks.length ≤ j → out.drop j = page.drop j) ∧
    holds out (endAt ks.length 0)
      (offsets width (dataStart width ks.length) (ks.take (i + 1))) := by
  intro out room table
  cases width with
  | some _ => exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  | none =>
    let ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp atKey
    have pos := table_pos (Nat.le_of_lt hi)
    have stop : endAt ks.length i + (little 4 (keyAt none ks (i + 1))).length ≤
        dataStart none ks.length := by
      rw [Tree.little_length]; exact stride hi _ _
    have step := patch (Nat.le_trans stop room)
    refine ⟨step.capacity, fun j hj => step.left j
      (Nat.le_trans hj (Nat.le_add_right _ _)),
      fun j hj => step.right j (Nat.le_trans stop hj), ?_⟩
    rw [table_step atKey]
    exact (step.before table (Nat.le_of_eq pos)).append step.placed pos

private theorem table_bound (width : Option Nat) (ks : List Bytes) (i : Nat) :
    endAt ks.length 0 +
        (offsets width (dataStart width ks.length) (ks.take i)).length ≤
      dataStart width ks.length := by
  rw [Tree.offset_length]
  cases width with
  | some _ => exact Nat.le_refl _
  | none =>
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 4
      (List.length_take_le' _ _)) _

-- This is a byte-model lemma. Only earlier ends need to fit to read the
-- cursor. To connect the output to a return, also check the new end.
theorem write_from_prefix {width : Option Nat} {ps : List Page}
    {ks : List Bytes} {before page key : Bytes} {i : Nat}
    {sums : Checksums} {p : Page}
    (room : size width ks ≤ before.length)
    (fits : fitsColumn width (dataStart width ks.length) (ks.take i))
    (h : Prefix width ps ks sums before i page)
    (atKey : ks[i]? = some key) (atChild : ps[i + 1]? = some p) :
    let mid := writeChild page ks.length (i + 1) p (sums (i + 1))
    keyOffset width ks.length mid i = keyAt width ks i ∧
      Prefix width ps ks sums before (i + 1)
        (writeNthKey width ks.length i page key p (sums (i + 1))) := by
  intro mid
  let ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp atKey
  let ⟨advance, stop⟩ := key_range width atKey
  have start : dataStart width ks.length ≤ keyAt width ks i :=
    Nat.le_add_right _ _
  have space := Nat.le_trans (data_le _ _) room
  have arrays := Nat.le_trans (table_le _ _) space
  have headLen := header_length (Nat.le_trans (header_le _ _) space) ks.length
  let ⟨len, head, cs, ptrs, suffix⟩ := append_child (sums := sums)
    (by rw [h.capacity]; exact arrays) hi atChild headLen h.head
    (fun j hj => h.checksums j (Nat.le_of_lt_succ hj)) h.pointers
  have cap : mid.length = before.length := len.trans h.capacity
  have table : holds mid (endAt ks.length 0)
      (offsets width (dataStart width ks.length) (ks.take i)) := by
    unfold holds
    rw [suffix _ (Nat.le_refl _)]
    exact h.table
  have actual := prefix_offset h.count fits table
  refine ⟨actual, ?_⟩
  unfold writeNthKey
  dsimp only
  rw [actual, advance]
  let ⟨tableLen, left, right, newTable⟩ := write_end atKey
    (by rw [cap]; exact space) table
  have length := tableLen.trans cap
  have last : keyAt width ks i + key.length ≤ size width ks := by
    rw [advance]; exact stop
  have data := patch (data := key)
    (Nat.le_trans last (Nat.le_trans room (Nat.le_of_eq length.symm)))
  have protect := Nat.le_trans (table_le _ _) start
  have same := fun j (hj : j ≤ endAt ks.length 0) =>
    (data.left j (Nat.le_trans hj protect)).trans (left j hj)
  refine ⟨hi, data.capacity.trans length, ?_, head.keep same ?_, ?_,
    ptrs.keep same ?_, data.before newTable ?_, ?_⟩
  · have ht := data_le width ks
    exact (data.right _ last).trans ((right _ ht).trans
      ((suffix _ (Nat.le_trans (table_le _ _) ht)).trans h.tail))
  · rw [headLen, Nat.zero_add]
    exact Nat.le_add_right 8 (24 * (ks.length + 1))
  · intro j hj
    refine (cs j hj).keep same ?_
    rw [Tree.little_length]
    have hcs := (child_bounds (Nat.le_trans hj hi)).2.1
    exact Nat.le_trans hcs (pointers_before_table _)
  · have len' := List.length_take_le (i + 1 + 1) ps
    have all := Nat.le_trans len' (Nat.succ_le_succ hi)
    rw [Tree.pages_length, ← pointers_end]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 8 all) _
  · exact Nat.le_trans (table_bound _ _ _) start
  · rw [data_step atKey]
    refine holds.append ?_ data.placed rfl
    apply data.before
    · unfold holds
      rw [right _ (Nat.le_refl _), suffix _ (table_le _ _)]
      exact h.data
    · exact Nat.le_refl _

theorem write_nth_key {width : Option Nat} {ps : List Page} {ks : List Bytes}
    {before page key : Bytes} {i : Nat} {sums : Checksums} {p : Page}
    (room : size width ks ≤ before.length)
    (fits : fitsColumn width (dataStart width ks.length) ks)
    (h : Prefix width ps ks sums before i page)
    (atKey : ks[i]? = some key) (atChild : ps[i + 1]? = some p) :
    let mid := writeChild page ks.length (i + 1) p (sums (i + 1))
    keyOffset width ks.length mid i = keyAt width ks i ∧
      Prefix width ps ks sums before (i + 1)
        (writeNthKey width ks.length i page key p (sums (i + 1))) :=
  write_from_prefix room (fits_take h.count fits) h atKey atChild

theorem build_through {c : Config} {p : Page} {page : Bytes}
    {ps : List Page} {ks : List Bytes} (h : Ready c p page ps ks)
    (debug : Bool) (sums : Checksums) (i : Nat) (hi : i ≤ ks.length) :
    ∃ bs, buildThrough debug c.keyWidth ps ks sums page i = some (i, bs) ∧
      Prefix c.keyWidth ps ks sums page i bs := by
  let ⟨_, _, _, _, room, ne, small, np, fits⟩ := h
  induction i with
  | zero =>
    have pos : 0 < ps.length := by rw [np]; exact Nat.zero_lt_succ _
    have first := List.getElem?_eq_getElem pos
    refine ⟨_, ?_, write_first_page room first debug sums⟩
    rw [buildThrough, first]
    dsimp only
    rw [ite_eq_left (And.intro (List.length_pos_iff.mpr ne) small)]
  | succ i ih =>
    let ⟨bs, prev, prefixOk⟩ := ih (Nat.le_of_lt hi)
    have next : i + 1 < ps.length := by rw [np]; exact Nat.succ_le_succ hi
    have key := List.getElem?_eq_getElem (l := ks) (i := i) hi
    have child := List.getElem?_eq_getElem next
    have done := write_nth_key room fits prefixOk key child
    refine ⟨_, ?_, done.2⟩
    rw [buildThrough, prev, key, child]
    dsimp only
    rw [ite_eq_left (show i < ks.length ∧ i = i from ⟨hi, rfl⟩)]

theorem installed (s : Store) (p : Page) (page : Bytes) :
    install s p page p = some page := by
  unfold install
  rw [ite_eq_left (show p.region = p.region ∧ p.index = p.index ∧
    p.order = p.order from ⟨rfl, rfl, rfl⟩)]

theorem other_page (s : Store) (p q : Page) (page : Bytes) (hne : q ≠ p) :
    install s p page q = s q := by
  have no : ¬(q.region = p.region ∧ q.index = p.index ∧ q.order = p.order) := by
    intro h
    apply hne
    cases p
    cases q
    exact congr (congr (congrArg Page.mk h.1) h.2.1) h.2.2
  unfold install
  rw [ite_eq_right no]

private theorem readable {c : Config} {p : Page} {before page : Bytes}
    {ps : List Page} {ks : List Bytes} (h : Ready c p before ps ks)
    (s : Store) (cap : page.length = before.length)
    (pad : BitVec 8) (rest sums : Bytes)
    (hr : rest.length = 4) (hs : sums.length = 16 * ps.length)
    (all : holds page 0 ([2, pad] ++ little 2 ks.length ++ rest ++ sums ++
      ps.flatMap Page.encode ++
      offsets c.keyWidth (dataStart c.keyWidth ks.length) ks ++ ks.flatten)) :
    Readable c s p ps ks page := by
  let ⟨valid, positive, capacity, small, _, ne, count, np, fits⟩ := h
  have complete := all.split
  rw [List.drop_zero, Nat.zero_add] at complete
  have stored := installed s p page
  have len := (congrArg List.length complete.symm).trans cap
  have ok : branch c (install s p page) p ps ks _ :=
    ⟨ne, count, np, fits,
      ⟨valid, positive, _, stored.trans (congrArg some complete),
        len.trans capacity, Nat.lt_of_le_of_lt (Nat.le_of_eq len) small⟩,
      pad, rest, sums, hr, hs, rfl⟩
  refine ⟨?_, Decode.branch ok⟩
  have full := (Tree.branch_length ok).1
  unfold holds at all
  rw [List.drop_zero, full] at all
  unfold size
  rw [all]
  exact ok

theorem finish {c : Config} {p : Page} {before page : Bytes}
    {ps : List Page} {ks : List Bytes} {sums : Checksums}
    (h : Ready c p before ps ks)
    (done : Prefix c.keyWidth ps ks sums before ks.length page)
    (s : Store) : Built c s p ps ks sums before page := by
  refine ⟨?_, done.capacity, done.tail, fun i hi =>
    (done.checksums i hi).read (sums i).isLt⟩
  let ⟨_, _, _, _, room, _, _, np, _⟩ := h
  have space := Nat.le_trans (data_le _ _) room
  have h8 := Nat.le_trans (header_le _ _) space
  have hr := padding_length h8
  let checks := (page.drop 8).take (16 * ps.length)
  have hs : checks.length = 16 * ps.length := by
    apply List.length_take_of_le
    rw [List.length_drop, done.capacity, np]
    apply Nat.le_sub_of_add_le
    rw [Nat.add_comm]
    exact Nat.le_trans (pointers_before_table _)
      (Nat.le_trans (table_le _ _) space)
  have hcs : holds page 8 checks := by unfold holds; rw [hs]
  have headLen := header_length h8 ks.length
  have first := done.head.append hcs (by rw [Nat.zero_add, headLen])
  have checksLen : (header before ks.length ++ checks).length =
      pointerAt ks.length 0 := by
    rw [List.length_append, headLen, hs, np]; rfl
  have pointers := done.pointers
  rw [List.take_of_length_le (Nat.le_of_eq np)] at pointers
  have second := first.append pointers (by rw [Nat.zero_add, checksLen])
  have pointersLen :
      (header before ks.length ++ checks ++ ps.flatMap Page.encode).length =
        endAt ks.length 0 := by
    rw [List.length_append, checksLen, Tree.pages_length, np, ← pointers_end]
    rfl
  have table := done.table
  have data := done.data
  rw [List.take_length] at table data
  have third := second.append table (by rw [Nat.zero_add, pointersLen])
  have full := third.append data (by
    rw [Nat.zero_add, List.length_append, pointersLen, Tree.offset_length]; rfl)
  exact readable h s done.capacity _ _ checks hr hs full

theorem build_law : BuildLaw := by
  intro c p page ps ks h
  refine ⟨layout h, ?_⟩
  intro debug sums
  have steps := build_through h debug sums
  refine ⟨steps, ?_⟩
  intro s
  let ⟨out, ran, done⟩ := steps ks.length (Nat.le_refl _)
  refine ⟨out, ?_, finish h done s⟩
  rw [build, ran]
  dsimp only
  rw [ite_eq_left rfl]

-- Lift an indexed write through a surrounding byte string. The right
-- context is disjoint only when the complete write fits in the middle.
private theorem write_after (xs ys data : Bytes) (i : Nat) :
    write (xs ++ ys) (xs.length + i) data = xs ++ write ys i data := by
  unfold write
  rw [take_add, List.take_left, List.drop_left, Nat.add_assoc xs.length,
    ← List.drop_drop, List.drop_left]
  simp only [List.append_assoc]

private theorem write_inside (xs zs : Bytes) {ys data : Bytes} {i : Nat}
    (h : i + data.length ≤ ys.length) :
    write (xs ++ ys ++ zs) (xs.length + i) data =
      xs ++ write ys i data ++ zs := by
  have first := Nat.le_trans (Nat.le_add_right _ _) h
  rw [List.append_assoc, write_after]
  unfold write
  rw [(split_append first).1, (split_append h).2]
  simp only [List.append_assoc]

private theorem write_pages {ps : List Page} {i : Nat} (hi : i < ps.length)
    (child : Page) :
    write (ps.flatMap Page.encode) (8 * i) child.encode =
      (ps.set i child).flatMap Page.encode := by
  induction ps generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons p ps ih =>
    have len : p.encode.length = 8 := Tree.little_length _ _
    cases i with
    | zero =>
      have n : child.encode.length = 8 := Tree.little_length _ _
      rw [List.set_cons_zero, List.flatMap_cons, List.flatMap_cons, write, n,
        Nat.mul_zero, Nat.zero_add, List.drop_left' len]
      rfl
    | succ i =>
      have pos : 8 * (i + 1) = p.encode.length + 8 * i := by
        rw [len, Nat.mul_succ, Nat.add_comm]
      rw [List.set_cons_succ, List.flatMap_cons, List.flatMap_cons,
        pos, write_after, ih (Nat.le_of_succ_le_succ hi)]

private theorem replace_arrays {ps : List Page} {i n : Nat}
    {head sums : Bytes} (tail : Bytes) (hh : head.length = 8)
    (hs : sums.length = 16 * ps.length) (np : ps.length = n + 1) (hi : i ≤ n)
    (child : Page) (sum : BitVec 128) :
    let checks := write sums (16 * i) (little 16 sum.toNat)
    checks.length = 16 * ps.length ∧
    writeChild (head ++ sums ++ ps.flatMap Page.encode ++ tail) n i child sum =
      head ++ checks ++ (ps.set i child).flatMap Page.encode ++ tail := by
  intro checks
  have valid : i < ps.length := by rw [np]; exact Nat.succ_le_succ hi
  have room : 16 * i + (little 16 sum.toNat).length ≤ sums.length := by
    rw [Tree.little_length, hs, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left 16 valid
  have pointers :
      8 * i + child.encode.length ≤ (ps.flatMap Page.encode).length := by
    rw [Page.encode, Tree.little_length, Tree.pages_length, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left 8 valid
  have len : checks.length = 16 * ps.length := (patch room).capacity.trans hs
  have pos : pointerAt n i = (head ++ checks).length + 8 * i := by
    rw [List.length_append, hh, len, np]; rfl
  have start : checksumAt i = head.length + 16 * i := by rw [hh]; rfl
  refine ⟨len, ?_⟩
  unfold writeChild
  dsimp only
  rw [start, List.append_assoc (head ++ sums), write_inside _ _ room,
    ← List.append_assoc (head ++ checks), pos, write_inside _ _ pointers,
    write_pages valid]

-- The count read for the pointer offset follows the checksum write. Even
-- child zero begins past the count, so the mutator and builder agree.
theorem write_child_page {page : Bytes} {n i : Nat}
    (room : endAt n 0 ≤ page.length) (count : holds page 2 (little 2 n))
    (small : n < 65536) (hi : i ≤ n) (child : Page) (sum : BitVec 128) :
    let mid := write page (checksumAt i) (little 16 sum.toNat)
    let out := writeChild page n i child sum
    readNat 2 (mid.drop 2) = n ∧ writeChildPage page i child sum = out ∧
      out.length = page.length ∧
      (out.drop (checksumAt i)).take 16 = little 16 sum.toNat ∧
      (out.drop (pointerAt n i)).take 8 = child.encode ∧
      ∀ j, (j < checksumAt i ∨ checksumAt i + 16 ≤ j) →
        (j < pointerAt n i ∨ pointerAt n i + 8 ≤ j) →
        out[j]? = page[j]? := by
  let ⟨a, b⟩ := child_patch hi room child sum
  let ⟨start, stop, low, _⟩ := child_bounds hi
  have num := (a.before count (Nat.le_trans (by decide : 4 ≤ 8) start)).read
    small
  refine ⟨num, ?_, b.capacity.trans a.capacity,
    b.before a.placed (Nat.le_trans stop low), b.placed, ?_⟩
  · unfold writeChildPage
    dsimp only
    rw [num]
    rfl
  · intro j outSum outPointer
    exact (b.outside outPointer).trans (a.outside outSum)

theorem replace_law : ReplaceLaw := by
  intro c s p ps ks used ok page data
  have len := (Tree.branch_length ok).1
  let ⟨ne, small, np, fits, store, pad, rest, sums, hr, hs, shape⟩ := ok
  let ⟨hp, hc, tail, stored, cap, bound⟩ := store
  have image := Option.some.inj (data.symm.trans stored)
  have room : size c.keyWidth ks ≤ page.length := by
    rw [image, List.length_append, len]
    exact Nat.le_add_right _ _
  have length := (congrArg List.length image).trans cap
  have limit := Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg List.length image))
    bound
  have ready : Ready c p page ps ks :=
    ⟨hp, hc, length, limit, room, ne, small, np, fits⟩
  have count : holds page 2 (little 2 ks.length) := by
    unfold holds
    rw [image, shape]
    simp only [List.append_assoc, List.drop_left'
      (show ([2, pad] : Bytes).length = 2 from rfl), List.take_left]
  refine ⟨?_, count.read small, layout ready, ?_⟩
  · rw [image, shape]; rfl
  intro i hi child sum
  have arrays := Nat.le_trans (table_le _ _)
    (Nat.le_trans (data_le _ _) room)
  let ⟨_, same, capacity, checksum, pointer, outside⟩ :=
    write_child_page arrays count small hi child sum
  rw [same]
  refine ⟨?_, capacity, checksum, pointer, outside⟩
  have next : Ready c p page (ps.set i child) ks :=
    ⟨hp, hc, length, limit, room, ne, small, List.length_set.trans np, fits⟩
  let head := [2, pad] ++ little 2 ks.length ++ rest
  have hh : head.length = 8 := by
    unfold head
    rw [List.length_append, hr]; rfl
  let table := offsets c.keyWidth (dataStart c.keyWidth ks.length) ks
  let ⟨newLen, update⟩ := replace_arrays (table ++ ks.flatten ++ tail)
    hh hs np hi child sum
  refine readable next s capacity pad rest _ hr
    (newLen.trans (by rw [List.length_set])) ?_
  unfold holds
  change used = head ++ sums ++ ps.flatMap Page.encode ++ table ++
    ks.flatten at shape
  simp only [← List.append_assoc] at update
  rw [image, shape, List.drop_zero, update, List.take_left]

theorem Replaced.read {c : Config} {s : Store} {p child : Page}
    {ps : List Page} {ks : List Bytes} {i : Nat} {sum : BitVec 128}
    {before after : Bytes} (h : Replaced c s p ps ks i child sum before after)
    (valid : ∀ q, q ∈ ps → q.valid) (hc : child.valid) :
    readPage c (install s p after) p = some (.branch (ps.set i child) ks) := by
  apply h.1.2
  intro q hq
  cases List.mem_or_eq_of_mem_set hq with
  | inl mem => exact valid _ mem
  | inr eq => subst q; exact hc

end BranchBuild
