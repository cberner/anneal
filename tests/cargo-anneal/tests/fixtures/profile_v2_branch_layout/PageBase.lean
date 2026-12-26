-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageCallsSpec
import LeafEditProofs
import DispositionSpec

namespace PageLog
open Spec BuilderBudget

variable {c : Config} {d : Directory} {s t : Store} {p q : Page}
  {xs : List Entry} {ps : List Page} {ks : List Bytes} {page : Bytes}

theorem slotBound (ok : p.valid) : slot p < 2^40 := by
  have hi : p.start < p.stop := by
    rw [Page.start, Page.stop, Nat.succ_mul]
    exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
  have room := Nat.lt_of_lt_of_le hi ok.2.2
  have region := Nat.mul_le_mul_left 1048576 ok.1
  rw [Nat.mul_succ] at region
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left room _) region

theorem countedSize (present : Present c s d) {lo : Nat}
    {leaves : List (Page × List Entry)} (live : CountedFrom d lo leaves)
    (start : lo ≤ 2^40) :
    lo + leaves.length ≤ 2^40 ∧
      (leaves.map Prod.snd).flatten.length ≤ leaves.length * 65535 := by
  induction leaves generalizing lo with
  | nil => exact ⟨start, Nat.le_refl _⟩
  | cons x leaves ih =>
    obtain ⟨p, xs⟩ := x
    obtain ⟨pos, found, more⟩ := live
    have valid : leaf c s p xs := present _ _ found
    obtain ⟨_, cap, _, _, _, _, good, _⟩ := valid
    obtain ⟨space, rows⟩ := ih more (slotBound good)
    constructor
    · rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.succ_le_succ pos) _) space
    · rw [List.length_cons, Nat.succ_mul, Nat.add_comm, List.map_cons,
        List.flatten_cons, List.length_append]
      exact Nat.add_le_add (Nat.le_of_succ_le_succ cap) rows

theorem Counted.bound {n : Nat} (count : Counted d n)
    (present : Present c s d) : n < 2^56 := by
  obtain ⟨leaves, live, rfl⟩ := count
  obtain ⟨limit, rows⟩ := countedSize present live (Nat.zero_le _)
  rw [Nat.zero_add] at limit
  exact Nat.lt_of_le_of_lt
    (Nat.le_trans rows (Nat.mul_le_mul_right _ limit)) (by decide)

theorem here {α : Type} (f : Page → Option α) (p : Page) (a : Option α) :
    put f p a p = a :=
  ite_eq_left ⟨rfl, rfl, rfl⟩

theorem away {α : Type} (f : Page → Option α) (a : Option α) (ne : q ≠ p) :
    put f p a q = f q := by
  apply ite_eq_right
  intro h
  apply ne
  cases p
  cases q
  dsimp only at h
  rw [h.1, h.2.1, h.2.2]

theorem other (h : separate p q) : separate q p := by
  cases h with
  | inl diff => exact .inl (Ne.symm diff)
  | inr gap => exact .inr gap.symm

-- The page order and page size together bound every slice passed to
-- the readers, including pages allocated before the first mutation.
theorem short (support : Supported c) (ok : p.valid) :
    extent c p < 2 ^ 63 := by
  have order := Nat.pow_le_pow_right (by decide : 2 > 0) ok.2.1
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt support.1) order)
    (by decide)

theorem buffer {used : Bytes} (support : Supported c)
    (stored : storedPage c s p used) :
    ∃ bs, s p = some bs ∧ bs.length = extent c p ∧ bs.length < 2 ^ 63 := by
  let ⟨ok, _, tail, saved, cap, _⟩ := stored
  exact ⟨used ++ tail, saved, cap,
    Nat.lt_of_le_of_lt (Nat.le_of_eq cap) (short support ok)⟩

theorem leafBuffer (support : Supported c) (valid : leaf c s p xs) :
    ∃ bs, s p = some bs ∧ bs.length = extent c p ∧ bs.length < 2 ^ 63 := by
  let ⟨_, _, _, _, _, _, stored⟩ := valid
  exact buffer support stored

theorem branchBuffer {used : Bytes} (support : Supported c)
    (valid : branch c s p ps ks used) :
    ∃ bs, s p = some bs ∧ bs.length = extent c p ∧ bs.length < 2 ^ 63 :=
  buffer support valid.2.2.2.2.1

-- Moving an unchanged image to a new page number requires both an
-- actual copy and the same extent. The allocation may be in any region.
theorem moveLeaf (h : leaf c s p xs) (ok : q.valid)
    (capacity : extent c q = extent c p) (copy : t q = s p) :
    leaf c t q xs := by
  let ⟨ne, count, order, k, v, pad, _, base, rest, stored, size, fit⟩ := h
  exact ⟨ne, count, order, k, v, pad, ok, base, rest, copy.trans stored,
    size.trans capacity.symm, fit⟩

theorem unchanged {node : Node} (h : Valid c s p node) (copy : t p = s p) :
    Valid c t p node := by
  cases node with
  | leaf xs =>
    let ⟨_, _, _, _, _, _, valid, _⟩ := h
    exact moveLeaf h valid rfl copy
  | branch ps ks =>
    let ⟨children, used, ne, count, size, fits, store, image⟩ := h
    let ⟨ok, base, tail, old, len, fit⟩ := store
    exact ⟨children, used, ne, count, size, fits,
      ⟨ok, base, tail, copy.trans old, len, fit⟩, image⟩

theorem different {node : Node} (fresh : Fresh d q) (atP : d p = some node) :
    p ≠ q := by
  intro same
  subst q
  have hi : p.start < p.stop := by
    rw [Page.start, Page.stop, Nat.succ_mul]
    exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
  cases fresh _ _ atP with
  | inl no => exact no rfl
  | inr either => exact either.elim (Nat.not_le_of_gt hi) (Nat.not_le_of_gt hi)

theorem pairBytes (valid : leaf c s p xs) (saved : s p = some page) :
    columnBytes c page = payload xs := by
  let ⟨count, _, _, locate⟩ := LeafEdit.positions valid saved
  let ⟨k, v⟩ := locate _ (Nat.le_refl _)
  let ⟨k0, v0⟩ := locate _ (Nat.zero_le _)
  have range (base : Nat) (f : Entry → Bytes) :
      LeafEdit.bytePos base (xs.map f) xs.length -
        LeafEdit.bytePos base (xs.map f) 0 = (xs.map f).flatten.length := by
    have h : (xs.map f).take xs.length = xs.map f :=
      List.take_of_length_le (by rw [List.length_map]; exact Nat.le_refl _)
    rw [LeafEdit.bytePos, LeafEdit.bytePos, h, List.take_zero, List.flatten_nil,
      List.length_nil, Nat.add_zero, Nat.add_sub_cancel_left]
  rw [columnBytes, count, k, k0, v, v0, LeafEdit.valuePos, LeafEdit.valuePos,
    LeafEdit.keys, range, range, Nat.add_comm]
  rfl

end PageLog
