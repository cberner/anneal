-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafPlan
import BuilderBudgetSpec

namespace LeafCast
open Trusted.MirSemantics Spec LeafBuild BuilderBudget LeafPlan LeafContext

-- The grant can exceed one page. There is no bound on the ends beyond
-- the capacity of this particular slice.
structure Inputs (c : Config) (old : Bytes) (xs : List Entry) : Prop where
  nonempty : xs ≠ []
  count : xs.length < 65536
  keys : Width c.keyWidth (xs.map Prod.fst)
  values : Width c.valueWidth (xs.map Prod.snd)
  room : leafSize c xs ≤ old.length
  slice : old.length < 2^63

variable {c : Config} {old : Bytes} {xs done rest : List Entry}
  {a : Entry} {s : LeafBuild.State} {bs : List AllocByte}

theorem Inputs.capacity (h : Inputs c old xs) :
    (layout c xs).size ≤ old.length := by
  have cap := h.room
  unfold leafSize payload at cap
  rw [← Nat.add_assoc] at cap
  exact cap

private theorem emptyColumn {col : Column} {n : Nat} {page : Bytes}
    (budget : col.base + col.bytes ≤ page.length) :
    Indexed col n page [] := by
  refine ⟨budget, ?_, ?_, ?_⟩
  · intro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    rfl
  · intro _ j _ hj
    exact False.elim (Nat.not_lt_zero j hj)
  · intro i _ hit
    rw [List.getElem?_nil] at hit
    cases hit

-- Even the base of an empty value column may already exceed u32.
-- Initialization only writes the tag and the count.
theorem initial (h : Inputs c old xs) :
    let l := layout c xs
    Prefix l old [] (l.new old) := by
  let l := layout c xs
  have values : l.values.base + l.valueBytes ≤ old.length := h.capacity
  have keys : l.keys.base + l.keyBytes ≤ old.length :=
    Nat.le_trans (Nat.le_add_right _ _) values
  have base : 4 ≤ l.keys.base :=
    Nat.le_trans (Nat.le_add_right 4 _) (Nat.le_add_right _ _)
  have four := Nat.le_trans base (Nat.le_trans (Nat.le_add_right _ _) keys)
  have tag : WriteOK old 0 [1] :=
    write_ok (Nat.le_trans (by decide : 1 ≤ 4) four)
  have count : WriteOK (write old 0 [1]) 2 (little 2 l.count) := by
    apply write_ok
    rw [tag.length, Tree.little_length]
    exact four
  have len : (l.new old).page.length = old.length :=
    count.length.trans tag.length
  refine ⟨rfl, len, new_bytes l old four, ?_, emptyColumn ?_, emptyColumn ?_⟩
  · change readNat 2 ((write (write old 0 [1]) 2 (little 2 l.count)).drop 2) =
      l.count
    have left : ((write old 0 [1]).take 2).length = 2 :=
      List.length_take_of_le (by
        rw [tag.length]
        exact Nat.le_trans (by decide : 2 ≤ 4) four)
    unfold write at left
    unfold write
    rw [List.append_assoc, List.drop_left' left]
    exact Decode.number (w := 2) h.count _
  · rw [len]; exact keys
  · rw [len]; exact values

private theorem widthFits {w : Option Nat} {items : List Bytes}
    (nonempty : items ≠ []) (width : Width w items)
    (size : items.flatten.length < 2^64) : PageInput.fits w := by
  intro n fixed
  cases items with
  | nil => exact False.elim (nonempty rfl)
  | cons x xs =>
    rw [List.flatten_cons, List.length_append, width _ (.head _) n fixed] at size
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) size

theorem materialize (h : Inputs c old xs)
    (before : Prefix (layout c xs) old done s) (le : done.length ≤ xs.length) :
    ∃ bs, LeafRecord.Stored (layout c xs) s bs := by
  have total : leafSize c xs < 2^64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt h.room h.slice) (by decide)
  have data : payload xs < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) total
  have k : (xs.map Prod.fst).flatten.length < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) data
  have v : (xs.map Prod.snd).flatten.length < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) data
  let ⟨bs, _, stored⟩ := LeafRecord.materialize (layout c xs) s
    (widthFits (fun e => h.nonempty (List.map_eq_nil_iff.mp e)) h.keys k)
    (widthFits (fun e => h.nonempty (List.map_eq_nil_iff.mp e)) h.values v)
    h.count (before.count.symm ▸ le) k (before.length.symm ▸ h.slice)
  exact ⟨bs, stored⟩

-- Only the last implication needs a narrow end. The two facts before
-- it justify the MIR operations up to and including the checked sum.
private theorem column {col : Column} {n i pos cap : Nat} {page x : Bytes}
    {all prior later : List Bytes}
    (split : all = prior ++ x :: later)
    (width : Width col.width all) (bytes : all.flatten.length = col.bytes)
    (table : 4 + col.skip + offsetBytes n col.width.isSome ≤ col.base)
    (capacity : col.base + col.bytes ≤ cap)
    (length : page.length = cap) (index : prior.length = i)
    (count : i + 1 ≤ n) (cursor : pos = col.base + prior.flatten.length) :
    Space col pos x ∧ EmitOK col page i pos x ∧
    ((col.width = none → pos + x.length < 4294967296) →
      Bounds col n cap (prior ++ [x])) := by
  have cut : all = (prior ++ [x]) ++ later := by
    rw [List.append_assoc]; exact split
  rw [cut] at bytes width
  have used : (prior ++ [x]).flatten.length ≤ col.bytes := by
    rw [List.flatten_append, List.length_append] at bytes
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq bytes)
  have stop : pos + x.length = col.base + (prior ++ [x]).flatten.length := by
    rw [cursor, List.flatten_append, List.flatten_singleton, List.length_append,
      Nat.add_assoc]
  have fits : pos + x.length ≤ col.base + col.bytes :=
    stop.symm ▸ Nat.add_le_add_left used col.base
  have before : col.base ≤ pos := by rw [cursor]; exact Nat.le_add_right _ _
  have fixed : ∀ y, y ∈ prior ++ [x] → ∀ w, col.width = some w → y.length = w :=
    fun y hit => width y (List.mem_append.mpr (.inl hit))
  refine ⟨⟨before, fits, fun eq =>
    (fixed x (List.mem_append.mpr (.inr (.head _))) _ eq).symm⟩, ?_, ?_⟩
  · refine emit_bounded ?_ (Nat.le_trans fits (length.symm ▸ capacity))
    intro var
    rw [var] at table
    apply Nat.le_trans _ (Nat.le_trans table
      (Nat.le_trans (Nat.le_add_right _ _) (length.symm ▸ capacity)))
    unfold Column.slot
    rw [Nat.add_right_comm 4, Nat.add_assoc, ← Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 count) _
  · intro small
    refine ⟨?_, used, ?_, table, capacity⟩
    · rw [List.length_append, List.length_singleton, index]
      exact count
    · cases eq : col.width with
      | none =>
        have fit := small eq
        rw [stop] at fit
        exact fit
      | some w => exact fun y hit => fixed y hit w eq

noncomputable abbrev data (c : Config) (xs : List Entry) (s : LeafBuild.State)
    (bs : List AllocByte) : Data := ⟨layout c xs, s, bs⟩

theorem prepare (h : Inputs c old xs) (split : xs = done ++ a :: rest)
    (before : Prefix (layout c xs) old done s)
    (stored : LeafRecord.Stored (layout c xs) s bs) :
    let d := data c xs s bs
    Attempt d a ∧
    ((c.keyWidth = none → k d + a.1.length < 4294967296) →
     (c.valueWidth = none → v d + a.2.length < 4294967296) →
      Plan d a ∧ Prefix d.layout old (done ++ [a]) (after d a)) := by
  let d := data c xs s bs
  have count : d.index + 1 ≤ d.count := by
    change s.written + 1 ≤ xs.length
    rw [before.count, split, List.length_append, List.length_cons]
    exact Nat.add_le_add_left (Nat.succ_pos _) _
  have ks : xs.map Prod.fst = done.map Prod.fst ++ a.1 :: rest.map Prod.fst := by
    rw [split, List.map_append, List.map_cons]
  have vs : xs.map Prod.snd = done.map Prod.snd ++ a.2 :: rest.map Prod.snd := by
    rw [split, List.map_append, List.map_cons]
  have keyLen : (done.map Prod.fst).length = s.written :=
    (List.length_map _).trans before.count.symm
  have valLen : (done.map Prod.snd).length = s.written :=
    (List.length_map _).trans before.count.symm
  let ⟨key, putK, rk⟩ := column (col := d.layout.keys) ks h.keys rfl
    (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) h.capacity)
    before.length keyLen count (before.keys.next keyLen)
  let ⟨value, putV, rv⟩ := column (col := d.layout.values) vs h.values rfl
    (Nat.le_add_right _ _) h.capacity (putK.length.trans before.length)
    valLen count (before.values.next valLen)
  refine ⟨⟨stored, key, value, before.keys.budget, before.values.budget,
    fun _ hi => LeafEnds.key before hi stored.bound,
    fun _ hi => LeafEnds.value before hi stored.bound, putK, putV⟩, ?_⟩
  intro narrowK narrowV
  have both : Bounds d.layout.keys d.count old.length
        ((done ++ [a]).map Prod.fst) ∧
      Bounds d.layout.values d.count old.length
        ((done ++ [a]).map Prod.snd) := by
    simp only [List.map_append, List.map_singleton]
    exact ⟨rk narrowK, rv narrowV⟩
  let ⟨ok, next⟩ := append_bounded h.count both before
  exact ⟨Plan.make stored before ok, next⟩

end LeafCast
