-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Horizons
import ReaderProof

namespace MVCC.Readers
variable {M : Type}

theorem positive (a : Book M) (id n : Nat) :
    id ∈ readerKeys a n ↔ 0 < tally a id n := by
  induction n with
  | zero => simp [readerKeys, tally]
  | succ n ih =>
    rw [readerKeys, tally]
    cases a n with
    | none => exact ih
    | some g =>
      rw [List.mem_cons, weight]
      cases Nat.decEq g.snap.id id with
      | isTrue h =>
        rw [ite_eq_left h]
        exact ⟨fun _ => Nat.zero_lt_succ _, fun _ => .inl h.symm⟩
      | isFalse h =>
        rw [ite_eq_right h]
        exact ⟨fun p => ih.mp (p.resolve_left (Ne.symm h)),
          fun p => .inr (ih.mpr p)⟩

theorem witness (a : Book M) (id n : Nat) :
    id ∈ readerKeys a n ↔
      ∃ i g, i < n ∧ a i = some g ∧ g.snap.id = id := by
  induction n with
  | zero => simp [readerKeys]
  | succ n ih =>
    constructor
    · intro p
      rw [readerKeys] at p
      have prev : id ∈ readerKeys a n →
          ∃ i g, i < n + 1 ∧ a i = some g ∧ g.snap.id = id := by
        intro q
        let ⟨i, g, lt, atI, eq⟩ := ih.mp q
        exact ⟨i, g, Nat.lt_succ_of_lt lt, atI, eq⟩
      cases h : a n with
      | none => rw [h] at p; exact prev p
      | some g =>
        rw [h, List.mem_cons] at p
        exact p.elim (fun eq => ⟨n, g, Nat.lt_succ_self _, h, eq.symm⟩) prev
    · intro p
      let ⟨i, g, lt, atI, eq⟩ := p
      rw [readerKeys]
      cases Nat.lt_succ_iff_lt_or_eq.mp lt with
      | inl before =>
        have q := ih.mpr ⟨i, g, before, atI, eq⟩
        cases a n with
        | none => exact q
        | some _ => exact .tail _ q
      | inr same =>
        subst i
        rw [atI]
        exact List.mem_cons.mpr (.inl eq.symm)

theorem accounted {r : Readers M} (valid : r.Valid) : r.Accounted := by
  intro id
  refine ⟨positive r.active id r.next, ?_⟩
  unfold keys
  rw [witness]
  constructor
  · intro h
    let ⟨i, g, _, atI, eq⟩ := h
    exact ⟨g.snap, ⟨i, g, atI, rfl⟩, eq⟩
  · intro h
    let ⟨s, ⟨i, g, atI, same⟩, eq⟩ := h
    exact ⟨i, g, (valid i g atI).1, atI, (congrArg Snapshot.id same).trans eq⟩

end MVCC.Readers

namespace MVCC.Reclaim

theorem least_mem (x : Nat) (xs : List Nat) : least x xs ∈ x :: xs := by
  induction xs generalizing x with
  | nil => exact .head _
  | cons y ys ih =>
    rw [least, Nat.min_def]
    split
    · exact .head _
    · exact .tail _ (ih y)

theorem least_le (x : Nat) (xs : List Nat) :
    ∀ y, y ∈ x :: xs → least x xs ≤ y := by
  induction xs generalizing x with
  | nil =>
    intro y h
    have eq := (List.mem_cons.mp h).resolve_right List.not_mem_nil
    exact Nat.le_of_eq eq.symm
  | cons z zs ih =>
    intro y h
    rw [least]
    cases List.mem_cons.mp h with
    | inl eq => rw [eq]; exact Nat.min_le_left _ _
    | inr rest => exact Nat.le_trans (Nat.min_le_right _ _) (ih z y rest)

theorem minimum (n : Nat) (xs : List Nat) :
    (xs = [] → first n xs = n) ∧ (xs ≠ [] → first n xs ∈ xs) ∧
    ∀ x, x ∈ xs → first n xs ≤ x := by
  cases xs with
  | nil => simp [first]
  | cons x xs =>
    exact ⟨fun eq => (by cases eq), fun _ => least_mem _ _, least_le _ _⟩

theorem cutoff (n : Nat) (ids : List Nat) (e : Nat) :
    e < limit n ids ↔ Allows ids n e := by
  cases ids with
  | nil => simp [limit, Allows]
  | cons x xs =>
    rw [limit, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨fun eq => (by cases eq),
      fun i hi => Nat.le_trans h (least_le _ _ i hi)⟩,
      fun h => h.2 _ (least_mem _ _)⟩

theorem before (k : Key) (n : Nat) :
    k.before ⟨n, 0⟩ ↔ k.id < n := by simp [Key.before]

theorem between (k : Key) (a b : Nat) :
    k.between a b ↔ a ≤ k.id ∧ k.id < b := by
  rw [Key.between, before, before, Nat.not_lt]

theorem decoded (w : Window) (m : Phase) : argument w m = some (high w m) := by
  cases m with
  | durable | deferred => rfl
  | after purge =>
    cases Nat.decEq purge sentinel with
    | isTrue eq => rw [argument, high, ite_eq_left eq, ite_eq_left eq]; rfl
    | isFalse ne => rw [argument, high, ite_eq_right ne, ite_eq_right ne]; rfl

variable {w : Window}

theorem Ready.bounded (h : Ready w) (x : Nat) (hx : x ∈ w.pins) :
    x ≤ w.latest := by
  cases List.mem_append.mp hx with
  | inl ref => exact h.bounds x ref
  | inr ancestor =>
    let ⟨_, _, eq⟩ := List.mem_map.mp ancestor
    exact Nat.le_trans (Nat.le_of_eq eq.symm) h.ordered

theorem Ready.ancestor (h : Ready w) (lt : w.durable < w.latest) :
    w.durable ∈ w.pins :=
  List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_, h.registered lt, rfl⟩))

theorem Ready.pendingId (h : Ready w) (id : Nat) (ref : id ∈ w.refs)
    (later : w.durable < id) : id ∈ w.secondary :=
  List.mem_filter.mpr ⟨List.mem_append.mpr (.inl ref),
    List.contains_iff_mem.mpr (h.known id ref later)⟩

theorem limit_le {n : Nat} {xs : List Nat} (h : ∀ i, i ∈ xs → i < n) :
    limit n xs ≤ n := by
  cases xs with
  | nil => exact Nat.le_refl _
  | cons x ys => exact h _ (least_mem x ys)

theorem Ready.writer (h : Ready w) (tx : Nat) (lt : w.latest < tx) :
    high w (.durable tx) ≤ tx ∧ high w (.deferred tx) ≤ tx :=
  ⟨limit_le (fun i hi => Nat.lt_of_le_of_lt (h.bounded i hi) lt),
   limit_le (fun i hi =>
     Nat.lt_of_le_of_lt (h.bounded i (List.mem_filter.mp hi).1) lt)⟩

theorem Ready.post (h : Ready w) (purge : Nat) :
    high w (.after purge) ≤ w.latest + 1 ∧
      (purge ≠ sentinel → high w (.after purge) ≤ purge + 1) := by
  have bound := (h.writer _ (Nat.lt_succ_self _)).1
  simp only [high]
  split
  · rename_i eq
    exact ⟨bound, fun ne => False.elim (ne eq)⟩
  · exact ⟨Nat.le_trans (Nat.min_le_left _ _) bound, fun _ => Nat.min_le_right _ _⟩

theorem horizons : Laws :=
  ⟨fun _ _ => Readers.accounted,
   ⟨minimum, cutoff, fun k a b => ⟨before k b, between k a b⟩, decoded⟩,
   fun _ h => ⟨h.bounded, h.ancestor, h.pendingId, h.writer, h.post⟩⟩

end MVCC.Reclaim
