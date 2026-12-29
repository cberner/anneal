-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import QueueIndexClient

namespace MVCC.QueueIndex
open Reclaim Isolation Isolation.Driver

variable {M : Type} {x : World M} {m : Durability} {a : Input}
  {rs data system : List Row} {f : Family} {b : Flush}

theorem noDuplicates (ps : List Nat) (ok : unique ps = true) : ps.Nodup := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    rw [unique, Bool.and_eq_true, Bool.not_eq_true'] at ok
    refine List.nodup_cons.mpr ⟨?_, ih ok.2⟩
    exact fun h => Bool.false_ne_true (ok.1.symm.trans (List.contains_iff_mem.mpr h))

theorem ordered (now : Nat) (f : Family) (rs : List Row)
    (ok : check now f rs = true) :
    RowOrder f rs ∧ ∀ r, r ∈ rs → r.key.id ≤ now := by
  unfold check at ok
  rw [Bool.and_eq_true] at ok
  let ⟨input, once⟩ := ok
  have good :
      rs.Pairwise (fun r s => r.key.before s.key) ∧
        ∀ r, r ∈ rs → r.key.id ≤ now ∧ (f = .data → r.pages ≠ []) := by
    clear once ok
    induction rs with
    | nil => exact ⟨.nil, fun _ h => by cases h⟩
    | cons r rs ih =>
      rw [valid, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, List.all_eq_true] at input
      let ⟨⟨⟨past, full⟩, order⟩, rest⟩ := input
      let ⟨shape, later⟩ := ih rest
      refine ⟨.cons ?_ shape, ?_⟩
      · intro s mem
        have cmp := order s mem
        rw [before, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq] at cmp
        exact cmp
      · intro s mem
        cases List.mem_cons.mp mem with
        | inl eq =>
          subst s
          refine ⟨past, ?_⟩
          intro data empty
          subst f
          rw [empty] at full
          cases full
        | inr h => exact later s h
  exact ⟨⟨good.1, noDuplicates _ once, fun e r h => (good.2 r h).2 e⟩,
    fun r h => (good.2 r h).1⟩

theorem appears (rs : List Row) (p : Nat) (k : Key) :
    Appears rs k p ↔ k ∈ locations rs p := by
  unfold Appears locations
  rw [List.mem_map]
  constructor
  · intro h
    let ⟨r, mem, key, page⟩ := h
    exact ⟨r, List.mem_filter.mpr ⟨mem, List.contains_iff_mem.mpr page⟩, key⟩
  · intro h
    let ⟨r, found, key⟩ := h
    let ⟨mem, page⟩ := List.mem_filter.mp found
    exact ⟨r, mem, key, List.contains_iff_mem.mp page⟩

theorem atKey (k : Key) (o : Option Key) : k ∈ o.toList ↔ o = some k := by
  cases o with
  | none => exact ⟨(fun h => by cases h), fun h => by cases h⟩
  | some t =>
    exact ⟨fun h => congrArg some (List.mem_singleton.mp h).symm,
      fun h => List.mem_singleton.mpr (Option.some.inj h).symm⟩

theorem fromJournal (d : Disk) (f : Family) (p : Nat) (k : Key) :
    retired d f p = some k ↔
      ∃ a, d.journal p = some a ∧ a.family = f ∧ a.retired = some k := by
  unfold retired
  rw [Option.bind_eq_some_iff]
  constructor
  · intro h
    let ⟨a, entry, val⟩ := h
    cases tag : a.family <;> cases f <;> rw [tag] at val
    · exact ⟨a, entry, tag, val⟩
    · cases val
    · cases val
    · exact ⟨a, entry, tag, val⟩
  · intro h
    let ⟨a, entry, tag, key⟩ := h
    refine ⟨a, entry, ?_⟩
    rw [tag]
    cases f <;> exact key

theorem membership (x : World M) (m : Durability) (f : Family) (p : Nat) (k : Key) :
    expected x m f p = some k ↔ Record x m f k p := by
  unfold expected
  rw [Option.bind_eq_some_iff]
  constructor
  · intro h
    let ⟨t, row, key⟩ := h
    let ⟨a, entry, tag, stamp⟩ := (fromJournal _ _ _ _).mp row
    refine ⟨a, t, entry, tag, stamp, ?_⟩
    cases f with
    | system =>
      refine ⟨(fun eq => by rw [eq] at tag; cases tag), ?_, ?_⟩
      · cases m <;> exact True.intro
      · cases m <;> exact Option.some.inj key
    | data =>
      dsimp only at key
      split at key
      · cases key
      · rename_i old
        refine ⟨?_, ?_⟩
        · intro _ j eq
          cases Option.some.inj (eq.symm.trans stamp)
          exact Nat.le_of_not_lt old
        · cases m with
          | immediate => exact ⟨True.intro, Option.some.inj key⟩
          | deferred =>
            dsimp only at key
            split at key
            · rename_i new
              exact ⟨new, Option.some.inj key⟩
            · cases key
  · intro h
    let ⟨a, t, entry, tag, stamp, old, active, key⟩ := h
    refine ⟨t, (fromJournal _ _ _ _).mpr ⟨a, entry, tag, stamp⟩, ?_⟩
    subst k
    cases f with
    | system => cases m <;> rfl
    | data =>
      dsimp only
      rw [ite_eq_right (Nat.not_lt_of_ge (old tag t stamp))]
      cases m with
      | immediate => rfl
      | deferred => exact ite_eq_left active

theorem Matches.indexed (align : Matches x m f rs) : Indexed x m f rs := by
  refine ⟨(ordered _ _ _ align.1).1, ?_⟩
  intro k p
  rw [appears, align.2, atKey, membership]

theorem lookup (rs : List Row) (id part : Nat) :
    present rs id part ↔ HasKey rs id part := by
  simp only [present, HasKey, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]

theorem Loaded.tables (loaded : Loaded x m a data system)
    (eq : b.present = present system) : Tables x m b data system := by
  refine ⟨loaded.user.indexed, loaded.admin.indexed, ?_, ?_⟩
  · rw [eq]
    exact lookup _
  · intro id i hit
    rw [eq, lookup] at hit
    let ⟨r, mem, name, _⟩ := hit
    exact name ▸ (ordered _ _ _ loaded.admin.1).2 r mem

theorem law : Law := by
  refine ⟨ordered, ?_⟩
  intro M x
  refine ⟨fun _ _ _ _ _ loaded eq => loaded.tables eq, ?_⟩
  intro file rs h
  refine ⟨(ordered _ _ _ h.2.1).1, ?_⟩
  intro k p
  rw [appears, h.2.2, atKey, fromJournal]

end MVCC.QueueIndex
