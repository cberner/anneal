-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UnpersistedClient
import RetirementProof

namespace MVCC.Unpersisted
open Reclaim

variable {s : State} {base size now p : Nat} {d : Disk}
  {u : Plan} {l : Ledger} {ps xs : List Nat}

theorem result (s : State) (p : Nat) :
    claim s p = some (s.pages p, if s.pages p then erase s p else s) := by
  unfold claim
  dsimp only
  rw [Reclaim.claim, Option.map_some]

theorem Matches.hit (matchSet : Matches base d s) (p : Nat) :
    s.pages p = true ↔ ∃ a, d.journal p = some a ∧ base < a.born := by
  rw [matchSet.live, recent]
  cases h : d.journal p <;> simp

theorem same (s : State) (p : Nat) : (erase s p).pages p = false := ite_eq_left rfl

theorem away (s : State) {p q : Nat} (ne : q ≠ p) :
    (erase s p).pages q = s.pages q := ite_eq_right ne

theorem Matches.forget (m : Matches base d s) (p : Nat) :
    Matches base (release d p) (erase s p) := by
  constructor
  · intro q
    dsimp only [erase, release, recent, Reclaim.erase]
    cases Nat.decEq q p with
    | isTrue eq => rw [ite_eq_left eq, ite_eq_left eq]
    | isFalse ne => rw [ite_eq_right ne, ite_eq_right ne]; exact m.live q
  · intro q
    dsimp only [erase, release, postPage, recent, Reclaim.erase]
    cases Nat.decEq q p with
    | isTrue eq => rw [ite_eq_left eq, ite_eq_left eq]; rfl
    | isFalse ne => rw [ite_eq_right ne, ite_eq_right ne]; exact m.system q
  · intro id q
    dsimp only [erase, reduced]
    cases Nat.decEq q p with
    | isTrue eq =>
      subst q
      rw [ite_eq_left rfl]
      split
      · simp
      · rename_i ne
        rw [m.index]
        exact ⟨fun h => False.elim (ne h), fun h => by cases h⟩
    | isFalse ne =>
      rw [ite_eq_right ne]
      split
      · rw [List.mem_filter, bne_iff_ne, m.index]
        exact ⟨And.left, fun h => ⟨h, ne⟩⟩
      · exact m.index id q
  · intro id
    dsimp only [erase]
    split
    · exact List.Pairwise.filter _ (m.once id)
    · exact m.once id
  · intro q id record
    dsimp only [erase] at record
    split at record
    · cases record
    · rename_i ne
      let ⟨yes, a, entry, facts⟩ := m.stored _ _ record
      refine ⟨(away _ ne).trans yes, a, ?_, facts⟩
      exact (erase_other _ ne).trans entry

theorem reset (inv : Inventory size now d) : Matches now d clear := by
  have no (p : Nat) : recent now d.journal p = false := by
    unfold recent
    cases h : d.journal p with
    | none => rfl
    | some a => exact decide_eq_false (Nat.not_lt_of_ge (inv.2 p a h).2.1)
  refine ⟨fun p => (no p).symm, ?_, ?_, fun _ => .nil,
    fun _ _ h => by cases h⟩
  · intro p
    rw [postPage, no]
    rfl
  · intro _ _
    exact ⟨(fun h => by cases h), fun h => by cases h⟩

theorem Added.fresh (added : Added u l ps xs) (normal : Issuable now u d l)
    (mem : p ∈ ps) : (u.install d l).journal p = some (u.fresh p) := by
  have owned := added.1.mem_iff.mp mem
  have keep : u.released p = false := by
    cases rel : u.released p with
    | false => rfl
    | true =>
      cases normal.retires p rel with
      | inl old =>
        let ⟨_, hit, _⟩ := old
        rw [(normal.privatePages p owned).2] at hit
        cases hit
      | inr adopted =>
        let ⟨_, entry⟩ := adopted.2.2
        rw [added.2.2.2 p] at entry
        cases entry
  exact issued owned keep

theorem install (inv : Inventory size now d) (before : base ≤ now)
    (m : Matches base d s) (normal : Issuable now u d l)
    (added : Added u l ps xs) :
    Matches base (u.install d l) (extend s u.id u.post ps xs) := by
  have later := Nat.lt_of_le_of_lt before normal.newer
  have new (p : Nat) (h : p ∈ ps) : d.journal p = none :=
    (normal.privatePages p (added.1.mem_iff.mp h)).2
  have inPast (p i : Nat) (record : s.allocation p = some i) : i ≠ u.id := by
    let ⟨_, a, entry, _, eq⟩ := m.stored _ _ record
    subst i
    exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (inv.2 _ _ entry).2.1 normal.newer)
  have absent (p : Nat) (h : p ∈ xs) : s.allocation p = none := by
    cases e : s.allocation p with
    | none => rfl
    | some i =>
      let ⟨_, a, entry, _⟩ := m.stored _ _ e
      rw [new p (added.2.2.1 p h).1] at entry
      cases entry
  have bits (p : Nat) :
      (extend s u.id u.post ps xs).pages p = recent base (u.install d l).journal p ∧
      (extend s u.id u.post ps xs).post p = postPage base (u.install d l).journal p := by
    dsimp only [extend]
    rw [m.live, m.system]
    unfold postPage recent
    cases hit : ps.contains p with
    | true =>
      have mem := List.contains_iff_mem.mp hit
      rw [new p mem, added.fresh normal mem]
      simp only [Plan.fresh, Option.map_some, Option.getD_some,
        Bool.false_and, Bool.false_or, Bool.and_true]
      change true = decide (base < u.id) ∧ u.post = (decide (base < u.id) && u.post)
      rw [decide_eq_true later]
      exact ⟨rfl, rfl⟩
    | false =>
      have no : ¬l.members.contains p = true := fun h => Bool.false_ne_true
        (hit.symm.trans (List.contains_iff_mem.mpr
          (added.1.mem_iff.mpr (List.contains_iff_mem.mp h))))
      dsimp only [Plan.install]
      rw [ite_eq_right no, Bool.or_false, Bool.and_false, Bool.or_false]
      cases d.journal p <;> exact ⟨rfl, rfl⟩
  refine ⟨fun p => (bits p).1, fun p => (bits p).2, ?_, ?_, ?_⟩
  · intro i p
    dsimp only [extend]
    cases Nat.decEq i u.id with
    | isTrue eq =>
      subst i
      rw [ite_eq_left rfl]
      split
      · rename_i h
        exact ⟨fun _ => rfl, fun _ => List.contains_iff_mem.mp h⟩
      · rename_i no
        exact ⟨fun h => False.elim (no (List.contains_iff_mem.mpr h)),
          fun h => False.elim (inPast _ _ h rfl)⟩
    | isFalse ne =>
      rw [ite_eq_right ne, m.index]
      split
      · rename_i h
        rw [absent p (List.contains_iff_mem.mp h)]
        exact ⟨(fun e => by cases e), fun e =>
          False.elim (ne (Option.some.inj e).symm)⟩
      · exact Iff.rfl
  · intro i
    dsimp only [extend]
    split
    · exact added.2.1
    · exact m.once i
  · intro p i entry
    dsimp only [extend] at entry
    split at entry
    · rename_i h
      let ⟨mem, data⟩ := added.2.2.1 p (List.contains_iff_mem.mp h)
      have fresh := added.fresh normal mem
      refine ⟨?_, u.fresh p, fresh, data, Option.some.inj entry⟩
      rw [(bits p).1, recent, fresh]
      exact decide_eq_true later
    · let ⟨yes, a, old, data, birth⟩ := m.stored p i entry
      exact ⟨by dsimp only [extend]; rw [yes]; rfl,
        u.update p a, normal.old old, data, birth⟩

theorem law : Law := by
  refine ⟨?_, fun _ _ _ inv => ⟨reset inv,
    fun _ _ _ _ _ _ => install inv⟩⟩
  intro base d s m p
  refine ⟨?_, ?_, m.forget p, ite_eq_left rfl, ite_eq_left rfl,
    fun _ ne => away _ ne⟩
  · rw [result, ← m.hit]
    cases s.pages p <;> simp
  · intro miss
    rw [result, miss]
    rfl

end MVCC.Unpersisted
