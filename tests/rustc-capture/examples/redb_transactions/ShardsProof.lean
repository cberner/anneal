-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Enumeration
import ShardsClient
import WorkProof
import Init.Data.List.Nat.Range

namespace MVCC.Shards
open Pages BitmapOps

variable {a : State} {l : Ledger} {p : Nat}

theorem bounds (p : Nat) : shard p < 64 ∧ hash p / 64 < 256 := by
  refine ⟨Nat.mod_lt _ (by decide), ?_⟩
  unfold hash
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide),
    Nat.div_lt_iff_lt_mul (by decide)]
  exact Nat.mod_lt _ (by decide)

theorem initial (id : Nat) : Matches empty (Ledger.empty id) := by
  refine ⟨Ledger.clean _ _, fun _ => .nil, ?_, fun _ => rfl⟩
  intro _ _
  exact ⟨(fun h => by cases h), fun h => by cases h.2⟩

theorem Matches.shardHas (m : Matches a l) (p : Nat) :
    has a p = l.members.contains p := by
  unfold has
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, m.member]
  exact ⟨And.right, fun h => ⟨rfl, h⟩⟩

theorem Matches.read (m : Matches a l) (p : Nat) :
    l.uncommitted hash p = some (contains a p) := by
  unfold contains
  rw [Ledger.test, m.shardHas, m.bits]

theorem Matches.exactHit (m : Matches a l) (p : Nat) :
    contains a p = true ↔ p ∈ l.members := by
  have eq := Option.some.inj ((m.read p).symm.trans (m.accurate.lookup p))
  rw [eq, List.contains_iff_mem]

theorem bit (f : Plane) (i j : Nat) :
    atBit (flag f i) j = if j = i then true else atBit f j := by
  cases decEq j i with
  | isTrue eq =>
    subst j
    rw [ite_eq_left rfl]
    unfold flag
    split
    · assumption
    · dsimp only [atBit]
      rw [ite_eq_left rfl]
      simp only [edit, ite_true, decide_true, Bool.or_true]
  | isFalse ne =>
    rw [ite_eq_right ne]
    unfold flag
    split
    · rfl
    · dsimp only [atBit]
      split
      · rename_i sameWord
        have pos : j % 64 ≠ i % 64 := by
          intro h
          have join := Nat.div_add_mod j 64
          rw [sameWord, h, Nat.div_add_mod] at join
          exact ne join.symm
        simp only [edit, ite_true, decide_eq_false pos, Bool.or_false]
      · rfl

theorem Matches.add (m : Matches a l) (miss : contains a p = false) :
    Matches (insert a p) (l.insert hash p) := by
  have absent : p ∉ l.members := fun h =>
    Bool.false_ne_true (miss.symm.trans ((m.exactHit p).mpr h))
  refine ⟨m.accurate.add absent, ?_, ?_, ?_⟩
  · intro k
    change (if k = shard p then p :: a.rows k else a.rows k).Nodup
    split
    · exact List.nodup_cons.mpr
        ⟨fun h => absent (((m.member k p).mp h).2), m.unique k⟩
    · exact m.unique k
  · intro k q
    change q ∈ (if k = shard p then p :: a.rows k else a.rows k) ↔
      k = shard q ∧ q ∈ p :: l.members
    rw [List.mem_cons]
    split
    · rename_i eq
      rw [List.mem_cons, m.member]
      constructor
      · intro h
        cases h with
        | inl x => subst q; exact ⟨eq, .inl rfl⟩
        | inr x => exact ⟨x.1, .inr x.2⟩
      · intro h
        exact h.2.elim Or.inl (fun mem => .inr ⟨h.1, mem⟩)
    · rename_i ne
      rw [m.member]
      exact ⟨fun h => ⟨h.1, .inr h.2⟩, fun h =>
        ⟨h.1, h.2.resolve_left (fun eq => ne (eq ▸ h.1))⟩⟩
  · intro i
    change atBit (flag a.filter (hash p)) i = _
    rw [bit, m.bits]
    rfl

theorem Matches.erase (m : Matches a l) (p : Nat) :
    Matches (remove a p).2 (l.remove p) := by
  refine ⟨m.accurate.erase p, ?_, ?_, m.bits⟩
  · intro k
    dsimp only [remove]
    split
    · exact List.Pairwise.filter _ (m.unique k)
    · exact m.unique k
  · intro k q
    dsimp only [remove]
    rw [Reclaim.remove_iff]
    split
    · rw [List.mem_filter, m.member, bne_iff_ne, and_assoc]
    · rename_i ne
      rw [m.member]
      exact ⟨fun h => ⟨h.1, h.2, fun eq => ne (eq ▸ h.1)⟩,
        fun h => ⟨h.1, h.2.1⟩⟩

theorem uniqueRange (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range_succ]
    refine List.nodup_append.mpr ⟨ih, .cons (fun _ h => by cases h) .nil, ?_⟩
    intro i lt j here eq
    have same := eq.trans (List.mem_singleton.mp here)
    exact Nat.ne_of_lt (List.mem_range.mp lt) same

theorem Matches.drain (m : Matches a l) :
    (take a).1.Perm l.members ∧ Matches (take a).2 l.drain := by
  have once : (take a).1.Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun k _ => m.unique k, List.Pairwise.imp ?_ (uniqueRange _)⟩
    intro i j ne x u y v eq
    subst y
    exact ne (((m.member i x).mp u).1.trans ((m.member j x).mp v).1.symm)
  refine ⟨enumeration once m.accurate.1 ?_,
    ⟨.nil, fun _ h => by cases h⟩, fun _ => .nil, ?_, m.bits⟩
  · intro p
    rw [take, List.mem_flatMap]
    constructor
    · intro h
      let ⟨k, _, mem⟩ := h
      exact ((m.member k p).mp mem).2
    · intro h
      exact ⟨_, List.mem_range.mpr (bounds p).1, (m.member _ _).mpr ⟨rfl, h⟩⟩
  · intro _ _
    exact ⟨(fun h => by cases h), fun h => by cases h.2⟩

theorem law : Law := by
  refine ⟨bounds, initial, ?_⟩
  intro a l m
  refine ⟨m.drain, ?_⟩
  intro p
  refine ⟨m.read p, m.exactHit p, m.add, m.erase p, ?_⟩
  rw [Ledger.disposition, ← m.shardHas]
  rfl

end MVCC.Shards
