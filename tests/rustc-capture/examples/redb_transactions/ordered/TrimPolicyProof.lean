-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimPolicyClient
import FreeTailProof

namespace MVCC.TrimPolicy
open BitmapOps Reclaim RollbackOps FileSpace

variable {d : Disk} {x : MemoryOps.State} {l : Layout} {k n : Nat}

theorem bound (size : l.valid) (max : n ≤ l.width) (force : Bool) :
    reduceBy force l n ≤ n ∧ (reduceBy force l n = l.width → 0 < l.last) := by
  have stopped : 0 ≤ n ∧ (0 = l.width → 0 < l.last) :=
    ⟨Nat.zero_le _, fun h => False.elim (Nat.ne_of_gt size.2.1 h.symm)⟩
  unfold reduceBy
  split
  · exact stopped
  split
  · exact stopped
  split
  · rename_i all
    exact ⟨Nat.le_refl _, fun _ => all.1⟩
  split
  · have lt := Nat.lt_of_le_of_lt (Nat.min_le_left (l.width - 1) n)
      (Nat.sub_lt size.2.1 (Nat.succ_pos 0))
    exact ⟨Nat.min_le_right _ _, fun h => False.elim (Nat.ne_of_lt lt h)⟩
  · have lt := Nat.lt_of_le_of_lt (Nat.div_le_div_right max)
      (Nat.div_lt_self size.2.1 (show 1 < 2 from Nat.lt_succ_self _))
    exact ⟨Nat.div_le_self _ _, fun h => False.elim (Nat.ne_of_lt lt h)⟩

theorem resize (size : l.valid) (limit : k ≤ l.width)
    (last : k = l.width → 0 < l.last) :
    (smaller l k).valid ∧
      (∀ r i, (smaller l k).inside r i ↔
        i < l.capacity ∧ (r < l.last ∨ (r = l.last ∧ i < l.width - k))) ∧
      (k ≠ 0 → (smaller l k).last < l.last ∨
        ((smaller l k).last = l.last ∧ (smaller l k).width < l.width)) := by
  obtain ⟨small, pos, max, cap⟩ := size
  unfold smaller
  split
  · rename_i all
    have more := last all
    have down := Nat.sub_lt more (Nat.succ_pos 0)
    refine ⟨⟨Nat.lt_trans down small, Nat.lt_of_lt_of_le pos max, Nat.le_refl _, cap⟩,
      ?_, fun _ => .inl down⟩
    intro r i
    change (i < l.capacity ∧ (r < l.last - 1 ∨
      (r = l.last - 1 ∧ i < l.capacity))) ↔ _
    rw [all, Nat.sub_self]
    constructor
    · rintro ⟨room, left | ⟨eq, _⟩⟩
      · exact ⟨room, .inl (Nat.lt_trans left down)⟩
      · exact ⟨room, .inl (eq.symm ▸ down)⟩
    · rintro ⟨room, left | ⟨_, bad⟩⟩
      · have le : r ≤ l.last - 1 := Nat.le_sub_one_of_lt left
        exact ⟨room, (Nat.lt_or_eq_of_le le).imp_right fun eq => ⟨eq, room⟩⟩
      · exact False.elim (Nat.not_lt_zero _ bad)
  · rename_i part
    have less := Nat.lt_of_le_of_ne limit part
    exact ⟨⟨small, Nat.sub_pos_of_lt less, Nat.le_trans (Nat.sub_le _ _) max, cap⟩,
      fun _ _ => Iff.rfl,
      fun nz => .inr ⟨rfl, Nat.sub_lt pos (Nat.pos_of_ne_zero nz)⟩⟩

-- A live page whose final position survives is wholly inside the
-- resized file, including when a whole trailing region disappears.
theorem keepLive (req : Input d x l)
    (inside : ∀ r i, (smaller l k).inside r i ↔
      i < l.capacity ∧ (r < l.last ∨ (r = l.last ∧ i < l.width - k)))
    (released : ∀ i, l.width - k ≤ i → i < l.width → unused x.free l.last i) :
    keep d (smaller l k) := by
  intro m live
  let p := Pages.page m
  obtain ⟨fits, pos⟩ := req.occupied m live
  have span := Pages.positive p
  have top := Nat.lt_of_le_of_lt (Nat.zero_le _) span
  have endAt := Nat.sub_lt top (Nat.succ_pos 0)
  have stays : (smaller l k).inside p.region (p.stop - 1) := by
    apply (inside _ _).mpr
    refine ⟨Nat.lt_of_lt_of_le endAt fits, ?_⟩
    rcases pos with before | ⟨last, high⟩
    · exact .inl before
    refine .inr ⟨last, ?_⟩
    rcases Nat.lt_or_ge (p.stop - 1) (l.width - k) with lt | le
    · exact lt
    obtain ⟨q, mem, region, left, right⟩ :=
      released _ le (Nat.lt_of_lt_of_le endAt high)
    have sep : M1.separate q p := req.available.2 q mem m live
    rcases sep with ne | below | above
    · exact False.elim (ne (region.trans last.symm))
    · exact False.elim (Nat.not_le_of_lt right
        (Nat.le_trans below (Nat.le_sub_one_of_lt span)))
    · exact False.elim (Nat.not_le_of_lt endAt (Nat.le_trans above left))
  have back : ∀ i, p.stop - 1 < i → p.stop ≤ i := by
    intro i lt
    exact Nat.le_trans (Nat.le_of_eq (Nat.sub_add_cancel top).symm) lt
  exact ⟨back _ stays.1, stays.2.imp_right fun h => ⟨h.1, back _ h.2⟩⟩

theorem law : Law := by
  intro d x l req
  have counted : FreeTail.Exact x.free l.last l.width (trailing x l) :=
    (FreeTail.law _ _ _ _ req.listed).2.1
  refine ⟨counted, ?_⟩
  intro force
  obtain ⟨start, eq, _, tail⟩ := counted
  have max : trailing x l ≤ l.width := eq.symm ▸ Nat.le_add_left _ _
  obtain ⟨le, last⟩ := bound req.size max force
  have limit := Nat.le_trans le max
  obtain ⟨size, inside, strict⟩ := resize req.size limit last
  have lower : start ≤ l.width - reduceBy force l (trailing x l) := by
    apply Nat.le_sub_of_add_le
    exact Nat.le_trans (Nat.add_le_add_left le start) (Nat.le_of_eq eq.symm)
  have rest := fun i h => tail i (Nat.le_trans lower h)
  exact ⟨limit, size, keepLive req inside rest, inside, rest, strict⟩

end MVCC.TrimPolicy
