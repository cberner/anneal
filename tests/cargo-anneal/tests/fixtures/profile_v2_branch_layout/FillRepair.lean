-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FillRepairSpec
import FillLeaves
import FillBranches
import LeafEraseProofs
import LeafEditProofs

namespace FillBounds
open Spec TreeFlow BuilderBudget PageLog TreeFlow.Repair

theorem erase (law : PlanDelete.Law) : Erase := by
  intro c d s p xs page ids supported free present found bytes nonempty legal ys choice
  let ⟨_, _, _, threshold, chosen⟩ :=
    law.2.2 c d s p xs page ids supported free present found bytes nonempty legal
  refine ⟨threshold, chosen, ?_⟩
  by_cases gone : ys = []
  · have empty : choice = .delete := by
      unfold choice
      rw [gone]
      rfl
    rw [empty]
    exact ⟨⟨fun _ => gone, fun _ => rfl⟩,
      ⟨fun h => (by cases h), fun h => False.elim (h.1 gone)⟩,
      ⟨fun h => (by cases h), fun h => False.elim (h.1 gone)⟩⟩
  have n := Nat.ne_of_gt (List.length_pos_iff.mpr gone)
  unfold choice disposition
  rw [ite_eq_right n]
  cases Nat.lt_or_ge (leafSize c ys) (Nat.div c.pageSize 3) with
  | inl low =>
    unfold leafSize at low
    rw [ite_eq_left low]
    exact ⟨⟨fun h => (by cases h), fun h => False.elim (gone h)⟩,
      ⟨fun _ => ⟨gone, low⟩, fun _ => rfl⟩,
      ⟨fun h => (by cases h), fun h => False.elim (Nat.not_le_of_gt low h.2)⟩⟩
  | inr high =>
    unfold leafSize at high
    rw [ite_eq_right (Nat.not_lt_of_ge high)]
    exact ⟨⟨fun h => (by cases h), fun h => False.elim (gone h)⟩,
      ⟨fun h => (by cases h), fun h => False.elim (Nat.not_lt_of_ge high h.2)⟩,
      ⟨fun _ => ⟨gone, high⟩, fun _ => rfl⟩⟩

-- This equivalence is shared by deletion and a window of replaced
-- leaves. The exceptional singleton includes exact page-size equality.
theorem wants (c : Config) (kept peer : List Entry) :
    absorbs c kept peer = true ↔
      kept ≠ [] ∧ leafSize c kept < Nat.div c.pageSize 3 ∧
      ¬(peer.length = 1 ∧ c.pageSize ≤ leafSize c peer) := by
  rw [Occupancy.law.2.2.1]
  exact ⟨fun h => ⟨h.1, h.2.1, fun large =>
    Nat.not_le_of_gt (h.2.2 large.1) large.2⟩,
    fun h => ⟨h.1, h.2.1, fun one => Nat.lt_of_not_ge fun big =>
      h.2.2 ⟨one, big⟩⟩⟩

private theorem stay {a : Leaves} {kept ys : List Entry}
    (ne : kept ≠ []) (live : ys ≠ []) (skip : ¬absorbs a.c kept ys = true) :
    repaired a kept ys =
      if a.p.i < a.p.neighbor then [kept, ys] else [ys, kept] := by
  have left : Spec.single kept = [kept] := by
    rw [Spec.single, List.isEmpty_eq_false_iff.mpr ne]; rfl
  have right : Spec.single ys = [ys] := by
    rw [Spec.single, List.isEmpty_eq_false_iff.mpr live]; rfl
  unfold repaired
  by_cases first : a.p.i < a.p.neighbor
  · rw [ite_eq_left first, ite_eq_left first]
    change (if absorbs a.c kept ys then Spec.pack a.c (kept ++ ys)
      else Spec.single kept ++ Spec.single ys) = _
    rw [ite_eq_right skip, left, right]; rfl
  rw [ite_eq_right first, ite_eq_right first]
  change (if absorbs a.c kept ys then Spec.pack a.c (ys ++ kept)
    else Spec.single ys ++ Spec.single kept) = _
  rw [ite_eq_right skip, left, right]; rfl

private theorem merge {a : Leaves} {kept ys : List Entry}
    (go : absorbs a.c kept ys = true) :
    repaired a kept ys = Spec.pack a.c (a.union kept ys) := by
  unfold repaired Leaves.union
  by_cases first : a.p.i < a.p.neighbor
  · rw [ite_eq_left first, ite_eq_left first]
    exact ite_eq_left go
  rw [ite_eq_right first, ite_eq_right first]
  exact ite_eq_left go

theorem siblings (delete : DeleteLaw) (near : NearLaw) : Siblings := by
  intro a d s xs db t ys src peer px py order kept both
  let ⟨adj, _, _, _, _, _, _, spare, combine⟩ := near a d s xs db t ys src peer
  have old : Spec.leaf a.c s a.old xs := src.base _ _ src.found
  have live : Spec.leaf a.c t a.m.q ys := peer.live.2.2.1 _ _ peer.found
  let ⟨n, size, _⟩ := LeafEdit.positions live peer.image
  have large : a.large ↔ ys.length = 1 ∧ a.c.pageSize ≤ leafSize a.c ys := by
    rw [Leaves.large, Leaves.n, n, size]
  let ⟨_, _, _, _, _, _, eligible, _⟩ :=
    delete a.c d s a.old xs a.page a.ids a.single peer.live.1 src.free src.base
      src.found src.image src.nonempty src.legal src.one
  let ⟨ne, sparse⟩ := eligible.mp src.choice
  have count := (LeafErase.rows src.legal a.c).sublist.length_le
  have attempt : absorbs a.c kept ys = true ↔ ¬a.large := by
    rw [wants]
    exact ⟨fun h big => h.2.2 (large.mp big),
      fun small => ⟨ne, sparse, fun big => small (large.mpr big)⟩⟩
  refine ⟨adj, ⟨ne, Nat.le_trans count (Nat.le_of_lt_succ old.2.1)⟩,
    sparse, large, attempt, ?_, ?_⟩
  · intro big
    exact ⟨spare big, stay ne live.1 (fun go => attempt.mp go big)⟩
  intro small
  have joined := combine small px py order
  exact ⟨joined, merge (attempt.mpr small), leaf_choice joined.2.1⟩

private theorem joined {a : Pair} {d : Directory} {s : Store} {b : Parts}
    (ok : a.Ready d s b) : JoinedBranch a b d s := by
  have ne : (a.join b).keys ≠ [] := List.length_pos_iff.mp
    (Nat.lt_of_lt_of_eq (Nat.succ_pos _) ok.2.1.symm)
  exact ⟨ok, branch_choice ok.2.2.1 ne⟩

theorem branch_siblings (inner : InnerLaw) : BranchSiblings := by
  intro a d s access
  let ⟨adj, _, child, branch⟩ := inner a d s access
  exact ⟨adj, fun x h => ⟨joined (child x h).1, (child x h).2⟩,
    fun b fit => ⟨joined (branch b fit).1, (branch b fit).2⟩⟩

theorem roots (finish : Finish.Law) : Roots := by
  let ⟨empty, _, collapse, _, leaf, branch⟩ := finish
  refine ⟨empty, collapse, leaf, ?_⟩
  intro c b support fit ne
  let ⟨_, pending, full, bytes⟩ := branch c b support fit ne
  exact ⟨fun small => pending ⟨ne, small⟩, full, bytes⟩

end FillBounds
