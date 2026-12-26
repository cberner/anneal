-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FillBuilderSpec
import BranchBounds
import BuilderGateBranch
import BuilderSplit
import BuilderLimit
import DispatchSplit
import DispatchBranch

namespace FillBounds
open Spec TreeFlow BuilderBudget PageLog Dispatch

-- The two child arrays have the same total length after splitting.
-- Pay for the second header and remove the promoted separator and,
-- for a variable column, its offset.
theorem branch_bytes (c : Config) (l r : List Bytes) (k : Bytes) :
    BranchBuild.size c.keyWidth l + BranchBuild.size c.keyWidth r +
      (offsetBytes 1 c.keyWidth.isSome + k.length) =
    BranchBuild.size c.keyWidth (l ++ k :: r) + 8 := by
  have count : (l ++ k :: r).length + 1 = (l.length + 1) + (r.length + 1) := by
    rw [List.length_append, List.length_cons, ← Nat.add_assoc,
      Nat.add_right_comm l.length, Nat.add_assoc]
  unfold BranchBuild.size branchSize
  rw [count, Nat.mul_add 24 (l.length + 1) (r.length + 1), List.length_append,
    List.length_cons, List.flatten_append,
    List.flatten_cons, List.length_append, List.length_append, ← offsets_add, ← offsets_add]
  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem branch_choice {c : Config} {b : Parts} (fit : Lift.Fits c b)
    (ne : b.keys ≠ []) : DecideBranch c b := by
  let a : BranchArgs := ⟨c.keyWidth, b.pages, b.keys, nodeSum b.nodes⟩
  have arity : a.ps.length = a.ks.length + 1 := by
    change (b.nodes.map Prod.fst).length = b.keys.length + 1
    rw [List.length_map, fit.count]
  have small : Gate.size a < 2^64 :=
    Nat.lt_trans (BuilderLimit.requests.2 c _ fit.lengths fit.limit) (by decide)
  refine ⟨List.length_pos_iff.mpr ne, Gate.law.2.2.2.2 c a rfl small, ?_, ?_⟩
  · intro keep
    let ⟨n, room⟩ := (Occupancy.law.2.2.2 c _ _ fit.limit).2 keep
    exact ⟨n, room, a.single arity (Nat.lt_succ_of_le n)⟩
  · intro split
    let ⟨pos, _, left, _, l, live, r, leftPages, rightPages, _, k, found, parts, _⟩ :=
      BuilderSplit.branch c b.pages b.keys arity split.1 fit.limit
    refine ⟨a.split arity split.1 fit.limit, ?_, l, live, r, leftPages, rightPages,
      k, found, parts, ?_⟩
    · exact Nat.lt_of_lt_of_eq pos left.symm
    · exact (branch_bytes c (Lift.leftKeys b) (Lift.rightKeys b) k).trans
        (congrArg (fun ks => BranchBuild.size c.keyWidth ks + 8) parts.symm)

theorem build_branches (law : Lift.Law) : BuildBranches := by
  constructor
  · intro c b fit ne
    exact ⟨branch_choice fit ne, fun d s scope free live =>
      law.2.1 _ _ _ _ scope fit ne free live⟩
  intro b d s src keys l r sep
  let ⟨_, count, _, fit, packed, casesSplit⟩ := law.2.2 b d s src keys l r sep
  have ne := List.length_pos_iff.mp (Nat.lt_of_lt_of_eq (Nat.succ_pos _) count.symm)
  exact ⟨branch_choice fit ne, packed, casesSplit⟩

theorem branch_batches (level : Level.Law) : BranchBatches := by
  intro c xs input groups
  let ⟨_, sized, build⟩ := level.2 _ _ input
  have fewer := (build (fun _ => ⟨⟨0,0,0⟩, []⟩)).2.2.1
  refine ⟨branches_bound _ _ input.many, fewer, ?_,
    fun gs => ⟨(build gs).1, (build gs).2.2.2⟩⟩
  intro ys mem keys a
  let ⟨lo, hi⟩ := sized _ mem
  have n : keys.length = ys.length - 1 := by
    rw [List.length_map, List.length_dropLast]
  have arity : a.ps.length = a.ks.length + 1 := by
    change (ys.map Splice.Arm.p).length = keys.length + 1
    rw [List.length_map, n, Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) lo)]
  refine ⟨?_, a.single arity (Nat.lt_succ_of_le ?_)⟩
  · unfold used charge BranchBuild.size
    rw [List.length_map]
  · change keys.length ≤ 65535
    rw [n]
    exact Nat.sub_le_sub_right hi 1

end FillBounds
