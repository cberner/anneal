-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BuilderPlanSpec
import NarrowLimits
import BuilderSplit
import SpliceLeaves
import SpliceBranches
import Tree

namespace PageLog
open Spec BuilderBudget

variable {c : Config} {d : Directory} {p q : Page} {xs : List Entry}
  {ps : List Page} {ks : List Bytes}

theorem endBoundary : EndBoundary := by
  exact ⟨⟨by decide, by decide, by decide⟩, by decide,
    fun h => Nat.not_succ_le_self _ h.1, by decide, by decide, by decide⟩

private theorem widths {w : Option Nat} {a b : List Bytes}
    (fits : Width w b) (sub : a.Sublist b) : Width w a :=
  fun x h => fits x (sub.subset h)

theorem leafPlan : LeafPlan := by
  intro c xs groups size pairs order keys values plan ys mem d p old fresh
    grant bound
  have chunks : groups.flatten = xs ∧
      ∀ ys, ys ∈ groups → ys ≠ [] ∧ ys.length ≤ 65535 := by
    cases plan with
    | inl pack =>
      let ⟨same, each⟩ := Tree.packing_law.2.1 c xs groups pack
      exact ⟨same, fun ys h =>
        ⟨(each ys h).1, Nat.le_of_lt_succ (each ys h).2⟩⟩
    | inr splice =>
      rw [splice]
      exact (SpliceLeaves.law c xs).2
  have sub := List.sublist_flatten_of_mem mem
  rw [chunks.1] at sub
  let ⟨ne, count⟩ := chunks.2 ys mem
  refine ⟨fresh, grant, ne, count, List.Pairwise.sublist sub order,
    widths keys (sub.map _), widths values (sub.map _), ?_⟩
  cases Nat.eq_or_lt_of_le (List.length_pos_iff.mpr ne) with
  | inl one =>
    exact BuilderLimit.limits.1 c ys size (fun x h => pairs x (sub.subset h))
      (.inl one.symm)
  | inr many =>
    cases Nat.lt_or_ge c.pageSize (leafSize c ys) with
    | inl big => exact Narrow.leafLimit grant bound many big
    | inr small =>
      exact BuilderLimit.limits.1 c ys size (fun x h => pairs x (sub.subset h))
        (.inr small)

private theorem branchGrant {qs : List Page} {ls : List Bytes}
    (size : c.pageSize < 4294967296) (lens : Keys ks) (valid : childrenValid ps)
    (width : Width c.keyWidth ks) (pages : qs.Sublist ps)
    (keys : ls.Sublist ks) (links : qs.length = ls.length + 1)
    (ne : ls ≠ []) (count : ls.length ≤ 65535) :
    BranchGrant c qs ls := by
  intro d p old sums fresh grant bound
  refine ⟨fresh, grant, ne, count, links, fun q h => valid q (pages.subset h),
    widths width keys, ?_⟩
  cases Nat.eq_or_lt_of_le (List.length_pos_iff.mpr ne) with
  | inl one =>
    exact BuilderLimit.limits.2 c ls size (fun x h => lens x (keys.subset h))
      (.inl one.symm)
  | inr many => exact Narrow.branchLimit size (Narrow.capacity grant) bound many

theorem branchPlan : BranchPlan := by
  intro c ps ks size lens valid width links ne count
  constructor
  · intro stay
    refine branchGrant size lens valid width (.refl _) (.refl _) links ne ?_
    exact Nat.le_of_not_lt (fun large => stay
      ⟨Nat.le_trans (by decide : 3 ≤ 65535) (Nat.le_of_lt large), .inr large⟩)
  · intro split
    let ⟨pos, _, a, _, small, other, fits, l, r, _⟩ :=
      BuilderSplit.branch c ps ks links split.1 count
    exact ⟨branchGrant size lens valid width (List.take_sublist _ _)
        (List.take_sublist _ _) l
        (List.length_pos_iff.mp (by rw [a]; exact pos)) small,
      branchGrant size lens valid width (List.drop_sublist _ _)
        (List.drop_sublist _ _) r (List.length_pos_iff.mp other) fits⟩

theorem branchSplice : BranchSplice := by
  intro c xs size lens valid width count ys mem
  let ⟨same, all⟩ := SpliceBranches.law c xs count
  let ⟨min, max⟩ := all ys mem
  have sub := List.sublist_flatten_of_mem mem
  rw [same] at sub
  apply branchGrant size lens valid width (sub.map Splice.Arm.p)
    ((SpliceBranches.omitLast sub).map Splice.Arm.key)
  · rw [List.length_map, List.length_map, List.length_dropLast,
      Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) min)]
  · apply List.length_pos_iff.mp
    rw [List.length_map, List.length_dropLast]
    exact Nat.sub_pos_of_lt min
  · rw [List.length_map, List.length_dropLast]
    exact Nat.sub_le_sub_right max 1

end PageLog
