-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FillBuilderSpec
import LeafBounds
import BuilderLimit
import BuilderGateBranch
import LeafDivisionProofs
import DispatchLeaf

namespace FillBounds
open Spec TreeFlow BuilderBudget PageLog Dispatch

private theorem size (c : Config) {xs : List Entry} (valid : Pairs xs)
    (count : xs.length ≤ 131070) : leafSize c xs < 2^64 :=
  Nat.lt_trans (BuilderLimit.requests.1 c xs valid count) (by decide)

private theorem build (c : Config) {xs : List Entry} (valid : Pairs xs)
    (count : xs.length ≤ 131070) : Dispatch.Leaf c xs :=
  Dispatch.leaf _ _ (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (size c valid count))

theorem leaf_choice {c : Config} {xs : List Entry} (fit : Rebuild.Fit c xs) :
    DecideLeaf c xs := by
  have total := size c fit.pairs fit.count
  have small : xs.length < 2^64 := Nat.lt_of_le_of_lt fit.count (by decide)
  refine ⟨Gate.law.2.2.1 _ _ _ small total, Gate.law.2.2.2.1 _ _ small total,
    pack _ _ fit.count, ?_, ?_⟩
  · intro keep
    have limit : xs.length ≤ 65535 := Nat.le_of_not_lt fun h =>
      keep ⟨Nat.lt_trans (by decide : 1 < 65535) h, .inr h⟩
    have same : Spec.pack c xs = [xs] := by
      unfold Rebuild.divide at keep
      rw [Spec.pack, ite_eq_right keep, Spec.single,
        List.isEmpty_eq_false_iff.mpr fit.nonempty]
      rfl
    exact ⟨⟨⟨fit.nonempty, limit⟩, Occupancy.law.2.1 _ _ same⟩,
      build c fit.pairs fit.count⟩
  · intro split
    exact ⟨LeafDivision.law _ _ fit.pairs split.1 fit.count,
      cut _ _ split.1 fit.count⟩

theorem build_leaves (packed : Rebuild.PackLaw) (replace : Rebuild.Law) :
    BuildLeaves := by
  constructor
  · intro c xs fit
    exact ⟨leaf_choice fit, fun d s scope free live => packed c d s xs scope free live fit⟩
  intro a d s x kv l r h pairs gap i create
  have fresh := replace a d s x kv l r h pairs gap i create
  exact ⟨fresh, leaf_choice fresh.1⟩

private theorem within {xs : List Entry} {ys : List (List Entry)}
    {zs : List Entry} (rows : ys.flatten = xs) (pairs : Pairs xs)
    (mem : zs ∈ ys) : Pairs zs := by
  have sub := List.sublist_flatten_of_mem mem
  rw [rows] at sub
  exact fun x h => pairs _ (sub.subset h)

theorem leaf_batches (range : Packing.GreedyLaw) (replace : Packing.ReplacementLaw) :
    LeafBatches := by
  intro c xs input groups
  let ⟨same, counts, make⟩ := replace c xs input
  have run := leaves_bound c xs
  refine ⟨(range c xs input).1, run, ?_, ?_, ?_⟩
  · intro ys mem
    exact build c (within same input.2.1 mem)
      (Nat.le_trans (counts ys mem).2 (by decide))
  · intro pre a b old _
    let ⟨rows, greedy, _⟩ := run
    rw [old] at rows greedy
    have lhs : a ∈ pre ++ [a,b] := List.mem_append.mpr (.inr (.head _))
    have rhs : b ∈ pre ++ [a,b] := List.mem_append.mpr (.inr (.tail _ (.head _)))
    let ⟨⟨ne, bounded⟩, _⟩ := greedy.all a lhs
    let ⟨⟨live, small⟩, _⟩ := greedy.all b rhs
    apply LeafDivision.law
    · intro x h
      exact (List.mem_append.mp h).elim
        (within rows input.2.1 lhs x) (within rows input.2.1 rhs x)
    · rw [List.length_append]
      exact Nat.add_le_add (List.length_pos_iff.mpr ne)
        (List.length_pos_iff.mpr live)
    · rw [List.length_append]
      exact Nat.add_le_add bounded small
  intro gs sep
  exact ⟨(make gs sep).1, (make gs sep).2.2⟩

end FillBounds
