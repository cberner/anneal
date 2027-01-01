-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiSetSpec
import MultiFrames
import MultiTree
import MultiBuild
import MultiCopy
import Init.RCases
import MultiGrow
import MultiShrink
import MultiRetire
import MultiMap

namespace TableProgress.Multi.Map
open Spec Dispatch Point TableApi

private theorem changes : Changes := by
  intro c d f a b p l r cut
  have h := effects p cut
  have copied := rebuilds l r (bytes f b)
  obtain ⟨old, new, absentPair, presentPair, exactSet, total, bound⟩ := h
  refine ⟨old, new, absentPair, presentPair, exactSet, total, copied.1, copied.2, ?_⟩
  intro raw
  refine ⟨missLaw _ _ _ _ _, duplicateLaw _ _ _ _ _ _, treeDup _ _ _ _ _, ?_⟩
  intro fits
  have small := Nat.lt_of_le_of_lt (Nat.succ_le_succ bound) fits
  refine ⟨treeAdd _ _ _ _ _ fits, ?_⟩
  intro len req cap
  refine ⟨fun _ => ⟨singleLaw _ _ _ _ _ _ fits, lastLaw _ _ _ _ _⟩, ?_⟩
  intro nonempty
  refine ⟨fun tail sum => reductionLaw _ _ _ _ _ tail sum _ _ _, ?_, ?_⟩
  · intro room
    apply shrinks _ _ _ _ _ _ _ _ _ _ room
    have count := List.length_pos_iff.mpr nonempty
    rw [List.length_append] at count
    rw [List.length_append, List.length_cons, Nat.add_succ]
    exact Nat.succ_lt_succ count
  · intro room
    exact ⟨promotionLaw _ _ _ _ _ _ _ _ _ _ fits small room,
      fun inline _ => grows _ _ _ _ _ _ _ _ _ _ fits small room inline⟩

private theorem clear : Clear := by
  intro c d f a p xs sorted
  have old := frames _ _ _ p _ sorted
  have empty := frames _ _ _ p [] .nil
  have fits : xs.length ≤ pairs (p.rows xs) := by
    rw [old.2.2.1]
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  refine ⟨old, empty, ?_, fun _ => unloadedLaw _ _, ?_⟩
  · rw [old.2.2.1, empty.2.2.1, List.length_nil, Nat.add_zero, Nat.add_right_comm,
      Nat.add_sub_cancel]
  · intro _ g bs raw group repr
    exact ⟨opening.builds .., removeAll _ _ _ _ _ _ _ repr fits⟩

private def emptyAt (c d k) : Place c d k :=
  ⟨[], [], (fun _ h => nomatch h), (fun _ h => nomatch h),
   .cons (fun _ h => nomatch h) .nil⟩

private theorem exampleSplit {d : Config} {a b c : Bytes}
    (ab : d.lt a b) (bc : d.lt b c) (ac : d.lt a c) (ne : b ∉ [a, c]) :
    Split d [a] [c] b := by
  refine ⟨List.pairwise_cons.mpr ⟨?_, .cons (fun _ h => nomatch h) .nil⟩, ?_, ?_, ne⟩
  · intro x h; rw [List.mem_singleton.mp h]; exact ac
  · intro x h; rw [List.mem_singleton.mp h]; exact ab
  · intro x h; rw [List.mem_singleton.mp h]; exact bc

private theorem examples : Examples := by
  intro cfg
  refine ⟨⟨emptyAt _ _ _, changes _ _ _ _ _ _ _ _ ?_⟩, ⟨emptyAt _ _ _, changes _ _ _ _ _ _ _ _ ?_⟩⟩
  · refine exampleSplit ?_ ?_ ?_ (by decide)
    · exact (show rank (little 8 255) < rank (little 8 256) by decide)
    · exact (show rank (little 8 256) < rank (little 8 257) by decide)
    · exact (show rank (little 8 255) < rank (little 8 257) by decide)
  · exact exampleSplit rfl rfl rfl (by decide)

theorem law : Law :=
  ⟨⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩,
   examples, frames, ⟨changes, transitions, nestedChanges,
   fun n f k v raw pos =>
    ⟨duplicateLaw n f k v raw pos, treeDup n f k v raw,
      fun fits => ⟨treeAdd n f k v raw fits,
        fun req cap => ⟨singleLaw n f k v req cap fits,
          fun m len => promotionLaw n f k v raw pos m len req cap fits⟩⟩⟩,
   fun n f k v raw => ⟨missLaw n f k v raw, lastLaw n f k v raw,
     reductionLaw n f k v raw⟩⟩,
   clear, rebuilds, fun _ s => reads s,
   fun n k => ⟨unloadedLaw n k, fun _ g bs raw xs group => removeAll n k g bs raw xs group⟩⟩

end TableProgress.Multi.Map
