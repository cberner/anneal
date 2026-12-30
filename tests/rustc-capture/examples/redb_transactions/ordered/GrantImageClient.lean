-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GrantImage
import GrantFramesClient
import ShardsProof

namespace MVCC.GrantImage.Client
open GrantFrames.Client (begin init single)
open Reservation.Client (empty allocated)
open PublicMap Reclaim

def file : File := ⟨64, [], fun _ _ _ _ _ => False, fun _ _ _ => False⟩
def first (low : Bool) : Job := ⟨⟨64, 256, 64⟩, 63, 0, 0, .policy low, true⟩

theorem zero (low : Bool) : (first low).p = 0 := by
  cases low <;> rfl

theorem growing (low : Bool) : Input file begin init (first low) allocated [] := by
  have valid : Buddy.Valid file.size begin.disk.arena :=
    ⟨⟨by decide, (fun _ _ h => by cases h),
        fun _ _ h => by obtain ⟨_, bad⟩ := h; cases bad⟩,
      .nil, fun _ h => by cases h⟩
  have sound : Sound (api file).config 0 1 begin :=
    ⟨⟨valid, fun _ _ h => by cases h⟩, (fun _ h => by cases h), rfl,
     ⟨.nil, fun _ h => by cases h⟩, fun _ _ h => by cases h⟩
  have aligned : MemoryOps.Aligned (api file).config begin init :=
    ⟨rfl, .reorder .nil, fun _ =>
      ⟨(fun h => by cases h), fun h => by cases h⟩,
     ⟨_, Shards.initial 1⟩, .nil, fun _ h => by cases h⟩
  have loc : PageWord.Located ⟨64, 256, 64⟩ 63 0 0 :=
    ⟨by decide, by unfold Spec.Page.valid; decide,
     by unfold Buddy.Fits; decide, by decide⟩
  refine ⟨rfl, loc, ⟨0, 1, sound⟩, aligned, (fun h => by cases h), ?_⟩
  rw [zero]
  exact single (n := 0) (r := ⟨1, 1, 0⟩) low Reservation.Client.extension
      (by decide) (by decide) (by unfold MergePlan.Fits; decide) (fun _ => rfl)

theorem allocate (law : Law) (low : Bool) :
    ∃ u, Report file begin init (first low) allocated [] u :=
  law _ _ _ _ _ _ (growing low)

theorem wrongPage (law : Law) (low : Bool) :
    ∃ u, Report file begin init (first low) allocated [] u ∧
      ∀ M (t : AllocEntry.Stack M), (first low).stack t →
        ∀ start len, AllocEntry.result t.entry ≠ .ok (.writable 1 start len) := by
  obtain ⟨u, done⟩ := allocate law low
  refine ⟨u, done, ?_⟩
  intro M t began start len wrong
  have eq := (done.checked _ t began).returned.symm.trans wrong
  have clash : (0 : Nat) = 1 := by
    exact (zero low).symm.trans (AllocCells.Cell.writable.inj (AllocCells.Cell.ok.inj eq)).1
  cases clash

end MVCC.GrantImage.Client
