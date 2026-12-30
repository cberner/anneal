-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BitmapPoolProof
import TakePlan
import BitmapPoolClient
import BitmapProof

namespace MVCC.TakePlan.Client
open BitmapOps
open Buddy (whole left right)

def flat : Levels := fun _ => []

theorem small {r : MergePlan.Region} {a : Grid} {z : Nat} (size : r.pages ≤ 64)
    (top : r.top ≤ 20) (free : RegionLimits.Contains r z a) : Input r a z flat := by
  refine ⟨top, free, ?_⟩
  intro d _
  change ∀ i, atBit (a z d) i = false → i < 64
  intro i found
  have fits := free ⟨z, i, d⟩ rfl found
  exact Nat.lt_of_lt_of_le fits.2.2.2.2.2.2 (Nat.le_trans (Nat.div_le_self _ _) size)

def layout : MergePlan.Region := ⟨4, 4, 2⟩
def extra := BitmapOps.put BitmapPool.Client.initial ⟨0, 2, 0⟩ false

theorem valid : Input layout extra 0 flat := by
  apply small (by decide) (by decide)
  intro p _ clear
  rcases BitmapPool.comparePage p (⟨0, 2, 0⟩) with here | here
  · subst p; unfold MergePlan.Fits; decide
  rcases BitmapPool.comparePage p (whole 0 0 0) with above | above
  · subst p; unfold MergePlan.Fits; decide
  rw [extra, different _ _ _ _ here, BitmapPool.Client.initial,
    BitmapPool.Client.pair, different _ _ _ _ above] at clear
  cases clear

theorem splits : (take layout BitmapPool.Client.initial 0 0 flat).index = some 0 ∧
    used (take layout BitmapPool.Client.initial 0 0 flat).grid (right 0 0 0) = false ∧
    used (take layout BitmapPool.Client.initial 0 0 flat).grid (whole 0 0 0) = true :=
  ⟨rfl, rfl, rfl⟩

-- A lower-address block exists at order one. Plain alloc must take
-- page two first. Only alloc_lowest will continue looking.
theorem priority (law : Law) (levels) (ok : Input layout extra 0 levels) :
    (take layout extra 0 0 levels).index = some 2 := by
  rw [(law layout extra 0 0 flat valid).2.2 _ ok]
  rfl

end MVCC.TakePlan.Client
