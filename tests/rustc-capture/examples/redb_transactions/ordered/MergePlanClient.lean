-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MergePlan

namespace MVCC.MergePlan.Client
open Buddy BitmapOps BitmapPool

def first : M1.Page := ⟨0, 0, 0⟩
def closed : Grid := fun _ _ _ _ => true
def both := BitmapOps.put (BitmapOps.put closed (buddy first) false)
  (buddy (parent first)) false

-- Two recursive joins, a half-sized last pair, and a busy neighbor.
-- The same region capacity admits all three layouts.
theorem two : (free ⟨4, 4, 2⟩ both first).block = whole 0 0 1 ∧
    (free ⟨4, 4, 2⟩ both first).visits.map Visit.route = [.join, .join, .top] :=
  ⟨rfl, rfl⟩

theorem tail : (free ⟨3, 4, 2⟩ closed ⟨0, 2, 0⟩).visits.map Visit.route = [.outside] := rfl

theorem busy : (free ⟨4, 4, 2⟩ closed first).visits.map Visit.route = [.busy] := rfl

theorem noSkip (law : Law) (v : Result) (miss : v.block.order = 0) :
    ¬Path ⟨4, 4, 2⟩ both first v := by
  intro path
  rw [law.2.1 _ _ _ _ path] at miss
  cases miss

end MVCC.MergePlan.Client
