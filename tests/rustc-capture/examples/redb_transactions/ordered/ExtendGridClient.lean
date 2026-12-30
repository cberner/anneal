-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ExtendGrid

namespace MVCC.ExtendGrid.Client
open BitmapOps FileGrowth

def fmt : Format := ⟨64, 8, 1⟩
def blank : Grid := fun _ _ _ _ => true
def one := BitmapOps.put blank ⟨0, 1, 0⟩ false
def two := BitmapOps.put one ⟨0, 1, 1⟩ false

theorem placed (law : Law) :
    Grown fmt (fun _ => none) blank 1 two 4 := by
  have step : Steps fmt blank 1 one 2 :=
    .add (p := ⟨0, 1, 0⟩) .start (by decide) .clear
  have steps : Steps fmt blank 1 two 4 :=
    .add (p := ⟨0, 1, 1⟩) step (by decide) .clear
  exact law _ _ _ _ _ _ (fun _ ⟨_, h⟩ => by cases h) (fun _ h => by cases h)
    steps (by decide)

-- The last block can precede a merge. Every newly freed position
-- is still accounted for independently of its final order.
theorem noGap (law : Law) {s a b n m} (old : Held fmt s n)
    (bound : Below fmt a n) (steps : Steps fmt a n b m) (i : Nat) (inside : i < 8)
    (added : n ≤ i) (upper : i < m) : available b 0 i := by
  apply ((law _ _ _ _ _ _ old bound steps (Nat.lt_of_le_of_lt added upper)).free
    0 i inside).mpr
  rw [address, Nat.zero_mul, Nat.zero_add]
  exact .inr ⟨added, upper⟩

end MVCC.ExtendGrid.Client
