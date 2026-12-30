-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimWithdraw
import FreeOrderClient

namespace MVCC.TrimWithdraw.Client
open FileSpace BitmapOps MergePlan.Client

-- Truncate the final page by splitting the free block [2, 4).
-- Allocating the right child keeps page 2 free, and conversely.
def pair : M1.Page := ⟨0, 1, 1⟩
def third : M1.Page := ⟨0, 2, 0⟩
def fourth : M1.Page := ⟨0, 3, 0⟩
def halve (keep : M1.Page) := BitmapOps.put (BitmapOps.put both pair true) keep false

theorem last : Remove 0 3 4 both (halve third) :=
  .more (p := fourth) rfl (.split rfl (.mark rfl)) .endAt

theorem other : Remove 0 2 3 both (halve fourth) :=
  .more (p := third) rfl (.split rfl (.mark rfl)) .endAt

example : used (halve third) fourth = true := rfl
example : used (halve third) third = false := rfl

theorem reverse (law : Law) (s xs ys) (ls : BitmapPool.Lists both xs)
    (ok : Buddy.Available s xs) (bits : BitmapPool.Contents (halve fourth) ys) :
    ¬Remove 0 3 4 both (halve fourth) := by
  intro wrong
  have here : unused ys 0 3 := ⟨fourth, (bits.1 _).mp rfl, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩
  exact (((law _ _ _ _ _ _ _ _ wrong ls ok bits).2.2.2 0 3).mp here).2
    ⟨rfl, Nat.le_refl _, Nat.lt_succ_self _⟩

end MVCC.TrimWithdraw.Client
