-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BitmapOps

namespace MVCC.BitmapOps.Client

-- A hint can name a word with no free bits. Never return its successor.
def full : Plane := fun _ _ => true

theorem exhausted : fromWord full 0 = none := rfl

-- Exercise the last bit in one word and the first bit in the next
-- with equal positions in different regions and at different orders.
def empty : Grid := fun _ _ _ _ => false

theorem neighbors (law : Law) :
    let a := put empty ⟨0, 63, 1⟩ true
    used a ⟨0, 63, 1⟩ = true ∧ used a ⟨0, 64, 1⟩ = false ∧
    used a ⟨0, 63, 0⟩ = false ∧ used a ⟨1, 63, 1⟩ = false ∧
    used (put a ⟨0, 63, 1⟩ false) ⟨0, 63, 1⟩ = false := by
  intro a
  have updates := law.2.2.2.2
  have result := (updates empty ⟨0, 63, 1⟩).2 true
  exact ⟨result.1, result.2 _ (by intro h; cases h),
    result.2 _ (by intro h; cases h), result.2 _ (by intro h; cases h),
    ((updates a _).2 false).1⟩

end MVCC.BitmapOps.Client
