-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FirstGrant

namespace MVCC.FirstGrant.Client
open PublicMap FirstWrite Reclaim

-- A larger extent might have room and still violate the allocator's
-- selection. In particular a one-page request cannot use order one.
theorem refuse (law : Law) {f : File} {a : Seed}
    (one : need a f ≤ f.size) (big : a.page.order = 1) {h x j b pool} :
    ¬ Attempt f a h x j b pool := by
  intro attempt
  have le : need a f ≤ Pages.capacity f.size 0 := by
    change need a f ≤ f.size * 1
    rw [Nat.mul_one]
    exact one
  have minimum := (law _ _ _ _ _ _ _ attempt).minimum 0 le
  rw [big] at minimum
  exact Nat.not_succ_le_zero 0 minimum

end MVCC.FirstGrant.Client
