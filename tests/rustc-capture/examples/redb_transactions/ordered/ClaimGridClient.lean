-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ClaimGrid

namespace MVCC.ClaimGrid.Client
open FileGrowth BitmapOps ExtendGrid

-- A selected extent in the last partial region fits within its
-- populated part, even when the region has spare capacity.
theorem tail (law : Law) {f : Format} {x : Layout} {a low b} {p : M1.Page} (ok : x.proper f)
    (capacity : f.capacity ≤ 1048576) (regions : x.count ≤ 1048576)
    (before : Below f a (x.slots f)) (pick : Reservation.Pick a low p b)
    (lastRegion : p.region = x.full) : p.stop ≤ x.tail := by
  have bound := (law _ _ _ _ _ _ ok capacity regions before pick).located.endAt
  rw [last, address, lastRegion] at bound
  exact Nat.le_of_add_le_add_left bound

end MVCC.ClaimGrid.Client
