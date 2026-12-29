-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HitStart
import HitDropEntry
import RedbKernel
import SlotStep

namespace Hit

-- Check the closed invocation separately from the abstract proof.
theorem checked : check = true := by
  unfold check task test reading readingWith engine
  rw [← SlotScan.engine]
  redb_kernel_refl

-- Read the shared page, inspect its size and ownership, drop the
-- shared handle and take the exclusive one. There is no mutable
-- page drop before this caller receives the guard.
def calls := [47, 40, 40, 40, 100, 104, 106, 104, 14, 108, 15]

theorem sequence :
    EmptyEdit.record engine resume input calls = some publicReturn := by
  unfold EmptyEdit.record engine
  simp only [← SlotScan.execute]
  redb_kernel_refl

end Hit
