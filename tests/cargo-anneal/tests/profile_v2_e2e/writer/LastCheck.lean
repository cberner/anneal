-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LastStart
import RedbKernel

namespace Last

theorem checked : check = true := by
  unfold check task test Hit.readingWith Hit.engine
  rw [← SlotScan.engine]
  redb_kernel_refl

theorem sequence :
    EmptyEdit.record Hit.engine resume input calls = some published := by
  unfold EmptyEdit.record Hit.engine
  simp only [← SlotScan.execute]
  redb_kernel_refl

end Last
