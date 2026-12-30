-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionDirectory
import RedbKernel
import SlotStep

namespace TransactionDirectory

-- Replay the byte-slice caller over the larger descriptor and extent.
-- SlotScan.engine proves the call optimization is the same engine.
theorem inserted : check = true := by
  unfold check task test
  rw [← SlotScan.engine]
  redb_kernel_refl

end TransactionDirectory
