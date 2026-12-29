-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FirstInsertStart
import RedbKernel
import SlotStep

namespace FirstInsert

-- Evaluate the actual public call in the kernel, including the
-- allocator, both page loans, queue merge and mutable-page drop.
theorem checkedSlices : check false = true := by
  unfold check task test engine
  rw [← SlotScan.engine]
  redb_kernel_refl

theorem returnedSlices : EmptyEdit.record (engine false) (resume false)
    (input false) calls = some (firstReturn false) := by
  unfold EmptyEdit.record engine
  simp only [← SlotScan.execute]
  redb_kernel_refl

theorem sequenceSlices : observed false = true :=
  congrArg Option.isSome returnedSlices

end FirstInsert
