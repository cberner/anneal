-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import QueueCode
import CommitProof

namespace MVCC.QueueCode

theorem data : Data := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem allocations : Allocations :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem system : SystemRecords := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro pages
  cases pages <;> rfl

theorem divert : Divert := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro bounded p ps
  rw [CommitCode.afterNonempty]
  cases bounded <;> rfl

theorem release : Release := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem law : Law :=
  ⟨data, allocations, system, divert, release⟩

end MVCC.QueueCode
