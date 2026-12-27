-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AllocationCode

namespace MVCC.AllocationCode

theorem handles : Handles := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem allocations : Allocations := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem frees : Frees := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem transfers : Transfers := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem law : Law := ⟨handles, allocations, frees, transfers⟩

end MVCC.AllocationCode
