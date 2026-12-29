-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MissStart
import RedbKernel

namespace Miss
open Trusted.Framework
open Hit (engine resume)

-- Fetch the leaf, read its bytes twice, read its page number,
-- drop the shared lease and merge an empty release queue.
def calls := [47, 40, 40, 104, 14, 15]

theorem checked : check = true := by
  redb_kernel_refl

theorem sequence :
    EmptyEdit.record engine resume input calls =
      some ⟨EmptyEdit.success, input.callerMem⟩ := by
  redb_kernel_refl

end Miss
