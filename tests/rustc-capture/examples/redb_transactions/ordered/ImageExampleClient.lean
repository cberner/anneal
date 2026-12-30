-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ImageExample

namespace MVCC.ImageExample.Client

-- The same Err tag and invalidated latch can accompany two
-- different visible versions.
theorem errors (law : Law) :
    ∃ f x s read active service flush,
      Run f x s read active service flush .disk ∧
      Run f x s read active service flush .later ∧
      DurableExample.Case.disk.failed = DurableExample.Case.later.failed ∧
      DurableExample.Case.disk.now ≠ DurableExample.Case.later.now := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, runs⟩ := law
  exact ⟨_, _, _, _, _, _, _, runs .disk, runs .later, rfl, by decide⟩

end MVCC.ImageExample.Client
