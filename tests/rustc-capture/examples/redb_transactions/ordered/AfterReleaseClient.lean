-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AfterRelease

namespace MVCC.AfterRelease.Client
open DeviceCall

theorem order (law : Law) :
    ∃ xs : List (Sample ClaimDevice.State), Batch xs [3, 4] ∧
      ¬Batch xs [4, 3] ∧ ¬Batch xs [3] := by
  obtain ⟨xs, h⟩ := law.2.1 [3, 4]
  have unique := (law.2.2 _ _ _ h).1
  refine ⟨xs, h, fun swapped => ?_, fun short => ?_⟩
  · cases unique _ swapped
  · cases unique _ short

end MVCC.AfterRelease.Client
