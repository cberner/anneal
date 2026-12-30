-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CommitImage

namespace MVCC.CommitImage.Client

-- A missing id at the pending lookup and a successful registration
-- are both after publication. Only the former invalidates the handle.
theorem pending (law : Law) (x flush quick worker barrier pin) :
    ∃ i : SubmitImage.Calls TagImage.Memory,
      Starts x i (.deferred flush quick worker barrier none .lookup) ∧
      ¬Starts x i (.deferred flush quick worker barrier (some pin) (.register .done)) := by
  obtain ⟨_, failed⟩ := law.1 x (.deferred flush quick worker barrier none .lookup)
  refine ⟨_, failed, fun done => ?_⟩
  cases ((law.2 _ _ _ _ failed).2 _ done).2

end MVCC.CommitImage.Client
