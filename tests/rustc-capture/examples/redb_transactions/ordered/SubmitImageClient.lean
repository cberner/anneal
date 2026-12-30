-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SubmitImage

namespace MVCC.SubmitImage.Client
open SubmitRun

-- The directory and system operations can succeed, with the
-- transaction failing later in the same durability worker.
theorem late (law : Law) (q t mode) :
    ∃ (i : Calls TagImage.Memory),
      Started i q t ⟨mode, false, false, true⟩ ∧
      ¬Started i q t ⟨mode, false, false, false⟩ ∧
      ∃ s, Applied i q t ⟨mode, false, false, true⟩ s ∧ SubmitCalls.invalidated s = true := by
  let r : Replies := ⟨mode, false, false, true⟩
  obtain ⟨i, start⟩ := law.1 q t r
  obtain ⟨⟨s, result⟩, _, fixed⟩ := law.2 _ i q t r start
  refine ⟨i, start, ?_, s, result, result.invalid.trans ?_⟩
  · intro ok
    have h := (fixed _ _ _ ok).2.2
    cases mode <;> cases h
  · cases mode <;> rfl

theorem earlier (law : Law) {M} {i : Calls M} {q t}
    (begin : Started i q t ⟨.immediate, true, false, false⟩) :
    ¬Started i q t ⟨.immediate, false, true, false⟩ := by
  intro later
  cases ((law.2 _ _ _ _ _ begin).2.2 _ _ _ later).2.2

end MVCC.SubmitImage.Client
