-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublishImage
import PublishRunClient

namespace MVCC.PublishImage.Client
open PublishRun.Client (resize)

-- All three callers report failure. Only the extraction happens
-- after publishing the new slots. Even a new policy cannot move
-- this memory error to a different storage call.
theorem resizeOnly (law : Law) :
    ∃ (i : TagImage.Invocation TagImage.Memory) (t : TypedCalls.Call),
      Applied i false (.disk resize) t ∧ i.output.result = .result true ∧
      (∀ quick cfg, ¬Started i quick (.disk ⟨cfg, .disk2, trivial⟩)) ∧
      (∀ quick cfg, ¬Started i quick (.write cfg (.extract false))) := by
  obtain ⟨i, start⟩ := law.1 false (.disk resize)
  obtain ⟨⟨t, result⟩, _, fixed⟩ := law.2 _ i _ _ start
  refine ⟨i, t, result, result.result, ?_, ?_⟩
  · intro q a bad
    cases (fixed q _ bad).2
  · intro q a bad
    cases (fixed q _ bad).1

end MVCC.PublishImage.Client
