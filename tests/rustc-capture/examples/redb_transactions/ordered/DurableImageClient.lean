-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DurableImage
import DeferredImage

namespace MVCC.DurableImage.Client

theorem afterWrite (law : Law) (a x cfg) :
    ∃ i : Sample, Started a x [4] (.write cfg (.extract false)) i ∧
      (∀ e, ¬Started a x [] (.disk e) i) ∧
      (∀ ps q, ¬Started a x ps (.write q .off) i) := by
  obtain ⟨i, start⟩ := law.1 a x [4] (.write cfg (.extract false))
  have fixed := (law.2 _ _ _ _ _ _ i start).2
  refine ⟨i, start, ?_, ?_⟩
  · intro e bad
    cases (fixed _ _ bad).1
  · intro ps q bad
    cases (fixed _ _ bad).2.2.1

-- The same caller failure and the same successful memory result
-- still distinguish a missing lookup from a failed registration.
theorem missing (law : DeferredImage.Law) (a x) :
    ∃ i : DeferredImage.Sample, DeferredImage.Started a x false .lookup i ∧
      ∀ q p, ¬DeferredImage.Started a x q (.register p) i := by
  obtain ⟨i, start⟩ := law.1 a x false .lookup
  refine ⟨i, start, ?_⟩
  intro q p bad
  cases ((law.2 _ _ _ _ _ _ _ i start).2 _ _ bad).2

end MVCC.DurableImage.Client
