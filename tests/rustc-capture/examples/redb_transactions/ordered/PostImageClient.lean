-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PostImage

namespace MVCC.PostImage.Client

-- The two failed extractions have indistinguishable Result tags.
-- A stack for one release cannot explain an invocation without it.
theorem interrupted (law : Law) :
    ∃ i : Option Sample, Started [0] (.extract false) i ∧
      ¬Started [] (.extract false) i ∧ ¬Started [0] (.empty false) i := by
  obtain ⟨i, h⟩ := (law.1 [0] (.extract false)).mpr rfl
  have exactCall := (law.2 _ _ _ _ _ _ _ h).2.2
  refine ⟨i, h, fun missing => ?_, fun success => ?_⟩
  · cases (exactCall _ _ missing).1
  · cases (exactCall _ _ success).2

theorem once (law : Law) (b : Bool) (p : Nat) :
    ∃ i : Option Sample, Started [p] (.freed b p [] .flush) i ∧
      ¬Started [p] (.freed b p [] (.save none false true .done)) i := by
  obtain ⟨i, h⟩ := (law.1 [p] (.freed b p [] .flush)).mpr rfl
  refine ⟨i, h, fun other => ?_⟩
  cases ((law.2 _ _ _ _ _ _ _ h).2.2 _ _ other).2

end MVCC.PostImage.Client
