-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReleaseImage

namespace MVCC.ReleaseImage.Client

theorem onePin (law : Law) : ∃ (i : Sample), ∃ t, Bound i 0 1 t ∧
    (i.locks.view.read i.locks.input.after).unlocked = true ∧
    (i.entry.view.read i.entry.input.after).removed = false := by
  obtain ⟨i, start⟩ := (law.1 0 1).mpr (by decide)
  obtain ⟨t, done⟩ := (law.2.1 _ _ _ i 0 1 start).1
  exact ⟨i, t, done, done.unlocked, done.removed⟩

theorem final (law : Law) : ∃ (i : Sample), ∃ t, Bound i 0 0 t ∧
    (i.locks.view.read i.locks.input.after).unlocked = true ∧
    (i.entry.view.read i.entry.input.after).removed = true := by
  obtain ⟨i, start⟩ := (law.1 0 0).mpr (by decide)
  obtain ⟨t, done⟩ := (law.2.1 _ _ _ i 0 0 start).1
  exact ⟨i, t, done, done.unlocked, done.removed⟩

end MVCC.ReleaseImage.Client
