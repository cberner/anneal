-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PostFailure

namespace MVCC.PostFailure.Client

theorem partialRelease (law : Law) (b p) :
    ∃ s, Bound b [p] s ∧ s.flag = .lit 1 ∧
      ReturnCode.inspect s.events = some ReturnCode.before := by
  obtain ⟨s, ran⟩ := (law b [p]).1
  have seen := (law b [p]).2 s ran
  exact ⟨s, ran, seen.flag, seen.error⟩

theorem changed {b pages ds s} (ok : Bound b pages s) :
    ¬PostFrames.Bound b pages ds s := by
  intro wrong
  have mismatch := ok.path.symm.trans wrong.path
  cases mismatch

end MVCC.PostFailure.Client
