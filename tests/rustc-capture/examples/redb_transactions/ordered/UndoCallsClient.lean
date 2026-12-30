-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UndoCalls

namespace MVCC.UndoCalls.Client

theorem failedResize (law : Law) (p ps) :
    ∃ s d, Bound false false (some true) (p :: ps) s ∧ s.drain = some d ∧
      RollFrames.Seen (p :: ps) d.pages ∧ Flow.reply s.work.events = some true := by
  obtain ⟨s, ok⟩ := (law false false (some true) (p :: ps)).1
  have seen := (law _ _ _ _).2 s ok
  have took := seen.spent
  cases got : s.drain with
  | none => rw [got] at took; cases took
  | some d => rw [got] at took; exact ⟨s, d, ok, got, took.1, seen.failed⟩

theorem alreadyFailed {old resize ps s} (ok : Bound old true resize ps s) :
    s.drain = none := by
  have skipped := ok.drain
  cases hit : s.drain with
  | none => rfl
  | some d => rw [hit] at skipped; cases skipped

end MVCC.UndoCalls.Client
