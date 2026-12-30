-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SubmitCalls

namespace MVCC.SubmitCalls.Client

theorem beforeMemory (law : Law) (id : Nat) :
    ∃ s, Bound false true .record s ∧ purge (some id) s = some (some id) ∧
      invalidated s = true := by
  obtain ⟨s, ok⟩ := (law false true .record).1
  have trace := (law _ _ _).2 s ok
  exact ⟨s, ok, trace.purged _ rfl, trace.store⟩

theorem cannotDisarm (law : Law) {quick restore mode s} (ok : Bound quick restore
    (.worker mode false) s) {r : Route} (failed : r.failed = true) :
    ¬Bound quick restore r s := by
  intro wrong
  have prior := ((law _ _ _).2 _ ok).store
  have next := ((law _ _ _).2 _ wrong).store
  have conflict := prior.symm.trans (next.trans failed)
  cases conflict

end MVCC.SubmitCalls.Client
