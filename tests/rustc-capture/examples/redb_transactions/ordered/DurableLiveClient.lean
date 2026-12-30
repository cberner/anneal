-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DurableLive

namespace MVCC.DurableLive.Client
open Reclaim Isolation PublicMap DurableCalls
open GuardOps (State)

theorem retained (law : Law) {f : File} {x y : State} {s a out}
    (ready : PublicDriver.Ready f x s) (tracked : DraftPages.Tracked f x)
    (ok : Legal f x s a y out) (failed : SubmitCalls.invalidated a.stack.submit = true) :
    y.db.invalid = true ∧ ∃ p, History (api f) x [(a.event p).event] y ∧
      Frames a.stack x.db.header a.flush.offered y.db.header
        (WriterNative.marks p.request.expected) := by
  obtain ⟨_, p, _, result, _⟩ := law _ _ _ _ _ _ ready tracked ok
  refine ⟨?_, p, (result.replay RangeLog.blank).history, result.memory⟩
  rw [result.invalid, failed, Bool.or_true]

theorem enabled {f : File} {x y : State} {a out ps cfg sweep}
    (run : Service f x a ps (.write cfg sweep) y out) : sweep ≠ .off := by
  cases run with
  | write _ _ _ scan =>
    cases scan with
    | interrupted => intro h; cases h
    | scanned => cases ps <;> intro h <;> cases h

theorem noSkip {f : File} {x y : State} {a out ps cfg} :
    ¬Service f x a ps (.write cfg .off) y out := by
  intro wrong
  exact enabled wrong rfl

end MVCC.DurableLive.Client
