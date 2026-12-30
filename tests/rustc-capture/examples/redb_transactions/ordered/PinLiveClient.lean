-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PinLive

namespace MVCC.PinLive.Client
open GuardOps Isolation ReturnCode Reclaim TypedCalls MirEvidencePublishMir

variable {x y : State} {b : Flush} {t : Call}

-- Existing active references make an injected add failure impossible
-- even if a caller can supply the surrounding error transcript.
theorem retained (h : Seen x y b .add t) (nonzero : active x ≠ 0) :
    ¬ PinRun.Returned b.more (active x) (persistent x) .add t :=
  fun called => nonzero (h.checked.mp called).1

theorem unchanged {p} (h : Seen x y b p t) (bad : p.failed = true) :
    references y = references x := by
  funext i
  unfold references ReaderCounts.live
  rw [h.refs]
  simp [bad]

theorem confirmed (h : Seen x y b .done t) :
    references y x.window.durable =
      some (ReaderCounts.total x.db.readers (others x) x.window.durable + 1) := by
  unfold references ReaderCounts.live
  rw [h.refs, ite_eq_left ⟨rfl, rfl⟩]
  rfl

end MVCC.PinLive.Client
