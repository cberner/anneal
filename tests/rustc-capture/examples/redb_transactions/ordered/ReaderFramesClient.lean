-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderFrames

namespace MVCC.ReaderFrames.Client
open TypedCalls MirEvidenceTxReadMir

-- Releasing the last active lock still leaves a persistent entry.
-- remove_reference and decrement_reference_count take opposite arms.
theorem durable (law : Law) :
    (∃ t, Uses body_removeRef [1] t) ∧ (∃ u, Uses body_decrement [0] u) := by
  have dropped := law.2.2.2.1 0 1
  exact ⟨dropped.2.2.1.1, dropped.2.2.2.1⟩

-- The same dynamic call cannot replay as both a final release and
-- one that leaves another active reader at that id.
theorem different {t} (last : Uses body_removeRef (releasePath 0) t) :
    ¬Uses body_removeRef (releasePath 1) t := by
  intro other
  have wrong : [1] = ([0] : List Nat) := last.2.symm.trans other.2
  cases wrong

theorem registered (law : Law) {M} (h : Header M) (t : Call)
    (run : Uses body_registerRead [0, 0, 0, 0] t) :
    MirView.fold (ReaderCalls.register (ReaderCalls.pairAt h)) .start t.events =
      some (.complete (latest h).user) :=
  ((law.1 _ h).2 t run).1

end MVCC.ReaderFrames.Client
