-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DecrementRun

namespace MVCC.DecrementRun.Client
open MirEvidenceTxReadMir ReaderFrames TypedCalls ControllerPath

theorem runCount (n : Nat) :
    (execute n).map (fun r =>
      (decisions r.1, departing r.2.data, r.2.data.saved, r.2.data.entry, r.2.data.removed)) =
      some (releasePath n, 0, some n, ReaderCounts.present n, n == 0) := by
  cases n <;> rfl

theorem refused (entry : Option Nat) (bad : entry = none ∨ entry = some 0) (n : Nat) :
    MirEval.run device body_decrement (n + 3) (some 0) (start entry) = none := by
  rcases bad with rfl | rfl <;> rfl

-- One reader and one persistent pin use the *last* active lock but
-- not the last map entry. The remove path cannot be used here.
example (t : Call) (lock : Uses body_decrement (releasePath 0) t)
    (map : Seen (0 + 1) t) : False := by
  obtain ⟨_, _, seen⟩ := map
  have bad : [1] = [0] := lock.2.symm.trans (seen.checked.used.2.trans seen.choices)
  cases bad

end MVCC.DecrementRun.Client
