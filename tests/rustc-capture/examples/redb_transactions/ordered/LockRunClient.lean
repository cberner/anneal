-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LockRun

namespace MVCC.LockRun.Client
open MirEvidenceTxReadMir ControllerPath TypedCalls

theorem executed (j n k) (ok : Job.possible n j) :
    (execute j n k).map (fun r => (decisions r.1, report r.2.data)) =
      some (j.path n, expect n k j) := by
  cases j with
  | acquire | release => cases n <;> rfl
  | compensate =>
    change n = 0 at ok
    subst n
    rfl

theorem rejected (j n k fuel) (inc : j = .acquire ∨ j = .compensate) :
    MirEval.run (device j true) j.body (fuel + 3) (some 0) (begin j n k) = none := by
  rcases inc with rfl | rfl <;> rfl

-- The same baseline can describe a persistent pin or another active
-- owner. Both releases call decrement with 2. Only the first unlocks.
example : (expect 0 1 .release).decrement = some 2 ∧
    (expect 1 0 .release).decrement = some 2 ∧
    (expect 0 1 .release).unlocked = true ∧
    (expect 1 0 .release).unlocked = false := ⟨rfl, rfl, rfl, rfl⟩

example (t : Call) (called : Uses body_removeRef [1] t)
    (other : Seen .release 1 0 t) : False := by
  obtain ⟨_, _, seen⟩ := other
  have bad : [1] = [0] := called.2.symm.trans (seen.checked.used.2.trans seen.choices)
  cases bad

end MVCC.LockRun.Client
