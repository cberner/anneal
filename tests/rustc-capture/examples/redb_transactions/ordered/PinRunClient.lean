-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PinRun

namespace MVCC.PinRun.Client
open TagRun ReturnCode MirEvidencePublishMir

theorem checked (more p) : (register more p).passes := by
  cases p <;> cases more <;> rfl

theorem duplicate (more) : check body_register (driver more true .done) 112 = none := by
  cases more <;> rfl

theorem already (n k fuel : Nat) :
    (MirEval.run (LockRun.device .compensate false) LockRun.Job.compensate.body
      (fuel + 15) (some 0) (LockRun.begin .compensate (n + 1) k)).map
      (fun r => r.2.reply) = some (some false) := by rfl

theorem noSecondFailure (law : PinRun.Law) (n k t more) :
    ¬ Returned more (n + 1) k .add t := by
  intro paired
  exact Nat.succ_ne_zero n (((law.2.2 _ _ _ _ _).mp paired).2.1)

end MVCC.PinRun.Client
