-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BarrierRun

namespace MVCC.BarrierRun.Client
open MirEvidencePublishMir ControllerPath

-- A preexisting pending version remains visible during staging,
-- even when the physical slot inside the mutex was overwritten.
example {M} (h : Header M) (v : Version M) :
    (memory { h with pending := true } v 3).exposed = { h with pending := true } ∧
      (memory h v 3).buffers.localState = publish h v .deferred ∧
      (memory h v 4).exposed = publish h v .deferred := ⟨rfl, rfl, rfl⟩

-- The same guard must be dropped after both stores. A fresh record
-- with the earlier guard, or an unlock before setting pending, fails.
example : monitor 3 (.drop (.result 16)) = some 4 := rfl
example : move 3 (.drop (.result 9)) = none := rfl
example : monitor 2 (.drop (.result 16)) = none := rfl
example : step false { begin with phase := 3 } (.edge (.drop ⟨23, []⟩ 13 false)) =
    some { begin with phase := 3 } := rfl

theorem returned (io : Bool) :
    (execute io).map (fun r =>
      (decisions r.1, r.2.data.reply, r.2.data.extended, r.2.data.ordered)) =
      some ([Slots.bit io], some io, !io, !io) := by
  cases io <;> rfl

end MVCC.BarrierRun.Client
