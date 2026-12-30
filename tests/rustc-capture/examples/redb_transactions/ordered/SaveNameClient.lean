-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SaveName
import DeviceCallClient

namespace MVCC.SaveName.Client
open DeviceCall

theorem duplicate (n tx fuel) :
    let q := inner n tx true
    MirEval.run q.device q.body (fuel + 7) (some 0) q.initial = none := by
  rfl

-- The first allocated pair is (1, 0) and can correspond to
-- transaction zero. Exchanging the fields changes the result.
theorem first (law : Law) {M} {i : Invocation M State} (run : Started (outer 0 0) i) :
    (i.view.read i.input.after).get 0 ≠ .pair 0 1 := by
  have ordered : (Reclaim.Saves.empty (M := Unit)).Ordered :=
    ⟨(fun _ h => by cases h), .nil⟩
  have ready := (law _ _ 0 ordered (by decide)).1.1
  have result := (DeviceCall.Client.outcome ready run).1
  intro swapped
  cases result.symm.trans swapped

end MVCC.SaveName.Client
