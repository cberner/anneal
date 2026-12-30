-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import QueueDevice
import DeviceCallClient

namespace MVCC.QueueDevice.Client

-- No scan even with rows in the source. A nonempty replacement
-- under the wrong transaction id is a different invocation.
theorem reversed (law : Law) (data) :
    ∃ i : DeviceCall.Sample (Machine Log), DeviceCall.Started (range data 7 3) i ∧
      (i.view.read i.input.after).state = [.compare 7 3] := by
  have valid := law.1 data 7 3
  obtain ⟨i, start⟩ := valid.available
  have log := (DeviceCall.Client.outcome valid start).2
  have same := congrArg List.reverse log
  rw [List.reverse_reverse] at same
  exact ⟨i, start, same⟩

theorem different (law : Law) (M) (i : DeviceCall.Invocation M (Machine Log))
    (ran : DeviceCall.Started (replace 7 [12]) i) :
    ¬DeviceCall.Started (replace 8 [12]) i := by
  intro bad
  have original := DeviceCall.Client.outcome (law.2 7 [12]).2 ran
  have changed := DeviceCall.Client.outcome (law.2 8 [12]).2 bad
  cases original.symm.trans changed

end MVCC.QueueDevice.Client
