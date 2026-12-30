-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import QueueDeviceClient
import DeviceCallProof
import ProcessFramesProof

namespace MVCC.QueueDevice

theorem ordered (data lo hi) : DeviceCall.Passes (range data lo hi) 9 := by
  unfold range
  cases h : decide (hi ≤ lo) with
  | false => exact ⟨rfl, rfl, rfl⟩
  | true =>
    have empty := ProcessFrames.empty data (of_decide_eq_true h)
    exact ⟨rfl, congrArg Cell.rows empty.symm, rfl⟩

theorem saved (i ps) : DeviceCall.Passes (replace i ps) 11 := by
  cases ps <;> exact ⟨rfl, rfl⟩

theorem law : Law := by
  have links := Links.law.allUnpersistedMir
  refine ⟨fun data lo hi => DeviceCall.law _ _ _ links.link_rangeData _
    (ordered data lo hi), ?_⟩
  intro i ps
  have clone : DeviceCall.Passes (copy i ps) 2 := ⟨rfl, rfl, rfl⟩
  exact ⟨DeviceCall.law _ _ _ links.link_copyData _ clone,
    DeviceCall.law _ _ _ links.link_replaceData _ (saved i ps)⟩

end MVCC.QueueDevice
