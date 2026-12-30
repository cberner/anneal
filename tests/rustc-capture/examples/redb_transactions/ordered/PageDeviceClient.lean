-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageDevice
import DeviceCallClient

namespace MVCC.PageDevice.Client
open DeviceCall

-- The returning caller fixes both the page and the decision to
-- enqueue. A different receiver cannot change these arguments.
theorem unique (law : Law) {g low p b} {M} {i : Invocation M AllocCells.State}
    (ran : Started (conditional g low p b) i) {g' low' p' b'}
    (other : Started (conditional g' low' p' b') i) :
    p = p' ∧ b = b' := by
  have a := (DeviceCall.Client.outcome ((law g low p).2.2 b).2.2 ran).2
  have z := (DeviceCall.Client.outcome ((law g' low' p').2.2 b').2.2 other).2
  have same := a.symm.trans z
  cases b <;> cases b' <;> cases same <;> exact ⟨rfl, rfl⟩

end MVCC.PageDevice.Client
