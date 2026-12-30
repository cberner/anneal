-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ShardDevice
import ShardIndexProof

namespace MVCC.ShardDevice.Client
open DeviceCall

theorem probe (law : Law) {M x p} {i : Invocation M State}
    (start : Started (contains (reply x p) p) i) :
    (i.view.read i.input.after).locals 0 = .number (Slots.bit (Shards.contains x p)) :=
  (DeviceCall.Client.outcome (law x p).1 start).1

-- The same atomic bit and mutex suffice for both pages. After
-- removing the first, the exact membership results must differ.
theorem collision (law : Law) {M N} {i : Invocation M State} {j : Invocation N State}
    (a : Started (contains (reply Shards.Client.one 2) 2) i)
    (b : Started (contains (reply Shards.Client.one 571970) 571970) j) :
    (i.view.read i.input.after).locals 0 ≠ (j.view.read j.input.after).locals 0 := by
  obtain ⟨_, _, _, gone, live, _⟩ := Shards.Client.collision
  rw [probe law a, probe law b, gone, live]
  intro bad
  cases bad

end MVCC.ShardDevice.Client
