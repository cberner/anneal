-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ShardIndex
import DeviceCallClient
import ShardsClient

namespace MVCC.ShardIndex.Client
open DeviceCall

-- Two different pages use the same lock and the same filter bit.
-- Only the set lookup can distinguish these two probes.
theorem collision (law : Law) {M N}
    {i : Invocation M State} {j : Invocation N State}
    (first : Started (filter 2) i) (second : Started (filter 571970) j) :
    (i.view.read i.input.after).locals 0 = (j.view.read j.input.after).locals 0 ∧
    Shards.shard 2 = Shards.shard 571970 := by
  obtain ⟨eq, bit, _⟩ := Shards.Client.collision
  rw [(DeviceCall.Client.outcome (law 2).2.1 first).1,
    (DeviceCall.Client.outcome (law 571970).2.1 second).1, bit]
  exact ⟨rfl, eq⟩

end MVCC.ShardIndex.Client
