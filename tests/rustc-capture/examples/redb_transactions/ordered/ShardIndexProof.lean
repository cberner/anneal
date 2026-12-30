-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ShardIndexClient
import DeviceCallProof
import ShardsProof
import NativeWitness

namespace MVCC.ShardIndex
open DeviceCall

theorem passes (p : Nat) : Passes (filter p) 14 := by
  have limit : Shards.hash p < 18446744073709551616 :=
    Nat.lt_trans ((Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mp (Shards.bounds p).2)
      (by decide)
  have small : Shards.hash p % 64 < 64 := Nat.mod_lt _ (by decide)
  exact ⟨rfl, rfl, ⟨⟨⟨⟨⟨⟨⟨True.intro, by decide⟩, by decide⟩,
    by decide⟩, by decide⟩, limit⟩, by decide⟩, by decide⟩, small⟩

theorem law : Law := by
  intro p
  have ok : Passes (index p) 3 := ⟨rfl, rfl, ⟨True.intro, by decide⟩, (Shards.bounds p).1⟩
  have links := Links.law.allOwnershipMir
  exact ⟨DeviceCall.law _ _ _ links.link_shard _ ok,
    DeviceCall.law _ _ _ links.link_flag _ (passes p), Shards.bounds p⟩

end MVCC.ShardIndex
