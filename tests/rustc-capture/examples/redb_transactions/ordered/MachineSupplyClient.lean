-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineSupply

namespace MVCC.MachineSupply.Client
open PublicMap GuardOps Isolation

theorem full {x : State} (stack)
    (hit : ReaderLive.count x + ReaderLive.persistent x = 18446744073709551615) :
    ¬Fits x x.acquire (.acquire stack (.build true)) := by
  intro room
  change ReaderLive.count x + ReaderLive.persistent x < _ at room
  rw [hit] at room
  exact Nat.lt_irrefl _ room

theorem history (law : Law) (snapshot : MachineSnapshot.Law)
    {f pool bits xs y t c} (init : Start f pool bits)
    (h : LiveDriver.Run f (World.empty [] pool) (PhysicalDriver.initial bits pool)
      xs y t RangeLog.blank c) (room : FitsAll xs) :
    ∃ ops, ops.map MachineHistory.Item.op = xs.map LiveDriver.Item.op ∧
      MachineHistory.Replay f (World.empty [] pool) (PhysicalDriver.initial bits pool)
        ops y t RangeLog.blank c := by
  obtain ⟨ops, same, run⟩ := law.2 _ _ _ _ _ _ _ _ h room
  exact ⟨ops, same, (snapshot _ _ _ _ _ _ _ init run).1⟩

end MVCC.MachineSupply.Client
