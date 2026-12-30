-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineHistory

namespace MVCC.MachineHistory.Client
open Isolation PublicMap

-- The history and the range trace are on one event list. In
-- particular a repeated cursor pickup needs its own legal tick.
theorem replay (law : Law) {f pool bits xs y t d} (init : Start f pool bits)
    (h : Run f (World.empty [] pool) (PhysicalDriver.initial bits pool)
      xs y t RangeLog.blank d) :
    let events := (xs.map Item.op).map Driver.Input.event
    History (api f) (World.empty [] pool) events y ∧ RangeLog.Trace RangeLog.blank events d ∧
      ∀ v, Protects y v → PhysicalDriver.Protected (api f) y t v := by
  have log := (law.2 _ _ _ _ _ _ _ init h).history
  exact ⟨log.history, log.positions, log.protect⟩

end MVCC.MachineHistory.Client
