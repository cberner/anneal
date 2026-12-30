-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SweepDeviceClient

namespace MVCC.SweepDevice
open Segments

theorem law : Law := by
  have links := Links.law.allTableMir
  constructor
  · intro hi d u bad
    match bad with
    | none | some .data | some .system =>
      exact valid links.link_durableSweep (durablePath _ _ _ _)
  intro lo hi d u bad
  apply valid links.link_volatileSweep
  cases bad with
  | true => exact failed lo hi d u
  | false =>
    refine pause (xs := [1, 0]) (ds := HorizonDevice.turns (d ++ u))
      (next := some 26) 12 ⟨rfl, rfl, trivial⟩ ?_
    exact before (xs := []) (ds := HorizonDevice.turns (d ++ u)) (next := some 17)
      (pred := fun m => m.data.log = progress lo hi (d ++ u) [])
      2 ⟨rfl, rfl, rfl⟩ fun _ h => loop _ h rfl

namespace Client

-- The returned Result alone cannot distinguish a data error from
-- a system error. Only the latter drops the extracted data vector.
theorem location (M) (i : DeviceCall.Invocation M State)
    (ran : DeviceCall.Started (durable 7 [2] [4] (some .system)) i) :
    let s := i.view.read i.input.after
    s.log.drops.reverse = [31, 25, 26] ∧
      ¬DeviceCall.Started (durable 7 [2] [4] (some .data)) i := by
  have h := DeviceCall.Client.outcome (law.1 _ _ _ _) ran
  refine ⟨h.2.2.2.2, ?_⟩
  intro bad
  have other := DeviceCall.Client.outcome (law.1 _ _ _ _) bad
  cases h.2.2.1.symm.trans other.2.2.1

theorem arrays (M) (i : DeviceCall.Invocation M State)
    (ran : DeviceCall.Started (deferred (some 2) 7 [2] [2, 4] false) i) :
    let s := i.view.read i.input.after
    s.log.marks.reverse = [[2], [2], [4]] ∧ s.log.data = some (some 2, 7) := by
  have h := DeviceCall.Client.outcome (law.2 _ _ _ _ _) ran
  exact ⟨h.2.2.2.1, h.2.1⟩

end Client
end MVCC.SweepDevice
