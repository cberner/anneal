-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ProcessDeviceClient
import ProcessFramesClient
import NativeWitness

namespace MVCC.ProcessDevice
open QueueDevice ProcessLines Segments

variable {x : Unpersisted.State} {lo hi : Nat} {data : Data}
variable {s : State} {m : Memory}

theorem empty (s : State) (h : s.remaining = []) : finish s [] = s := by
  obtain ⟨a, rs, q, xs, ys, zs⟩ := s
  change rs = _ at h
  cases h
  rfl

theorem run (rs : Rows) (start : At s m) (same : s.remaining = rs)
    (finalState : finish s rs = finish (enter x lo hi data) (selected lo hi data)) :
    Returns (request x lo hi data) (some 9) m (ProcessFrames.path rs) := by
  induction rs generalizing s m with
  | nil =>
    refine before (ds := []) 3 (stop start same) ?_
    intro t state
    obtain ⟨eq, ids, _⟩ := state
    exact last 3 ⟨rfl, rfl, ids, eq.trans ((empty s same).symm.trans finalState)⟩
  | cons row rest ih =>
    obtain ⟨i, ps⟩ := row
    refine before (ds := ProcessFrames.path rest) 12 (lap start same) ?_
    intro t state
    refine before (ds := ProcessFrames.path rest) 1 (back state) ?_
    intro u atHead
    exact ih atHead rfl ((consistent _ _ _ _).trans finalState)

theorem law : Law := by
  intro x lo hi data
  apply valid Links.law.allUnpersistedMir.link_process
  exact before (ds := ProcessFrames.path (selected lo hi data)) 9
    (first x lo hi data) (fun _ h => run _ h rfl rfl)

namespace Client
open ProcessLines.Client (pool)

theorem rows (M) (i : DeviceCall.Invocation M (Machine State))
    (start : DeviceCall.Started (request pool 9 11 ProcessFrames.Client.data) i) :
    let output := (i.view.read i.input.after).state
    output.processed.reverse = [9, 10] ∧
      output.replacements.reverse = [(9, [5]), (10, [])] ∧
      output.filtered.reverse = [[3, 5], [8]] := by
  have out := DeviceCall.Client.outcome (law pool 9 11 ProcessFrames.Client.data) start
  dsimp only
  rw [out.2]
  exact ⟨rfl, rfl, rfl⟩

end Client
end MVCC.ProcessDevice
