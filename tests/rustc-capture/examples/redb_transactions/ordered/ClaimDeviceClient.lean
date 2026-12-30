-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ClaimDevice

namespace MVCC.ClaimDevice.Client
open DeviceCall

-- Compare projections separately to avoid expanding every worker
-- local into the type of the pair. A missing execution fails even
-- when the expected branch list is empty.
def Matches (q : Request State) (fuel : Nat) :=
  let run := execute q fuel
  run.map (fun p => ControllerPath.decisions p.1) = some q.path ∧
    q.post (run.getD ([], ReplayDevice.start q.initial)).2.data

theorem passes {q fuel} (h : Matches q fuel) : Passes q fuel := by
  unfold Matches at h
  unfold Passes
  cases e : execute q fuel with
  | none => rw [e] at h; cases h.1
  | some v =>
    rw [e] at h
    exact ⟨Option.some.inj h.1, h.2⟩

theorem indexed (p i last) : Matches (claim p true (some i) last) 24 := by
  cases last <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem claimed (p hit id last) : Passes (claim p hit id last) 24 := by
  apply passes
  cases hit with
  | false => exact ⟨rfl, rfl, rfl, rfl⟩
  | true =>
    cases id with
    | none => exact ⟨rfl, rfl, rfl, rfl⟩
    | some i => exact indexed p i last

theorem tried (p hit) : Passes (attempt p hit) 11 := by
  apply passes
  cases hit <;> exact ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩

theorem called (p hit) : Passes (callback p hit) 5 := by
  apply passes
  cases hit <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem tested (p hit) : Passes (keep p hit) 2 := by
  apply passes
  cases hit <;> exact ⟨rfl, rfl, rfl, rfl⟩

end MVCC.ClaimDevice.Client
