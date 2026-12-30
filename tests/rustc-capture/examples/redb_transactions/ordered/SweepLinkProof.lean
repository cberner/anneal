-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SweepLinkClient

namespace MVCC.SweepLink
open Reclaim Isolation Driver Driver.Loops SweepImage

theorem law : Law := by
  intro M x m s a loaded aligned d u plan f site
  have scan := SweepImage.law M x m s (stop m d f) a loaded aligned
  have worker := valid x d u f m
  constructor
  · obtain ⟨i, started⟩ := scan.1
    exact ⟨i, started, worker.available⟩
  intro T C W A R i r start entry
  obtain ⟨v, w, out, h, p, done⟩ := scan.2 T C W A i start
  have same := plan.symm.trans done.trace.schedule
  cases same
  obtain ⟨t, run⟩ := worker.records
  obtain ⟨result, admin, ids, tag⟩ := reply site entry
  exact ⟨⟨t, worker.bound R r entry t run⟩, ⟨out, h, p, done⟩, result,
    forwarded done entry, admin, ids.trans (submitted (start.marks d u plan)).symm,
    fun _ ok other => (reply ok other).2.2.2.symm.trans tag⟩

namespace Client
open Schedule.Post SweepImage.Example

theorem stopped :
    ∃ i : SweepImage.Sample, ∃ r : DeviceCall.Sample SweepDevice.State,
      Checked barrier .deferred ready source data empty (.system 0) i r ∧
      (output r).locals 0 = .returned true ∧ (output r).log.data = some (some 2, 3) ∧
      (output r).log.marks = [] ∧ ¬DeviceCall.Started
        (request barrier data empty .complete .deferred) r := by
  have live := law _ barrier .deferred ready source loaded checked data empty rfl
    (.system 0) (Nat.le_refl _)
  obtain ⟨i, started, r, entry⟩ := live.1
  have ok := live.2 _ _ _ _ _ i r started entry
  have log := DeviceCall.Client.outcome (valid _ _ _ _ _) entry
  refine ⟨i, r, ok, ok.result, log.2.1, ?_, ?_⟩
  · have zero := congrArg List.reverse log.2.2.2.1
    rw [List.reverse_reverse] at zero
    exact zero
  · intro bad
    cases ok.fixed .complete trivial bad

theorem tooMany : ¬Site.Valid .deferred data empty (.system 1) := by
  intro h
  cases h

end Client
end MVCC.SweepLink
