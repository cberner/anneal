-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GrantFramesClient
import PageCallsProof
import ReservationProof
import RegionCallsProof

namespace MVCC.GrantFrames
open Pages Reclaim
open MemoryOps (State)

theorem first {bits order grow} (policy) (needed : Needed bits order grow) :
    ∃ t, Initial bits policy order grow t := by
  cases grow with
  | false => exact ⟨none, True.intro⟩
  | true =>
    have ready : RegionScan.Ready bits order none RegionScan.Client.noHint :=
      ⟨fun z _ => needed rfl z, .done (fun _ h => by cases h) rfl⟩
    obtain ⟨t, run⟩ := (RegionCalls.law _ policy _ none _).1.mp ready
    exact ⟨some ⟨_, t⟩, run⟩

theorem exhausted {bits policy order grow t} (initial : Initial bits policy order grow t) :
    Exhausted bits policy order grow t ∧ Needed bits order grow := by
  cases grow <;> cases t
  · exact ⟨True.intro, fun h => by cases h⟩
  · cases initial
  · cases initial
  · have fail := (RegionCalls.law _ _ _ none _).2 _ initial
    exact ⟨fail, fun _ => fail.checked.excluded⟩

theorem earliest {bits policy p b log}
    (previous : RegionScan.earlier bits p.order (some p.region))
    (selected : Candidate.Seen bits policy p b log) :
    First bits policy p := by
  intro q le free
  constructor
  · apply Nat.le_of_not_gt
    intro lt
    have busy := previous q.region lt q.order le q.index
    exact Bool.noConfusion (free.symm.trans busy)
  · intro low same
    exact (selected.minimum low _).mp ⟨q, ⟨same.symm, le⟩, free, Nat.le_refl _⟩

theorem seen {h x p b pool a} (run : Bound h x p b pool a) : Seen h x p b pool a := by
  have got := (RegionCalls.law _ _ _ _ _).2 _ run.success
  have selected := (Candidate.served run.claim).2
  obtain ⟨failed, needed⟩ := exhausted run.first
  exact ⟨PoolFrames.reserve run.entry, failed, needed, got, selected,
    earliest got.checked.excluded selected, ⟨a.active, run.growth, selected.issued, run.pool⟩,
    got.parent.computed⟩

theorem grant {method h x p b pool t} (issued : Grant method h x p b pool t) :
    BitmapPool.Issue (x.arena h) x.bitmap p b pool ∧
      PageTracking.update true true p x.user = some t ∧ PageCalls.Reserve x p t := by
  obtain ⟨a, bound, _, result⟩ := issued
  have got := seen bound
  exact ⟨Reservation.law.1 _ _ _ _ _ _ _ got.bitmap,
    got.parent.result.symm.trans result, a.allocation, bound.entry, result⟩

-- Preserve the supplied grid and region plan through existential
-- stack construction. A caller proving grow can use that exact
-- intermediate state for the second allocation attempt.
theorem deliver {h : Work} {x : State} {p b pool method grow t active hints r}
    (needed : Needed x.bitmap (page p).order grow)
    (growth : Reservation.Grow h.disk.arena.store x.bitmap grow active)
    (retry : Retry active (low method) (page p) b pool hints r)
    (updated : PageTracking.update true true p x.user = some t) :
    ∃ a, Bound h x p b pool a ∧ a.allocation.method = method ∧
      a.allocation.grow = grow ∧ a.allocation.result x true p = some t ∧
      a.active = active ∧ a.success.hints = hints ∧ a.winner.region = r := by
  obtain ⟨a, run, m, g, tracked⟩ := (PoolFrames.law x true p).2.2.1 t method grow updated
  subst method
  subst grow
  obtain ⟨scan, pick, contents⟩ := retry
  obtain ⟨start, tried⟩ := first (low a.method) needed
  obtain ⟨last, done⟩ := (RegionCalls.law _ (low a.method) _ (result p) _).1.mp scan
  obtain ⟨calls, won, same⟩ := Candidate.located pick
  exact ⟨⟨a, start, active, ⟨hints, last⟩, calls⟩,
    ⟨run, tried, growth, done, won, contents⟩, rfl, rfl, tracked, rfl, rfl, same⟩

theorem law : Law := by
  intro h x p b pool
  refine ⟨fun _ => seen, fun _ _ => grant, ?_⟩
  intro method grow t hit updated
  obtain ⟨needed, active, hints, growth, _, retry⟩ := hit
  obtain ⟨a, run, m, g, tracked, _⟩ := deliver (h := h) (x := x) needed growth retry updated
  exact ⟨a, run, m, g, tracked⟩

end MVCC.GrantFrames
