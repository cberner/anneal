-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UndoRun

namespace MVCC.UndoRun.Client

theorem latch (io) : (checkLatch io).passes := by cases io <;> rfl

theorem checked (io failed) : (work io failed).passes := by
  cases io <;> cases failed <;> rfl

theorem repaired (old failed) : (repair old failed).passes := by
  cases old <;> cases failed <;> rfl

open TagRun MirEval ControllerPath MirEvidenceFinishMir

-- Split the calculation where the two arbitrary lengths become
-- a Boolean. point checks both the prefix and this exact cut by
-- definitional equality to the ordinary evaluator.
private def prefixAt (a : Inputs) : Nat → Option (ReplayDevice.Tracked TagRun.State × List Visit)
  | 0 => some (ReplayDevice.start (TagRun.start a), [])
  | n + 1 => do
    let (x, v) ← prefixAt a n
    let t ← tick (ReplayDevice.lift (device a) State.sites contact) body_rollGrowth n x
    some (t.state, t.visit :: v)

private def crossing (a : Inputs) (shrink : Bool) := do
  let (x, vs) ← prefixAt a 6
  let d := ReplayDevice.lift (device a) State.sites contact
  let t ← tick d body_rollGrowth 6 x
  let n := digit shrink
  let v := { t.visit with value := some n }
  (drive d body_rollGrowth 105 (some (Flow.select n 7 [(0, 21)])) t.state (v :: vs)).map
    fun (r : MirEval.Result (ReplayDevice.Tracked TagRun.State)) =>
      (decisions r.1, report r.2.data)

private theorem point (x y bad) :
    check body_rollGrowth (growth x y bad).request 112 =
      crossing (growth x y bad).request (decide (y < x)) := by rfl

theorem arbitrary (x y bad) : (growth x y bad).passes := by
  change check body_rollGrowth (growth x y bad).request 112 = _
  rw [point]
  by_cases h : y < x
  · rw [decide_eq_true h]
    have e : resize x y bad = some bad := by simp [resize, h]
    simp only [growth, e]
    cases bad <;> rfl
  · rw [decide_eq_false h]
    have e : resize x y bad = none := by simp [resize, h]
    simp only [growth, e]
    cases bad <;> rfl

theorem cannotResize {old pages} {s : UndoCalls.Stack} {d} (drain : s.drain = some d)
    (done : Completed old false none pages s) :
    ¬ (growth 44 40 false).Seen d.growth := by
  have released := done.released
  rw [drain] at released
  exact fun stored => by cases (released.2 44 40 false).mp stored

end MVCC.UndoRun.Client
