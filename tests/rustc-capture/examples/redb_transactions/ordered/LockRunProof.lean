-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LockRunClient
import DecrementRunProof

namespace MVCC.LockRun
open MirEvidenceTxReadMir TypedCalls ReaderFrames

theorem consistent (n a e b) (step : ReadCode.effect a e = some b) :
    ReaderCounts.changeCount (n + a) e = some (n + b) := by
  have offset := DecrementRun.offset n a e b step
  unfold ReaderCounts.changeCount
  split
  · cases a with
    | zero => cases step
    | succ a =>
      change some a = some b at step
      have eq := Option.some.inj step
      subst b
      exact ReaderCounts.down (n + a)
  · exact offset

theorem query {n k j} {s : State} (result : report s = expect n k j)
    (total locks) (seen : s.query = some (total, locks)) :
    ReadCode.activeLocks total k = some locks := by
  have ready : (expect n k j).query = some (total, locks) :=
    (congrArg Report.query result).symm.trans seen
  cases j with
  | acquire | compensate =>
    cases ready
    rw [Nat.add_right_comm]
    exact ReadCode.lockCount.2.1 _ _
  | release =>
    cases ready
    exact ReadCode.lockCount.2.1 _ _

theorem nested {n k j} {s : State} (result : report s = expect n k j) : Nested n k s := by
  intro total call
  have recorded : (expect n k j).decrement = some total :=
    (congrArg Report.decrement result).symm.trans call
  have count : total = n + k + 1 := by
    cases j <;> cases recorded <;> rfl
  rw [count]
  have inner := DecrementRun.law.1 (n + k)
  exact ⟨rfl, ReaderCounts.down _, inner.1, fun u run => ((inner.2 u).mp run).1⟩

theorem links (j : Job) : ∃ path, MirView.Matches j.body path j.projection := by
  cases j with
  | acquire | compensate => exact ⟨_, Links.law.allTxReadMir.link_addRef⟩
  | release => exact ⟨_, Links.law.allTxReadMir.link_removeRef⟩

theorem observed {j n k t} (ok : Job.possible n j) (used : Uses j.body (j.path n) t) :
    Seen j n k t ∧
    Completed t ReaderCounts.changeCount (n + k + j.before) (n + k + j.after) := by
  have proof := Client.executed j n k ok
  cases run : execute j n k with
  | none => rw [run] at proof; cases proof
  | some pair =>
    rcases pair with ⟨vs, s⟩
    rw [run, Option.map_some] at proof
    obtain ⟨choices, result⟩ := Prod.mk.inj (Option.some.inj proof)
    obtain ⟨name, linked⟩ := links j
    have cert := ReplayDevice.law _ _ _ linked _ _ (device j false) State.own
      ReadCode.effect (begin j n k) 15 vs s run
    have checked := cert.checked t ⟨used.1, used.2.trans choices.symm⟩
    have frame := ReplayDevice.mapFrame (n + k + ·) (consistent (n + k)) cert.frame
    refine ⟨⟨vs, s, checked, cert.raw, cert.unique, frame, choices, result, query result,
      nested result⟩, completed ?_⟩
    have step := MirView.fold_eq frame checked.raw.applied [.returned (t.state 0)]
    change MirView.fold ReaderCounts.changeCount (n + k + j.before) t.events =
      some (n + k + s.data.own) at step
    have units : s.data.own = j.after := by
      have ans := congrArg Report.units result
      cases j <;> exact ans
    rw [units] at step
    exact step

theorem law : Law := by
  constructor
  · intro j n k ok
    constructor
    · cases j with
      | acquire => exact (ReaderFrames.law.2.2.1 n k).1
      | compensate => exact (ReaderFrames.law.2.1 k).1
      | release => exact (ReaderFrames.law.2.2.2.1 n k).2.2.1.1
    · intro t
      refine ⟨observed ok, ?_⟩
      rintro ⟨⟨_, _, seen⟩, _⟩
      exact ⟨seen.checked.used.1, seen.checked.used.2.trans seen.choices⟩
  · intro j n k t inc recorded
    constructor
    · rintro ⟨vs, s, _, run⟩
      by_cases cap : 18446744073709551615 ≤ n + k
      · have overflow : full n k = true := decide_eq_true cap
        have impossible := MirEval.computed run (Nat.le_add_right vs.length 3)
        rw [overflow, Client.rejected j n k vs.length inc] at impossible
        cases impossible
      · exact Nat.lt_of_not_ge cap
    · intro room
      have fits : full n k = false := decide_eq_false (Nat.not_le.mpr room)
      obtain ⟨vs, s, seen⟩ := recorded
      refine ⟨vs, s, seen, ?_⟩
      rw [fits]
      exact seen.raw

end MVCC.LockRun
