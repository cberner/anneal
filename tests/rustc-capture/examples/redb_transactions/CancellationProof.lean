-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Cancellation
import WriterProof
import FinishProof

namespace MVCC.Cancellation
open Writers

theorem readLatch (io : Bool) : check io = some io := by cases io <;> rfl

theorem repair (old failed : Bool) : repairFlag old failed = some (old || failed) := by
  cases old <;> cases failed <;> rfl

theorem restored (old io : Bool) (ps : List Nat) (resize : Option Bool) :
    revert old ps io resize =
      if io then some ⟨.ioError, true, true, []⟩
      else if resize.getD false then some ⟨.growthError, true, true, ps⟩
      else some ⟨.clean, false, old, ps⟩ := by
  have drain := FinishCode.drains Nat ps
  cases io with
  | true =>
    unfold revert
    simp only [Option.bind_some, ite_true, repair]
    cases old <;> rfl
  | false =>
    cases resize with
    | none =>
      change (repairFlag old false).bind (fun flag =>
        (FinishCode.drain ps).map (fun xs => Rolled.mk .clean false flag xs)) = _
      rw [repair, drain, Bool.or_false]
      rfl
    | some b =>
      cases b
      · change (repairFlag old false).bind (fun flag =>
          (FinishCode.drain ps).map (fun xs => Rolled.mk .clean false flag xs)) = _
        rw [repair, drain, Bool.or_false]
        rfl
      · change (repairFlag old true).bind (fun flag =>
          (FinishCode.drain ps).map (fun xs => Rolled.mk .growthError true flag xs)) = _
        rw [repair, drain, Bool.or_true]
        rfl

def report (old : Bool) (ps : List Nat) (r : Input) :=
  let pages := match r.io with | true => [] | false => ps
  Report.mk r.expected r.returns (old || mustRepair r.expected) pages

theorem result (leak : Leak) (old : Bool) (ps : List Nat) (r : Input) :
    run leak old ps r = some (report old ps r) := by
  cases r with
  | mk why io resize =>
    unfold run
    simp only [readLatch, Option.bind_some, restored]
    cases why <;> cases io <;> cases e : resize.getD false <;>
      simp only [report, Input.expected, Input.returns, e, Bool.false_eq_true,
        ite_false, ite_true, Option.bind_some, mustRepair, Bool.or_true, Bool.or_false]
    all_goals cases leak <;> rfl

theorem law : Law := by
  intro M db w r
  refine ⟨?_, ⟨rfl, ?_, ?_, _, ?_, result db.leak db.repair w.allocated r⟩,
    transition db w r.expected⟩
  all_goals
    cases r with
    | mk why io resize =>
      cases why <;> cases io <;> cases e : resize.getD false <;>
        simp only [Input.expected, e, Bool.false_eq_true, ite_false, ite_true, Legal,
          finish, evolve, invalidate, Bool.or_false, returnedPages, FinishCode.drains Nat]

variable {M : Type}

theorem witness (db : Database M) (w : Draft M) (e : End) (ok : Legal e)
    (kind : (∃ why how, e = .cancel why how) ∨ e = .storageDrop) :
    ∃ r, Matches db (finish db w e) w e r := by
  have available := fun r => (law M db w r).2.1
  cases kind with
  | inr eq =>
    subst e
    exact ⟨_, available ⟨.implicitDrop, true, none⟩⟩
  | inl cancelled =>
    let ⟨why, how, eq⟩ := cancelled
    subst e
    cases how with
    | clean => exact ⟨_, available ⟨why, false, none⟩⟩
    | growthError => exact ⟨_, available ⟨why, false, some true⟩⟩
    | ioError =>
      cases why with
      | implicitDrop => cases ok
      | explicitAbort => exact ⟨_, available ⟨.explicitAbort, true, none⟩⟩
      | poisoned => exact ⟨_, available ⟨.poisoned, true, none⟩⟩

end MVCC.Cancellation
