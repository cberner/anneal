-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SubmitRecords

namespace MVCC.SubmitCalls
open TypedCalls ReturnCode

variable {quick restore : Bool} {r : Route} {s : Stack}

theorem callee (ok : Bound quick restore r s) :
    CommitCode.selectCalls (path quick restore r) = some (selected s) := by
  obtain ⟨_, log⟩ := helper quick restore r
  rw [CommitCode.selectCalls, played Links.law.allCommitMir.link_helper log ok.dispatch]
  rfl

theorem answerFrom (quick restore : Bool) (r : Route) :
    (CommitCode.selectCalls (path quick restore r)).bind answer =
      some (r.target, r.failed, r.failed) := by
  have casesOf := answerLaw.2 quick restore
  cases r with
  | directory => exact casesOf.1
  | record => exact casesOf.2.1
  | worker mode failed =>
    cases mode with
    | immediate => exact casesOf.2.2 .immediate failed
    | deferred => exact casesOf.2.2 .deferred failed

theorem worker (mode : Durability) (failed : Bool) :
    CommitCode.selectCalls (path quick restore (.worker mode failed)) =
      some (CommitCode.setup quick restore ++ CommitCode.helperExit mode failed) := by
  cases mode with
  | immediate => exact (CommitCode.dispatch.2.2 quick restore).2.2 .immediate failed
  | deferred => exact (CommitCode.dispatch.2.2 quick restore).2.2 .deferred failed

theorem argument (id : Option Nat) (ok : Bound quick id.isSome r s) :
    purge id s = some id := by
  have setup := CommitCode.dispatch.2.2 quick id.isSome
  have log := (callee ok).symm
  rw [purge]
  cases r with
  | directory =>
    rw [Option.some.inj (log.trans setup.1)]
    cases id <;> cases quick <;> rfl
  | record =>
    rw [Option.some.inj (log.trans setup.2.1)]
    cases id <;> cases quick <;> rfl
  | worker mode failed =>
    rw [Option.some.inj (log.trans (worker mode failed))]
    cases id <;> cases quick <;> cases mode <;> cases failed <;> rfl

theorem actionSeen {failed : Bool} (ok : Uses (action failed) [] s.action) :
    Flow.trace (if failed then FinishMir.invalidate else FinishMir.disarmLatch) [] =
      some s.action.events ∧ invalidated s = failed := by
  cases failed with
  | false =>
    have ran := same Links.law.allFinishMir.link_disarmLatch FinishCode.latch.2.2.2.1 ok
    exact ⟨played Links.law.allFinishMir.link_disarmLatch FinishCode.latch.2.2.2.1 ok,
      by rw [invalidated, ran]; rfl⟩
  | true =>
    obtain ⟨_, trace⟩ := mapped FinishCode.latch.2.2.2.2.2.2
    have ran := played Links.law.allFinishMir.link_invalidate trace ok
    refine ⟨ran, ?_⟩
    have path : (Flow.trace FinishMir.invalidate []).map wrote = some true := rfl
    rw [ran, Option.map_some] at path
    exact Option.some.inj path

theorem seen (ok : Bound quick restore r s) : Seen quick restore r s := by
  obtain ⟨_, guardLog⟩ := guard r.failed
  obtain ⟨_, release⟩ := drop r.failed
  have reply := answerFrom quick restore r
  rw [callee ok, Option.bind_some] at reply
  have result := actionSeen (s := s) ok.final
  refine ⟨callee ok, reply, ?_,
    played Links.law.allFinishMir.link_latched guardLog ok.latched,
    played Links.law.allFinishMir.link_armLatch FinishCode.latch.2.2.1 ok.armed,
    played Links.law.allFinishMir.link_latchDrop release ok.dropped,
    result.1, result.2,
    played Links.law.allFinishMir.link_checkedCommit FinishCode.commit.2.1 ok.entered,
    played Links.law.allFinishMir.link_commit FinishCode.commit.1 ok.called⟩
  intro id eq
  rw [← eq] at ok
  exact argument id ok

theorem law : Law := fun _ _ _ => ⟨available _ _ _, fun _ => seen⟩

end MVCC.SubmitCalls
