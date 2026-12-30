-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SubmitCallsClient
import TypedCallsProof
import NativeWitness
import FinishProof
import PostProof

namespace MVCC.SubmitCalls
open TypedCalls ReturnCode

theorem guard (failed : Bool) :
    ∃ log, Flow.trace FinishMir.latched [Slots.bit (!failed), Slots.bit failed] =
      some log := by
  cases failed with
  | false => exact ⟨_, FinishCode.latch.1⟩
  | true => exact ⟨_, FinishCode.latch.2.1⟩

theorem drop (failed : Bool) :
    ∃ log, Flow.trace FinishMir.latchDrop [Slots.bit failed] = some log := by
  cases failed with
  | false => exact ⟨_, FinishCode.latch.2.2.2.2.1⟩
  | true => exact ⟨_, FinishCode.latch.2.2.2.2.2.1⟩

theorem helper (quick restore : Bool) (r : Route) :
    ∃ log, Flow.trace CommitMir.helper (path quick restore r) = some log := by
  have casesOf := CommitCode.dispatch.2.2 quick restore
  cases r with
  | directory => exact mapped casesOf.1
  | record => exact mapped casesOf.2.1
  | worker mode failed =>
    cases mode with
    | immediate => exact mapped (casesOf.2.2 .immediate failed)
    | deferred => exact mapped (casesOf.2.2 .deferred failed)

theorem effect (failed : Bool) : ∃ t, Uses (action failed) [] t := by
  cases failed with
  | false => exact issue Links.law.allFinishMir.link_disarmLatch FinishCode.latch.2.2.2.1
  | true =>
    obtain ⟨_, ok⟩ := mapped FinishCode.latch.2.2.2.2.2.2
    exact issue Links.law.allFinishMir.link_invalidate ok

theorem available (quick restore r) : ∃ s, Bound quick restore r s := by
  obtain ⟨ext, call⟩ := issue Links.law.allFinishMir.link_commit FinishCode.commit.1
  obtain ⟨inner, entered⟩ :=
    issue Links.law.allFinishMir.link_checkedCommit FinishCode.commit.2.1
  obtain ⟨arm, armed⟩ := issue Links.law.allFinishMir.link_armLatch FinishCode.latch.2.2.1
  obtain ⟨_, log⟩ := helper quick restore r
  obtain ⟨worker, invoked⟩ := issue Links.law.allCommitMir.link_helper log
  obtain ⟨_, latch⟩ := guard r.failed
  obtain ⟨g, held⟩ := issue Links.law.allFinishMir.link_latched latch
  obtain ⟨_, exit⟩ := drop r.failed
  obtain ⟨release, done⟩ := issue Links.law.allFinishMir.link_latchDrop exit
  obtain ⟨action, result⟩ := effect r.failed
  exact ⟨⟨ext, inner, arm, worker, g, release, action⟩,
    invoked, held, armed, done, result, entered, call⟩

end MVCC.SubmitCalls
