-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderFramesClient
import ReaderOpenProof
import TypedCallsProof

namespace MVCC.ReaderFrames
open TypedCalls MirEvidenceTxReadMir ReaderCounts

theorem completed {S : Type} {t : Call} {act : MirView.Service S} {x y}
    (out : MirView.fold act x t.events = some y) : Completed t act x y := by
  refine ⟨out, ?_⟩
  intro mem op read frame a z start path
  have h := MirView.fold_eq frame path [.returned (t.state 0)]
  rw [start] at h
  exact h.symm.trans out

theorem checked {S : Type} {b name p ds} {act : MirView.Service S} {x y}
    (link : MirView.Matches b name p)
    (ok : (MirView.trace b ds).bind (MirView.fold act x) = some y) :
    Checked b ds act x y := by
  rw [link.events] at ok
  obtain ⟨log, trace⟩ := TypedCalls.bind ok
  refine ⟨issue link trace, ?_⟩
  intro t run
  rw [played link trace run, Option.bind_some] at ok
  exact completed ok

theorem acquired (n k : Nat) :
    Checked body_addRef (acquirePath n) changeCount (n + k) (n + k + 1) := by
  apply checked Links.law.allTxReadMir.link_addRef
  have active : ReadCode.activeLocks (n + k + 1) k = some (n + 1) := by
    rw [Nat.add_right_comm n k 1]
    exact ReadCode.lockCount.2.1 _ _
  have got := up n k
  rw [add, active, Option.bind_some] at got
  have eq : (n + 1 = 1) = (n = 0) :=
    propext ⟨Nat.succ.inj, fun h => congrArg Nat.succ h⟩
  simp only [eq] at got
  exact got

theorem released (n k : Nat) : Removed n k := by
  refine ⟨checked Links.law.allTxReadMir.link_guardDrop ReaderCalls.deallocates,
    checked Links.law.allTxReadMir.link_deallocate ?_,
    checked Links.law.allTxReadMir.link_removeRef ?_,
    checked Links.law.allTxReadMir.link_decrement ?_⟩
  · have got := lastCount n k
    rw [last, ReaderCalls.deallocates] at got
    exact got
  · have got := removed n k
    rw [remove, ReadCode.previous, Option.bind_some, ReadCode.lockCount.2.1,
      Option.bind_some] at got
    exact got
  · have got := down (n + k)
    have eq : (n + k + 1 = 1) = (n + k = 0) :=
      propext ⟨Nat.succ.inj, fun h => congrArg Nat.succ h⟩
    simp only [decrement, execute, eq] at got
    exact got

theorem law : Law := by
  refine ⟨?_, fun n => checked Links.law.allTxReadMir.link_addRef (both n).1,
    acquired, released, ?_⟩
  · intro M h
    apply checked Links.law.allTxReadMir.link_registerRead
    rw [Links.law.allTxReadMir.link_registerRead.events, ReadCode.registration.1,
      ReaderCalls.pair]
    rfl
  · intro f
    apply checked Links.law.allTxReadMir.link_registerRead
    cases f <;> rfl

end MVCC.ReaderFrames
