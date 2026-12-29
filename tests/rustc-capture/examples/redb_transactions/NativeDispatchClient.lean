-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativeDispatch
import NativePostProof
import RollbackOpsProof

namespace MVCC.NativeDispatch.Client
open Reclaim Isolation Isolation.Schedule Isolation.Schedule.Post
open NativePrepare.Client

def firstPass := Driver.primary prepared third b
def midway := { b with processed := [] }
def stopped := discardAfter prepared third (.before .immediate) b.finalWork.disk []
def refused := discardAfter prepared (b.close third) (.before .immediate)
  b.finalWork.disk b.processed

theorem empty : QueueIndex.Published firstPass [] [] := by
  have full := Driver.Loops.executed.mp checked.1
  have preparedOk := (noChange.stable (Maps.laws dir ord) valid).1
  have seen := (full.swept checked.2.1).firstPass checked.2.1 preparedOk rfl
  have quiet : Driver.Quiet prepared b := by
    refine ⟨by decide, ?_⟩
    rintro _ ⟨_, _, _, h | h⟩
    · cases h
    · exact Nat.lt_irrefl _ h.1
  have noneLeft := (seen.quiet quiet).1
  refine ⟨rfl, rfl, ?_⟩
  intro p
  cases e : QueueIndex.retired firstPass.disk .data p with
  | none => rfl
  | some k =>
    let ⟨_, hit, _⟩ :=
      (noneLeft.index k p).mpr ((QueueIndex.fromJournal _ _ _ _).mp e)
    cases hit

-- The scan may stop after returning the page. Only the complete
-- scan reports the processed id. A write failure still sees both
-- effects, but the header changes only on publication.
theorem write :
    Commit db unpinned.start start third false (.preparation .sweep) stopped done ∧
    Commit db unpinned.start start (b.close third) false (.disk .flush2) refused done ∧
    Commit db unpinned.start start (b.close third) false (.write policy (.empty false))
      firstPass DirectDrain.Client.delivered ∧
    stopped.store 0 = none ∧ refused.store 0 = none ∧ firstPass.store 0 = none ∧
    stopped.now = 2 ∧ refused.now = 2 ∧ firstPass.now = 3 ∧
    midway.processed = [] ∧ b.processed = [2] := by
  have full : Full db prepared third ready .immediate b done := ⟨scanned, finished⟩
  have part : NativePrepare.Interrupted prepared ready .sweep midway :=
    ⟨1, input, rows, [], ⟨[[0]], [2]⟩, ⟨[], []⟩,
      ⟨[0], [[]], Unpersisted.clear⟩, loaded, rfl, rfl, rfl⟩
  exact ⟨.flush directory (.interrupted midway false .sweep rfl
      (fun h => by cases h) part finished.operations),
    .flush directory (.disk b .flush2 full),
    .flush directory (.durable b policy full DirectDrain.Client.receipt.1
      (by unfold fits; decide) (.scanned (ps := []) (ids := []) (job := .flush)
        empty rfl (.idle _ _))), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def cancel := RollbackOps.Client.abort
def rollback := Driver.rolled unpinned.start caller unpinned.start.work cancel
def discarded := { start with alloc := RollbackOps.discard start.alloc }

theorem abort :
    Cancel db unpinned.start start caller cancel rollback discarded ∧
    rollback.store 0 = some (data 40) ∧ rollback.now = 2 :=
  ⟨.stop (w := caller) (j := unpinned.start.work) cancel rfl .nil
    (order := []) ⟨.refl _, _, .nil, ⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩

end MVCC.NativeDispatch.Client
