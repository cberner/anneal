-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RetireFramesClient
import ShardFramesProof
import CallRecords
import AllocationProof

namespace MVCC.RetireFrames
open TypedCalls MirEvidenceAllocationMir MirEvidenceOwnershipMir ReaderFrames

theorem mutator : Runs MirEvidenceTxEditMir.body_defer [] :=
  records Links.law.allTxEditMir.link_defer rfl

theorem available (x : Shards.State) (p : Nat) : ∃ s, Bound x p s := by
  have queue : ∀ b, Runs body_conditional (route b) := by
    intro b
    cases b <;> exact records Links.law.allAllocationMir.link_conditional rfl
  have freeOwned : ∀ b, Runs body_freeOwned (route b) := by
    intro b
    cases b <;> exact records Links.law.allAllocationMir.link_freeOwned rfl
  obtain ⟨u, a⟩ := mutator.1
  obtain ⟨v, b⟩ := (queue (Shards.remove x p).1).1
  obtain ⟨w, c⟩ := (freeOwned (Shards.remove x p).1).1
  obtain ⟨z, d⟩ := (ShardFrames.law x p).2.1.1
  exact ⟨⟨u, v, w, z⟩, a, b, c, d⟩

theorem visit {t : Call} {b} (p : Nat) (run : Uses body_freeOwned (route b) t) :
    outcome t = some b ∧ Completed t (free b p) [] (if b then [p] else []) := by
  have link := Links.law.allAllocationMir.link_freeOwned
  cases b with
  | false =>
    have eq := same link AllocationCode.frees.2.1 run
    rw [outcome, eq]
    refine ⟨rfl, completed ?_⟩
    rw [eq]
    rfl
  | true =>
    have eq := same link AllocationCode.frees.1 run
    rw [outcome, eq]
    refine ⟨rfl, completed ?_⟩
    rw [eq]
    rfl

theorem pushed {t b} (p : Nat) (run : Uses body_conditional (route b) t)
    (xs : List Nat) : Completed t (enqueue b p) xs (if b then xs else xs ++ [p]) := by
  have link := Links.law.allAllocationMir.link_conditional
  apply completed
  cases b with
  | false =>
    rw [same link AllocationCode.frees.2.2.2.1 run]
    rfl
  | true =>
    rw [same link AllocationCode.frees.2.2.1 run]
    rfl

theorem law : Law := by
  refine ⟨rfl, fun x p => ⟨available x p, ?_⟩⟩
  intro s run
  have done := visit p run.release
  exact ⟨mutator.2 _ run.mutator, (ShardFrames.law x p).2.1.2 _ run.remove,
    done.1, done.2, pushed p run.queue⟩

end MVCC.RetireFrames
