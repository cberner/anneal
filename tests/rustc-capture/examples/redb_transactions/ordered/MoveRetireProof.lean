-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MoveRetireClient
import MarkFramesProof
import RetireFramesProof

namespace MVCC.MoveRetire
open TypedCalls MirEvidenceAllocationMir
open MemoryOps (State)

variable {x : State} {p : Nat} {a : Stack}

theorem ignored : Runs MirEvidenceBuddyMir.body_ignored [] :=
  records Links.law.allBuddyMir.link_ignored rfl

theorem available (x : State) (p : Nat) : ∃ a, Bound x p a := by
  have paths : ∀ b, Runs body_freeOwned (RetireFrames.route b) := by
    intro b
    cases b <;> exact records Links.law.allAllocationMir.link_freeOwned rfl
  obtain ⟨i, start⟩ := ignored.1
  obtain ⟨t, worker⟩ := (paths (Shards.remove x.privateSet p).1).1
  obtain ⟨u, remove⟩ := (ShardFrames.law x.privateSet p).2.1.1
  exact ⟨⟨i, t, u⟩, start, worker, remove⟩

theorem seen (ok : Bound x p a) : Seen x p a := by
  have result := RetireFrames.visit p ok.release
  exact ⟨ignored.2 _ ok.ignored, (ShardFrames.law x.privateSet p).2.1.2 _ ok.remove,
    result.1, result.2⟩

theorem law : Law := by
  intro x p
  refine ⟨fun _ => seen, ?_, ?_⟩
  · intro b
    constructor
    · rintro ⟨a, call, eq⟩
      exact Option.some.inj ((seen call).reply.symm.trans eq)
    · intro eq
      obtain ⟨a, call⟩ := available x p
      exact ⟨a, call, (seen call).reply.trans (congrArg some eq)⟩
  · intro b xs t
    have recycle := (MarkFrames.law.2 x false p).2 b xs t
    constructor
    · intro actual
      obtain ⟨same, done⟩ := recycle.mp actual.called
      exact ⟨actual.separate, (Option.some.inj same).symm, done⟩
    · rintro ⟨apart, eq, done⟩
      exact ⟨apart, recycle.mpr ⟨congrArg some eq.symm, done⟩⟩

end MVCC.MoveRetire
