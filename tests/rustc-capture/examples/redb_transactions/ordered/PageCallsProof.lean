-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageCallsClient
import PoolFramesProof
import EditFramesProof
import RetireFramesProof
import MemoryOpsProof

namespace MVCC.PageCalls
open Reclaim
open MemoryOps (State)

theorem decisions (x : State) (p : Nat) : Decisions x p := by
  have pool := PoolFrames.law x true p
  have retire := RetireFrames.law.2 x.privateSet p
  refine ⟨?_, fun site fit => (EditFrames.law.2 x p site fit).1, ?_,
    fun t => (pool.2.2.2 t).symm⟩
  · intro t
    constructor
    · rintro ⟨a, used, eq⟩
      exact (pool.1 a used).result.symm.trans eq
    · intro update
      obtain ⟨a, bound, _, _, done⟩ := pool.2.2.1 t (.policy false) false update
      exact ⟨a, bound, done⟩
  · intro b
    constructor
    · rintro ⟨s, used, eq⟩
      exact Option.some.inj ((retire.2 s used).decision.symm.trans eq)
    · intro eq
      obtain ⟨s, used⟩ := retire.1
      exact ⟨s, used, (retire.2 s used).decision.trans (congrArg some eq)⟩

theorem law : Law := by
  refine ⟨decisions, ?_⟩
  intro c now id h x ok link p
  have check := decisions x p
  have test := (link.decisions ok).2.2 p
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b pool a hit used
    obtain ⟨grant, fresh⟩ := link.grant ok hit
    obtain ⟨_, matchesSet⟩ := link.shards
    refine ⟨grant, fresh, (PoolFrames.reserve used).recorded ?_⟩
    rw [matchesSet.shardHas]
    cases eq : h.ledger.members.contains p with
    | false => rfl
    | true => exact False.elim (fresh (List.contains_iff_mem.mp eq))
  · intro site fit allowed
    have edit := (check.2.1 site fit).mp allowed
    have own := (Gates.allowed site _ fit).mp edit
    exact ⟨ok.owned (test.1.trans (congrArg some own.1)),
      fun v image => (test.2.2 _ image site fit).2.1 edit⟩
  · intro b call
    rw [← (check.2.2.1 b).mp call]
    exact test.2.1
  · intro v image reach
    have shared := fun site fit => (test.2.2 _ image site fit).2.2 reach
    have no := (shared .root true).2
    refine ⟨(check.2.2.1 false).mpr no, ?_, ?_⟩
    · intro yes
      cases no.symm.trans ((check.2.2.1 true).mp yes)
    · intro site fit allowed
      exact Gates.fallback site
        (Option.some.inj ((shared site fit).1.symm.trans ((check.2.1 _ _).mp allowed)))

end MVCC.PageCalls
