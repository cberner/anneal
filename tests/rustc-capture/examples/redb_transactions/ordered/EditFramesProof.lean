-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditFramesClient
import ShardFramesProof
import CallRecords
import AllocationProof
import GatesProof

namespace MVCC.EditFrames
open TypedCalls Gates MirEvidenceAllocationMir
open MemoryOps (State)

theorem reached (site : Site) (own fit : Bool) :
    (destination (finish site own fit) == some (branch site).edit) =
      (own && enabled site fit) := by
  cases site <;> cases own <;> cases fit <;> rfl

theorem branches (site : Site) (own fit : Bool) :
    destination (finish site own fit) = some (branch site).edit ↔
    gate site own fit = some .edit := by
  rw [← beq_iff_eq, reached, Bool.and_eq_true_iff, Gates.allowed]

theorem query : Runs body_uncommitted [] :=
  records Links.law.allAllocationMir.link_uncommitted rfl

theorem edit : Runs body_mutable [] :=
  records Links.law.allAllocationMir.link_mutable rfl

theorem write : Runs body_writeAccess [0, 0] :=
  records Links.law.allAllocationMir.link_writeAccess rfl

theorem address : Runs MirEvidenceOwnershipMir.body_address [0] :=
  records Links.law.allOwnershipMir.link_address rfl

theorem seen {x : State} {p site fit s} (run : Bound x p site fit s) :
    Seen x p site fit s := by
  have permission := (branches site (Shards.contains x.privateSet p) fit).mp
    ((congrArg destination run.gate).trans run.target)
  have raw := same Links.law.allAllocationMir.link_uncommitted AllocationCode.handles.2.2.1 run.query
  refine ⟨(ShardFrames.law _ _).1.2 _ run.test, ?_,
    ((Gates.allowed _ _ _).mp permission).1, permission, edit.2 _ run.edit,
    write.2 _ run.write, address.2 _ run.address⟩
  rw [raw]
  rfl

theorem law : Law := by
  refine ⟨branches, ?_⟩
  intro x p site fit
  refine ⟨⟨?_, ?_⟩, fun _ => seen⟩
  · rintro ⟨s, run⟩
    exact (seen run).allowed
  · intro ok
    obtain ⟨q, asked⟩ := query.1
    obtain ⟨u, probed⟩ := (ShardFrames.law x.privateSet p).1.1
    obtain ⟨v, mutated⟩ := edit.1
    obtain ⟨w, wrote⟩ := write.1
    obtain ⟨a, located⟩ := address.1
    exact ⟨⟨q, u, finish site (Shards.contains x.privateSet p) fit, v, w, a⟩, asked, probed,
      rfl, (branches site _ fit).mpr ok, mutated, wrote, located⟩

end MVCC.EditFrames
