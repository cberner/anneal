-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MarkFrames

namespace MVCC.MoveRetire
open TypedCalls MirEvidenceAllocationMir MirEvidenceOwnershipMir
open MemoryOps (State)

-- relocate_helper passes a new Ignore tracker even if the writer
-- still has a normal tracker for its other allocations. This path
-- calls free_if_uncommitted directly and performs the push itself.
structure Stack where
  ignored : Call
  release : Call
  remove : Call

structure Bound (x : State) (p : Nat) (a : Stack) : Prop where
  ignored : Uses MirEvidenceBuddyMir.body_ignored [] a.ignored
  release : Uses body_freeOwned (RetireFrames.route (Shards.remove x.privateSet p).1) a.release
  remove : Uses body_forget [] a.remove

def Removed (x : State) (p : Nat) (answer : Bool) :=
  ∃ a, Bound x p a ∧ RetireFrames.outcome a.release = some answer

structure Recycled (x : State) (p : Nat) (b : BitmapOps.Grid)
    (xs : Pool) (t : PageTracking.Policy) : Prop where
  separate : p ∉ PageTracking.entries x.user
  called : MarkFrames.Release x false p b xs t

structure Seen (x : State) (p : Nat) (a : Stack) : Prop where
  ignored : MirView.trace MirEvidenceBuddyMir.body_ignored [] = some a.ignored.events
  remove : ReaderFrames.Completed a.remove (ShardFrames.forget p)
    (false, x.privateSet) (Shards.remove x.privateSet p)
  reply : RetireFrames.outcome a.release = some (Shards.remove x.privateSet p).1
  conditional : ReaderFrames.Completed a.release
    (RetireFrames.free (Shards.remove x.privateSet p).1 p) []
    (if (Shards.remove x.privateSet p).1 then [p] else [])

def Law :=
  ∀ x p,
    (∀ a, Bound x p a → Seen x p a) ∧
    (∀ b, Removed x p b ↔ (Shards.remove x.privateSet p).1 = b) ∧
    ∀ b xs t, Recycled x p b xs t ↔ p ∉ PageTracking.entries x.user ∧
      t = x.user ∧ MergeFrames.Release x.bitmap p b xs

end MVCC.MoveRetire
