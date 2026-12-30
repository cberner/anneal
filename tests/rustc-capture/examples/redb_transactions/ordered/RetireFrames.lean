-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ShardFrames
import AllocatorCalls

namespace MVCC.RetireFrames
open TypedCalls MirEvidenceAllocationMir MirEvidenceOwnershipMir
open ReaderFrames

structure Stack where
  mutator : Call
  queue : Call
  release : Call
  remove : Call

-- The PageAllocator branches on remove. Only the true edge calls
-- TransactionalMemory.free. On the false edge the caller pushes the
-- very same page, once, onto the vector supplied by the mutator.
def outcome (t : Call) :=
  match t.events.getLast? with
  | some (.returned (.lit 0)) => some false
  | some (.returned (.lit 1)) => some true
  | _ => none

def released (s : Stack) := outcome s.release

def route (b : Bool) := [Slots.bit b]

structure Bound (x : Shards.State) (p : Nat) (s : Stack) : Prop where
  mutator : Uses MirEvidenceTxEditMir.body_defer [] s.mutator
  queue : Uses body_conditional (route (Shards.remove x p).1) s.queue
  release : Uses body_freeOwned (route (Shards.remove x p).1) s.release
  remove : Uses body_forget [] s.remove

def free (b : Bool) (p : Nat) : MirView.Service (List Nat)
  | xs, .branch (.result 1) n => if n = Slots.bit b then some xs else none
  | xs, .call 4 _ [.result 3, .input 2, .input 3] => some (xs ++ [p])
  | xs, _ => some xs

def enqueue (b : Bool) (p : Nat) : MirView.Service (List Nat)
  | xs, .branch (.result 0) n => if n = Slots.bit b then some xs else none
  | xs, .call 3 _ [.input 4, .input 2] => some (xs ++ [p])
  | xs, _ => some xs

structure Seen (x : Shards.State) (p : Nat) (s : Stack) : Prop where
  mutator : MirView.trace MirEvidenceTxEditMir.body_defer [] = some s.mutator.events
  remove : Completed s.remove (ShardFrames.forget p) (false, x) (Shards.remove x p)
  decision : released s = some (Shards.remove x p).1
  freed : Completed s.release (free (Shards.remove x p).1 p) []
    (if (Shards.remove x p).1 then [p] else [])
  deferred : ∀ xs, Completed s.queue (enqueue (Shards.remove x p).1 p) xs
    (if (Shards.remove x p).1 then xs else xs ++ [p])

def Law :=
  MirView.Calls MirEvidenceTxEditMir.body_defer 1 body_conditional ∧
  ∀ x p, (∃ s, Bound x p s) ∧ ∀ s, Bound x p s → Seen x p s

end MVCC.RetireFrames
