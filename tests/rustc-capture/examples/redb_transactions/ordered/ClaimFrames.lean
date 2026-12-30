-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderFrames
import Callbacks
import TrackingCode

namespace MVCC.ClaimFrames
open TypedCalls ReaderFrames Unpersisted
open MirEvidenceUnpersistedMir MirEvidenceTableMir

def path (hit tracked last : Bool) :=
  if hit then if tracked then [1, 1, 0, Slots.bit last] else [1, 0] else [0]

-- The claim's caller releases its mutex before entering free_helper.
-- Run the two bodies separately. Keep the exact branch, page argument
-- and return visible at their common boundary.
structure Stack where
  take : Call
  attempt : Call
  release : Option Call

def Helper : Bool → Option Call → Prop
  | false, none => True
  | true, some t => Uses MirEvidenceBuddyMir.body_releaseHelper [] t
  | _, _ => False

structure Bound (s : State) (p : Nat) (a : Stack) : Prop where
  owned : Uses body_take (path (s.pages p) (tracking s p).1 (tracking s p).2) a.take
  free : Uses body_tryFree [Slots.bit (s.pages p)] a.attempt
  helper : Helper (s.pages p) a.release

def after (s : State) (p : Nat) := if s.pages p then erase s p else s

-- Keep the removed allocation id across the lookup of its set.
-- A missing epoch and an empty one both enumerate no pages.
def remove (hit : Bool) (id : Option Nat) (p : Nat) : MirView.Service State
  | x, .call 0 _ [.field (.input 1) 0, .input 2] =>
    some (if hit then { x with pages := fun q => if q = p then false else x.pages q } else x)
  | x, .call 2 _ [.field (.input 1) 4, .input 2] =>
    some { x with post := fun q => if q = p then false else x.post q }
  | x, .call 4 _ [.field (.input 1) 2, .input 2] =>
    some { x with allocation := fun q => if q = p then none else x.allocation q }
  | x, .call 8 _ [.result 7, .input 2] =>
    some { x with byId := fun i => if id = some i then reduced x p i else x.byId i }
  | x, _ => some x

def release (p : Nat) : MirView.Service (List Nat)
  | ps, .call 6 _ [.input 1, .input 2, .input 3] => some (p :: ps)
  | ps, _ => some ps

def Released : Bool → Option Call → Prop
  | false, none => True
  | true, some t => MirView.trace MirEvidenceBuddyMir.body_releaseHelper [] = some t.events
  | _, _ => False

structure Seen (s : State) (p : Nat) (a : Stack) : Prop where
  returned : a.take.events.getLast? = some (.returned (.lit (Slots.bit (s.pages p))))
  answer : a.attempt.events.getLast? = some (.returned (.lit (Slots.bit (s.pages p))))
  removed : Completed a.take (remove (s.pages p) (s.allocation p) p) s (after s p)
  freed : Completed a.attempt (release p) [] (if s.pages p then [p] else [])
  helper : Released (s.pages p) a.release
  outcome : claim s p = some (s.pages p, after s p)

-- The captured predicate closes over the concrete volatile release
-- callback. collect keeps exactly the pages for which claim missed.
structure Visit where
  keep : Call
  callback : Call
  nested : Stack

structure Filter (s : State) (p : Nat) (a : Visit) : Prop where
  test : Uses body_keep [] a.keep
  callback : Uses body_volatileRelease [] a.callback
  nested : Bound s p a.nested

structure Applied (s : State) (p : Nat) (a : Visit) : Prop where
  predicate : a.keep.events = [
    .call 0 "core::ops::FnMut::call_mut" [Flow.member 1 0, .op "tuple" [.input 2]],
    .returned (.op "Not" [.result 0])]
  callback : a.callback.events = [Flow.deref 0 (Flow.member 1 0), ReclaimCode.trackNone 1,
    ReclaimCode.tryFree 2 (.result 0) (.input 2) 1, .drop (.result 1), .returned (.result 2)]
  nested : Seen s p a.nested
  result : Callbacks.call .deferred .data s p = some (!(s.pages p), after s p)

def Law :=
  AllocatorCalls.Callbacks ∧ ∀ s p,
    ((∃ a, Bound s p a) ∧ ∀ a, Bound s p a → Seen s p a) ∧
    (∃ a, Filter s p a) ∧ ∀ a, Filter s p a → Applied s p a

end MVCC.ClaimFrames
