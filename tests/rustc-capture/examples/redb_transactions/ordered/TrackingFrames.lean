-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderFrames
import PageTracking

namespace MVCC.TrackingFrames
open MirEvidenceBuddyMir TypedCalls PageTracking

-- The system tracker starts in Ignore, even when the user tracker
-- is already closed. Compaction can also disable the user tracker.
def selected (data : Bool) (x : Policy) := if data then x else .ignore

def enabled : Policy → Bool
  | .ignore => false
  | _ => true

def outer (add : Bool) := if add then body_track else body_untrack
def inner (add : Bool) := if add then body_addTracked else body_removeTracked

structure Stack where
  enabled : Call
  method : Call
  policy : Option Call

def Nested (add : Bool) : Policy → Option Call → Prop
  | .ignore, none => True
  | .track _, some t => Uses (inner add) [1, 1] t
  | _, _ => False

structure Bound (x : Policy) (add : Bool) (s : Stack) : Prop where
  load : Uses body_enabled [] s.enabled
  lock : Uses (outer add) [Slots.bit (enabled x)] s.method
  edit : Nested add x s.policy

-- A successful policy call requires insert or remove to return true.
-- The return follows from the old contents of the selected set and
-- the very page passed to the helper. No post-call list is supplied.
def applySet (p : Nat) : MirView.Service Policy
  | .track xs, .call 3 "alloc::collections::BTreeSet::<T, A>::insert"
      [.field (.input 1) 0, .input 2] =>
    if xs.contains p then none else some (.track (p :: xs))
  | .track xs, .call 3 "alloc::collections::BTreeSet::<T, A>::remove"
      [.field (.input 1) 0, .input 2] =>
    if xs.contains p then some (.track (xs.filter fun q => q != p)) else none
  | _, .call .. => none
  | x, _ => some x

def result (p : Nat) (x : Policy) : Option Call → Option Policy
  | none => some x
  | some t => MirView.fold (applySet p) x t.events

def returned (data : Bool) (p : Nat) (x : Policy) (s : Stack) :=
  (result p (selected data x) s.policy).map fun y => if data then y else x

def Frames (p : Nat) (x y : Policy) : Option Call → Prop
  | none => y = x
  | some t => ReaderFrames.Completed t (applySet p) x y

structure Seen (data add : Bool) (p : Nat) (x : Policy) (s : Stack) : Prop where
  read : MirView.trace body_enabled [] = some s.enabled.events
  lock : MirView.trace (outer add) [Slots.bit (enabled (selected data x))] =
    some s.method.events
  exact : returned data p x s = update data add p x
  changed : ∀ y, returned data p x s = some y →
    Frames p (selected data x) (selected data y) s.policy

def Law :=
  ∀ data add p x,
    ((∃ s, Bound (selected data x) add s) ↔ selected data x ≠ .closed) ∧
    (∀ s, Bound (selected data x) add s → Seen data add p x s) ∧
    ∀ y, update data add p x = some y ↔
      ∃ s, Bound (selected data x) add s ∧ returned data p x s = some y

end MVCC.TrackingFrames
