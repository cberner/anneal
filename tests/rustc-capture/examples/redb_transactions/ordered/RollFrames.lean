-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedSteps
import FinishCode
import MirEvidenceFinishMir

namespace MVCC.RollFrames
open Flow TypedCalls MirEvidenceFinishMir

def path : List Nat → List Nat
  | [] => [0]
  | _ :: rest => 1 :: path rest

def next := Event.call 5 "core::iter::Iterator::next" [.result 3]
def free := Event.call 11 "tree_store::page_store::page_manager::TransactionalMemory::free"
  [.result 8, payload 5, .result 10]

-- Unlike a single loop slice, the iterator in local 10 is the
-- result of into_iter at block 3, throughout the whole invocation.
def step := [next, arm 5 1, deref 8 (member 1 0),
  .call 10 "tree_store::page_store::base::PageTracker::ignore" [], free, .drop (.result 10)]

def turns : List Nat → List Event
  | [] => [next, arm 5 0, .drop (.result 2), .returned unit]
  | _ :: rest => step ++ turns rest

def calls (pages : List Nat) := FinishCode.beginDrain ++ turns pages

abbrev Log := List Nat × List Nat

def relevant : Event → Bool
  | .call 11 _ _ => true
  | _ => false

-- The iterator service supplies the concrete values in take order.
-- Charge exactly one free per returned payload, including its memory
-- receiver and the temporary ignore tracker.
def release : MirView.Service Log
  | (p :: rest, out), .call 11
      "tree_store::page_store::page_manager::TransactionalMemory::free"
      [.result 8, .field (.result 5) 0, .result 10] => some (rest, p :: out)
  | _, _ => none

def Bound (pages : List Nat) (t : Call) := Uses body_rollPages (path pages) t

structure Seen (pages : List Nat) (t : Call) : Prop where
  trace : t.events = calls pages
  frees : t.events.filter relevant = pages.map (fun _ => free)
  effect : Effect t relevant release (pages, []) (fun s => s = ([], pages.reverse))

def Law :=
  ∀ pages, (∃ t, Bound pages t) ∧ ∀ t, Bound pages t → Seen pages t

end MVCC.RollFrames
