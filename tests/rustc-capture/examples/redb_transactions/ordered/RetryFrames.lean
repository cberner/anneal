-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedSteps
import Pages
import BuddyCode
import MirEvidenceBuddyMir

namespace MVCC.RetryFrames
open Flow TypedCalls MirEvidenceBuddyMir

-- The region tracker supplies a sequence of failed candidates and
-- then either exhaustion or a successful region and index. The page
-- order and allocation policy stay in locals 2 and 3 on every lap.
abbrev Hit := Nat × Nat

def output (order : Nat) (last : Option Hit) :=
  last.map fun hit => M1.Page.mk hit.1 hit.2 order

def path (low ok : Bool) : List Nat → List Nat
  | [] => if ok then [1, Slots.bit low, 1] else [0]
  | _ :: xs => 1 :: Slots.bit low :: 0 :: path low ok xs

def worker (low : Bool) :=
  if low then BuddyCode.attempt 1 7 BuddyMir.findLow else BuddyCode.attempt 0 9 BuddyMir.alloc

def reject (low : Bool) :=
  worker low ++ [arm (if low then 7 else 9) 0, BuddyCode.tracker 14 (.input 1),
    .call 15 "tree_store::page_store::region::RegionTracker::mark_full"
      [.result 14, .input 2, payload 2]]

def selectPage (low : Bool) := worker low ++ BuddyCode.hit (if low then 7 else 9)
def exhausted := BuddyCode.scan ++ [arm 2 0, ok nothing]

def calls (low ok : Bool) : List Nat → List Event
  | [] => if ok then selectPage low else exhausted
  | _ :: xs => reject low ++ calls low ok xs

inductive Search where
  | find (misses : List Nat) (last : Option Hit)
  | tryPage (region : Nat) (index : Option Nat) (rest : Search)
  | mark (region : Nat) (rest : Search)
  | number (region index block : Nat)
  | done (value : Option M1.Page)

def relevant : Event → Bool
  | .call 2 .. | .call 7 .. | .call 9 .. | .call 12 .. | .call 15 .. => true
  | _ => false

def allocate (low : Bool) (i : Nat) (s : Search) : Option Search :=
  if i = (if low then 7 else 9) then
    match s with
    | .tryPage r none rest => some (.mark r rest)
    | .tryPage r (some n) _ => some (.number r n i)
    | _ => none
  else none

-- Check the origins of the allocator arguments, the mark_full
-- action on each rejected region and the three fields passed to
-- PageNumber::new. The local frame supplies the concrete values.
def step (low : Bool) (order : Nat) : MirView.Service Search
  | .find [] none, .call 2 _ [.result 1, .input 2] => some (.done none)
  | .find [] (some (r, n)), .call 2 _ [.result 1, .input 2] =>
    some (.tryPage r (some n) (.find [] none))
  | .find (r :: xs) last, .call 2 _ [.result 1, .input 2] =>
    some (.tryPage r none (.find xs last))
  | s, .call i _ [.result 4, .input 2] => allocate low i s
  | .mark _ rest, .call 15 _ [.result 14, .input 2, .field (.result 2) 0] => some rest
  | .number r n i, .call 12 _ [.field (.result 2) 0, .field (.result j) 0, .input 2] =>
    if i = j then some (.done (some ⟨r, n, order⟩)) else none
  | _, _ => none

def Bound (low ok : Bool) (misses : List Nat) (t : Call) :=
  Uses body_retry (path low ok misses) t

structure Seen (low : Bool) (misses : List Nat) (last : Option Hit)
    (order : Nat) (t : Call) : Prop where
  trace : t.events = calls low last.isSome misses
  computed : MirView.fold (step low order) (.find misses last) (t.events.filter relevant) =
    some (.done (output order last))
  effect : Effect t relevant (step low order) (.find misses last)
    (fun s => s = .done (output order last))

def Law :=
  ∀ low ok misses, (∃ t, Bound low ok misses t) ∧
    ∀ t, Bound low ok misses t → ∀ (last : Option Hit) order,
      last.isSome = ok → Seen low misses last order t

end MVCC.RetryFrames
