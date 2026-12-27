-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Handoff

namespace MVCC.Reclaim

-- The first filter works on the original system queue. Allocating and
-- updating SYSTEM_FREED_TABLE can retire additional system pages. Its
-- loop pops chunks from the back, so the order of the callbacks can
-- differ from both the input order and the order of new retirements.
structure DeferredQueue where
  initial : List Nat
  added : List Nat
  callbacks : List Nat

namespace DeferredQueue
open Flow

-- The first predicate returns the membership call itself. In the loop
-- look at the actual receiver of the push. A hit must divert the page
-- into the captured vector. A miss appends it to the reserved row.
def destination (first hit : Bool) : Option Bool :=
  if first then
    match trace TableMir.postFilter [] with
    | some [_, .call 1 _ [.result 0, .input 2], .returned (.result 1)] => some hit
    | _ => none
  else
    match turn TableMir.systemPage 35 [1, 1, Slots.bit hit] with
    | some [_, _, _, _, .call 40 _ [_, .field (.result 35) 0],
        .branch (.result 40) 1,
        .call 42 _ [.field (.field (.input 1) 2) 0, .field (.result 35) 0],
        .stopped 35] => some true
    | some [_, _, _, _, .call 40 _ [_, .field (.result 35) 0],
        .branch (.result 40) 0, _, .call 46 _ [.result 45, .field (.result 35) 0],
        .store (.field (.input 1) 4) (.lit 1), .stopped 35] => some false
    | _ => none

def select (first : Bool) (test : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | p :: ps => (destination first (test p)).bind fun diverted =>
    (select first test ps).map fun rest => if diverted then p :: rest else rest

def execute (q : DeferredQueue) (test : Nat → Bool) :=
  (select true test q.initial).bind fun before =>
    (select false test q.callbacks).map fun during => before ++ during

def direct (q : DeferredQueue) (test : Nat → Bool) :=
  q.initial.filter test ++ q.callbacks.filter test

def saved (q : DeferredQueue) (test : Nat → Bool) :=
  q.callbacks.filter fun p => !test p

-- Read the allocation's original birth. The bookkeeping for a
-- retirement never changes that epoch. An unpersisted page satisfies
-- the same membership test when encountered in the callback.
def test (base : Nat) (u : Plan) (d : Disk) (p : Nat) :=
  match (d.journal p).or (u.adopted p) with
  | some a => decide (base < a.born)
  | none => false

def waiting (q : DeferredQueue) (test : Nat → Bool) :=
  q.initial.filter fun p => !test p

-- The source ledger, and iterator and callback contracts. Neither
-- the direct drain nor the safety of any release is a premise.
structure Source (q : DeferredQueue) (base : Nat) (u : Plan) (d : Disk) : Prop where
  once : (q.initial ++ q.added).Nodup
  list : ∀ p, p ∈ q.initial ++ q.added ↔ SystemRow u d p
  skipped : q.waiting (test base u d) = [] → q.added = []
  order : q.callbacks.Perm (q.waiting (test base u d) ++ q.added)

def Partition (q : DeferredQueue) (u : Plan) (d : Disk) (test : Nat → Bool) :=
  q.execute test = some (q.direct test) ∧
  (q.direct test).Nodup ∧ (q.saved test).Nodup ∧
    ∀ p, (p ∈ q.direct test ↔ SystemRow u d p ∧ test p = true) ∧
      (p ∈ q.saved test ↔ SystemRow u d p ∧ test p = false)

-- Run the vector only after both the memory barrier and ancestor pin
-- succeed. Rows that were stored cannot be reclaimed by a subsequent
-- non-durable scan. They wait for the durable cutoff.
def Delivered (w : Window) (size : Nat) (q : DeferredQueue) (u : Plan)
    (d : Disk) (l : Ledger) :=
  let f := test w.durable u d
  let source := u.install d l
  let pages := q.direct f
  let target := pages.foldl release source
  Partition q u d f ∧
  Drain w (.direct .deferred) source pages target ∧ SafeDrain w size source pages target ∧
  ∀ p, p ∈ q.saved f → p ∉ pages ∧
    ∃ a, target.journal p = some a ∧ a.family = .system ∧
      a.retired = some (u.key p) ∧
      (∀ next scan tx, w.durable ≤ next.durable → scan.phase = .deferred tx →
        ¬Selected next (.queued scan) a) ∧
      ∀ later tx present,
        Selected later (.queued ⟨.durable tx, present⟩) a ↔ Allows later.pins tx u.id

def Law :=
  (∀ first hit, destination first hit = some hit) ∧
  ∀ size now u d l q w, Inventory size now d → Issuable now u d l →
    Source q w.durable u d → Ready w → w.latest = u.id →
      Delivered w size q u d l

end DeferredQueue
end MVCC.Reclaim
