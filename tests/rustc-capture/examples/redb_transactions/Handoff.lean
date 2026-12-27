-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Retirement
import RepairCode

namespace MVCC.Reclaim
open RepairCode

-- Project the queue observed by each successful store_system_freed_pages
-- call to its sequence of stored page numbers. Include pages appended
-- during pagination. Pages newly queued after the last such call stay
-- on the shared vector for the post-publication drain. Ordered iteration
-- and faithful Arc, vector and table operations are service contracts.
inductive Repair where
  | disabled
  | damaged
  | snapshot (last : List Nat) (retries : List Retry)

def batches (last : List Nat) : List Retry → List Nat
  | [] => last
  | r :: rs => r.pages ++ batches last rs

def Repair.saved : Repair → List Nat
  | .snapshot last rs => batches last rs
  | _ => []

def Repair.path : Repair → List Nat
  | .disabled => [0]
  | .damaged => [1, 1]
  | .snapshot .. => [1, 0, 0]

def Repair.checked : Repair → Prop
  | .snapshot last rs => Attempts last rs
  | _ => True

structure Queues where
  repair : Repair
  direct : List Nat

def Queues.pages (q : Queues) := q.repair.saved ++ q.direct

-- Read the epoch and queue operands of the closure. Each retry must
-- pass the same transaction's field 4, a clone of the captured handle
-- and None. Only a successful snapshot returns to the caller.
open Flow in
def storeRound (id : Nat) (pages : List Nat) : Option (List (Nat × Nat)) :=
  match sectionEvents TableMir.saveAllocator 1 16 [0, 0] [40, 9] with
  | some [.call 40 _ [.field (.input 1) 1], .call 9 _ [
      .field (.input 1) 0, .input 2, .field (.field (.input 1) 0) 4,
      .result 40, .op "core::prelude::v1::None" []], .stopped 16] =>
    some (pages.map fun p => (id, p))
  | _ => none

def saveRounds (id : Nat) (last : List Nat) : List Retry →
    Option (List (Nat × Nat))
  | [] => storeRound id last
  | r :: rs => (storeRound id r.pages).bind fun rows =>
    (saveRounds id last rs).map (rows ++ ·)

-- Resolve the handle returned by the getter all the way to the capture
-- at 62 and the drain at 90. The same queue identity is required even
-- on the paths without a snapshot.
open Flow CommitMir in
def Queues.route (q : Queues) (id : Nat) : Option (List (Nat × Nat) × List Nat) :=
  let ds := [0, 0] ++ q.repair.path ++ [0, 0]
  match sectionEvents durableCommit 138 93 ds [42, 43, 44, 62, 86, 87, 88, 89, 90] with
  | some (.call 42 _ [.result 138] :: .call 43 _ [.result 42] ::
      .call 44 _ [.result 43] :: rest) =>
    let drain := fun (tail : List Event) (stored : List (Nat × Nat)) =>
      match tail with
      | [.call 86 _ [.result 44], .call 87 _ [.result 86], .call 88 _ [.result 87],
         .call 89 _ [.result 88], .call 90 _ [.result 89, _], .stopped 93] =>
        some (stored, q.direct)
      | _ => none
    match rest, q.repair with
    | .call 62 _ [_, _, .op _ [.input 1, .result 44]] :: tail, .snapshot last rs =>
      (saveRounds id last rs).bind (drain tail)
    | tail, .disabled | tail, .damaged => drain tail []
    | _, _ => none
  | _ => none

-- The release list and its partition are the M3 service transcript.
-- The journal need not already contain retirement keys. They follow
-- from publication, including for a page adopted after it was queued.
def SystemRow (u : Plan) (d : Disk) (p : Nat) :=
  u.released p = true ∧ ∃ a, (d.journal p = some a ∨ u.adopted p = some a) ∧
    a.family = .system

structure Handoff (q : Queues) (u : Plan) (d : Disk) : Prop where
  once : q.pages.Nodup
  list : ∀ p, p ∈ q.pages ↔ SystemRow u d p

def Queues.routed (q : Queues) (id : Nat) :=
  q.repair.checked ∧
    q.route id = some (q.repair.saved.map (fun p => (id, p)), q.direct)

def Delivered (w : Window) (size : Nat) (q : Queues) (u : Plan) (d : Disk) :=
  q.routed u.id ∧
  Drain w (.direct .immediate) d q.direct (q.direct.foldl release d) ∧
  ∀ t, Drain w (.direct .immediate) d q.direct t →
    SafeDrain w size d q.direct t ∧
    ∀ p, p ∈ q.repair.saved → p ∉ q.direct ∧
      ∃ a, t.journal p = some a ∧ a.family = .system ∧ a.retired = some (u.key p) ∧
        ∀ later tx present,
          Selected later (.queued ⟨.durable tx, present⟩) a ↔
            Allows later.pins tx u.id

def HandoffLaw :=
  (∀ q : Queues, ∀ id, q.routed id) ∧
  ∀ size now u d l q w, Inventory size now d → Issuable now u d l →
    Handoff q u d → Ready w → w.latest = u.id → w.durable = w.latest →
      Delivered w size q u (u.install d l)

end MVCC.Reclaim
