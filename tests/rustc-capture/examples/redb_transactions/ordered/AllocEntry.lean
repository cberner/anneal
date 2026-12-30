-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AllocRun

namespace MVCC.AllocEntry
open AllocCells DeviceCall PoolFrames

-- Pass the actual inner return to each caller. The recorded insert
-- uses the page number projected from that return. The tracker and
-- private set are different receivers with different methods.
def service (answer : Cell) (s : State) (i : Nat) : String → List Cell → Option State
  | "core::ops::Deref::deref", [.memory g] => some (s.put i (.memory g))
  | "core::ops::Deref::deref", [.privateSet] => some (s.put i .privateSet)
  | "core::ops::Try::branch", [.ok x] => some (s.put i (.next x))
  | "tree_store::page_store::page_manager::TransactionalMemory::allocate",
      [.memory g, .number n, .tracker] =>
    some ((s.put i answer).note (.allocate g n false))
  | "tree_store::page_store::page_manager::TransactionalMemory::allocate_lowest",
      [.memory g, .number n, .tracker] =>
    some ((s.put i answer).note (.allocate g n true))
  | "tree_store::page_store::page_manager::TransactionalMemory::allocate_helper",
      [.memory g, .number n, .number b] =>
    some ((s.put i answer).note (.helper g n b))
  | "tree_store::page_store::base::Page::get_page_number", [.writable p _ _] =>
    some (s.put i (.page p))
  | "tree_store::page_store::base::PageTracker::insert", [.tracker, .page p] =>
    some ((s.put i .plain).note (.track p))
  | "tree_store::page_store::page_manager::UncommittedPages::insert",
      [.privateSet, .page p] =>
    some ((s.put i .plain).note (.record p))
  | _, _ => none

def workerBody : Method → Flow.Body
  | .policy false => BuddyMir.allocate
  | _ => BuddyMir.lowest

def entryBody : Method → Flow.Body
  | .policy _ => AllocationMir.allocate
  | .lowest => AllocationMir.lowest

def worker (g : Geometry) (n p : Nat) (m : Method) (answer : Cell) : Request State :=
  ⟨m.worker, workerBody m, device (returning (service answer)),
    start (.memory g) (.number n) .tracker [], [0],
    Result g p [.track p, .helper g n (Slots.bit (GrantFrames.low m))]⟩

def entry (g : Geometry) (n p : Nat) (m : Method) (answer : Cell) : Request State :=
  ⟨m.entry, entryBody m, device (returning (service answer)),
    start (.allocator g (GrantFrames.low m)) (.number n) .tracker [], m.outer,
    Result g p [.record p, .allocate g n (GrantFrames.low m)]⟩

structure Stack (M : Type) where
  helper : Invocation M State
  worker : Invocation M State
  entry : Invocation M State

variable {M : Type}

def result (i : Invocation M State) := (i.view.read i.input.after).locals 0

structure Began (g : Geometry) (n p : Nat) (m : Method) (grow : Bool)
    (t : Stack M) : Prop where
  helper : Started (AllocRun.request g n p (GrantFrames.low m) grow) t.helper
  worker : Started (worker g n p m (result t.helper)) t.worker
  entry : Started (entry g n p m (result t.worker)) t.entry

structure Checked (g : Geometry) (n p : Nat) (a : Issue) (t : Stack M) : Prop where
  helper : Bound (AllocRun.request g n p (GrantFrames.low a.method) a.grow)
    t.helper a.helper
  worker : Bound (worker g n p a.method (result t.helper)) t.worker a.worker
  entry : Bound (entry g n p a.method (result t.worker)) t.entry a.entry
  returned : result t.entry = .ok (value g p)

def Law :=
  ∀ g n p, AllocRun.Sized g n p →
    (∀ m grow, ∃ t : Stack (ReplayDevice.Tracked State), Began g n p m grow t) ∧
    ∀ M (t : Stack M) x a, Reserve x true p a →
      Began g n p a.method a.grow t → Checked g n p a t

end MVCC.AllocEntry
