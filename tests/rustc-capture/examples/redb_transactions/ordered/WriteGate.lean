-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageDevice

namespace MVCC.WriteGate
open Pages AllocCells DeviceCall
open Buddy (address stop)

inductive Reply where
  | order (error : Nat)
  | storage (error : Nat)
  | writable

-- The order check is a fallible service on the page argument. The
-- storage call takes an existing address, with fresh set to false.
def service (r : Reply) (s : State) (i : Nat) : String → List Cell → Option State
  | "tree_store::page_store::page_manager::TransactionalMemory::check_page_order", [.page p] =>
    let answer := match r with
      | .order e => Cell.failed e
      | _ => .ok .plain
    some ((s.put i answer).note (.checkOrder p))
  | "tree_store::page_store::cached_file::PagedCachedFile::write",
      [.storage, .number a, .number n, .number fresh] =>
    let answer := match r with
      | .storage e => Cell.failed e
      | _ => .ok (.buffer a n)
    some ((s.put i answer).note (.write a n fresh))
  | path, args => AllocRun.service s i path args

def result (g : Geometry) (p : Nat) : Reply → Cell
  | .order e | .storage e => .failed e
  | .writable => .ok (value g p)

def path : Reply → List Nat
  | .order _ => [1]
  | .storage _ => [0, 1]
  | .writable => [0, 0]

def calls (g : Geometry) (p : Nat) : Reply → List Effect
  | .order _ => [.checkOrder p]
  | _ => [.checkOrder p, .address p g.layout,
    .write (address g.layout (page p)) (capacity g.size p) 0]

def request (g : Geometry) (p : Nat) (r : Reply) : Request State :=
  ⟨MirEvidenceAllocationMir.body_writeAccess, AllocationMir.writeAccess,
    device (returning (service r)), start (.memory g) (.page p) .plain [],
    path r, fun s => PageDevice.done (result g p r) (calls g p r) s ∧ s.due⟩

def Fits (g : Geometry) (p : Nat) : Reply → Prop
  | .order _ => 20 < (page p).order
  | _ => (page p).order ≤ 20 ∧ stop g.layout (page p) < SpanRun.word

structure Stack (M : Type) where
  inner : Invocation M State
  outer : Invocation M State

variable {M : Type}

def Started (g : Geometry) (low : Bool) (p : Nat) (r : Reply) (i : Stack M) :=
  DeviceCall.Started (request g p r) i.inner ∧
  DeviceCall.Started (PageDevice.mutable g low p (AllocEntry.result i.inner)) i.outer

structure Returned (g : Geometry) (low : Bool) (p : Nat) (r : Reply) (i : Stack M) : Prop where
  memory : ∃ t, Bound (request g p r) i.inner t
  allocator : ∃ t, Bound (PageDevice.mutable g low p (AllocEntry.result i.inner)) i.outer t
  writes : (i.inner.view.read i.inner.input.after).effects.reverse = calls g p r
  same : AllocEntry.result i.outer = AllocEntry.result i.inner
  answer : AllocEntry.result i.outer = result g p r
  exact : ∀ alt, Fits g p alt → Started g low p alt i → alt = r

def Law := ∀ g low p r, Fits g p r →
  Valid (request g p r) ∧
  (∃ i : Stack (ReplayDevice.Tracked State), Started g low p r i) ∧
  ∀ M (i : Stack M), Started g low p r i → Returned g low p r i

end MVCC.WriteGate
