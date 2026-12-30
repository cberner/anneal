-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AllocEntry
import RetireFrames

namespace MVCC.PageDevice
open AllocCells DeviceCall MirEvidenceAllocationMir

-- A set response is the actual scalar returned by the inner
-- invocation. Each site logs the page it forwards before branching.
-- The tracker and deferred vector are separate parameters.
def service (response : Cell) (s : State) (i : Nat) : String → List Cell → Option State
  | "core::ops::Deref::deref", [.tracker] => some (s.put i .tracker)
  | "tree_store::page_store::page_manager::PageAllocator::conditional_free",
      [.allocator _ _, .page p, .tracker, .deferred] =>
    some ((s.put i .plain).note (.conditional p))
  | "tree_store::page_store::page_manager::PageAllocator::free_if_uncommitted",
      [.allocator _ _, .page p, .tracker] =>
    some ((s.put i response).note (.detach p))
  | "tree_store::page_store::page_manager::UncommittedPages::remove",
      [.privateSet, .page p] => some ((s.put i response).note (.remove p))
  | "tree_store::page_store::page_manager::TransactionalMemory::free",
      [.memory g, .page p, .tracker] => some ((s.put i .plain).note (.freeOwned g p))
  | "alloc::vec::Vec::<T, A>::push", [.deferred, .page p] =>
    some ((s.put i .plain).note (.enqueue p))
  | "tree_store::page_store::page_manager::UncommittedPages::contains",
      [.privateSet, .page p] => some ((s.put i response).note (.contains p))
  | "tree_store::page_store::page_manager::TransactionalMemory::get_page_mut",
      [.memory g, .page p] => some ((s.put i response).note (.access g p))
  | path, args => AllocEntry.service response s i path args

def done (v : Cell) (log : List Effect) (s : State) :=
  s.locals 0 = v ∧ s.effects.reverse = log

def mutator (g : Geometry) (low : Bool) (p : Nat) : Request State :=
  ⟨MirEvidenceTxEditMir.body_defer, TxEditMir.defer, device (service .plain),
    start (.mutator g low) (.page p) .plain [], [], done .plain [.conditional p]⟩

def conditional (g : Geometry) (low : Bool) (p : Nat) (b : Bool) : Request State :=
  let args : Nat → Cell
    | 1 => .allocator g low
    | 2 => .page p
    | 3 => .tracker
    | 4 => .deferred
    | _ => .plain
  let log := if b then [Effect.detach p] else [.detach p, .enqueue p]
  ⟨body_conditional, AllocationMir.conditional, device (service (.number (Slots.bit b))),
    ⟨args, [], [], [], True⟩, [Slots.bit b], done .plain log⟩

def release (g : Geometry) (low : Bool) (p : Nat) (b : Bool) : Request State :=
  let log := if b then [Effect.remove p, .freeOwned g p] else [.remove p]
  let reply := Cell.number (Slots.bit b)
  ⟨body_freeOwned, AllocationMir.freeOwned, device (service reply),
    start (.allocator g low) (.page p) .tracker [], [Slots.bit b], done reply log⟩

def query (g : Geometry) (low : Bool) (p : Nat) (b : Bool) : Request State :=
  let reply := Cell.number (Slots.bit b)
  ⟨body_uncommitted, AllocationMir.uncommitted, device (service reply),
    start (.allocator g low) (.page p) .plain [], [], done reply [.contains p]⟩

def mutable (g : Geometry) (low : Bool) (p : Nat) (answer : Cell) : Request State :=
  ⟨body_mutable, AllocationMir.mutable, device (service answer),
    start (.allocator g low) (.page p) .plain [], [], done answer [.access g p]⟩

def Law :=
  ∀ g low p, Valid (mutator g low p) ∧
    (∀ answer, Valid (mutable g low p answer)) ∧
    ∀ b, Valid (query g low p b) ∧ Valid (release g low p b) ∧ Valid (conditional g low p b)

end MVCC.PageDevice
