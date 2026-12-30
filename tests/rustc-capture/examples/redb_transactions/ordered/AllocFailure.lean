-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AllocEntry

namespace MVCC.AllocFailure
open AllocCells DeviceCall PoolFrames

-- At this pin allocate_helper_retry only returns Ok. An unsuccessful
-- search for free space produces Ok(None), which requests growth.
-- Storage errors can instead arise from grow or the final write.
inductive Point where
  | grow
  | write (p : Nat) (grew : Bool)

def Legal (g : Geometry) (n : Nat) : Point → Prop
  | .grow => 0 < g.size ∧ n < SpanRun.word ∧ GrantSize.order g.size n ≤ 20
  | .write p _ => AllocRun.Sized g n p

def respond (point : Point) (e : Nat) (s : State) (i : Nat)
    (method : String) (args : List Cell) : Option State :=
  match point, method, args with
  | .grow, "tree_store::page_store::page_manager::TransactionalMemory::grow",
      [.memory _, .lock, .number k] =>
    some ((s.put i (.failed e)).note (.grow k))
  | .write .., "tree_store::page_store::cached_file::PagedCachedFile::write",
      [.storage, .number a, .number n, .number fresh] =>
    some ((s.put i (.failed e)).note (.write a n fresh))
  | _, _, _ => AllocRun.service s i method args

def attempts : Point → List (Option Nat)
  | .grow => [none]
  | .write p grew => AllocRun.answers p grew

def decisions : Point → List Nat
  | .grow => [0, 0, 1]
  | .write _ false => [0, 1, 1]
  | .write _ true => [0, 0, 0, 0, 1]

def effects (g : Geometry) (n : Nat) (low : Bool) : Point → List Effect
  | .grow =>
    let k := GrantSize.order g.size n
    [.unlock, .grow k, .search k (Slots.bit low) none, .round (GrantSize.units g.size n)]
  | .write p grew => AllocRun.effects g n p low grew

def Failed (e : Nat) (expected : List Effect) (s : State) :=
  s.locals 0 = .failed e ∧ s.effects = expected ∧ s.attempts = [] ∧ s.due

def helper (g : Geometry) (n : Nat) (m : Method) (point : Point) (e : Nat) : Request State :=
  let low := GrantFrames.low m
  ⟨MirEvidenceBuddyMir.body_allocateHelper, BuddyMir.allocateHelper,
    device (returning (respond point e)),
    start (.memory g) (.number n) (.number (Slots.bit low)) (attempts point),
    decisions point, Failed e (effects g n low point)⟩

def worker (g : Geometry) (n : Nat) (m : Method) (answer : Cell) (e : Nat) : Request State :=
  ⟨m.worker, AllocEntry.workerBody m, device (returning (AllocEntry.service answer)),
    start (.memory g) (.number n) .tracker [], [1],
    Failed e [.helper g n (Slots.bit (GrantFrames.low m))]⟩

def outer : Method → List Nat
  | .policy b => [Slots.bit b, 1]
  | .lowest => [1]

def entry (g : Geometry) (n : Nat) (m : Method) (answer : Cell) (e : Nat) : Request State :=
  ⟨m.entry, AllocEntry.entryBody m, device (returning (AllocEntry.service answer)),
    start (.allocator g (GrantFrames.low m)) (.number n) .tracker [], outer m,
    Failed e [.allocate g n (GrantFrames.low m)]⟩

variable {M : Type}

structure Began (g : Geometry) (n : Nat) (m : Method) (point : Point) (e : Nat)
    (t : AllocEntry.Stack M) : Prop where
  helper : Started (helper g n m point e) t.helper
  worker : Started (worker g n m (AllocEntry.result t.helper) e) t.worker
  entry : Started (entry g n m (AllocEntry.result t.worker) e) t.entry

def log (i : Invocation M State) := (i.view.read i.input.after).effects

-- The memory helper drops the lock on failure. A failed write
-- follows an allocation, so absence of tracker calls does not
-- imply that the allocation bitmaps have reverted.
structure Report (g : Geometry) (n : Nat) (m : Method) (point : Point) (e : Nat)
    (t : AllocEntry.Stack M) : Prop where
  helper : log t.helper = effects g n (GrantFrames.low m) point
  worker : log t.worker = [.helper g n (Slots.bit (GrantFrames.low m))]
  entry : log t.entry = [.allocate g n (GrantFrames.low m)]
  same : AllocEntry.result t.helper = .failed e ∧ AllocEntry.result t.worker = .failed e ∧
    AllocEntry.result t.entry = .failed e
  skipped : ∀ p, .track p ∉ log t.worker ∧ .record p ∉ log t.entry

structure Checked (g : Geometry) (n : Nat) (m : Method) (point : Point) (e : Nat) : Prop where
  rounding : Valid (CeilRun.request (GrantSize.units g.size n))
  helper : Valid (helper g n m point e)
  worker : Valid (worker g n m (.failed e) e)
  entry : Valid (entry g n m (.failed e) e)
  available : ∃ t : AllocEntry.Stack (ReplayDevice.Tracked State), Began g n m point e t
  records : ∀ M (t : AllocEntry.Stack M), Began g n m point e t → Report g n m point e t

def Law :=
  ∀ g n point, Legal g n point → ∀ m e, Checked g n m point e

end MVCC.AllocFailure
