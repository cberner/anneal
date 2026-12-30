-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GrantImage
import ShardDevice
import WriteGate

namespace MVCC.OwnershipImage
open DeviceCall TypedCalls
open AllocCells (Geometry)
open ShardDevice (reply)
open MemoryOps (State)

-- An existing record must describe the same typed execution. A
-- concrete finite witness keeps the universal check nonempty.
structure Recorded {D : Type} (q : Request D) (t : Call) : Prop where
  sample : ∃ i : Sample D, Started q i
  checked : ∀ M (i : Invocation M D), Started q i → Bound q i t

structure Lookup (g : Geometry) (low : Bool) (x : State) (p : Nat)
    {M N} (i : Invocation M ShardDevice.State)
    (j : Invocation N AllocCells.State) (b : Bool) : Prop where
  inner : Started (ShardDevice.contains (reply x.privateSet p) p) i
  scalar : (i.view.read i.input.after).locals 0 = .number (Slots.bit b)
  outer : Started (PageDevice.query g low p b) j

structure Predicate (g : Geometry) (low : Bool) (x : State) (p : Nat) : Prop where
  available : ∃ (i : Sample ShardDevice.State) (j : Sample AllocCells.State) (b : Bool),
    Lookup g low x p i j b
  decision : ∀ M N (i : Invocation M ShardDevice.State) (j : Invocation N AllocCells.State)
    (b : Bool), Lookup g low x p i j b → AllocEntry.result j = .number (Slots.bit b) ∧
    b = Shards.contains x.privateSet p ∧
    (∀ site fit, PageCalls.Edit x p site fit ↔ Gates.gate site b fit = some .edit) ∧
    ∀ c now id h, Reclaim.Sound c now id h → MemoryOps.Aligned c h x →
      h.ledger.uncommitted c.hash p = some b ∧ PageCalls.Removed x p b ∧
      (b = true ↔ p ∈ h.ledger.members)

structure Write (g : Geometry) (low : Bool) (x : State) (p : Nat)
    (site : Gates.Site) (fit : Bool) (s : EditFrames.Stack) : Prop where
  frames : EditFrames.Seen x p site fit s
  test : Recorded (ShardDevice.contains (reply x.privateSet p) p) s.test
  query : Recorded (PageDevice.query g low p true) s.query
  span : Recorded (SpanRun.request g.layout p) s.address
  memory : Recorded (WriteGate.request g p .writable) s.write
  allocator : Recorded (PageDevice.mutable g low p (.ok (AllocCells.value g p))) s.edit
  same : ∀ M (i : WriteGate.Stack M), WriteGate.Started g low p .writable i →
    Bound (PageDevice.mutable g low p (AllocEntry.result i.inner)) i.outer s.edit ∧
      AllocEntry.result i.outer = .ok (AllocCells.value g p)

-- Feed the result of remove to free_if_uncommitted and the result
-- of that call to conditional_free. The two booleans are read from
-- separate machines. Neither is an assumed ownership decision.
structure Chain (M N : Type) where
  remove : Invocation M ShardDevice.State
  release : Invocation N AllocCells.State
  queue : Invocation N AllocCells.State
  caller : Invocation N AllocCells.State

variable {M N : Type}

structure Input (g : Geometry) (low : Bool) (x : State) (p : Nat)
    (i : Chain M N) (a b : Bool) : Prop where
  remove : Started (ShardDevice.forget (reply x.privateSet p) p) i.remove
  first : (i.remove.view.read i.remove.input.after).locals 0 = .number (Slots.bit a)
  release : Started (PageDevice.release g low p a) i.release
  second : AllocEntry.result i.release = .number (Slots.bit b)
  queue : Started (PageDevice.conditional g low p b) i.queue
  caller : Started (PageDevice.mutator g low p) i.caller

structure Output (g : Geometry) (low : Bool) (x : State) (p : Nat)
    (i : Chain M N) (a b : Bool) (s : RetireFrames.Stack) : Prop where
  owned : a = (Shards.remove x.privateSet p).1
  forwarded : b = a
  decision : RetireFrames.released s = some b
  remove : Bound (ShardDevice.forget (reply x.privateSet p) p) i.remove s.remove
  release : Bound (PageDevice.release g low p a) i.release s.release
  queue : Bound (PageDevice.conditional g low p b) i.queue s.queue
  caller : Bound (PageDevice.mutator g low p) i.caller s.mutator
  result : RetireFrames.Seen x.privateSet p s

abbrev SampleChain :=
  Chain (ReplayDevice.Tracked ShardDevice.State) (ReplayDevice.Tracked AllocCells.State)

def Law :=
  (∀ f h x a b pool u, GrantImage.Report f h x a b pool u →
    Recorded (ShardDevice.record (reply x.privateSet a.p) a.p) u.allocation.record) ∧
  (∀ g low x p, Predicate g low x p) ∧
  ∀ g low x p,
    (∀ site fit s, WriteGate.Fits g p .writable → EditFrames.Bound x p site fit s →
      Write g low x p site fit s) ∧
    (∃ i : SampleChain, ∃ a b, Input g low x p i a b) ∧
    ∀ M N (i : Chain M N) a b, Input g low x p i a b →
      PageCalls.Removed x p b ∧
      ∀ s, RetireFrames.Bound x.privateSet p s → Output g low x p i a b s

end MVCC.OwnershipImage
