-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderFrames
import PublicDriver
import LockRun
import ReaderRun

namespace MVCC.ReleaseLive
open TypedCalls MirEvidenceTxReadMir ReaderFrames ReaderCounts
open Isolation PublicMap GuardOps

-- The same four calls are observable on the constructor's error
-- path and when the final handle to a registration goes away.
structure Stack where
  guard : Call
  deallocate : Call
  remove : Call
  decrement : Call

structure UsesAll (t : Stack) (n k : Nat) : Prop where
  owner : Uses body_guardDrop [0, 1] t.guard
  tracker : Uses body_deallocate [] t.deallocate
  locks : Uses body_removeRef (releasePath n) t.remove
  entry : Uses body_decrement (releasePath (n + k)) t.decrement

structure Freed (t : Stack) (n k : Nat) : Prop where
  owner : Completed t.guard ReaderCalls.guard 0 1
  tracker : Completed t.deallocate (ReaderCounts.deallocate k) (n + k + 1) (n + k)
  locks : Completed t.remove changeCount (n + k + 1) (n + k)
  entry : Completed t.decrement ReadCode.effect (n + k + 1) (n + k)
  counted : DecrementRun.Seen (n + k) t.decrement
  machine : LockRun.Seen .release n k t.remove
  destructor : ReaderRun.destructor.Seen t.guard
  deallocation : ReaderRun.deallocate.Seen t.deallocate

def released (x : State) (i : Nat) (g : Registration Rows) (h : Handle) :=
  x.readers (x.db.readers.release i g h)

def active (x : State) (id : Nat) := x.db.readers.count id + (others x).active id

-- Check both zero tests against the physical count at this id. Drops
-- of a guard with a surviving strong owner do not invoke the tracker.
def Traces (x : State) (i : Nat) (g : Registration Rows) (h : Handle) :=
  let id := g.snap.id
  let y := released x i g h
  let n := active y id
  let k := (others x).persistent id
  if (Readers.rest g h).isEmpty then
    dropOwners g h = 1 ∧
    references x id = some (n + k + 1) ∧ references y id = present (n + k) ∧
    (∃ t, UsesAll t n k) ∧ ∀ t, UsesAll t n k → Freed t n k
  else dropOwners g h = 0 ∧ references x = references y

def Law :=
  ∀ f x s i g h, PublicDriver.Ready f x s → x.db.readers.active i = some g → h ∈ g.users →
    let y := released x i g h
    Traces x i g h ∧ GuardOps.Effect x (.drop i h) y ∧
    ∀ c, PublicDriver.Replay f x s [.client (.read (.drop i h))] y s
      c (RangeLog.put c i h.name none)

end MVCC.ReleaseLive
