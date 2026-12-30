-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReleaseLive
import SlotChoice
import PublicSnapshot

namespace MVCC.ReaderLive
open TypedCalls MirEvidenceTxReadMir ReaderCounts
open PublicMap GuardOps

-- The caller supplies completed records. Read the registration and
-- page results from their dynamic paths. Neither the proposed pair
-- nor a model history is an input.
structure Build where
  snapshot : Call
  latest : Call
  slot : Call
  pin : Call
  guard : Call
  transaction : Call
  directory : Call
  tree : Call
  cleanup : Option ReleaseLive.Stack

inductive Stage where
  | tracker
  | state (snapshot : Call)
  | build (calls : Build)

structure Stack where
  outer : Call
  allocated : Call
  register : Call
  stage : Stage

def decode (s : Stack) : Option Attempt :=
  match s.register.path, s.stage with
  | [0, 1], .tracker => some (.early .tracker)
  | [0, 0, 1], .state _ => some (.early .snapshot)
  | [0, 0, 0, 0], .build t =>
    match t.tree.path with
    | [0] | [1, 0] => some (.build true)
    | [1, 1] => some (.build false)
    | _ => none
  | _, _ => none

-- A shared header without an external range lock and a no-op active
-- lock cannot return a lock conflict in ExclusiveWriter mode. Keep
-- those injected errors in the compensating guard laws. The remaining
-- failure edges are conditional on the indicated service reply.
def Possible (x : State) : Attempt → Prop
  | .early .tracker | .early .snapshot => True
  | .early _ => False
  | .build ok => x.current.user.root.isSome = true ∨ ok = true

def count (x : State) := ReleaseLive.active x x.now
def persistent (x : State) := (others x).persistent x.now
def slotBody (secondary : Bool) :=
  if secondary then body_secondarySlot else body_primarySlot
def loadPath (root : Root) (ok : Bool) :=
  if root.isSome then [1, Slots.bit (!ok)] else [0]

def Unwind (x : State) : Bool → Option ReleaseLive.Stack → Prop
  | true, none => True
  | false, some u => ReleaseLive.UsesAll u (count x) (persistent x)
  | _, _ => False

structure Loaded (x : State) (t : Build) (ok : Bool) : Prop where
  possible : Possible x (.build ok)
  state : Uses body_snapshot [0, 0] t.snapshot
  choose : Uses body_latestSlot [Slots.bit x.db.header.pending] t.latest
  selected : Uses (slotBody x.db.header.pending) [] t.slot
  pin : Uses body_addRef (ReaderFrames.acquirePath (count x)) t.pin
  guard : Uses body_newRead [] t.guard
  transaction : Uses body_transaction [Slots.bit (!ok)] t.transaction
  table : Uses body_tableTree [Slots.bit (!ok)] t.directory
  tree : Uses body_btree (loadPath x.current.user.root ok) t.tree
  cleanup : Unwind x ok t.cleanup

def Nested (x : State) : Stage → Attempt → Prop
  | .tracker, .early .tracker => True
  | .state snap, .early .snapshot => Uses body_snapshot [0, 1] snap
  | .build t, .build ok => Loaded x t ok
  | _, _ => False

def failure : Attempt → Bool
  | .early _ => true
  | .build _ => false

def path : Attempt → List Nat
  | .early e => ReaderOpen.decisions e
  | .build _ => [0, 0, 0, 0]

structure Bound (x : State) (s : Stack) (a : Attempt) : Prop where
  outer : Uses body_beginRead [Slots.bit (failure a)] s.outer
  allocated : Uses body_allocateRead [Slots.bit (failure a)] s.allocated
  registered : Uses body_registerRead (path a) s.register
  nested : Nested x s.stage a

-- Read both return projections in the completed snapshot call. The
-- slot interpreter supplies the value of the single receiver.
def pair (x : State) (t : Build) : Option (Snapshot Rows) :=
  match t.snapshot.events.getLast? with
  | some (.returned (.op "core::prelude::v1::Ok" [.op "tuple"
      [.field (.result 12) 3, .field (.result 12) 1]])) =>
    (load x.db.header).map Version.user
  | _ => none

def Cleanup (x : State) : Bool → Option ReleaseLive.Stack → Prop
  | true, none => True
  | false, some u => ReleaseLive.Freed u (count x) (persistent x)
  | _, _ => False

structure Constructed (x : State) (s : Stack) (t : Build) (ok : Bool) : Prop where
  fetched : pair x t = some x.current.user
  pinned : ReaderFrames.Completed t.pin changeCount (count x + persistent x)
    (count x + persistent x + 1)
  acquired : LockRun.Seen .acquire (count x) (persistent x) t.pin
  returns : LockRun.Returns .acquire (count x) (persistent x) t.pin ↔
    count x + persistent x < 18446744073709551615
  registered : ReaderFrames.Completed s.register (ReaderCalls.register (pair x t))
    .start (.complete x.current.user)
  guard : MirView.trace body_newRead [] = some t.guard.events
  selected : MirView.trace body_latestSlot [Slots.bit x.db.header.pending] = some t.latest.events
  machine : SlotChoice.Selected ⟨x.db.header.primary, x.db.header.pending, false⟩ t.latest
  slot : MirView.trace (slotBody x.db.header.pending) [] = some t.slot.events
  read : MirView.trace body_btree (loadPath x.current.user.root ok) = some t.tree.events
  opened : MirView.trace body_tableTree [Slots.bit (!ok)] = some t.directory.events
  built : MirView.trace body_transaction [Slots.bit (!ok)] = some t.transaction.events
  cleanup : Cleanup x ok t.cleanup

def Returned (x : State) (s : Stack) : Attempt → Prop
  | .early _ => ReaderFrames.Completed s.register ReaderOpen.errorStep 0 0
  | .build ok => ∃ t, s.stage = .build t ∧ Constructed x s t ok

structure Derived (f : File) (x : State) (service : ServiceOps.State)
    (s : Stack) (a : Attempt) : Prop where
  observed : decode s = some a
  outer : MirView.trace body_beginRead [Slots.bit (failure a)] = some s.outer.events
  allocated : MirView.trace body_allocateRead [Slots.bit (failure a)] = some s.allocated.events
  returned : Returned x s a
  result : execute x a = some (GuardOps.result x (attempt x a).1 (attempt x a).2)
  history : ∀ c, let event := attempt x a
    PublicDriver.Replay f x service [.client (.read event.1)] event.2 service c c
  success : a = .build true → ∀ c, RangeLog.Vacant c x.db.readers.next →
    PublicSnapshot.Acquisition f x service c
  failure : a ≠ .build true → (attempt x a).2 = x ∧ execute x a = some (none, references x)

def Law :=
  (∀ x a, Possible x a → ∃ s, Bound x s a) ∧
    ∀ f x service s a, PublicDriver.Ready f x service → Bound x s a →
      Derived f x service s a

end MVCC.ReaderLive
