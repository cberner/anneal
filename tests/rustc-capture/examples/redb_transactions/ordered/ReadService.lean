-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderLive

namespace MVCC.ReadService
open ReaderLive GuardOps TypedCalls
open MirEvidenceTxReadMir

-- The inputs to one attempt in ExclusiveWriter. Each service can
-- return Err. An earlier failure suppresses the later calls. With
-- an empty directory there is no get_page and its reply is ignored.
structure Replies where
  tracker : Bool
  state : Bool
  page : Bool

def Replies.attempt (r : Replies) (x : State) : Attempt :=
  if r.tracker then .early .tracker
  else if r.state then .early .snapshot
  else .build (!(x.current.user.root.isSome && r.page))

def registry : Attempt → ReaderRun.Fault
  | .early .header => .header
  | .early .tracker => .tracker
  | .early .snapshot => .snapshot
  | .early .lock => .pin
  | .build _ => .success

def pageError : Attempt → Bool
  | .early _ => false
  | .build ok => !ok

-- Connect each caller's Result to its callee's return. In particular
-- a constructor error is after registration. begin_read propagates
-- it directly, while allocate_read must already have returned Ok.
structure Open (x : State) (t : Build) (ok : Bool) : Prop where
  possible : x.current.user.root.isSome = true ∨ ok = true
  fetched : (ReaderRun.snapshot false).Seen t.snapshot
  latest : SlotChoice.Selected ⟨x.db.header.primary, x.db.header.pending, false⟩ t.latest
  slot : Uses (slotBody x.db.header.pending) [] t.slot
  pin : LockRun.Seen .acquire (count x) (persistent x) t.pin
  guard : ReaderRun.guard.Seen t.guard
  tree : (ReaderRun.tree x.current.user.root.isSome (!ok)).Seen t.tree
  directory : (ReaderRun.directory (!ok)).Seen t.directory
  built : (ReaderRun.build (!ok)).Seen t.transaction
  unwind : Cleanup x ok t.cleanup

def Inner (x : State) : Stage → Attempt → Prop
  | .tracker, .early .tracker => True
  | .state t, .early .snapshot => (ReaderRun.snapshot true).Seen t
  | .build t, .build ok => Open x t ok
  | _, _ => False

structure Completed (x : State) (s : Stack) (a : Attempt) : Prop where
  outer : (ReaderRun.outer (failure a) (pageError a)).Seen s.outer
  allocated : (ReaderRun.acquire (failure a)).Seen s.allocated
  registered : (ReaderRun.register (registry a)).Seen s.register
  nested : Inner x s.stage a

-- Errors before registration perform no increment. Opening the
-- directory can fail after the increment, so even a compensated
-- acquisition needs one available unit on the way in.
def Fits (x : State) : Attempt → Prop
  | .early _ => True
  | .build _ => count x + persistent x < 18446744073709551615

def Returns (x : State) (s : Stack) (a : Attempt) :=
  Completed x s a ∧ ∀ t, s.stage = .build t →
    LockRun.Returns .acquire (count x) (persistent x) t.pin

def Law :=
  (∀ x s a, Bound x s a ↔ Completed x s a) ∧
  (∀ x s a, Returns x s a ↔ Completed x s a ∧ Fits x a) ∧
    ∀ x r, (∃ s, Completed x s (Replies.attempt r x)) ∧
      ∀ s, Completed x s (r.attempt x) → decode s = some (r.attempt x) ∧
        ∀ a, Bound x s a → a = r.attempt x

end MVCC.ReadService
