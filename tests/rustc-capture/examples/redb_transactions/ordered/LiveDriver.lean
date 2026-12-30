-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReadService
import DeferredLive
import DurableLive
import EarlyLive
import CancelLive

namespace MVCC.LiveDriver
open Reclaim Isolation PublicMap
open GuardOps (State attempt)

-- Keep the return records on the same history as the ordered calls.
-- The local cases below are exactly the remaining service operations.
-- In particular an administrative event cannot stand in for a close.
def Ordinary : Event Rows → Prop
  | .finish .. | .read (.begin ..) | .read (.failed ..) | .read (.drop ..) => False
  | _ => True

inductive Record where
  | service (op : Event Rows)
  | acquire (stack : ReaderLive.Stack) (a : GuardOps.Attempt)
  | release (i : Nat) (g : Registration Rows) (h : Handle) (stack : Option ReleaseLive.Stack)
  | early (a : EarlyLive.Input) (stage : EarlyCalls.Stage)
  | deferred (a : DeferredLive.Input) (r : Outcome.Deferred)
  | durable (a : DurableLive.Input) (pages : List Nat) (p : DurableCalls.Path)
  | cancel (a : CancelLive.Input) (r : Cancellation.Input)

def input (x : State) : Record → Driver.Input Rows
  | .service op => .client op
  | .acquire _ a => .client (.read (attempt x a).1)
  | .release i _ h _ => .client (.read (.drop i h))
  | .early a stage => a.event stage
  | .deferred a r => a.event r
  | .durable a _ p => a.event p
  | .cancel a r => a.event r

def Drop (check : ReleaseLive.Stack → Nat → Nat → Prop) (x y : State)
    (g : Registration Rows) (h : Handle) : Option ReleaseLive.Stack → Prop
  | none => (Readers.rest g h).isEmpty = false
  | some calls => (Readers.rest g h).isEmpty = true ∧
    check calls (ReleaseLive.active y g.snap.id) ((GuardOps.others x).persistent g.snap.id)

-- Every stage, including the number of completed release callbacks,
-- must match the particular call records and the service execution.
def Invoke (f : File) (x : State) (s : ServiceOps.State) (y : State)
    (t : ServiceOps.State) : Record → Prop
  | .service op => Ordinary op ∧ PublicDriver.Invoke f x s (.client op) y t
  | .acquire stack a => ReaderLive.Bound x stack a ∧ y = (attempt x a).2 ∧ t = s
  | .release i g h stack => x.db.readers.active i = some g ∧ h ∈ g.users ∧
    y = ReleaseLive.released x i g h ∧ t = s ∧ Drop ReleaseLive.UsesAll x y g h stack
  | .early a stage => EarlyLive.Service f x s a.stack.turns a.offer a.mode stage y t ∧
    EarlyCalls.Bound (ReturnCode.policy a.quick x.db.repair) x.restoredId.isSome stage a.stack
  | .deferred a r => DeferredLive.Legal f x s a t ∧
    DeferredCalls.decode a.stack = some r ∧ y = a.world x r
  | .durable a ps p => a.flush.User f x s ∧ a.flush.SystemBatch f x s .immediate ∧
    a.transfer x ∧ DurableLive.Service f x a ps p y t ∧
    DurableCalls.Bound a.queue (a.repair x) x.restoredId.isSome ps p a.stack
  | .cancel a r => ∃ u, CancelLive.Legal f x s a r u ∧
    y = a.endAt x r ∧ t = { s with alloc := u }

def Observed (f : File) (x : State) (s : ServiceOps.State) (y : State)
    (t : ServiceOps.State) : Record → Prop
  | .service _ => True
  | .acquire stack a => ReaderLive.Derived f x s stack a ∧ ReadService.Completed x stack a ∧
    (ReadService.Returns x stack a ↔ ReadService.Fits x a)
  | .release i g h stack => ReleaseLive.Traces x i g h ∧ Drop ReleaseLive.Freed x y g h stack
  | .early a stage => EarlyLive.Derived f x s a stage y t
  | .deferred a r => DeferredLive.Derived f x s a t r
  | .durable a ps p => DurableLive.Derived f x s a y t ps p
  | .cancel a r => CancelLive.Derived f x s a r t.alloc

structure Item where
  before : State
  source : ServiceOps.State
  call : Record
  after : State
  target : ServiceOps.State

def Item.op (v : Item) := input v.before v.call

inductive Run (f : File) (x : State) (s : ServiceOps.State) :
    List Item → State → ServiceOps.State → RangeLog.Ledger → RangeLog.Ledger → Prop where
  | nil {c} : Run f x s [] x s c c
  | snoc {xs y t op z u c d r} (past : Run f x s xs y t c d)
      (call : Invoke f y t z u op) (tick : RangeLog.Tick d (input y op).event r) :
    Run f x s (xs ++ [⟨y, t, op, z, u⟩]) z u c r

structure Ready (f : File) (x : State) (s : ServiceOps.State) : Prop where
  publicState : PublicDriver.Ready f x s
  pages : DraftPages.Tracked f x

structure Checked (f : File) (v : Item) : Prop where
  before : Ready f v.before v.source
  observed : Observed f v.before v.source v.after v.target v.call
  invoked : PublicDriver.Invoke f v.before v.source v.op v.after v.target
  result : PublicDriver.Local f v.before v.op v.after
  after : Ready f v.after v.target

structure Replay (f : File) (x : State) (s : ServiceOps.State)
    (xs : List Item) (y : State) (t : ServiceOps.State) (c d : RangeLog.Ledger) : Prop where
  each : ∀ v, v ∈ xs → Checked f v
  operations : PublicDriver.Run f x s (xs.map Item.op) y t c d
  history : PublicDriver.Replay f x s (xs.map Item.op) y t c d
  ready : Ready f y t

def Law := ∀ f,
  (∀ pool bits, Start f pool bits →
    Ready f (World.empty [] pool) (PhysicalDriver.initial bits pool)) ∧
  ∀ x s, Ready f x s →
    (∀ y t op, Invoke f x s y t op → Checked f ⟨x, s, op, y, t⟩) ∧
    ∀ xs y t c d, Run f x s xs y t c d → Replay f x s xs y t c d

end MVCC.LiveDriver
