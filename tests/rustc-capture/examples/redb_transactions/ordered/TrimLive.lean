-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimRun
import DurableLive

namespace MVCC.TrimLive
open Reclaim Isolation PublicMap TrimPolicy TrimTurns TypedCalls
open GuardOps (State)

-- The commit input contains a mode and a two-phase flag. Compute
-- shrunk from the loop that supplied the nested reply in that call.
abbrev Log := Option (Loop × Call)

def changed : Log → Bool
  | none => false
  | some (turn, _) => shrunk turn

def policy (mode : Option Bool) (two : Bool) (log : Log) : Outcome.Policy :=
  ⟨mode, two, mode.isSome && changed log, fun h => (Bool.and_eq_true_iff.mp h).1⟩

inductive Exit where
  | disk (err : Publication.Error)
  | write (sweep : Outcome.Sweep)

structure Attempt where
  mode : Option Bool
  two : Bool
  log : Log
  exit : Exit
  allowed : match exit with
    | .disk err => PublishRun.Reachable (policy mode two log) err
    | .write _ => True

def Attempt.route (b : Attempt) : DurableCalls.Path :=
  match b with
  | ⟨m, t, log, .disk e, ok⟩ => .disk ⟨policy m t log, e, ok⟩
  | ⟨m, t, log, .write sweep, _⟩ => .write (policy m t log) sweep

-- The initial check can fail before try_shrink. Its own injected
-- error has no successful local return. Both leave no completed log.
def Attempt.selected (b : Attempt) :=
  match b.exit with
  | .disk .check | .disk .shrink => none
  | _ => b.mode

def Ran (mode : Option Bool) (log : Log) (z : ServiceOps.State) (l : Layout)
    (t : ServiceOps.State) (h : Layout) :=
  match mode, log with
  | none, none => t = z ∧ h = l
  | some force, some (turn, call) =>
    TrimRun.Run force z l t h turn ∧ Uses MirEvidenceTrimMir.body_shrink (path turn) call
  | _, _ => False

def Actual (d : Disk) (mode : Option Bool) (log : Log) (z : ServiceOps.State)
    (l : Layout) (t : ServiceOps.State) (h : Layout) :=
  match mode, log with
  | none, none => t = z ∧ h = l
  | some force, some (turn, call) =>
    TrimRun.Seen d force z l t h turn ∧ call.events.filter calls = actions turn ∧
      call.state 0 = result (shrunk turn)
  | _, _ => False

-- Split the system calls at entry to TransactionalMemory::commit.
-- The state at this cut still has the original tail in its bitmaps.
def Prior (f : File) (x : State) (s : ServiceOps.State)
    (a : DurableLive.Input) (z : ServiceOps.State) :=
  (FlushCalls.Input.SystemBatch { a.flush with closed := z } f x s .immediate)

def disk (a : DurableLive.Input) := a.flush.batch.finalWork.disk

structure Legal (f : File) (x : State) (s : ServiceOps.State) (a : DurableLive.Input)
    (z : ServiceOps.State) (l h : Layout) (b : Attempt) (ps : List Nat)
    (y : State) (out : ServiceOps.State) : Prop where
  user : a.flush.User f x s
  prior : Prior f x s a z
  ready : TrimCut.Ready (disk a) z l
  run : Ran b.selected b.log z l a.flush.closed h
  pending : a.transfer x
  service : DurableLive.Service f x a ps b.route y out
  stack : DurableCalls.Bound a.queue (a.repair x) x.restoredId.isSome ps b.route a.stack

structure Derived (f : File) (x : State) (s : ServiceOps.State) (a : DurableLive.Input)
    (z : ServiceOps.State) (l h : Layout) (b : Attempt) (ps : List Nat)
    (y : State) (out : ServiceOps.State) : Prop where
  actual : Actual (disk a) b.selected b.log z l a.flush.closed h
  ready : TrimCut.Ready (disk a) a.flush.closed h
  positions : TrimCut.Remains z a.flush.closed h
  legal : DurableLive.Legal f x s a y out
  derived : DurableLive.Derived f x s a y out ps b.route
  resize : b.route.error = some .resize →
    TrimCut.strict l h ∧ out = a.flush.closed ∧ y.db.header = x.db.header ∧
      y.db.invalid = true

def Law :=
  ∀ f x s a z l h b ps y out, PublicDriver.Ready f x s → DraftPages.Tracked f x →
    Legal f x s a z l h b ps y out → Derived f x s a z l h b ps y out

end MVCC.TrimLive
