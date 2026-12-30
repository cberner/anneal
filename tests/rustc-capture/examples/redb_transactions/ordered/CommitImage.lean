-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SubmitImage
import LiveDriver

namespace MVCC.CommitImage
open Reclaim Isolation PublicMap TypedCalls
open GuardOps (State)

-- A service includes the worker, memory and callback records. It
-- does not supply the outer commit stack or a separate success flag.
inductive Work where
  | early (offer : Draft Rows) (mode : Durability) (quick : Bool) (worker : Option Call)
      (turns : Nat) (stage : EarlyCalls.Stage)
  | deferred (flush : FlushCalls.Input) (quick : Bool) (worker barrier : Call)
      (pin : Option Call) (r : Outcome.Deferred)
  | durable (flush : FlushCalls.Input) (worker publish : Call) (post : Option PostCalls.Stack)
      (pages : List Nat) (p : DurableCalls.Path)

def Work.attach (w : Work) (s : SubmitCalls.Stack) : LiveDriver.Record :=
  match w with
  | .early offer mode quick worker n stage =>
    .early ⟨offer, mode, quick, s, worker, n⟩ stage
  | .deferred flush quick worker barrier pin r =>
    .deferred ⟨flush, quick, s, worker, barrier, pin⟩ r
  | .durable flush worker publish post ps p =>
    .durable ⟨flush, s, worker, publish, post⟩ ps p

def Work.quick : Work → Bool
  | .early _ _ q .. | .deferred _ q .. => q
  | .durable flush .. => flush.batch.quick

def earlyReply (mode : Durability) : EarlyCalls.Stage → SubmitRun.Replies
  | .directory => ⟨mode, true, false, false⟩
  | .record => ⟨.immediate, false, true, false⟩
  | .prepare e => ⟨e.mode, false, false, true⟩

def Work.replies : Work → SubmitRun.Replies
  | .early _ mode _ _ _ stage => earlyReply mode stage
  | .deferred _ _ _ _ _ r => ⟨.deferred, false, false, (DeferredCalls.branch r).failed⟩
  | .durable _ _ _ _ _ p => ⟨.immediate, false, false, p.failed⟩

-- The remaining premises are local to the worker. In particular
-- the deferred pin call and the durable post-commit pass use the
-- very results and callback prefix selected by these services.
def Services (f : File) (x : State) (s : ServiceOps.State)
    (y : State) (t : ServiceOps.State) : LiveDriver.Record → Prop
  | .early a stage =>
    let policy := ReturnCode.policy a.quick x.db.repair
    EarlyLive.Service f x s a.stack.turns a.offer a.mode stage y t ∧
    stage.possible policy = true ∧ EarlyCalls.UsesWorker policy a.stack.turns stage a.stack.worker
  | .deferred a r =>
    let stored := a.flush.batch.stored
    a.flush.User f x s ∧ allowed x .deferred ∧ a.flush.SystemBatch f x s .deferred ∧
    Uses MirEvidencePublishMir.body_barrier [Slots.bit (DeferredCalls.io r)] a.stack.barrier ∧
    DeferredCalls.PinCall stored.more r a.stack.pin ∧
    Uses MirEvidenceCommitMir.body_volatileCommit
      (DeferredTurns.path (a.queue x) stored.data (DeferredCalls.branch r)) a.stack.deferred ∧
    a.handoff x t ∧ y = a.world x r
  | .durable a ps p =>
    a.flush.User f x s ∧ a.flush.SystemBatch f x s .immediate ∧ a.transfer x ∧
    DurableLive.Service f x a ps p y t ∧
    Uses MirEvidencePublishMir.body_publish (p.memory (a.repair x).quick) a.stack.publish ∧
    PostCalls.Bound ps p.post a.stack.post ∧
    Uses MirEvidenceCommitMir.body_durableCommit
      (DurableTurns.path a.queue (a.repair x) p.io p.reply) a.stack.durable
  | _ => False

variable {M : Type}

def Starts (x : State) (i : SubmitImage.Calls M) (w : Work) :=
  SubmitImage.Started i w.quick x.restoredId.isSome w.replies

structure Returned (x : State) (i : SubmitImage.Calls M) (w : Work)
    (stack : SubmitCalls.Stack) : Prop where
  caller : SubmitImage.Applied i w.quick x.restoredId.isSome w.replies stack
  driver : ∀ f s y t, LiveDriver.Ready f x s → Services f x s y t (w.attach stack) →
    LiveDriver.Invoke f x s y t (w.attach stack) ∧
      LiveDriver.Checked f ⟨x, s, w.attach stack, y, t⟩

def Law :=
  (∀ x w, ∃ i : SubmitImage.Calls TagImage.Memory, Starts x i w) ∧
  ∀ M x (i : SubmitImage.Calls M) w, Starts x i w →
    (∃ stack, Returned x i w stack) ∧
    ∀ other, Starts x i other → other.quick = w.quick ∧ other.replies.route = w.replies.route

end MVCC.CommitImage
