-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Cleanup
import DeferredQueue
import Outcome

namespace MVCC.Isolation
open Reclaim

-- A normal commit sweeps old rows before publication. A durable commit
-- can also start a second, non-durable publication with the same user
-- root and the successor id. That pass takes its horizon from the purge
-- in the first commit, and sees the registrations after settlement.
inductive Pass where
  | normal (mode : Durability)
  | epilogue (purge : Nat)

def Pass.mode : Pass → Durability
  | .normal m => m
  | .epilogue _ => .deferred

def Pass.post : Pass → Bool
  | .normal _ => false
  | .epilogue _ => true

def Pass.phase (id : Nat) : Pass → Phase
  | .normal .immediate => .durable id
  | .normal .deferred => .deferred id
  | .epilogue h => .after h

variable {M : Type}

def prepare (x : World M) (w : Draft M) (a : Api M) (pass : Pass)
    (present : Nat → Nat → Prop) : Stage :=
  let arm := match pass with
    | .normal .immediate => some x.base.user.id
    | _ => none
  let pre := Scan.mk (pass.phase x.db.clock) present
  let frozen := fun p =>
    Reach a.config.links x.store (seed w.version.user.root) p ∧
      p ∈ x.work.ledger.members
  ⟨x.window, x.source.id, .queued pre, arm, frozen⟩

-- Outputs of the table flush, system tree and tracker services. Work
-- hints can only restrict a future scan. Neither the horizon nor the
-- published transaction id is supplied by those hints.
structure Flush where
  system : Root
  finalWork : Work
  released : Nat → Bool
  part : Nat → Nat
  owner : Nat → Family
  present : Nat → Nat → Prop
  stored : Outcome.Stored
  processed : List Nat
  extracted : List Nat
  queues : Queues
  deferred : DeferredQueue

def Flush.more (b : Flush) := b.stored.more

def Flush.close (b : Flush) (w : Draft M) : Draft M :=
  ⟨⟨w.version.user, b.system⟩, b.finalWork.ledger.members, none⟩

def Flush.plan (b : Flush) (x : World M) (pass : Pass) : Plan :=
  ⟨x.db.clock, x.source.id, b.released, b.part, b.owner, pass.post,
    b.finalWork.adopted⟩

-- A restore requeues younger allocations. The table service also
-- reports every retirement from the selected source version.
def DataRow (u : Plan) (now : Nat) (d : Disk) (p : Nat) :=
  ∃ a, d.journal p = some a ∧ a.family = .data ∧
    (u.released p = true ∨ (u.base < now ∧ u.base < a.born))

def Flush.quick (b : Flush) := match b.queues.repair with
  | .disabled => false
  | _ => true

-- These service replies must agree with the actual queues, rollback
-- horizon and existing repair latch. The epilogue has no data vector
-- and does not divert system pages into the caller's direct drain.
def Hints (x : World M) (pass : Pass) (b : Flush) :=
  let u := b.plan x pass
  let d := b.finalWork.disk
  match pass with
  | .normal .immediate =>
    b.queues.repair.path = (ReturnCode.policy b.quick x.db.repair).ds
  | .normal .deferred =>
    b.stored.system =
        !(b.deferred.saved (DeferredQueue.test x.window.durable u d)).isEmpty ∧
      (b.stored.data = true ↔ ∃ p, DataRow u x.now d p)
  | .epilogue _ =>
    b.stored.data = false ∧ (b.stored.system = true ↔ ∃ p, SystemRow u d p)

-- The user tree is closed before the sweep. Its M3 obligation only
-- mentions the *input* store, source graph and private pages. We must
-- carry that evidence through all system operations and retirements.
-- The system tree itself finishes after the sweep. The M3 retirement
-- list refers to journal entries of the corresponding input tree.
structure Prepared (a : Api M) (x : World M) (w : Draft M) (pass : Pass)
    (b : Flush) : Prop where
  closed : x.db.leak ≠ .openTable
  flushed : w.pending = none
  ops : Cleanup a.config (prepare x w a pass b.present) x.work b.finalWork b.extracted
  swept : pass.post = true → b.extracted ≠ []
  data : ∀ p, Reach a.config.links x.store (seed w.version.user.root) p →
    (p ∈ x.work.ledger.members ∧ b.owner p = .data ∧ b.released p = false) ∨
    (b.released p = false ∧ Reach a.config.links x.store (seed x.source.root) p)
  system : Lineage a.config.links x.now (b.plan x pass) b.finalWork.disk
    b.finalWork.ledger (systemView (b.close w).version)
  retires : ∀ p, b.released p = true →
    (b.plan x pass).retires x.now b.finalWork.disk p
  onlySystem : pass.post = true → ∀ p, p ∈ b.finalWork.ledger.members →
    b.owner p = .system
  systemQueue : pass.mode = .immediate →
    Handoff b.queues (b.plan x pass) b.finalWork.disk
  deferredQueue : pass = .normal .deferred →
    DeferredQueue.Source b.deferred x.window.durable (b.plan x pass) b.finalWork.disk
  hints : Hints x pass b

-- The full ghost journal records the publication even on a late
-- error. A failed tracker registration may leave fewer physical pins
-- than this projection. The invalidation latch then forbids *all*
-- subsequent writer starts, so no sweep can depend on a missing pin.
def Pass.settle (p : Pass) (failed : Bool) :=
  match p.mode with
  | .immediate => true
  | .deferred => !failed

-- The ordinary sweep marks ids before either memory call. The
-- epilogue marks only after registering its new transaction. Failure
-- to register cannot create a new work hint, even when the ghost
-- journal has to retain an ancestor pin for that publication.
def Flush.marked (b : Flush) (pass : Pass) (failed : Bool) :=
  if pass.post && failed then [] else b.processed

def install (x : World M) (w : Draft M) (pass : Pass) (b : Flush)
    (failed : Bool) : World M :=
  let id := x.db.clock
  let t := (x.tracker.finish (pass.settle failed)).publish id pass.mode
    (b.more && !failed) (b.marked pass failed)
  let d := (b.plan x pass).install b.finalWork.disk b.finalWork.ledger
  let db := Writers.finish x.db (b.close w) (.installed pass.mode failed)
  let missed := match pass.mode with
    | .immediate => false
    | .deferred => failed
  ⟨db, t, Work.start d id, w.version.user, false, none, missed⟩

def Survivors (a : Api M) (x y : World M) :=
  ∀ s, y.holds s → x.holds s ∧
    Preserves a.config.links (seed s.root) x.store y.store

-- Only immediately after a successful install can the direct drain
-- free system retirements under this commit's own id. In deferred
-- mode, it must first successfully claim an unpersisted page.
def replaceDisk (x : World M) (d : Disk) : World M :=
  { x with work := Work.start d x.db.clock }

-- An immediate writer drains even on a subsequent epilogue error.
-- In contrast the deferred vector is consumed only on successful
-- registration. The epilogue stores all its system retirements.
def Flush.divert (b : Flush) (x : World M) (pass : Pass) (base : Nat) :=
  b.deferred.direct (DeferredQueue.test base (b.plan x pass) b.finalWork.disk)

def complete (x : World M) (pass : Pass) (b : Flush) (failed : Bool)
    (t : World M) :=
  match pass with
  | .normal .immediate => replaceDisk t (b.queues.direct.foldl release t.disk)
  | .normal .deferred =>
    if failed then t else
      replaceDisk t ((b.divert x pass t.window.durable).foldl release t.disk)
  | .epilogue _ => t

inductive Publication (a : Api M) (x : World M) (w : Draft M) (pass : Pass)
    (b : Flush) (failed : Bool) : World M → Prop where
  | done (ready : Prepared a x w pass b) :
      Publication a x w pass b failed
        (complete x pass b failed (install x w pass b failed))

def WorkFlag (x : World M) (w : Draft M) (pass : Pass) (b : Flush) :=
  Hints x pass b ∧
  ReturnCode.work b.stored.data b.stored.system = some b.more ∧
  ∀ pin : ReturnCode.Pin, pin.run b.more = some pin.failed ∧
    (pass = .normal .deferred →
      Outcome.deferred x.db.header (b.close w).version b.stored (.register pin) =
        some ⟨publish x.db.header (b.close w).version .deferred, true, none, pin.failed⟩)

-- The same ordered extraction list must drive the closure, the
-- continuation's branch and the checked secondary publication.
open Flow CommitCode in
def Sweep (a : Api M) (x : World M) (w : Draft M) (pass : Pass)
    (b : Flush) (failed : Bool) :=
  WorkFlag x w pass b ∧
  Callbacks (prepare x w a pass b.present) x.work b.finalWork b.extracted ∧
  ∀ purge, pass = .epilogue purge →
    b.extracted ≠ [] ∧ flagged b.extracted (.lit 0) = some (.lit 1) ∧
    epiloguePath (decide (purge ≠ sentinel)) b.extracted
      [0, 0, 0, 0, Slots.bit failed] =
      some (reserved ++ if failed then [errorExit 59 56, .returned (.result 59)]
        else [.call 61
          "transaction_tracker::TransactionTracker::mark_non_durable_freed_pages_processed"
          [.result 78, .field triple 2], returnedUnit]) ∧
    ∀ pin : ReturnCode.Pin, pin.failed = failed →
      Outcome.save x.db.header x.current (decide (purge ≠ sentinel))
        (b.extracted.headD 0) b.extracted.tail b.system false b.stored.system pin =
          some ⟨publish x.db.header (Writers.extra x.current b.system) .deferred,
            some b.system, some failed⟩

-- Directory finalization precedes the system sweep. Writers can still
-- recycle other private pages during the sweep and the direct drain.
def Flushed (a : Api M) (x : World M) (w : Draft M) (y : World M) :=
  w.pending = none ∧ Frame a.config.links (seed w.version.user.root) x.store y.store

def Installed (a : Api M) (x : World M) (w : Draft M) (pass : Pass)
    (b : Flush) (failed : Bool) (y : World M) :=
  Valid a y ∧ Survivors a x y ∧
  y.db = Writers.finish x.db (b.close w) (.installed pass.mode failed) ∧
  y.current = (b.close w).version ∧
  y.tracker = (x.tracker.finish (pass.settle failed)).publish x.db.clock
    pass.mode (b.more && !failed) (b.marked pass failed) ∧
  PinEffects x.tracker x.base.user.id x.db.clock
    (b.more && !failed) (b.marked pass failed) ∧
  Sweep a x w pass b failed ∧ Flushed a x w y ∧
  (match pass.mode with
   | .immediate => y.base = (b.close w).version
   | .deferred => y.base = x.base)

def Handled (a : Api M) (x : World M) (w : Draft M) (pass : Pass)
    (b : Flush) (failed : Bool) (y : World M) :=
  let t := install x w pass b failed
  (pass.mode = .immediate →
    Delivered t.window a.config.size b.queues (b.plan x pass) t.disk ∧
    Drain t.window (.direct .immediate) t.disk b.queues.direct y.disk) ∧
  (pass = .normal .deferred →
    if failed then y = t else
      b.deferred.Delivered t.window a.config.size (b.plan x pass)
        b.finalWork.disk b.finalWork.ledger ∧
      Drain t.window (.direct .deferred) t.disk
        (b.divert x pass t.window.durable) y.disk)

def InstallLaw :=
  ∀ M (a : Api M) x w pass b failed y, Laws a → Valid a x →
    x.active w → Publication a x w pass b failed y →
      Installed a x w pass b failed y ∧ Handled a x w pass b failed y

end MVCC.Isolation
