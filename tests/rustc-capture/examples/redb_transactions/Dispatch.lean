-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SweepTrace

namespace MVCC.Isolation.Driver
open Reclaim Writers

variable {M : Type}

-- Services reached after the user directory flush. Inputs carry
-- facts about this run (including both storage replies). No constructor
-- takes a desired End, equality to an End, or an Exit proof.
inductive Call (a : Api M) (x : World M) (w : Draft M) :
    Draft M → Bool → Outcome.Request → World M → Prop where
  | record {j} (quick : Bool) (present : Nat → Nat → Prop)
      (ops : Cleanup a.config (prepare x w a (.normal .immediate) present) x.work j []) :
      Call a x w w quick .record (discard x w (.before .immediate) j.disk)
  | preparation (b : Flush) (quick : Bool) (early : ReturnCode.Early)
      (possible : early.possible (ReturnCode.policy quick x.db.repair) = true)
      (mode : allowed x early.mode) (cut : Loops.Stopped x early b)
      (ops : Cleanup a.config (prepare x w a (.normal early.mode) b.present)
        x.work b.finalWork b.extracted) :
      Call a x w w quick (.preparation early)
        (discardAfter x w (.before early.mode) b.finalWork.disk b.processed)
  | disk (b : Flush) (failure : MVCC.Publication.Error)
      (ready : Prepared a x w (.normal .immediate) b) (full : Loops.Executed x .immediate b) :
      Call a x w (b.close w) b.quick (.disk failure)
        (discardAfter x (b.close w) (.before .immediate) b.finalWork.disk b.processed)
  | barrier (b : Flush) (quick : Bool) (mode : allowed x .deferred)
      (ready : Prepared a x w (.normal .deferred) b)
      (full : Loops.Executed x .deferred b) :
      Call a x w (b.close w) quick (.barrier b.stored .io)
        (discardAfter x (b.close w) (.before .deferred) b.finalWork.disk b.processed)
  | lookup (b : Flush) (quick : Bool) (mode : allowed x .deferred)
      (ready : Prepared a x w (.normal .deferred) b)
      (full : Loops.Executed x .deferred b) :
      Call a x w (b.close w) quick (.barrier b.stored .lookup)
        (install x w (.normal .deferred) b true)
  | register (b : Flush) (quick : Bool) (pin : ReturnCode.Pin)
      (mode : allowed x .deferred) (ready : Prepared a x w (.normal .deferred) b)
      (full : Loops.Executed x .deferred b) :
      Call a x w (b.close w) quick (.barrier b.stored (.register pin))
        (complete x (.normal .deferred) b pin.failed
          (install x w (.normal .deferred) b pin.failed))
  | durable {sweep z} (b : Flush) (cfg : Outcome.Policy)
      (ready : Prepared a x w (.normal .immediate) b) (full : Loops.Executed x .immediate b)
      (room : fits (fresh (primary x w b).db))
      (post : Post a (primary x w b) x.tracker.saves.horizon sweep z) :
      Call a x w (b.close w) b.quick (.write cfg sweep) z

-- Start with the live private draft, before the call to flush_and_close.
inductive Commit (a : Api M) (x : World M) :
    Draft M → Bool → Outcome.Request → World M → Prop where
  | directory {w j} (quick : Bool) (m : Durability)
      (live : x.active w) (mode : allowed x m) (closed : x.db.leak ≠ .openTable)
      (ops : Actions a.config none x.work j) :
      Commit a x w quick (.directory m) (discard x w (.before m) j.disk)
  | flush {w directory finalized j offered quick req y}
      (data : DataFlush a x w directory finalized j)
      (rest : Call a (x.flushed w directory j)
        (finishData w directory j.ledger.members) offered quick req y) :
      Commit a x offered quick req y

-- A failed edit or restore can change the private ledger before any
-- of the three cancellation paths. Use the I/O latch once to select
-- the outcome. A storage-failure Drop skips rollback and retains the
-- disk from the last private action, including any releases.
def rolled (x : World M) (w : Draft M) (j : Work) (r : Cancellation.Input) :=
  let disk := match r.expected with
    | .cancel _ how => rollback j how
    | _ => j.disk
  discard x w r.expected disk

inductive Cancel (a : Api M) (x : World M) :
    Draft M → Cancellation.Input → World M → Prop where
  | stop {w j} (r : Cancellation.Input) (live : x.active w)
      (ops : Actions a.config none x.work j) :
      Cancel a x { w with allocated := j.ledger.members } r (rolled x w j r)

def Effects (x y : World M) (w : Draft M) (quick : Bool) (req : Outcome.Request) :=
  let r := ReturnCode.policy quick x.db.repair
  let failed := invalidate req.expected
  Outcome.Enabled r x.changed req ∧
    y.db.invalid = (x.db.invalid || failed) ∧
    ∀ restore, Outcome.run x.db.header w r restore x.changed req =
      some ⟨req.expected, y.db.header, failed, failed⟩

def reachedMemory : Outcome.Request → Prop
  | .disk _ | .write .. | .barrier .. => True
  | _ => False

-- At either memory call both iterators have completed. Keep that
-- evidence even for failed storage. A successful durable write also
-- exposes the state between the two possible publications.
def AtMemory (a : Api M) (x y : World M) (w : Draft M) (quick : Bool)
    (req : Outcome.Request) :=
  reachedMemory req →
    ∃ draft directory finalized j b,
      DataFlush a x draft directory finalized j ∧
      let t := x.flushed draft directory j
      let u := finishData draft directory j.ledger.members
      w = b.close u ∧ Prepared a t u (.normal req.mode) b ∧
      Complete t req.mode b ∧ Swept t req.mode b ∧
      match req with
      | .disk _ => quick = b.quick ∧
        y = discardAfter t w (.before .immediate) b.finalWork.disk b.processed
      | .barrier stored result =>
        stored = b.stored ∧
        match result with
        | .io => y = discardAfter t w (.before .deferred) b.finalWork.disk b.processed
        | .lookup => Installed a t u (.normal .deferred) b true y
        | .register pin => Installed a t u (.normal .deferred) b pin.failed y
      | .write _ sweep =>
        let mid := primary t u b
        quick = b.quick ∧ Installed a t u (.normal .immediate) b false mid ∧
        FirstPass t b mid ∧ Post a mid x.tracker.saves.horizon sweep y ∧
        Chosen mid x.tracker.saves.horizon req.expected
      | _ => False

-- On a preparation error expose the precise place where the scan
-- stopped, the actual release prefix and the resulting disk. A failure
-- inside the scan cannot mark either set of processed ids.
def Intermediate (a : Api M) (x y : World M) (w : Draft M) (quick : Bool)
    (req : Outcome.Request) :=
  match req with
  | .preparation e =>
    ∃ draft directory finalized j b,
      DataFlush a x draft directory finalized j ∧
      let t := x.flushed draft directory j
      w = finishData draft directory j.ledger.members ∧
      Loops.seen e (ReturnCode.policy quick x.db.repair) =
        some (Loops.atScan e.mode (Loops.stage e)) ∧
      Loops.Cut t e b ∧
      Cleanup a.config (prepare t w a (.normal e.mode) b.present)
        t.work b.finalWork b.extracted ∧
      (∀ p a k, t.disk.journal p = some a → a.retired = some k →
        (y.disk.journal p = none ↔ p ∈ b.extracted)) ∧
      y = discardAfter t w (.before e.mode) b.finalWork.disk b.processed
  | _ => AtMemory a x y w quick req

def DispatchLaw :=
  ∀ M (a : Api M) x w y, Laws a → Valid a x →
    (∀ quick req, Commit a x w quick req y →
      Exit a x w req.expected y ∧ Effects x y w quick req ∧
        Intermediate a x y w quick req) ∧
    ∀ input, Cancel a x w input y →
      Exit a x w input.expected y ∧ Cancellation.Matches x.db y.db w input.expected input

end MVCC.Isolation.Driver
