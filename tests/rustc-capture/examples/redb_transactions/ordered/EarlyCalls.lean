-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SubmitRun
import EarlyTurns

namespace MVCC.EarlyCalls
open TypedCalls ReturnCode

inductive Stage where
  | directory
  | record
  | prepare (atCall : Early)

def Stage.route : Stage → SubmitCalls.Route
  | .directory => .directory
  | .record => .record
  | .prepare e => .worker e.mode true

def Stage.possible (r : Repair) : Stage → Bool
  | .prepare e => e.possible r
  | _ => true

structure Stack where
  submit : SubmitCalls.Stack
  worker : Option Call
  turns : Nat

def UsesWorker (r : Repair) (n : Nat) : Stage → Option Call → Prop
  | .prepare e, some t => Uses (EarlyTurns.body e.mode) (EarlyTurns.path n r e) t
  | .directory, none | .record, none => True
  | _, _ => False

structure Bound (r : Repair) (restore : Bool) (stage : Stage) (s : Stack) : Prop where
  possible : stage.possible r = true
  submit : SubmitCalls.Bound r.quick restore stage.route s.submit
  worker : UsesWorker r s.turns stage s.worker

-- Read the return site and the actual helper target. The numerical
-- site for a failed header lock also occurs in the first deferred
-- flush. The source, Try and FromResidual operands are checked in
-- Early.checked independently of this decoder.
def site : Option Durability → Nat → Option Stage
  | none, 22 => some .directory
  | none, 42 => some .record
  | some .immediate, 12 => some (.prepare .data)
  | some .immediate, 19 => some (.prepare .hold)
  | some .immediate, 28 => some (.prepare .oldest)
  | some .immediate, 35 => some (.prepare .sweep)
  | some .immediate, 40 => some (.prepare .allocated)
  | some .immediate, 50 => some (.prepare .system)
  | some .immediate, 56 => some (.prepare .delete)
  | some .immediate, 66 => some (.prepare .repair)
  | some .immediate, 73 => some (.prepare .checksum)
  | some .deferred, 8 => some (.prepare .pending)
  | some .deferred, 19 => some (.prepare .firstFlush)
  | some .deferred, 38 => some (.prepare .store)
  | some .deferred, 44 => some (.prepare .secondFlush)
  | some .deferred, 49 => some (.prepare .finalize)
  | _, _ => none

def decode (s : Stack) :=
  let log := SubmitCalls.selected s.submit
  let events := (s.worker.map Call.events).getD log
  match events.getLast? with
  | some (.returned (.result i)) => site (CommitCode.target log) i
  | _ => none

def Stopped (r : Repair) (n : Nat) : Stage → Option Call → Prop
  | .prepare e, some t => inspect t.events = some before ∧ e.checked t.events = true ∧
    t.events.filter EarlyTurns.watch = EarlyTurns.calls n r e
  | .directory, none | .record, none => True
  | _, _ => False

structure Seen (r : Repair) (restore : Bool) (stage : Stage) (s : Stack) : Prop where
  submit : SubmitCalls.Seen r.quick restore stage.route s.submit
  dispatch : SubmitRun.Selected r.quick restore stage.route s.submit
  stopped : Stopped r s.turns stage s.worker
  decoded : decode s = some stage
  invalidated : SubmitCalls.invalidated s.submit = true

def Law :=
  ∀ r restore (stage : Stage),
    (∀ n, stage.possible r = true ↔ ∃ s, Bound r restore stage s ∧ s.turns = n) ∧
    ∀ s, Bound r restore stage s → Seen r restore stage s

end MVCC.EarlyCalls
