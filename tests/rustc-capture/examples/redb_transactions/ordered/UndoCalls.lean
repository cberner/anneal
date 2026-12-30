-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RollFrames
import WriterAbort

namespace MVCC.UndoCalls
open TypedCalls MirEvidenceFinishMir WriterAbort

structure Drain where
  pages : Call
  growth : Call

structure Stack where
  check : Call
  work : Call
  repair : Call
  drain : Option Drain

def latch (io : Bool) := if io then [1, 0] else [0]
def rollback (io : Bool) (resize : Option Bool) := if io then [1] else [0, Slots.bit (resize.getD false)]
def adjust : Option Bool → List Nat
  | none => [0]
  | some failed => [1, Slots.bit failed]

def flag (old io : Bool) (resize : Option Bool) :=
  if io || resize.getD false then [0] else [1, Slots.bit old]

-- A storage failure leaves the private pages for recovery. A resize
-- failure happens after taking the private set and releasing it.
def Drained (ps : List Nat) (resize : Option Bool) : Bool → Option Drain → Prop
  | true, none => True
  | false, some d => RollFrames.Bound ps d.pages ∧ Uses body_rollGrowth (adjust resize) d.growth
  | _, _ => False

structure Bound (old io : Bool) (resize : Option Bool) (ps : List Nat) (s : Stack) : Prop where
  check : Uses body_checkLatch (latch io) s.check
  work : Uses body_rollback (rollback io resize) s.work
  repair : Uses body_repair (flag old io resize) s.repair
  drain : Drained ps resize io s.drain

def more : Option Drain → List Op
  | none => []
  | some d => d.growth.events.flatMap (operations [])

def ops (s : Stack) :=
  let work := s.work.events.flatMap (operations (more s.drain))
  s.repair.events.flatMap (operations work)

def read (t : Call) :=
  match t.events.getLast? with
  | some (.returned (.op "core::prelude::v1::Err" _)) => some true
  | some (.returned (.op "core::prelude::v1::Ok" _)) => some false
  | _ => none

def Freed (ps : List Nat) (resize : Option Bool) : Bool → Option Drain → Prop
  | true, none => True
  | false, some d =>
    RollFrames.Seen ps d.pages ∧ Flow.reply d.growth.events = some (resize.getD false)
  | _, _ => False

structure Seen (old io : Bool) (resize : Option Bool) (ps : List Nat) (s : Stack) : Prop where
  checked : read s.check = some io
  spent : Freed ps resize io s.drain
  failed : Flow.reply s.work.events = some (io || resize.getD false)
  effects : undo old io resize = some (ops s)

def Law :=
  ∀ old io resize ps, (∃ s, Bound old io resize ps s) ∧
    ∀ s, Bound old io resize ps s → Seen old io resize ps s

end MVCC.UndoCalls
