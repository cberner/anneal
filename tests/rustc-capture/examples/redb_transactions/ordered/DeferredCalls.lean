-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HeaderFrames
import DeferredTurns
import WriterPins
import SubmitRun

namespace MVCC.DeferredCalls
open TypedCalls Outcome ReturnCode
open MirEvidencePublishMir MirEvidenceCommitMir

-- The submitting client supplies the call records, not an End or a
-- success flag. The absence of a registration means either the barrier
-- or the subsequent id lookup failed. Distinguish them on the actual
-- memory branch. Recheck the registration's work argument separately.
structure Stack where
  submit : SubmitCalls.Stack
  deferred : Call
  barrier : Call
  pin : Option Call

def decode (s : Stack) : Option Deferred :=
  match s.barrier.path, s.pin with
  | [1], none => some .io
  | [0], none => some .lookup
  | [0], some t =>
    match t.path with
    | [1] => some (.register .lock)
    | [0, 1] => some (.register .add)
    | [0, 0, 1, _] => some (.register .done)
    | _ => none
  | _, _ => none

def io : Deferred → Bool
  | .io => true
  | _ => false

def branch : Deferred → Late
  | .io => .barrier
  | .lookup => .lookup
  | .register p => if p.failed then .register else .ok

def route (r : Deferred) := SubmitCalls.Route.worker .deferred (branch r).failed

def PinCall (more : Bool) : Deferred → Option Call → Prop
  | .register p, some t => Uses body_register (WriterPins.choices more p) t
  | .io, none | .lookup, none => True
  | _, _ => False

-- Match the complete deferred path to the ledger's batch. The
-- worker follows each supplied iterator reply through exhaustion.
-- The service supplies the nested operations and their ABI.
structure Bound (batch : DeferredTurns.Batch) (quick restore : Bool) (saved : Stored) (s : Stack) (r : Deferred) : Prop where
  memory : Uses body_barrier [Slots.bit (io r)] s.barrier
  registration : PinCall saved.more r s.pin
  data : Uses body_volatileCommit
    (DeferredTurns.path batch saved.data (branch r)) s.deferred
  submit : SubmitCalls.Bound quick restore (route r) s.submit

def Accepted (batch : DeferredTurns.Batch) (quick restore : Bool) (saved : Stored) (s : Stack) :=
  ∃ r, Bound batch quick restore saved s r

def Registration (more : Bool) : Deferred → Option Call → Prop
  | .register p, some t => p.log more = some t.events ∧ Flow.reply t.events = some p.failed
  | .io, none | .lookup, none => True
  | _, _ => False

structure Seen (batch : DeferredTurns.Batch) (quick restore : Bool) (saved : Stored) (s : Stack) (r : Deferred) : Prop where
  decoded : decode s = some r
  memory : ∀ (M : Type) (h : Header M) (v : Version M),
    HeaderFrames.ResultOf h v s.barrier (HeaderFrames.deferred h v (io r))
  pin : Registration saved.more r s.pin
  worker : DeferredTurns.Calls batch saved.data (branch r) s.deferred
  returned : inspect s.deferred.events =
    some ⟨some .deferred, false, false, (branch r).failed⟩
  submit : SubmitCalls.Seen quick restore (route r) s.submit
  dispatch : SubmitRun.Selected quick restore (route r) s.submit

def Law :=
  ∀ batch quick restore saved r,
    (∃ s, Bound batch quick restore saved s r) ∧
    ∀ s, Bound batch quick restore saved s r → Seen batch quick restore saved s r

end MVCC.DeferredCalls
