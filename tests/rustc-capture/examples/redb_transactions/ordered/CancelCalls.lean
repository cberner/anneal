-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UndoCalls

namespace MVCC.CancelCalls
open TypedCalls Writers MirEvidenceFinishMir

def failed (r : Cancellation.Input) := r.io || r.resize.getD false

def body : Cause → MirView.Body
  | .explicitAbort => body_abort
  | .poisoned => body_checkedCommit
  | .implicitDrop => body_dropTx

def path (leak : Leak) (r : Cancellation.Input) :=
  let no := Slots.bit (failed r)
  match r.cause with
  | .explicitAbort => []
  | .poisoned =>
    match leak with
    | .openTable => [0, 0, no]
    | _ => [1, no]
  | .implicitDrop => if r.io then [0, 0, 1] else [0, 0, 0, no]

def skip (r : Cancellation.Input) :=
  match r.cause with
  | .implicitDrop => r.io
  | _ => false

-- Explicit abort and forced abort drop a completed transaction.
-- Only an implicit drop tests storage before entering abort_inner.
structure Stack where
  outer : Call
  exit : Call
  undo : Option UndoCalls.Stack

def Exit (r : Cancellation.Input) (t : Call) :=
  match r.cause with
  | .implicitDrop => Uses body_checkLatch (UndoCalls.latch r.io) t
  | _ => Uses body_dropTx [1] t

def Undo (old : Bool) (pages : List Nat) (r : Cancellation.Input)
    (u : Option UndoCalls.Stack) :=
  match skip r, u with
  | true, none => True
  | false, some z => UndoCalls.Bound old r.io r.resize pages z
  | _, _ => False

structure Bound (leak : Leak) (old : Bool) (pages : List Nat)
    (r : Cancellation.Input) (s : Stack) : Prop where
  outer : Uses (body r.cause) (path leak r) s.outer
  exit : Exit r s.exit
  undo : Undo old pages r s.undo

def Checked (r : Cancellation.Input) (t : Call) :=
  match r.cause with
  | .implicitDrop => UndoCalls.read t = some r.io
  | _ => t.events.flatMap (WriterAbort.operations []) = [WriterAbort.Op.saves]

def Rolled (old : Bool) (pages : List Nat) (r : Cancellation.Input)
    (u : Option UndoCalls.Stack) :=
  match skip r, u with
  | true, none => True
  | false, some z => UndoCalls.Seen old r.io r.resize pages z
  | _, _ => False

-- Splice the cleanup and undo sublogs at the caller's drop and
-- abort_inner call. An implicit drop has its own cleanup inline.
def ops (s : Stack) (cause : Cause) :=
  let inner := (s.undo.map UndoCalls.ops).getD []
  match cause with
  | .implicitDrop => s.outer.events.flatMap (WriterAbort.operations inner)
  | _ => s.outer.events.flatMap (WriterAbort.expand inner
      (s.exit.events.flatMap (WriterAbort.operations [])))

structure Seen (leak : Leak) (old : Bool) (pages : List Nat)
    (r : Cancellation.Input) (s : Stack) : Prop where
  outer : WriterAbort.outer leak r = some s.outer.events
  returned : Cancellation.returned (failed r) s.outer.events = some r.returns
  exit : Checked r s.exit
  undo : Rolled old pages r s.undo
  effects : ∀ created,
    WriterAbort.execute (WriterAbort.start old created pages) (ops s r.cause) =
      some (WriterAbort.after old created pages r)

def Law :=
  ∀ leak old pages r, (∃ s, Bound leak old pages r s) ∧
    ∀ s, Bound leak old pages r s → Seen leak old pages r s

end MVCC.CancelCalls
