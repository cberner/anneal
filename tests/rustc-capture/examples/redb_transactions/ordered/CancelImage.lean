-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UndoImage
import LiveDriver

namespace MVCC.CancelImage
open Writers CancelRun Reclaim Isolation PublicMap
open GuardOps (State)

def input (why : Cause) (q : UndoImage.Request) : Cancellation.Input :=
  ⟨why, q.io, q.change⟩

structure Calls (M : Type) where
  outer : TagImage.Invocation M
  exit : TagImage.Invocation M
  undo : Option (UndoImage.Calls M)

variable {M : Type}

-- Only an implicit drop can stop before abort_inner. Explicit and
-- forced abort drop the already completed transaction instead.
def Undo (old : Bool) (why : Cause) (q : UndoImage.Request) :
    Option (UndoImage.Calls M) → Prop
  | none => CancelCalls.skip (input why q) = true
  | some i => CancelCalls.skip (input why q) = false ∧ UndoImage.Started i old q

structure Started (i : Calls M) (leak : Leak) (old : Bool)
    (why : Cause) (q : UndoImage.Request) : Prop where
  call : TagImage.Accepts i.outer (enter leak (input why q))
  exit : TagImage.Accepts i.exit (exit (input why q))
  undo : Undo old why q i.undo

def Done (old : Bool) (why : Cause) (q : UndoImage.Request) (ps : List Nat) :
    Option (UndoImage.Calls M) → Option UndoCalls.Stack → Prop
  | none, none => CancelCalls.skip (input why q) = true
  | some i, some s => UndoImage.Applied i old q ps s
  | _, _ => False

structure Applied (i : Calls M) (leak : Leak) (old : Bool) (why : Cause)
    (q : UndoImage.Request) (ps : List Nat) (z : CancelCalls.Stack) : Prop where
  call : TagImage.Bound i.outer (enter leak (input why q)) z.outer
  exit : TagImage.Bound i.exit (exit (input why q)) z.exit
  done : Done old why q ps i.undo z.undo
  bound : CancelCalls.Bound leak old ps (input why q) z
  seen : CancelCalls.Seen leak old ps (input why q) z

-- The caller provides the open draft, intervening private effects,
-- take order and physical rollback. The return records are derived.
structure Job where
  writer : Draft Rows
  work : Work
  alloc : MemoryOps.State
  order : List Nat

def Job.attach (a : Job) (z : CancelCalls.Stack) : CancelLive.Input :=
  ⟨a.writer, a.work, a.alloc, a.order, z⟩

structure Services (f : File) (x : State) (s : ServiceOps.State) (a : Job)
    (r : Cancellation.Input) (t : MemoryOps.State) : Prop where
  live : x.active a.writer
  before : MemoryOps.Run (api f).config x.work s.alloc a.work a.alloc
  unwind : RollbackOps.Unwind a.work a.alloc r a.order t

def recorded (x : State) (s : ServiceOps.State) (a : Job) (r : Cancellation.Input)
    (t : MemoryOps.State) (z : CancelCalls.Stack) : LiveDriver.Item :=
  ⟨x, s, .cancel (a.attach z) r, (a.attach z).endAt x r, { s with alloc := t }⟩

def Law :=
  (∀ leak old why q, ∃ i : Calls TagImage.Memory, Started i leak old why q) ∧
  ∀ M (i : Calls M) leak old why q, Started i leak old why q →
    (∀ ps, ∃ z, Applied i leak old why q ps z) ∧
    (∀ other, Started i leak old why other → input why other = input why q) ∧
    ∀ f x s a t, LiveDriver.Ready f x s → x.db.leak = leak → x.db.repair = old →
      Services f x s a (input why q) t →
      ∃ z, Applied i leak old why q a.order z ∧
        LiveDriver.Invoke f x s ((a.attach z).endAt x (input why q))
          { s with alloc := t } (.cancel (a.attach z) (input why q)) ∧
        LiveDriver.Checked f (recorded x s a (input why q) t z)

end MVCC.CancelImage
