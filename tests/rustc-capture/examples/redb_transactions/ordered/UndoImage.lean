-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TagImage
import UndoRun

namespace MVCC.UndoImage
open UndoRun

-- Storage may already have failed before rollback. A failure of the
-- resize itself is observable only after draining the private pages,
-- and only when the original file was shorter.
structure Request where
  io : Bool
  current : Nat
  original : Nat
  failed : Bool

def Request.change (q : Request) :=
  if q.io then none else resize q.current q.original q.failed

def Request.growth (q : Request) := UndoRun.growth q.current q.original q.failed

structure Calls (M : Type) where
  check : TagImage.Invocation M
  work : TagImage.Invocation M
  repair : TagImage.Invocation M
  growth : Option (TagImage.Invocation M)

variable {M : Type}

def Drain (q : Request) : Option (TagImage.Invocation M) → Prop
  | none => q.io = true
  | some call => q.io = false ∧ TagImage.Accepts call q.growth

structure Started (i : Calls M) (old : Bool) (q : Request) : Prop where
  check : TagImage.Accepts i.check (checkLatch q.io)
  work : TagImage.Accepts i.work (work q.io (q.change.getD false))
  repair : TagImage.Accepts i.repair (repair old (q.io || q.change.getD false))
  drain : Drain q i.growth

def Drained (q : Request) (ps : List Nat) :
    Option (TagImage.Invocation M) → Option UndoCalls.Drain → Prop
  | none, none => q.io = true
  | some call, some d =>
    q.io = false ∧ RollFrames.Seen ps d.pages ∧ TagImage.Bound call q.growth d.growth
  | _, _ => False

structure Applied (i : Calls M) (old : Bool) (q : Request) (ps : List Nat)
    (s : UndoCalls.Stack) : Prop where
  bound : UndoCalls.Bound old q.io q.change ps s
  seen : UndoCalls.Seen old q.io q.change ps s
  check : TagImage.Bound i.check (checkLatch q.io) s.check
  work : TagImage.Bound i.work (work q.io (q.change.getD false)) s.work
  repair : TagImage.Bound i.repair (repair old (q.io || q.change.getD false)) s.repair
  drain : Drained q ps i.growth s.drain

-- The allocator supplies the actual take order. Every call of free
-- in this rollback uses one element of that order. A fresh record
-- for different lengths must still have the same observed resize.
def Law :=
  (∀ old q, ∃ i : Calls TagImage.Memory, Started i old q) ∧
  ∀ M (i : Calls M) old q, Started i old q →
    (∀ ps, (∃ s, Applied i old q ps s) ∧
      ∀ s, UndoCalls.Bound old q.io q.change ps s → Applied i old q ps s) ∧
    ∀ other, Started i old other → other.io = q.io ∧ other.change = q.change

end MVCC.UndoImage
