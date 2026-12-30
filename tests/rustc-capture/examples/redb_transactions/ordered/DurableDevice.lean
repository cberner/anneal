-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeferredDevice
import DurableTurns

namespace MVCC.DurableDevice
open TagRun ControllerPath ReturnCode DurableTurns MirEvidenceCommitMir

structure Replies where
  quick : Bool
  damaged : Bool
  io : Bool
  -- In ExclusiveWriter mode only the configured comparison decides
  -- whether the epilogue will run after a successful memory call.
  post : Option Bool

def Replies.repair (r : Replies) := policy r.quick r.damaged

structure State where
  tags : TagRun.State
  rows : QueueIndex.Vectors
  stored : QueueIndex.Vectors
  direct : List Nat
  freed : List Nat

def row : QueueIndex.Vectors → Cell
  | [] => .variant 0
  | (i, ps) :: _ => .item (.fields (put (put blank 0 (.scalar i)) 1 (.vector ps)))

def reply (r : Replies) (s : State) : Nat → Cell
  | 4 => row s.rows
  | 7 | 15 | 24 | 31 | 137 | 138 | 46 | 139 | 62 | 69 | 87 => .result false
  | 59 => .scalar (digit r.damaged)
  | 76 => .result r.io
  | 93 => DeferredDevice.nextPage s.direct
  | 103 => .scalar (digit r.post.isSome)
  | 107 => .scalar 0
  | 110 => .result (r.post.getD false)
  | _ => .plain

-- Record both fields at the store call. A matching number of next
-- calls alone would lose the association between id and vector.
def calls (s : State) : Nat → List MirView.Input → Option State
  | 4, [_] => some { s with rows := s.rows.tail }
  | 7, [_, i, ps] =>
    match operand s.tags.locals i, operand s.tags.locals ps with
    | .scalar n, .vector xs => some { s with stored := (n, xs) :: s.stored }
    | _, _ => none
  | 93, [_] => some { s with direct := s.direct.tail }
  | 97, [_, a, _] => do
    let p ← scalar s.tags a
    some { s with freed := p :: s.freed }
  | 4, _ | 7, _ | 93, _ | 97, _ => none
  | _, _ => some s

def step (r : Replies) (pc : Nat) (op : Instruction) (s : State) : Option State := do
  let tags ← TagRun.step ⟨blank, reply r s⟩ pc op s.tags
  let t ← match op with
    | .edge (.call _ args _ _) => calls s pc args
    | _ => some s
  some { t with tags }

def device (r : Replies) : MirEval.Device State :=
  ⟨fun s => scalar s.tags, step r⟩

def writer (quick : Bool) := Cell.fields (put blank 13 (.scalar (digit quick)))

def initial (b : Batch) (r : Replies) : State :=
  ⟨start ⟨put blank 1 (writer r.quick), blank⟩, b.pending, [], b.direct, []⟩

def Completed (b : Batch) (r : Replies) (s : State) :=
  s.tags.locals 0 = .result (r.io || r.post.getD false) ∧ s.rows = [] ∧
  s.stored.reverse = b.pending ∧ s.direct = (if r.io then b.direct else []) ∧
  s.freed.reverse = (if r.io then [] else b.direct)

def request (b : Batch) (r : Replies) : DeviceCall.Request State :=
  ⟨body_durableCommit, CommitMir.durableCommit, device r, initial b r,
    path b r.repair r.io r.post, Completed b r⟩

-- As with the deferred worker, the service supplies iterator data
-- and method replies. The caller must forward each yielded value
-- and derive the exit, including an error after a successful drain.
def Law := ∀ b r, DeviceCall.Valid (request b r)

end MVCC.DurableDevice
