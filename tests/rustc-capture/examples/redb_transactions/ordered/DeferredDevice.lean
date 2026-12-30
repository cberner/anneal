-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeferredTurns
import DeviceCall
import TagRun

namespace MVCC.DeferredDevice
open TagRun ControllerPath ReturnCode DeferredTurns MirEvidenceCommitMir

-- Inputs at three fallible service calls, in order. A later reply
-- has no effect if the caller already returned.
structure Replies where
  barrier : Bool
  lookup : Bool
  register : Bool

def Replies.late (r : Replies) : Late :=
  if r.barrier then .barrier
  else if r.lookup then .lookup
  else if r.register then .register
  else .ok

structure State where
  tags : TagRun.State
  source : List Nat
  pushed : List Nat
  drain : List Nat
  freed : List Nat

def nextPage : List Nat → Cell
  | [] => .variant 0
  | p :: _ => .item (.scalar p)

def reply (r : Replies) (s : State) : Nat → Cell
  | 3 | 10 | 15 | 21 | 34 | 40 | 43 => .result false
  | 27 => nextPage s.source
  | 55 => .result r.barrier
  | 68 => .result r.lookup
  | 71 => .result r.register
  | 80 => nextPage s.drain
  | 85 => .scalar 1
  | _ => .plain

-- Observe the actual second argument of push and free. Only the
-- system-table callback can extend the vector between the loops.
def calls (added : List Nat) (s : State) : Nat → List MirView.Input → Option State
  | 27, [_] => some { s with source := s.source.tail }
  | 29, [_, a] => do
    let p ← scalar s.tags a
    some { s with pushed := p :: s.pushed }
  | 34, _ => some { s with drain := s.pushed.reverse ++ added }
  | 80, [_] => some { s with drain := s.drain.tail }
  | 85, [_, a, _] => do
    let p ← scalar s.tags a
    some { s with freed := p :: s.freed }
  | 27, _ | 29, _ | 80, _ | 85, _ => none
  | _, _ => some s

def step (added : List Nat) (r : Replies) (pc : Nat) (op : Instruction)
    (s : State) : Option State := do
  let tags ← TagRun.step ⟨blank, reply r s⟩ pc op s.tags
  let t ← match op with
    | .edge (.call _ args _ _) => calls added s pc args
    | _ => some s
  some { t with tags }

def device (added : List Nat) (r : Replies) : MirEval.Device State :=
  ⟨fun s => scalar s.tags, step added r⟩

def initial (ps : List Nat) (data : Bool) : State :=
  ⟨start ⟨put blank 4 (.scalar (digit data)), blank⟩, ps, [], [], []⟩

def Completed (b : Batch) (late : Late) (s : State) :=
  s.tags.locals 0 = .result late.failed ∧ s.source = [] ∧
  s.pushed.reverse = b.initial ∧
  s.drain = (if late.failed then b.pages else []) ∧
  s.freed.reverse = (if late.failed then [] else b.pages)

def request (b : Batch) (data : Bool) (r : Replies) : DeviceCall.Request State :=
  ⟨body_volatileCommit, CommitMir.volatileCommit, device b.added r,
    initial b.initial data, path b data r.late, Completed b r.late⟩

-- The iterator replies and successful free_if_unpersisted calls
-- are services. The caller determines iteration, arguments, branch
-- choices and the final Result, for vectors of any finite length.
def Law := ∀ b data r, DeviceCall.Valid (request b data r)

end MVCC.DeferredDevice
