-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ControllerRun
import WriterCalls
import Outcome

namespace MVCC.WriterMemory
open Flow MirEvidencePublishMir

variable {M : Type}

-- Only releasing the state mutex lets a reader observe a pair. The
-- staging slot may *already* be the latest one (consecutive deferred
-- commits). The durable path can rotate a private clone without ever
-- publishing it. Keep all three objects separate until the unlock.
inductive Guard where
  | idle
  | writing
  | copied
  | installed
  | staging
  | staged
  | ready

structure State (M : Type) where
  buffers : Publication.Buffers M
  exposed : Header M
  guard : Guard
  releases : List Durability

def initialState (h : Header M) : State M := ⟨⟨h, h⟩, h, .idle, []⟩

def release (s : State M) (mode : Durability) :=
  State.mk s.buffers s.buffers.localState .idle (s.releases ++ [mode])

-- The storage flush and even a successful header swap affect no
-- reader directly. Require the two stores to be in one locked region,
-- followed by a drop of that very guard. The implicit and explicit
-- drops in MIR have different forms.
def step (v : Version M) (s : State M) (e : Event) : Option (State M) :=
  let t := { s with buffers := Publication.applyEvent v s.buffers e }
  match s.guard, e with
  | .idle, .call 113 _ [.field (.input 1) 2] => some { t with guard := .writing }
  | .writing, .store (.field (.result 119) 0) (.result 26) =>
    some { t with guard := .copied }
  | .copied, .store (.field (.result 121) 2) (.lit 0) =>
    some { t with guard := .installed }
  | .installed, .call 122 "core::mem::drop" [.result 114] =>
    some (release t .immediate)
  | .idle, .call 15 _ [.field (.input 1) 2] => some { t with guard := .staging }
  | .staging, .call 18 _ [.field (.result 17) 0, .input 4, .input 2, .input 3] =>
    some { t with guard := .staged }
  | .staged, .store (.field (.result 19) 2) (.lit 1) =>
    some { t with guard := .ready }
  | .ready, .drop (.result 16) => some (release t .deferred)
  | .idle, .call 34 _ _ | .idle, .call 56 _ _
  | .idle, .store (.field (.result 26) 2) (.input 5)
  | .idle, .store (.field (.result 26) 3) (.result 57) => some t
  | _, _ => none

-- Keep every store, not just the stores expected on success. The old
-- state lock at the start of commit is read only for these fields.
def relevant : Event → Bool
  | .call 113 _ _ | .call 122 _ _ | .call 34 _ _ | .call 56 _ _
  | .call 15 _ _ | .call 18 _ [.field (.result 17) 0, _, _, _]
  | .drop (.result 16) | .store _ _ => true
  | _ => false

structure Result (M : Type) where
  header : Header M
  releases : List Durability
  error : Bool

def observe (s : State M) (failed : Bool) : Option (Result M) :=
  match s.guard with
  | .idle => some ⟨s.exposed, s.releases, failed⟩
  | _ => none

def applyLog (h : Header M) (v : Version M) (log : List Event) :=
  (MirView.trace body_stage []).bind fun fields =>
    let stored := fields.foldl (Publication.writePart v) (h.slots (!h.primary))
    MirView.fold (step stored) (initialState h) (log.filter relevant)

def execute (h : Header M) (v : Version M) (b : MirView.Body) (ds : List Nat) :=
  (MirView.trace b ds).bind fun log =>
    (reply log).bind fun failed =>
      (applyLog h v log).bind fun s => observe s failed

def primary (h : Header M) (v : Version M) (cfg : Outcome.Policy) (quick : Bool) :=
  execute h v body_publish
    (Publication.choices cfg.shrink (quick || cfg.two) cfg.shrunk ++ [1])

def secondary (h : Header M) (v : Version M) (failed : Bool) :=
  execute h v body_barrier [Slots.bit failed]

def rejected (h : Header M) (v : Version M) (e : Publication.Error) (two : Bool) :=
  execute h v body_publish (Publication.failurePath two e)

-- The prefix ends after every fallible operation including resize.
-- No caller can acquire an intermediate id/root pair at this point.
def Before (h : Header M) (v : Version M) (cfg : Outcome.Policy) (two : Bool) :=
  let ds := Publication.choices cfg.shrink two cfg.shrunk
  let log := Publication.ready cfg.shrink two cfg.shrunk
  MirView.Returns body_publish (ds ++ [1]) (log ++ Publication.activate) ∧
  (applyLog h v log).map (fun s => (s.exposed, s.releases)) = some (h, [])

def Law :=
  ∀ (M : Type) (h : Header M) (v : Version M),
    secondary h v false = some ⟨publish h v .deferred, [.deferred], false⟩ ∧
    secondary h v true = some ⟨h, [], true⟩ ∧
    (∀ e two, rejected h v e two = some ⟨h, [], true⟩) ∧
    ∀ cfg quick, Before h v cfg (quick || cfg.two) ∧
      primary h v cfg quick = some ⟨publish h v .immediate, [.immediate], false⟩

end MVCC.WriterMemory
