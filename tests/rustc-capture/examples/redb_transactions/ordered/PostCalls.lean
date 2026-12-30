-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeferredCalls
import PostFailure

namespace MVCC.PostCalls
open TypedCalls Outcome ReturnCode MirEvidencePublishMir

-- The epilogue can return without a memory call, after a failed
-- barrier, or after registering another transaction. Keep the
-- barrier and its optional registration together.
structure Commit where
  barrier : Call
  register : Option Call

structure Stack where
  worker : PostFrames.Stack
  memory : Option Commit

def afterJob : Job → After
  | .flush => .flush
  | .store => .store
  | .checksum => .checksum
  | .save _ true _ _ => .barrier
  | .save _ false _ pin => .registered pin.failed

def registration (io : Bool) (pin : Pin) : Deferred :=
  if io then .io else .register pin

def Save : Job → Option Commit → Prop
  | .save _ io stored pin, some t =>
    Uses body_barrier [Slots.bit io] t.barrier ∧
      DeferredCalls.PinCall stored (registration io pin) t.register
  | .flush, none | .store, none | .checksum, none => True
  | _, _ => False

-- On error, the caller has no list of processed ids to return.
-- Use the callback service's actual prefix of released pages.
def pages (released : List Nat) : Sweep → List Nat
  | .extract _ => released
  | .freed _ p ps _ => p :: ps
  | _ => []

def Bound (released : List Nat) : Sweep → Option Stack → Prop
  | .off, none => True
  | .extract b, some s => PostFailure.Bound b released s.worker ∧ s.memory = none
  | .empty b, some s => PostFrames.Bound b [] [1] s.worker ∧ s.memory = none
  | .freed b p ps job, some s =>
    PostFrames.Bound b (p :: ps) (afterJob job).ds s.worker ∧ Save job s.memory
  | _, _ => False

def Saved : Job → Option Commit → Prop
  | .save system io stored pin, some t =>
    (∀ (M : Type) (h : Header M) (v : Version M),
      let w := Writers.extra v system
      HeaderFrames.ResultOf h w t.barrier (HeaderFrames.deferred h w io)) ∧
      DeferredCalls.Registration stored (registration io pin) t.register
  | .flush, none | .store, none | .checksum, none => True
  | _, _ => False

def report : Sweep → Option Report
  | .off => none
  | .extract _ => some before
  | .empty _ => some ⟨none, false, false, false⟩
  | .freed _ _ _ job => some (afterJob job).report

def read : Option Stack → Option (Option Report)
  | none => some none
  | some s => (inspect s.worker.events).map some

def response (sweep : Sweep) := (report sweep).map Report.failed

def Seen (released : List Nat) (sweep : Sweep) (stack : Option Stack) :=
  read stack = some (report sweep) ∧
  match stack with
  | none => sweep = .off
  | some s =>
    s.worker.calls.map PostFrames.Visit.page = pages released sweep ∧
    (∀ v, v ∈ s.worker.calls → PostFrames.Fired v) ∧
    match sweep with
    | .freed _ _ _ job => Saved job s.memory
    | _ => s.memory = none

def Law :=
  ∀ released sweep, (∃ s, Bound released sweep s) ∧
    ∀ s, Bound released sweep s → Seen released sweep s

end MVCC.PostCalls
