-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PostFrames
import ClaimDevice

namespace MVCC.AfterRelease
open TagRun ControllerPath DeviceCall ClaimDevice
open MirEvidenceCommitMir

-- Field zero of the closure is the exclusive borrow of local 22
-- in the worker. Observe the indirect store before the allocator
-- call, independently of the flag used when resuming the worker.
def closure := Cell.fields (put blank 0 (.guard 22))

def initial (p : Nat) : ClaimDevice.State :=
  ⟨start ⟨put (put blank 1 closure) 2 (.scalar p), blank⟩, []⟩

def step (pc : Nat) (op : Instruction) (s : ClaimDevice.State) : Option ClaimDevice.State :=
  match op with
  | .statement (.assign ⟨i, [.deref]⟩ e) =>
    match s.tags.locals i, evaluate s.tags.locals e, s.calls with
    | .guard 22, .scalar 1, [] =>
      some { s with tags := { s.tags with stores := (1, 0, .scalar 1) :: s.tags.stores } }
    | _, _, _ => none
  | _ => ClaimDevice.step blank pc op s

def device : MirEval.Device ClaimDevice.State := ⟨fun s => scalar s.tags, step⟩

def Recorded (p : Nat) (s : ClaimDevice.State) :=
  s.tags.stores = [(1, 0, .scalar 1)] ∧
  s.calls = [(8, [.plain, .scalar p, .plain]), (7, [])] ∧ s.tags.drops = [17]

def request (p : Nat) : Request ClaimDevice.State :=
  ⟨body_afterRelease, CommitMir.afterRelease, device, initial p, [0], Recorded p⟩

abbrev Call (M : Type) := Invocation M ClaimDevice.State

variable {M : Type}

inductive Batch : List (Call M) → List Nat → Prop where
  | nil : Batch [] []
  | next {i p rest pages} (head : Started (request p) i) (tail : Batch rest pages) :
    Batch (i :: rest) (p :: pages)

inductive Fired : List (Call M) → List PostFrames.Visit → Prop where
  | nil : Fired [] []
  | next {i v rest visits} (head : Bound (request v.page) i v.call)
      (tail : Fired rest visits) : Fired (i :: rest) (v :: visits)

def Law :=
  (∀ p, Valid (request p)) ∧
  (∀ ps, ∃ xs : List (Sample ClaimDevice.State), Batch xs ps) ∧
  ∀ M (xs : List (Call M)) ps, Batch xs ps →
    (∀ qs, Batch xs qs → qs = ps) ∧
    ∀ vs : List PostFrames.Visit, vs.map PostFrames.Visit.page = ps →
      (∀ v, v ∈ vs → TypedCalls.Uses body_afterRelease [0] v.call) → Fired xs vs

end MVCC.AfterRelease
