-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeviceCall
import ReaderRun

namespace MVCC.SaveGuard
open ControllerPath DeviceCall MirEvidenceSaveMir
open TagRun (Cell)

-- Follow the reference option through a transfer and both drops.
-- The tracker service removes the name. Only the guard can ask it
-- to release a read reference.
inductive Event where
  | take (before : Nat)
  | discard (before : Nat)
  | give (before : Nat)
  | owns (present : Nat)
  | forget (name : Nat)
  | decrement

structure State where
  frame : TagRun.State
  events : List Event

def State.put (s : State) (i : Nat) (x : Cell) : State :=
  { s with frame := { s.frame with writes := (i, x) :: s.frame.writes } }

def State.note (s : State) (e : Event) := { s with events := e :: s.events }

def localArg (a : Cell) : TagRun.Inputs := ⟨TagRun.put TagRun.blank 1 a, TagRun.blank⟩

def start (a : Cell) : State := ⟨TagRun.start (localArg a), []⟩

def receiver (name : Nat) (g : Cell) : Cell :=
  .fields (TagRun.put (TagRun.put TagRun.blank 1 (.scalar name)) 3 g)

def field (s : State) :=
  match s.frame.locals 1 with
  | .fields get => get 3
  | _ => .plain

def service (s : State) (i : Nat) : String → List Cell → Option State
  | "core::option::Option::<T>::take", [.variant b] =>
    some (((s.put 1 (.guard 0)).put i (.variant b)).note (.take b))
  | "core::mem::drop", [.variant b] =>
    some ((s.put i .plain).note (.discard b))
  | "db::TransactionGuard::release_to_database", [.guard b] => do
    let frame ← TagRun.save s.frame 1 3 (.guard 0)
    some (({ s with frame }.put i .plain).note (.give b))
  | "core::option::Option::<T>::is_some", [.variant b] => some (s.put i (.scalar b))
  | "db::TransactionGuard::owns_reference", [.guard b] =>
    some ((s.put i (.scalar b)).note (.owns b))
  | "db::TransactionGuard::tracker", [.guard 1] => some (s.put i .plain)
  | "core::ops::Deref::deref", [_] => some (s.put i .plain)
  | "transaction_tracker::TransactionTracker::remove_savepoint_registration",
      [_, .scalar name] => some ((s.put i .plain).note (.forget name))
  | "transaction_tracker::TransactionTracker::deallocate_read_transaction", [_, _, _] =>
    some ((s.put i .plain).note .decrement)
  | _, _ => none

def step (pc : Nat) (op : Instruction) (s : State) : Option State :=
  match op with
  | .edge (.call f args i _) =>
    service s i f.path (args.map (TagRun.operand s.frame.locals))
  | _ => (TagRun.step (localArg .plain) pc op s.frame).map fun y => { s with frame := y }

def device : MirEval.Device State := ⟨fun s => TagRun.scalar s.frame, step⟩

def transfer : Request State :=
  ⟨body_transfer, SaveMir.transfer, device, start (.guard 1), [0],
   fun s => s.frame.locals 1 = .guard 0 ∧ s.events.reverse = [.take 1, .discard 1]⟩

def persist (name : Nat) : Request State :=
  ⟨body_setPersistent, SaveMir.setPersistent, device, start (receiver name (.guard 1)), [],
   fun s => field s = .guard 0 ∧ s.events = [.give 1]⟩

def owns (b : Bool) : Request State :=
  let k := Slots.bit b
  ⟨body_ownsPin, SaveMir.ownsPin, device, start (.guard k), [0, k],
   fun s => s.frame.locals 0 = .scalar k⟩

def handle (name : Nat) (b : Bool) : Request State :=
  let k := Slots.bit b
  ⟨body_saveDrop, SaveMir.saveDrop, device, start (receiver name (.guard k)), [k],
   fun s => field s = .guard k ∧
     s.events.reverse = if b then [.owns 1, .forget name] else [.owns 0]⟩

def guard (b : Bool) : Request State :=
  let k := Slots.bit b
  ⟨MirEvidenceTxReadMir.body_guardDrop, TxReadMir.guardDrop, device, start (.guard k), [0, k],
   fun s => s.events = if b then [.decrement] else []⟩

def Law :=
  Valid transfer ∧
  ∀ name, Valid (persist name) ∧ ∀ b, Valid (owns b) ∧ Valid (handle name b) ∧ Valid (guard b)

end MVCC.SaveGuard
