-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReplayDevice

namespace MVCC.DecrementRun
open MirEvidenceTxReadMir TypedCalls ReaderFrames
open ControllerPath (Instruction Run decisions)

-- The map projection at the id supplied to get_mut. A zero count
-- exists between the store and the remove. It must never be confused
-- with an absent id or with the condition for dropping an active lock.
structure State where
  entry : Option Nat
  found : Option (Option Nat)
  cell : Option Nat
  pair : Option (Nat × Bool)
  stored : Bool
  saved : Option Nat
  zero : Option Bool
  removed : Bool

def start (entry : Option Nat) : State :=
  ⟨entry, none, none, none, false, none, none, false⟩

def initialState (n : Nat) := start (some (n + 1))

def scalar (s : State) : MirView.Input → Option Nat
  | .move ⟨8, [.field 1 _]⟩ => s.pair.map fun p => Slots.bit p.2
  | .move ⟨9, []⟩ => s.zero.map Slots.bit
  | _ => none

-- An absent entry cannot unwrap. Subtracting from zero fails the
-- captured assertion before the write. Only the overflow flag is
-- observed on that path. Representable counts are a service premise.
def step (s : State) : Instruction → Option State
  | .edge (.call ⟨"alloc::collections::BTreeMap::<K, V, A>::get_mut", _⟩
      [.move ⟨5, []⟩, .move ⟨6, []⟩] 4 _) => some { s with found := some s.entry }
  | .edge (.call ⟨"core::option::Option::<T>::unwrap", _⟩ [.move ⟨4, []⟩] 3 _) =>
    s.found.join.map fun n => { s with cell := some n }
  | .statement (.assign ⟨8, []⟩
      (.binary "SubWithOverflow" (.copy ⟨3, [.deref]⟩) (.scalar _ 1))) =>
    s.cell.map fun n => { s with pair := some (n - 1, n == 0) }
  | .statement (.assign ⟨3, [.deref]⟩ (.use (.move ⟨8, [.field 0 _]⟩) true)) =>
    s.pair.map fun p => { s with entry := some p.1, stored := true }
  | .statement (.assign ⟨10, []⟩ (.use (.copy ⟨3, [.deref]⟩) true)) =>
    some { s with saved := s.entry }
  | .statement (.assign ⟨9, []⟩ (.binary "Eq" (.move ⟨10, []⟩) (.scalar _ 0))) =>
    s.saved.map fun n => { s with zero := some (n == 0) }
  | .edge (.call ⟨"alloc::collections::BTreeMap::<K, V, A>::remove", _⟩
      [.move ⟨12, []⟩, .move ⟨13, []⟩] 11 _) =>
    if s.entry = some 0 then some { s with entry := none, removed := true } else none
  | .edge (.call ..) | .statement (.assign ⟨_, _ :: _⟩ _) => none
  | _ => some s

def device : MirEval.Device State := ⟨scalar, fun _ op s => step s op⟩

-- Check the one departing reference separately and lift the frame
-- over the n remaining references. The arithmetic and branch in
-- step still use the whole count, including persistent pins.
def departing (s : State) : Nat := if s.stored then 0 else 1

def input (n : Nat) :=
  ReplayDevice.actual device departing ReadCode.effect (initialState n)

def execute (n : Nat) :=
  MirEval.run (ReplayDevice.lift device departing ReadCode.effect) body_decrement
    7 (some 0) (ReplayDevice.start (initialState n))

structure Observed (n : Nat) (t : Call) (vs : List ControllerPath.Visit)
    (s : ReplayDevice.Tracked State) : Prop where
  checked : TypedPath.Checked body_decrement TxReadMir.decrement (input n vs s) t
  raw : Run body_decrement device.machine (some 0) (initialState n) vs s.data
  only : ∀ ws y, Run body_decrement device.machine (some 0) (initialState n) ws y →
    ws = vs ∧ y = s.data
  choices : decisions vs = releasePath n
  frame : MirView.Frame (input n vs s).op (fun x => n + departing x.data) ReadCode.effect
  saved : s.data.saved = some n
  entry : s.data.entry = ReaderCounts.present n
  removed : s.data.removed = (n == 0)

def Seen (n : Nat) (t : Call) := ∃ vs s, Observed n t vs s

def Law :=
  (∀ n, (∃ t, Uses body_decrement (releasePath n) t) ∧
    ∀ t, Uses body_decrement (releasePath n) t ↔
      Seen n t ∧ Completed t ReadCode.effect (n + 1) n) ∧
  ∀ entry, entry = none ∨ entry = some 0 →
    ¬∃ vs y, Run body_decrement device.machine (some 0) (start entry) vs y

end MVCC.DecrementRun
