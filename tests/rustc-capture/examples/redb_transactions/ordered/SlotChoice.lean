-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedPath
import Slots
import TxReadMir
import MirEvidenceTxReadMir

namespace MVCC.SlotChoice
open ControllerPath MirEvidenceTxReadMir
open Slots (Flags Frame Item set bit)
open TypedCalls (Call Uses)

-- Execute the captured latest_slot wrapper on the actual two flags.
-- Borrowed references denote item locations in the slot projection.
-- A helper invocation runs the selected header method's captured MIR.
def bitAt (s : Flags) := bit (if s.pending then !s.primary else s.primary)

def helper (s : Flags) (secondary : Bool) :=
  Slots.run SlotMir.program s 6 (if secondary then 2 else 3) 0 (Slots.start .header)

def scalar (f : Frame) : MirView.Input → Option Nat
  | .move ⟨2, []⟩ =>
    match f 2 with
    | some (.scalar i) => some i
    | _ => none
  | _ => none

inductive Perform (s : Flags) : Nat → Instruction → Frame → Frame → Prop where
  | live {pc f i} : Perform s pc (.statement (.live i)) f (set f i none)
  | dead {pc f i} : Perform s pc (.statement (.dead i)) f (set f i none)
  | pending {f : Frame} {ty} (owner : f 1 = some .state) :
    Perform s 0 (.statement (.assign ⟨2, []⟩ (.use (.copy ⟨1, [.deref, .field 2 ty]⟩) true)))
      f (set f 2 (some (.scalar (bit s.pending))))
  | branch {f} :
    Perform s 0 (.edge (.switch (.move ⟨2, []⟩) [(0, 3)] 1)) f (set f 2 none)
  | borrow {pc i ty} {f : Frame} (owner : f 1 = some .state) :
    Perform s pc (.statement (.assign ⟨i, []⟩
      (.borrow "Shared" false ⟨1, [.deref, .field 0 ty]⟩))) f (set f i (some .header))
  | secondary {f : Frame} {ty} (arg : f 4 = some .header) :
    Perform s 1 (.edge (.call ⟨TxReadMir.secondarySlot.path, ty⟩ [.move ⟨4, []⟩] 3 (some 2))) f
      (set (set f 4 none) 3 (helper s true))
  | primary {f : Frame} {ty} (arg : f 6 = some .header) :
    Perform s 3 (.edge (.call ⟨TxReadMir.primarySlot.path, ty⟩ [.move ⟨6, []⟩] 5 (some 4))) f
      (set (set f 6 none) 5 (helper s false))
  | result {pc i f} :
    Perform s pc (.statement (.assign ⟨0, []⟩ (.borrow "Shared" false ⟨i, [.deref]⟩))) f
      (set f 0 (f i))
  | jump {pc f} : Perform s pc (.edge (.jump 5)) f f
  | done {f} : Perform s 5 (.edge .done) f f

def machine (s : Flags) : Machine Frame := ⟨scalar, Perform s⟩

-- A moved or dead local has no value to relate. Each returned
-- reference still has the exact helper call as its origin.
def represents (s : Flags) (v : Flow.Value) : Option Item → Prop
  | none => True
  | some .state => v = .input 1
  | some .header => v = Flow.member 1 0
  | some (.scalar i) => v = Flow.member 1 2 ∧ i = bit s.pending
  | some (.slot i) =>
    (v = .result 1 ∧ i = bit (!s.primary)) ∨ (v = .result 3 ∧ i = bit s.primary)
  | some .array => False

def holds (s : Flags) (e : Flow.Env) (f : Frame) := ∀ i, represents s (e i) (f i)

def invocation (s : Flags) (vs : List Visit) (f : Frame) : TypedPath.Input Frame :=
  ⟨machine s, holds s, Slots.start .state, vs, f⟩

def origin (s : Flags) := Flow.Value.result (if s.pending then 1 else 3)

def Answer (s : Flags) (t : Call) (vs : List Visit) (f : Frame) :=
  TypedPath.Checked body_latestSlot TxReadMir.latestSlot (invocation s vs f) t ∧
    f 0 = some (.slot (bitAt s)) ∧ t.state 0 = origin s ∧
    Slots.execute SlotMir.program s true = some (if s.pending then !s.primary else s.primary)

structure Selected (s : Flags) (t : Call) : Prop where
  supplied : ∃ vs f, TypedPath.Admitted body_latestSlot (invocation s vs f)
  every : ∀ vs f, Run body_latestSlot (machine s) (some 0) (Slots.start .state) vs f →
    Answer s t vs f

def Law :=
  ∀ s, (∃ t, Uses body_latestSlot [bit s.pending] t) ∧
    ∀ t, Uses body_latestSlot [bit s.pending] t → Selected s t

end MVCC.SlotChoice
