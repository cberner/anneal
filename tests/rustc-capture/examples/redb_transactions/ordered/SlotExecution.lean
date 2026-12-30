-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SlotModel

namespace MVCC.SlotChoice
open ControllerPath MirEvidenceTxReadMir
open Slots (Flags bit)

-- Fetch every instruction for the selected path from the actual
-- typed body. A missing block would fail Run.block's equality.
def atPc (pc : Nat) (v : Option Nat) : Visit :=
  ⟨pc, (MirView.fetch body_latestSlot pc).getD ⟨[], .unreachable⟩, v⟩

def route (secondary : Bool) :=
  [atPc 0 (some (bit secondary)), atPc (if secondary then 1 else 3) none,
    atPc (if secondary then 2 else 4) none, atPc 5 none]

theorem continueAt {s pc code value next x y u rest} {p : Slots.Frame → Prop}
    (eq : MirView.fetch body_latestSlot pc = some code)
    (body : Statements (machine s) pc x code.statements y)
    (go : Successor (machine s) y code.edge value next)
    (edge : (machine s).perform pc (.edge code.edge) y u)
    (tail : ∃ z, Run body_latestSlot (machine s) next u rest z ∧ p z) :
    ∃ z, Run body_latestSlot (machine s) (some pc) x
      (⟨pc, code, value⟩ :: rest) z ∧ p z := by
  obtain ⟨z, run, returned⟩ := tail
  exact ⟨z, .block eq body go edge run, returned⟩

def tested (b : Bool) :=
  Slots.set (Slots.set (Slots.set (Slots.start .state) 2 none) 2 (some (.scalar (bit b)))) 2 none

theorem readBack (s : Flags) :
    ∃ f, Run body_latestSlot (machine s) (some 0)
      (Slots.start .state) (route s.pending) f ∧ f 0 = some (.slot (bitAt s)) := by
  rcases s with ⟨a, b, c⟩
  cases b with
  | false =>
    refine continueAt rfl (.cons .live (.cons (.pending rfl) .nil)) (.branch rfl) .branch ?_
    change ∃ f, Run body_latestSlot (machine ⟨a, false, c⟩) (some 3) (tested false)
      [atPc 3 none, atPc 4 none, atPc 5 none] f ∧ f 0 = some (.slot (bitAt ⟨a, false, c⟩))
    refine continueAt
      rfl (.cons .live (.cons .live (.cons (.borrow rfl) .nil))) .call (.primary rfl) ?_
    refine continueAt rfl (.cons .result (.cons .dead (.cons .dead .nil))) .jump .jump ?_
    refine ⟨_, .block rfl (.cons .dead .nil) .done .done .endAt, ?_⟩
    exact primary ⟨a, false, c⟩
  | true =>
    refine continueAt rfl (.cons .live (.cons (.pending rfl) .nil)) (.branch rfl) .branch ?_
    change ∃ f, Run body_latestSlot (machine ⟨a, true, c⟩) (some 1) (tested true)
      [atPc 1 none, atPc 2 none, atPc 5 none] f ∧ f 0 = some (.slot (bitAt ⟨a, true, c⟩))
    refine continueAt
      rfl (.cons .live (.cons .live (.cons (.borrow rfl) .nil))) .call (.secondary rfl) ?_
    refine continueAt rfl (.cons .result (.cons .dead (.cons .dead .nil))) .jump .jump ?_
    refine ⟨_, .block rfl (.cons .dead .nil) .done .done .endAt, ?_⟩
    exact secondary ⟨a, true, c⟩

theorem choices (b) : decisions (route b) = [bit b] := by
  cases b <;> rfl

end MVCC.SlotChoice
