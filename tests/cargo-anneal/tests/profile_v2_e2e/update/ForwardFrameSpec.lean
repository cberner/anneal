-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ForwardWorkerSpec

namespace Update.Machine
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

variable {σ τ : Type}

-- A wrapper owes exactly one nested mutation. Set the bit on entry,
-- clear it at the matching return, and keep it across other calls.
abbrev WrapperInv (σ : Type) := Nat → Regs → Bool → σ → Prop

def beginAt (m : Call.Method) (l : Call.Layer) (live : WrapperInv σ) :=
  live 0 (frame l.owner m.before m.args) true

-- The other calls encode keys, release temporary state or build a
-- handle. They never receive the result of the nested edit.
def passive (m : Call.Method) (l : Call.Layer) : Bindings :=
  ⟨m.fixed, m.config, l.target, unit, unit⟩

-- A callback can publish the same image twice. Use the counter
-- itself at each quiet transfer instead of inferring its value
-- from equality of transaction images. The nested mutation can
-- advance it between the push and the matching pop.
structure FrameClock (e : Engine σ) (a : Adapter σ τ) (id : Nat)
    (m : Call.Method) (l : Call.Layer) (live : WrapperInv σ)
    (pos : σ → Nat) : Prop where
  jump : ∀ {pc s due x t j z y}, live pc s due x →
    step l.body pc s = some (t, .jump j) → Lead e id pc 0 x z →
    e.tick z = .step y → pos y = pos x
  other : ∀ {pc s due x t name args dst j v edit z y path},
    live pc s due x → step l.body pc s = some (t, .invoke name args dst j) →
    name ≠ l.target → (passive m l).call name args = some (v, edit) →
    Lead e id pc 0 x z → Segment e a.service (e.depth z) z y path →
    pos y = pos x
  child : ∀ {pc s x t args dst j z y}, live pc s true x →
    step l.body pc s = some (t, .invoke l.target args dst j) →
    Lead e id pc 0 x z → e.tick z = .step y → pos y = pos x
  back : ∀ {pc s x t args dst j z y last v cell w}, live pc s true x →
    step l.body pc s = some (t, .invoke l.target args dst j) →
    Lead e id pc 0 x z → e.tick z = .step y →
    AtExit e a l.target y last v (some cell) → e.tick last = .step w →
    pos w = pos last
  close : ∀ {pc s x t v z}, live pc s false x →
    step l.body pc s = some (t, .done v) → Lead e id pc 0 x z →
    pos z = pos x

def Continue (e : Engine σ) (a : Adapter σ τ) (l : Call.Layer)
    (live : WrapperInv σ) (s : Regs) (dst pc : Nat) (entry : σ) :=
  ∀ z answer cell, AtExit e a l.target entry z answer (some cell) →
    ∃ y, e.tick z = .step y ∧ e.depth entry = e.depth y + 1 ∧
      a.state y = a.state z ∧ a.abi.reg y dst = some answer ∧
      a.abi.cell y = some cell ∧
      live pc (resumeAt s dst answer (some cell)) false y

-- Block-local ABI rules. Entering the child requires one actual call
-- step. The continuation handles any observed reply, and supplies
-- neither execution of the child nor its return value.
-- The last rule specifies which local observations the caller must
-- make. Both the adapter and direct reader use the same transfers.
structure WrapperRules (e : Engine σ) (a : Adapter σ τ) (id : Nat)
    (m : Call.Method) (l : Call.Layer) (live : WrapperInv σ)
    (enter : σ → Prop) (reads : σ → σ → Regs → Data → Prop) : Prop where
  jump : ∀ pc s due x t j, live pc s due x →
    step l.body pc s = some (t, .jump j) →
    ∃ z y, Lead e id pc 0 x z ∧ e.tick z = .step y ∧ e.depth y = e.depth z ∧
      a.state y = a.state x ∧ live j t due y
  other : ∀ pc s due x t name args dst j v edit, live pc s due x →
    step l.body pc s = some (t, .invoke name args dst j) →
    name ≠ l.target → (passive m l).call name args = some (v, edit) →
    ∃ z y path, Lead e id pc 0 x z ∧ Incoming e a.abi z args ∧
      Segment e a.service (e.depth z) z y path ∧ a.abi.reg y dst = some v ∧
      a.state y = a.state x ∧ live j (resumeAt t dst v edit) due y
  child : ∀ pc s due x t args dst j, live pc s due x →
    step l.body pc s = some (t, .invoke l.target args dst j) →
    due = true ∧ ∃ z y, Lead e id pc 0 x z ∧ Incoming e a.abi z args ∧
      e.tick z = .step y ∧ e.depth y = e.depth z + 1 ∧
      a.state y = a.state x ∧ Here e l.target 0 0 y ∧ enter y ∧
      Continue e a l live t dst j y
  close : ∀ pc s due x t v, live pc s due x →
    step l.body pc s = some (t, .done v) →
    due = false ∧ ∃ z, Lead e id pc 0 x z ∧ ReturnsAt e id z ∧ reads x z t v

-- The original forward rule requires a valid adapter exit, the
-- unchanged transaction, the result register and the root cell.
abbrev Wrapper (e : Engine σ) (a : Adapter σ τ) (id : Nat)
    (m : Call.Method) (l : Call.Layer) (live : WrapperInv σ) (enter : σ → Prop) :=
  WrapperRules e a id m l live enter fun x z t v =>
    a.validExit z ∧ a.state z = a.state x ∧ a.abi.reg z 0 = some v ∧
      a.abi.cell z = read t slot

def Started (m : Call.Method) (init : Regs) (b : Direct.Instance)
    (q : Schedule) (e : Engine σ) (a : Adapter σ τ) (id : Nat)
    (db : Direct.Backend τ) (x : σ) :=
  ∃ outer inner worker,
    beginAt m m.outer outer x ∧
    Wrapper e a id m m.outer outer (beginAt m m.inner inner) ∧
    Wrapper e a m.outer.target m m.inner inner
      (worker 0 init q.events q.drops q.requests) ∧
    Controller e a db m.config m.inner.target b q worker

-- The public return pops the final frame. Its caller sees the same
-- transaction and the same register and root observations.
def Complete (e : Engine σ) (a : Adapter σ τ) (id : Nat) :=
  ∀ z, e.depth z = 1 → ReturnsAt e id z → a.validExit z →
    ∃ out, e.tick z = .done (.returned out) ∧
      a.held out.callerMem = a.state z ∧
      a.abi.returned out = a.abi.reg z 0 ∧
      a.abi.header out.callerMem = a.abi.cell z

end Update.Machine
