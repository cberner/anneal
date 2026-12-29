-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturnShapeSpec

namespace Update.Machine.Caller
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

variable {σ τ : Type}

-- Follow matching prefixes of one wrapper. The only path with a
-- mutable call follows the actual child entry and return instruction.
-- No constructor reaches forward to the next block or final result.
inductive Seen (e : Engine σ) (a : Adapter σ τ) (id : Nat)
    (m : Call.Method) (l : Call.Layer) (input : σ → Prop) : WrapperInv σ where
  | first {x} : input x →
    Seen e a id m l input 0 (frame l.owner m.before m.args) true x
  | jump {pc s due x t j z y} :
    Seen e a id m l input pc s due x →
    step l.body pc s = some (t, .jump j) →
    Lead e id pc 0 x z → e.tick z = .step y →
    Seen e a id m l input j t due y
  | other {pc s due x t name args dst j v edit z y path} :
    Seen e a id m l input pc s due x →
    step l.body pc s = some (t, .invoke name args dst j) →
    name ≠ l.target → (passive m l).call name args = some (v, edit) →
    Lead e id pc 0 x z → Segment e a.service (e.depth z) z y path →
    Seen e a id m l input j (resumeAt t dst v edit) due y
  | back {pc s x t args dst j z y last v cell w} :
    Seen e a id m l input pc s true x →
    step l.body pc s = some (t, .invoke l.target args dst j) →
    Lead e id pc 0 x z → e.tick z = .step y →
    AtExit e a l.target y last v (some cell) → e.tick last = .step w →
    Seen e a id m l input j (resumeAt t dst v (some cell)) false w

def CalledFrom (e : Engine σ) (a : Adapter σ τ) (id : Nat)
    (m : Call.Method) (l : Call.Layer) (input : σ → Prop) (y : σ) :=
  ∃ pc s x t args dst j z, Seen e a id m l input pc s true x ∧
    step l.body pc s = some (t, .invoke l.target args dst j) ∧
    Lead e id pc 0 x z ∧ e.tick z = .step y

-- The finite check observes the control transfers. In the history
-- rule the installed interpreters supply the stack facts. In that
-- case require state continuity only for the matching return link.
inductive FrameSource where
  | observed
  | installed

-- Compare the name, operands, result register and transaction of
-- a completed call. For the mutable child the local rule applies
-- separately to the push and pop. These facts mention no map.
structure FrameLocal (e : Engine σ) (a : Adapter σ τ) (id : Nat)
    (m : Call.Method) (l : Call.Layer) (input : σ → Prop)
    (source : FrameSource)
    (reads : Bool → σ → σ → Regs → Data → Prop) : Prop where
  jump : ∀ pc s due x t j z, Seen e a id m l input pc s due x →
    step l.body pc s = some (t, .jump j) → Lead e id pc 0 x z →
    Moves e a.service z fun y => e.tick z = .step y ∧ e.depth y = e.depth z ∧
      a.state y = a.state x ∧ Here e id j 0 y
  other : ∀ pc s due x t name args dst j v edit z,
    Seen e a id m l input pc s due x →
    step l.body pc s = some (t, .invoke name args dst j) →
    name ≠ l.target → (passive m l).call name args = some (v, edit) →
    Lead e id pc 0 x z →
      (match (generalizing := false) source with
       | .observed => Stays e a.service z ∧ Incoming e a.abi z args
       | .installed => Incoming e a.abi z args) ∧
      ∀ y path, Segment e a.service (e.depth z) z y path →
        a.abi.reg y dst = some v ∧ a.state y = a.state x ∧ Here e id j 0 y
  child : ∀ pc s due x t args dst j z, Seen e a id m l input pc s due x →
    step l.body pc s = some (t, .invoke l.target args dst j) →
    Lead e id pc 0 x z →
    match (generalizing := false) source with
    | .observed => due = true ∧ Incoming e a.abi z args ∧
        Moves e a.service z fun y => e.tick z = .step y ∧
          e.depth y = e.depth z + 1 ∧ a.state y = a.state x ∧ Here e l.target 0 0 y
    | .installed => Incoming e a.abi z args ∧
        ∀ y f, e.tick z = .step y → e.active y = some f →
          f.retDst? = some ⟨dst, []⟩ → f.retTarget? = some j →
          a.state y = a.state x
  back : ∀ pc s x t args dst j z y last v cell,
    Seen e a id m l input pc s true x →
    step l.body pc s = some (t, .invoke l.target args dst j) →
    Lead e id pc 0 x z → e.tick z = .step y →
    AtExit e a l.target y last v (some cell) →
    Moves e a.service last fun w => e.tick last = .step w ∧
      e.depth y = e.depth w + 1 ∧ a.state w = a.state last ∧
      a.abi.reg w dst = some v ∧ a.abi.cell w = some cell ∧ Here e id j 0 w
  close : ∀ pc s due x t v z, Seen e a id m l input pc s due x →
    step l.body pc s = some (t, .done v) → Lead e id pc 0 x z →
    reads due x z t v

-- A client can check the control facts directly, or recover them from
-- the installed code for each projected return. Both paths use the
-- same local frame and transition rules.
abbrev FrameRules (e : Engine σ) (a : Adapter σ τ) (id : Nat)
    (m : Call.Method) (l : Call.Layer) (input : σ → Prop)
    (reads : σ → σ → Regs → Data → Prop) :=
  FrameLocal e a id m l input .observed fun due x z t v =>
    due = false ∧ ReturnsAt e id z ∧ reads x z t v

-- The usual rule observes this exit through the adapter. The public
-- return also admits a rule reading the single frame directly.
abbrev FrameABI (e : Engine σ) (a : Adapter σ τ) (id : Nat)
    (m : Call.Method) (l : Call.Layer) (input : σ → Prop) :=
  FrameRules e a id m l input fun x z t v =>
    a.validExit z ∧ a.state z = a.state x ∧
      a.abi.reg z 0 = some v ∧ a.abi.cell z = read t slot

end Update.Machine.Caller
