-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturnFrameSpec

namespace Update.Machine.Caller.WrapperStore
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public

variable {σ τ : Type}

-- The outer wrapper stores its result before the last cleanup call.
-- For a changed slot, walk from block entry to this exact assignment.
-- The two reads must agree across the rest of this transfer.
inductive Assigned (e : Engine σ) (a : Layout σ) (y : σ) (v : Data) :
    List StatementKind → σ → Regs → Prop where
  | write {x z s rhs tail} :
    expr s rhs = some v → e.tick x = .step z → a.reg z 0 = some v →
    a.reg y 0 = a.reg z 0 →
    Assigned e a y v (.assign ⟨0, []⟩ rhs :: tail) x s
  | next {x z s t op tail} :
    statements s [op] = some t → e.tick x = .step z →
    Assigned e a y v tail z t → Assigned e a y v (op :: tail) x s

def Across (e : Engine σ) (a : Layout σ) (b : Body)
    (pc : Nat) (x : σ) (s : Regs) (y : σ) (t : Regs) :=
  t 1000 = s 1000 ∧ a.cell y = a.cell x ∧
  ∀ v, t 0 = some v →
    (s 0 = some v ∧ a.reg y 0 = a.reg x 0) ∨
    ∃ block, b.basicBlocks[pc]? = some block ∧
      Assigned e a y v block.statements x s

-- In the inner wrapper the call itself supplies local zero. In the
-- public wrapper local zero has no value when that call returns.
abbrev Destination (t : Regs) (dst : Nat) :=
  dst ≠ 1000 ∧ (dst = 0 ∨ t 0 = none)

def cleanup : StatementKind → Bool
  | .storageDead i => !Nat.beq i 0 && !Nat.beq i 1000
  | _ => false

def lastBlock (b : Body) (pc : Nat) :=
  match b.basicBlocks[pc]? with
  | some block =>
    match block.terminator with
    | .return_ => block.statements.all cleanup
    | _ => false
  | none => false

-- Start at the unique call that can change the root. Every later
-- transfer must preserve the cell, even a successful passive call.
structure Links (e : Engine σ) (a : Adapter σ τ) (id : Nat)
    (m : Call.Method) (l : Call.Layer) (input : σ → Prop) : Prop where
  jump : ∀ {pc s x t j z y}, Seen e a id m l input pc s false x →
    step l.body pc s = some (t, .jump j) → Lead e id pc 0 x z →
    e.tick z = .step y → Across e a.abi l.body pc x s y t
  other : ∀ {pc s x t name args dst j v edit z y path},
    Seen e a id m l input pc s false x →
    step l.body pc s = some (t, .invoke name args dst j) →
    name ≠ l.target → (passive m l).call name args = some (v, edit) →
    Lead e id pc 0 x z → Segment e a.service (e.depth z) z y path →
    Across e a.abi l.body pc x s y (resumeAt t dst v edit)

-- Require continuity with the values already visible on entry to
-- the return block. The projected reply is absent from both rules.
-- Leave the pending flag, call instructions, stack growth and return
-- site to the installed code. Each wrapper calls its child once.
def Kept (e : Engine σ) (a : Adapter σ τ) (id : Nat)
    (m : Call.Method) (l : Call.Layer) (input : σ → Prop) :=
  Links e a id m l input ∧
    FrameLocal e a id m l input .installed fun _ x z _ _ =>
      a.validExit z ∧ a.state z = a.state x ∧
      a.abi.reg z 0 = a.abi.reg x 0 ∧ a.abi.cell z = a.abi.cell x

def Read (e : Engine σ) (a : Adapter σ τ) (id : Nat)
    (m : Call.Method) (input : σ → Prop) (reader : σ → Option Out) :=
  Links e a id m m.outer input ∧
    FrameLocal e a id m m.outer input .installed fun _ x z _ _ =>
      Memory.first e id z = false ∧ ∀ out, reader z = some out →
        a.held out.callerMem = a.state x ∧ a.abi.returned out = a.abi.reg x 0 ∧
        a.abi.header out.callerMem = a.abi.cell x

end Update.Machine.Caller.WrapperStore
