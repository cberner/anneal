-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ChargesSpec

namespace Update.Descent.Blocks
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine

variable {σ τ : Type}

structure Sample where
  id : Nat
  visits : List Nat
  exit : Option Nat
  slot : Option Data

-- Log the first statement position of each block in the actual stack.
-- Keep the depth as well as the identifier, since insert_helper recurs
-- into the same body with a separate set of registers.
abbrev Entry := Nat × Nat × Nat

def log (e : Engine σ) (x : σ) (before : List Entry) :=
  match e.active x with
  | none => before
  | some f =>
    if f.stmtIdx == 0 then (e.depth x, f.defId, f.blockIdx) :: before
    else before

noncomputable def blocks (depth id : Nat) (entries : List Entry) :=
  (entries.filterMap fun (d, i, pc) =>
    if d == depth && i == id then some pc else none).reverse

-- A decrease in stack depth alone does not say which instruction
-- ran. Keep a missing or non-returning terminator visible.
noncomputable def exitPC (e : Engine σ) (id : Nat) (x : σ) :=
  if EditCheck.returnedAt e id x then (e.active x).map (·.blockIdx) else none

noncomputable def scan (fixed : Bool) (e : Engine σ) (a : Layout σ) :
    List Entry → List (σ × σ) → List Sample
  | _, [] => []
  | before, edge :: path =>
    let entries := log e edge.1 before
    let rest := scan fixed e a entries path
    match capture fixed e a edge with
    | none => rest
    | some (id, slot) =>
      ⟨id, blocks (e.depth edge.1) id entries, exitPC e id edge.1, slot⟩ :: rest

noncomputable def samples (fixed : Bool) (e : Engine σ) (a : Layout σ)
    (path : List (σ × σ)) :=
  (scan fixed e a [] path).reverse

-- Reach a block through projected instructions and local service
-- inputs. A step consumes the PC seen in the native run. Supplying
-- an input consumes the head of the same frame's service list.
inductive Front (p : Frame.Code) (seen : List Nat) :
    List Nat → Nat → Regs → List Frame.Input → Prop where
  | first : Front p seen seen p.start.pc p.start.regs p.start.inputs
  | more {pc rest s inputs} {act : Frame.Action} {z : Frame.Next} :
    Front p seen (pc :: rest) pc s (act.reply.toList ++ inputs) →
    Frame.next p.body pc s act = some z → z.guard →
    Front p seen rest z.pc z.regs inputs

-- Only local facts at reached blocks. Check the PC and, for a
-- retiring block, the actual return terminator and the read of
-- register zero after its statements. No required return value.
def Local (p : Frame.Code) (raw : Sample) :=
  ∀ left pc s inputs, Front p raw.visits left pc s inputs →
    ∃ rest, left = pc :: rest ∧
      ((∃ t v, step p.body pc s = some (t, .done v)) →
       rest = [] ∧ raw.exit = some pc ∧ ∃ b, p.body.basicBlocks[pc]? = some b ∧
         b.terminator = .return_ ∧
         ∀ t, statements s b.statements = some t → raw.slot = t 0)

-- A rule supplies a body with service inputs and interprets the
-- operations of that frame. The first argument is the reply read
-- from the inner frame. The last function sees only this frame's
-- own reply when interpreting a single-slot erase.
abbrev Writes := Data → Option (List Request)
abbrev Rule := Option Data → Frame.Code → Writes → Prop

inductive Prepared : List Rule → List Data → List (List Request) → Prop where
  | nil : Prepared [] [] []
  | cons {rule : Rule} {rs ys bills p charge v bill} :
    Prepared rs ys bills → rule ys.head? p charge →
    Frame.Executes p v → charge v = some bill →
    Prepared (rule :: rs) (v :: ys) (bill :: bills)

def read (xs : List Sample) := xs.head?.bind Sample.slot

-- The input programs are fixed by the primitive feed. For each
-- possible instantiation at the actual child reply, check the live
-- block positions and the charges on the observed primitive calls.
def Inspect : List Rule → List Sample → List (List Request) → Prop
  | [], [], [] => True
  | rule :: rs, x :: xs, bill :: bills =>
    Inspect rs xs bills ∧
      ∀ p charge, rule (read xs) p charge →
        Local p x ∧ x.slot.bind charge = some bill
  | _, _, _ => False

end Update.Descent.Blocks
