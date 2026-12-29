-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturnWorkerSpec

namespace EditCheck
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update.Machine
open Dispatch Spec


-- The remove interpreter reads the caller's slots directly. Require
-- the specific moves, destination and continuation that it models.
-- Insertion evaluates its own two moves using the V2 operations.
private def mergeSite : Nat → Nat → List Operand → Place → Nat → Bool
  | 6, 15, [.move ⟨18, []⟩, .move ⟨22, []⟩], ⟨17, []⟩, 4
  | 7, 15, [.move ⟨18, []⟩, .move ⟨22, []⟩], ⟨17, []⟩, 4 => true
  | 10, 15, [.move ⟨16, []⟩, .move ⟨20, []⟩], ⟨15, []⟩, 4
  | 11, 15, [.move ⟨16, []⟩, .move ⟨20, []⟩], ⟨15, []⟩, 4 => true
  | _, 15, _, _, _ => false
  | _, _, _, _, _ => true

-- Check the service number and both sides of the return edge.
noncomputable def edge {σ : Type} (e : Engine σ) (x y : σ) (requested : Nat) : Bool :=
  Caller.edge e x y requested mergeSite

-- A deterministic service can resume only a real external call.
-- The empty and nonempty witnesses supply different interpreters.
abbrev Stub := Caller.Handler

variable {σ : Type}

noncomputable def serve (e : Engine σ) (f : Stub σ) : Service σ :=
  Caller.serve e f

def advance (e : Engine σ) (x : σ) : Option σ :=
  match e.tick x with
  | .step y => some y
  | _ => none

-- Run the statements in one block, stopping at its terminator.
noncomputable def lead (e : Engine σ) (id pc : Nat) : Nat → Nat → σ → Option σ
  | 0, _, _ => none
  | fuel + 1, i, x =>
    match e.active x with
    | none => none
    | some f =>
      match f.sysrootOp?, activeFrameBody e.program f with
      | none, some b =>
        if Nat.beq f.defId id && Nat.beq f.blockIdx pc && Nat.beq f.stmtIdx i then
          match b.basicBlocks[pc]? with
          | none => none
          | some block =>
            if Nat.beq block.statements.length i then some x
            else
              match advance e x with
              | some y =>
                if Nat.beq (e.depth x) (e.depth y) then lead e id pc fuel (i + 1) y
                else none
              | none => none
        else none
      | _, _ => none

noncomputable def proceed (e : Engine σ) (f : Stub σ) (x : σ) : Option σ :=
  match e.tick x with
  | .step y => some y
  | .fault .unsupported =>
    match f x with
    | some (id, y) => if edge e x y id then some y else none
    | none => none
  | _ => none

noncomputable def resumeAtDepth (e : Engine σ) (f : Stub σ) (d : Nat) :
    Nat → σ → Option σ
  | 0, _ => none
  | fuel + 1, x =>
    match proceed e f x with
    | some y =>
      if Nat.beq (e.depth y) d then some y
      else if d < e.depth y then resumeAtDepth e f d fuel y else none
    | none => none

end EditCheck
