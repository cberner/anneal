-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditFrameSpec
import WrapperStoreSpec

namespace EditCheck
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Update Update.Machine

variable {σ : Type}

def assigned (e : Engine σ) (a : Layout σ) (y : σ) (v : Data) :
    List StatementKind → σ → Regs → Bool
  | [], _, _ => false
  | op :: tail, x, s =>
    match e.tick x with
    | .step z =>
      match op with
      | .assign ⟨0, []⟩ rhs =>
        matchesData (expr s rhs) v && matchesData (a.reg z 0) v &&
          agreeReads (a.reg y 0) (a.reg z 0)
      | _ =>
        match statements s [op] with
        | some t => assigned e a y v tail z t
        | none => false
    | _ => false

-- Before the child returns, the wrapper has no reply to preserve.
-- Afterwards check the root and the origin of each live answer.
noncomputable def checkAcross (t : Case σ) (l : Call.Layer) (pc : Nat)
    (x : σ) (s : Regs) (y : σ) (u : Regs) (due : Bool) :=
  due || (agreeReads (u 1000) (s 1000) &&
    agreeReads (t.view.abi.cell y) (t.view.abi.cell x) &&
    match u 0 with
    | none => true
    | some v =>
      if matchesData (s 0) v then
        agreeReads (t.view.abi.reg y 0) (t.view.abi.reg x 0)
      else
        match l.body.basicBlocks[pc]? with
        | some block => assigned t.e t.view.abi y v block.statements x s
        | none => false)

-- Decide the same condition that the unbounded proof derives
-- from the wrapper prefix. Keep it in the checked specification.
def destination (t : Regs) (dst : Nat) :=
  decide (Caller.WrapperStore.Destination t dst)

end EditCheck
