-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WrapperCheckSpec

namespace EditCheck
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update Update.Machine
open Spec Dispatch TreeFlow Public

variable {σ : Type}

def atStart (e : Engine σ) (id : Nat) (x : σ) :=
  match e.active x with
  | some f =>
    match f.sysrootOp? with
    | none => Nat.beq f.defId id && Nat.beq f.blockIdx 0 && Nat.beq f.stmtIdx 0
    | some _ => false
  | none => false

-- Share the block traversal between a complete forward run and a
-- check that stops at the public slot, before the terminal tick.
noncomputable def wrapTo (t : Case σ) (id : Nat)
    (accept : σ → σ → Data → Data → Option (Reply σ)) (m : Call.Method)
    (l : Call.Layer) (child : σ → Option (Reply σ)) :
    Nat → Nat → Regs → Bool → σ → Option (Reply σ)
  | 0, _, _, _, _ => none
  | fuel + 1, pc, s, due, x =>
    match lead t.e id pc 40 0 x, step l.body pc s with
    | some z, some (u, .jump j) =>
      match advance t.e z with
      | some y =>
        if Nat.beq (t.e.depth y) (t.e.depth z) && decide (t.visible y = t.visible x) &&
            t.control (Caller.checkSwitch t.e l.body.basicBlocks pc z u) &&
            checkAcross t l pc x s y u due then
          wrapTo t id accept m l child fuel j u due y
        else none
      | none => none
    | some z, some (u, .invoke name xs dst j) =>
      if argumentsAt t.e t.view.abi z (Nat.beq name) xs then
        if Nat.beq name l.target then
          match advance t.e z with
          | some y =>
            if due && Nat.beq (t.e.depth y) (t.e.depth z + 1) &&
                atStart t.e l.target y && decide (t.visible y = t.visible x) &&
                destination u dst then
              match child y with
              | some a =>
                match advance t.e a.exit with
                | some w =>
                  if Nat.beq (t.e.depth y) (t.e.depth w + 1) &&
                      matchesData (t.view.abi.reg w dst) a.data &&
                      matchesData (t.view.abi.cell w) a.root &&
                      decide (t.visible w = t.visible a.exit) &&
                      t.control (Caller.parked t.e id pc dst j a.exit) then
                    -- The unique nested call is now spent. A second
                    -- attempt must fail before invoking its body.
                    wrapTo t id accept m l (fun _ => none) fuel j
                      (resumeAt u dst a.data (some a.root)) false w
                  else none
                | none => none
              | none => none
            else none
          | none => none
        else
          match (Machine.passive m l).call name xs,
                t.trail (t.e.depth z) 80 z with
          | some (v, edit), some (y, path) =>
            if matchesData (t.view.abi.reg y dst) v &&
                decide (t.visible y = t.visible x) &&
                checkAcross t l pc x s y (resumeAt u dst v edit) due &&
                t.control (callback t.e id dst j z path) then
              wrapTo t id accept m l child fuel j (resumeAt u dst v edit) due y
            else none
          | _, _ => none
      else none
    | some z, some (u, .done v) =>
      match due, read u slot with
      | false, some root =>
        if Caller.WrapperStore.lastBlock l.body pc then accept x z v root else none
      | _, _ => none
    | _, _ => none

noncomputable def endFrame (t : Case σ) (id : Nat) (x z : σ) (v root : Data) :=
  if t.visible z = t.visible x then finish t id z v root else none

noncomputable def wrap (t : Case σ) (id : Nat) :=
  wrapTo t id (endFrame t id)

end EditCheck
