-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ExitTagged
import ReturnSequential

namespace Update.Machine.Caller.ReturnSlot
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

variable {id : Nat}

private theorem atEnd (block : BasicBlock) (f : FrameState)
    (atLast : f.stmtIdx = block.statements.length) :
    Trusted.MirSemantics.getElem? block.statements f.stmtIdx = none := by
  rw [standardIndex, atLast]
  exact List.getElem?_eq_none (Nat.le_refl _)

private theorem clean {r : Option Out} {p : Program} {s : StateTb}
    (h : Reports Prod.fst r (evalStepTbWithState p WriteMir.tbProgramMeta 0 s)) :
    Reports (fun u => u) r (evalStepTbWith p WriteMir.tbProgramMeta 0 s) := by
  unfold evalStepTbWith
  cases eq : evalStepTbWithState p WriteMir.tbProgramMeta 0 s with
  | fault => exact True.intro
  | step => rw [eq] at h; exact False.elim h
  | done pair => rw [eq] at h; cases pair; exact h

private theorem just {α : Type} {xs : List α} (h : xs.length = 1) :
    ∃ x, xs = [x] := by
  cases xs with
  | nil => cases h
  | cons x ys =>
    cases ys with
    | nil => exact ⟨_, rfl⟩
    | cons => cases h

theorem ordinary {s : State} (atRet : ReturnsAt (sequential id) id s)
    (one : s.frames.length = 1) :
    Reports (fun u => u) (plain (sequential id).program s) ((sequential id).tick s) := by
  obtain ⟨f, b, block, enter, _, _, active, selected, last, term⟩ := atRet
  obtain ⟨g, eq⟩ := just one
  change s.frames.head? = some f at enter
  rw [eq] at enter
  cases enter
  let p := (sequential id).program
  change Reports _ (plain p s) (evalStepV2 p s)
  unfold plain evalStepV2
  rw [eq]
  dsimp only
  rw [active]
  dsimp only
  rw [standardIndex, selected]
  dsimp only
  rw [atEnd _ _ last]
  dsimp only
  rw [last, Nat.beq_refl, ite_eq_left rfl, term]
  exact seq _ _ _ _ _ _ _ _ term

theorem borrowed {s : StateTb} (atRet : ReturnsAt (Machine.borrows id) id s)
    (one : s.frames.length = 1) :
    Reports (fun u => u) (tagged (Machine.borrows id).program s)
      ((Machine.borrows id).tick s) := by
  obtain ⟨f, b, block, enter, _, _, active, selected, last, term⟩ := atRet
  obtain ⟨g, eq⟩ := just one
  change s.frames.head?.map FrameTb.frame = some f at enter
  rw [eq] at enter
  cases enter
  let p := (Machine.borrows id).program
  change Reports _ (tagged p s) (evalStepTbWith p WriteMir.tbProgramMeta 0 s)
  apply clean
  unfold tagged evalStepTbWithState
  rw [eq]
  dsimp only
  rw [active]
  dsimp only
  rw [standardIndex, selected]
  dsimp only
  rw [atEnd _ _ last]
  dsimp only
  rw [last, Nat.beq_refl, ite_eq_left rfl, term]
  exact tag _ _ _ _ _ _ _ _ _ term

end Update.Machine.Caller.ReturnSlot
