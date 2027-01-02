-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Trusted.MirSemantics.Boundary

/-!
# The steps of a state of the Tree Borrows machine

`StepTbWith` relates a state to each step with a valid choice. A state has more
than one only if it calls `CoreCallOp.ptrAlignOffset`, and there the evaluator
refuses the choice `0`. So a step or outcome of the evaluator at `0` is the only
one of its state.
-/

public section

namespace Anneal.MirWp.TbChoice

open Trusted.MirAst Trusted.MirSemantics

/-- Each state has a valid choice. -/
theorem exists_valid (p : Program) (s : StateTb) :
    ∃ c : Choice, ValidChoiceTb p s c := by
  unfold ValidChoiceTb
  cases alignOffsetStepTb p s with
  | true => exact ⟨1, fun h => nomatch h⟩
  | false => exact ⟨0, rfl⟩

private theorem all_get {α : Type} {f : α → Bool} :
    ∀ {xs : List α} {i : Nat} {x : α},
      xs.all f = true → Trusted.MirSemantics.getElem? xs i = some x → f x = true
  | [], _, _, _, h => nomatch h
  | a :: xs, i, x, all, h => by
    change (f a && xs.all f) = true at all
    cases ha : f a with
    | false => rw [ha] at all; exact nomatch all
    | true =>
      rw [ha] at all
      cases i with
      | zero => cases h; exact ha
      | succ i => exact all_get all h

/-- No state of a program without `CoreCallOp.ptrAlignOffset` calls it. -/
theorem fixed_of_exact {p : Program}
    (exact_ : programChoicesExactV2 p = true) (s : StateTb) :
    alignOffsetStepTb p s = false := by
  unfold programChoicesExactV2 at exact_
  unfold alignOffsetStepTb
  cases s.frames with
  | nil => rfl
  | cons f rest =>
    dsimp only
    cases hBody : activeFrameBody p f.frame with
    | none => rfl
    | some body =>
      dsimp only
      cases hBb : Trusted.MirSemantics.getElem? body.basicBlocks f.frame.blockIdx with
      | none => rfl
      | some bb =>
        dsimp only
        have none_ : (alignOffsetTerm? bb.terminator).isSome = false := by
          unfold activeFrameBody at hBody
          cases hSys : f.frame.sysrootOp? with
          | some op =>
            rw [hSys] at hBody
            cases hBody
            unfold sysrootNumBody at hBb
            cases hIdx : f.frame.blockIdx with
            | zero => rw [hIdx] at hBb; cases op <;> cases hBb <;> rfl
            | succ _ => rw [hIdx] at hBb; cases op <;> cases hBb
          | none =>
            rw [hSys] at hBody
            dsimp only at hBody
            have inBody := all_get exact_ hBody
            have here := all_get inBody hBb
            cases ht : bb.terminator with
            | coreCall op args dst target unwind =>
              rw [ht] at here
              cases op with
              | ptrAlignOffset _ _ => exact nomatch here
              | _ => rfl
            | _ => rfl
        rw [none_]
        cases Nat.beq f.frame.stmtIdx bb.statements.length <;> rfl

variable [ByteOrder] [TargetLayoutProfile] [runs : RunWatch] {p : Program}
  {progMeta : TbProgramMeta} {s : StateTb}
  {r : StepResult StateTb TerminalOut}

/-- What the evaluator finds at the choice `0` and does not refuse, it finds at
each choice. -/
theorem eval_choice (h : evalStepTbWith p progMeta 0 s = r)
    (supported : r ≠ .fault .unsupported) (c : Choice) :
    evalStepTbWith p progMeta c s = r := by
  cases c with
  | zero => exact h
  | succ c =>
    unfold evalStepTbWith at h ⊢
    change (match evalStepTbWithState p progMeta 0 s with
      | .step st => StepResult.step st
      | .done (out, _) => .done out
      | .fault k =>
        match k, c + 1 with
        | .unsupported, c + 1 => evalAlignOffsetTb p s c
        | k, _ => .fault k) = r
    cases hs : evalStepTbWithState p progMeta 0 s with
    | step _ => rw [hs] at h; exact h
    | done _ => rw [hs] at h; exact h
    | fault k =>
      rw [hs] at h
      cases k with
      | undefined => exact h
      | unsupported => exact absurd h.symm supported

/-- A step or outcome of the evaluator is one of the machine. -/
theorem step_of_eval (h : evalStepTbWith p progMeta 0 s = r)
    (supported : r ≠ .fault .unsupported := by exact fun h => nomatch h) :
    StepTbWith p progMeta s r :=
  let ⟨c, valid⟩ := exists_valid p s
  ⟨c, valid, eval_choice h supported c⟩

/-- A step or outcome of the evaluator is the only one of the machine. -/
theorem eq_of_step {r' : StepResult StateTb TerminalOut}
    (h : evalStepTbWith p progMeta 0 s = r)
    (step : StepTbWith p progMeta s r')
    (supported : r ≠ .fault .unsupported := by exact fun h => nomatch h) :
    r' = r :=
  let ⟨c, _, h'⟩ := step
  h'.symm.trans (eval_choice h supported c)

/-- At a state that does not call `CoreCallOp.ptrAlignOffset`, the evaluator at
the choice `0` says what the machine does, also if it refuses the state. -/
theorem step_iff (fixed : alignOffsetStepTb p s = false) :
    StepTbWith p progMeta s r ↔ evalStepTbWith p progMeta 0 s = r := by
  have valid (c : Choice) : ValidChoiceTb p s c ↔ c = 0 := by
    unfold ValidChoiceTb
    rw [fixed]
    exact Iff.rfl
  constructor
  · intro ⟨c, hc, h⟩
    rw [(valid c).mp hc] at h
    exact h
  · exact fun h => ⟨0, (valid 0).mpr rfl, h⟩

end Anneal.MirWp.TbChoice

end
