-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FrameMemory

namespace Update.Frame
open Trusted.MirAst Dispatch

-- Compare two partial computations. If the first succeeds the
-- second succeeds with a related result. Reads return the same data.
-- Writes can preserve additional registers in the larger file.
def Follows {α : Type} (r : α → α → Prop) (x y : Option α) :=
  ∀ ⦃v⦄, x = some v → ∃ u, y = some u ∧ r v u

namespace Follows
variable {α β : Type} {r : β → β → Prop}

theorem none {y : Option β} : Follows r Option.none y := by
  intro _ eq
  cases eq

theorem done {v w : β} (rel : r v w) : Follows r (some v) (some w) := by
  intro _ eq
  cases eq
  exact ⟨_, rfl, rel⟩

theorem seq {x y : Option α} (h : Keeps x y) {f g : α → Option β}
    (rest : ∀ v, Follows r (f v) (g v)) :
    Follows r (x.bind f) (y.bind g) := by
  intro out ran
  cases hx : x with
  | none => rw [hx] at ran; cases ran
  | some v =>
    rw [h hx]
    rw [hx] at ran
    exact rest v ran

end Follows

theorem Extends.block {s t : Regs} (h : Extends s t) (ss : List StatementKind) :
    Follows Extends (statements s ss) (statements t ss) := by
  induction s, ss using statements.induct generalizing t with
  | case1 => exact Follows.done h
  | case2 _ _ ih | case3 _ _ _ ih => exact ih h
  | case4 _ i _ ih | case5 _ i _ ih => exact ih (h.set i none)
  | case6 _ i rv _ ih =>
    rw [statements, statements]
    exact Follows.seq (h.eval rv) fun v => ih v (h.set i (some v))
  | case7 _ j _ rv _ ih =>
    rw [statements, statements]
    apply Follows.seq (h 1)
    intro a
    cases a with
    | fields xs =>
      apply Follows.seq (Keeps.same xs[j]?)
      intro _
      exact Follows.seq (h.eval rv) fun v => ih xs v (h.set _ _)
    | _ => exact Follows.none
  | case8 _ i rv _ ih =>
    rw [statements, statements]
    apply Follows.seq (h i)
    intro a
    cases a with
    | alias j =>
      apply Follows.seq (h j)
      intro _
      exact Follows.seq (h.eval rv) fun v => ih j v (h.set _ _)
    | _ => exact Follows.none
  | case9 =>
    simp only [statements, *]
    exact Follows.none

end Update.Frame
