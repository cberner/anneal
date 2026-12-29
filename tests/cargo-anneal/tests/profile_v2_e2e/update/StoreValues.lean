-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import StoreFlowSpec

namespace Update.Machine.StoreFlow
open Spec Dispatch TreeFlow

variable {σ : Type} {x : σ} {s t : Regs} {e : Engine σ}
    {a : Layout σ} {b : Direct.Instance} {pc : Nat}

def Live (l : Layout σ) (x : σ) (s : Regs) (f : Field) :=
  ∀ v, s (index f) = some v → observe l x f = some v

theorem Live.after {l : Layout σ} {y : σ} {u : Regs} {f : Field}
    (start : Live l x s f) (step : Origin e l b pc x s y u f) :
    Live l y u f := by
  intro v present
  rcases step v present with ⟨old, same⟩ | ⟨block, _, write⟩
  · exact same.trans (start v old)
  generalize block.code = ops at write
  clear present start step
  induction write with
  | bind _ _ _ read same => exact same.trans read
  | more _ _ _ ih => exact ih

def Visible (a : Layout σ) (x : σ) (s : Regs) :=
  Live a x s .result ∧ Live a x s .root

theorem Initial.visible (h : Initial a x s) : Visible a x s := by
  constructor
  · intro v eq
    cases h.1.symm.trans eq
  · intro v eq
    exact h.2.trans eq

theorem fresh {dst} {h r : Data} (away : dst ≠ 1000) :
    Direct.set (Direct.set t 1000 (some h)) dst (some r) 1000 = some h := by
  have other : Nat.beq 1000 dst = false := by
    cases eq : Nat.beq 1000 dst with
    | false => rfl
    | true => exact False.elim (away (Nat.eq_of_beq_eq_true eq).symm)
  rw [Direct.set, other]
  rfl

-- The finisher supplies its root after the callback. On all other
-- transfers, each visible value is inherited or comes from a store.
theorem Visible.next {y : σ} {u : Regs} {op : Direct.Transfer}
    (prior : Visible a x s) (links : Cross e a b pc x s y u op)
    (cell : ∀ xs dst j, op = .finish xs dst j → dst ≠ 1000 → a.cell y = u 1000) :
    Visible a y u := by
  obtain ⟨ret, root⟩ := links
  refine ⟨prior.1.after ret, ?_⟩
  cases op with
  | finish =>
    intro v value
    exact (cell _ _ _ rfl root).trans value
  | _ => exact prior.2.after root

theorem Visible.returned {v root : Data}
    (live : Visible a x s) (code : b.code[pc]? = some ⟨[], .return_⟩)
    (step : Direct.step b.code pc s = some (t, .done v root)) :
    a.reg x 0 = some v ∧ a.cell x = some root := by
  rw [Direct.step, code] at step
  dsimp only [bind, Option.bind, Direct.instructions, Direct.exit] at step
  cases val : s 0 with
  | none => rw [val] at step; cases step
  | some a =>
    rw [val] at step
    cases head : s 1000 with
    | none => rw [head] at step; cases step
    | some h =>
      rw [head] at step
      cases step
      exact ⟨live.1 _ val, live.2 _ head⟩

end Update.Machine.StoreFlow
