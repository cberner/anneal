-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ControllerRun

namespace MirView

def noCut : State → Prop
  | .stopped _ _ _ => False
  | _ => True

theorem transfer_noCut (pc e ds log t) : noCut (transfer pc e ds log none t) := by
  cases t with
  | call f args dest target => cases target <;> exact True.intro
  | switch a arms other =>
    dsimp only [transfer]
    cases arms.all (fun kv => kv.2 == other) with
    | true => exact True.intro
    | false =>
      cases ds with
      | nil => exact True.intro
      | cons k rest =>
        dsimp only []
        cases Flow.possible (operand e a) k <;> exact True.intro
  | done => cases ds <;> exact True.intro
  | _ => exact True.intro

theorem advance_noCut (b : Body) (s : State) (ok : noCut s) :
    noCut (advance b none s) := by
  cases s with
  | next pc e ds log =>
    dsimp only [advance, step]
    cases fetch b pc with
    | none => exact True.intro
    | some blk => exact transfer_noCut _ _ _ _ _
  | _ => exact ok

theorem twice_noCut {f : State → State} (h : ∀ s, noCut s → noCut (f s))
    (s : State) (ok : noCut s) : noCut (twice f s) := by
  have a := h s ok
  unfold twice
  cases e : f s <;> rw [e] at a <;> first | exact a | exact h _ a

theorem eight_noCut {f : State → State} (h : ∀ s, noCut s → noCut (f s)) :
    ∀ s, noCut s → noCut (twice (twice (twice f)) s) :=
  twice_noCut (twice_noCut (twice_noCut h))

theorem complete : Complete := by
  intro b name p link ds events
  rw [← link.events]
  unfold trace resume
  constructor
  · intro path
    have noStop : noCut (run b none (entry 0 ds)) :=
      eight_noCut (eight_noCut (eight_noCut (advance_noCut b))) _ True.intro
    cases e : run b none (entry 0 ds) with
    | returned log env =>
      rw [e] at path
      exact ⟨log, env, e, (Option.some.inj path).symm⟩
    | stopped pc log env =>
      rw [e] at noStop
      exact False.elim noStop
    | _ => rw [e] at path; cases path
  · intro done
    let ⟨log, env, path, eq⟩ := done
    rw [path, eq]
    rfl

theorem pieces : Pieces := by
  intro b name p link
  constructor
  · intro first last ds
    unfold slice resume Flow.slice Flow.resume
    rw [link.all]
    rfl
  · intro head ds
    unfold turn resume Flow.turn Flow.resume
    rw [link.all, link.one]
    rfl

end MirView
