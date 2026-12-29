-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturnWorkerSpec
import EditSteps

namespace EditCheck.Witness
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update Update.Machine
open Update.Machine.Caller Spec Dispatch TreeFlow Public PageLog

variable {σ τ : Type} {e : Engine σ} {a : Adapter σ τ} {h : Service σ}
  {id pc i d : Nat} {x y z : σ} {path : List (σ × σ)} {s : Regs}
  {m : Call.Method} {l : Call.Layer} {enter input : σ → Prop} {due : Bool}

theorem head (here : Lead e id pc i x z) : Here e id pc i x := by
  cases here with
  | stop got => exact got
  | more got => exact got

private theorem lengthAt (pre : Lead e id pc i x z) :
    ∃ b bb, Trusted.MirSemantics.getElem? e.program.bodies id = some b ∧ b.basicBlocks[pc]? = some bb ∧
      i ≤ bb.statements.length := by
  induction pre with
  | stop here active body block len =>
    obtain ⟨f, frame, ordinary, name, _⟩ := here
    cases Option.some.inj (frame.symm.trans active)
    simp only [activeFrameBody, ordinary, name] at body
    exact ⟨_, _, body, block, Nat.le_of_eq len.symm⟩
  | more _ _ _ _ ih =>
    obtain ⟨_, _, body, block, len⟩ := ih
    exact ⟨_, _, body, block, Nat.le_trans (Nat.le_succ _) len⟩

private theorem pastEnd {f b bb}
    (here : Here e id pc i x) (active : e.active x = some f)
    (body : activeFrameBody e.program f = some b)
    (block : b.basicBlocks[pc]? = some bb) (len : bb.statements.length = i)
    (pre : Lead e id pc (i+1) y z) : False := by
  obtain ⟨f', same, ordinary, name, _⟩ := here
  cases Option.some.inj (active.symm.trans same)
  simp only [activeFrameBody, ordinary, name] at body
  obtain ⟨_, _, entry, atPC, endAt⟩ := lengthAt pre
  cases Option.some.inj (body.symm.trans entry)
  cases Option.some.inj (block.symm.trans atPC)
  rw [len] at endAt
  exact Nat.lt_irrefl _ endAt

theorem sameEnd (p : Lead e id pc i x y) (q : Lead e id pc i x z) : y = z := by
  induction p with
  | stop here active body block len =>
    cases q with
    | stop => rfl
    | more _ _ _ tail => exact False.elim (pastEnd here active body block len tail)
  | more _ step _ tail ih =>
    cases q with
    | stop here active body block len => exact False.elim (pastEnd here active body block len tail)
    | more _ other _ suffix =>
      rw [step] at other
      cases other
      exact ih suffix

theorem samePath {other} (one : Determinate e h)
    (p : Segment e h d x y path) (q : Segment e h d x z other) :
    y = z ∧ path = other := by
  induction p generalizing other with
  | stop step level =>
    cases q with
    | stop next _ => cases one.1 _ _ _ step next; exact ⟨rfl, rfl⟩
    | more next high =>
      cases one.1 _ _ _ step next
      rw [level] at high
      exact False.elim (Nat.lt_irrefl _ high)
  | more step high _ ih =>
    cases q with
    | stop next level =>
      cases one.1 _ _ _ step next
      rw [level] at high
      exact False.elim (Nat.lt_irrefl _ high)
    | more next _ tail =>
      cases one.1 _ _ _ step next
      obtain ⟨rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩

theorem advances {rule : σ → Prop} (one : Determinate e h)
    (edge : Next e h x y) (ok : rule y) : Moves e h x rule := by
  refine ⟨fun _ last => one.2 _ _ _ last edge, ?_⟩
  intro z step
  cases one.1 _ _ _ edge step
  exact ok

theorem stays (one : Determinate e h)
    (run : Segment e h (e.depth x) x y path) : Stays e h x := by
  cases run with
  | stop next depth => exact advances one next (Nat.le_of_eq depth.symm)
  | more next high => exact advances one next (Nat.le_of_lt high)

end EditCheck.Witness
