-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicCallerSpec
import Init.Data.Nat.Basic

namespace Update.Machine.Caller
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

variable {σ : Type} {e : Engine σ} {f : Handler σ}
    {x y : σ} {id : Nat} {out : Out}

theorem called {accept : Accept} (h : edge e x y id accept = true) : Called e x y id := by
  unfold edge at h
  split at h
  · rename_i fx gy ax ay
    split at h
    · rename_i b root resumed body
      split at h
      · rename_i bb block
        split at h
        · rename_i call
          split at h
          · rename_i callee item
            simp only [Bool.and_eq_true, Nat.beq_eq] at h
            obtain ⟨⟨⟨⟨⟨⟨⟨external, rfl⟩, _⟩, pos⟩, same⟩, target⟩, first⟩, depth⟩ := h
            refine ⟨fx, b, bb, _, _, _, ax, root, body, block, pos, call, ?_,
              ⟨gy, ay, resumed, same, target, first⟩, depth⟩
            rw [item, Option.map_some, external]
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem accepts (h : Called e x y id) : edge e x y id anyCall = true := by
  obtain ⟨fx, b, bb, ops, dst, pc, ax, root, body, block, pos, call, external,
    ⟨gy, ay, resumed, same, target, first⟩, depth⟩ := h
  cases item : e.program.bodies[id]? with
  | none => rw [item] at external; cases external
  | some callee =>
    have flag : callee.isExternal = true := by
      rw [item] at external
      exact Option.some.inj external
    simp only [edge, anyCall, ax, ay, root, resumed, body, block, call, item, flag,
      pos, same, target, first, depth, Nat.beq_refl]
    rfl

theorem one : Determinate e (serve e f) := by
  constructor
  · intro x y z first second
    cases first with
    | tick a =>
      cases second with
      | tick b => rw [a] at b; cases b; rfl
      | external _ b =>
        have h := b.2
        rw [a] at h
        cases h
    | external _ a =>
      cases second with
      | tick b =>
        have h := a.2
        rw [b] at h
        cases h
      | external _ b => exact (Prod.mk.inj (Option.some.inj (a.1.symm.trans b.1))).2
  · intro x out y done step
    cases step with
    | tick a => rw [done] at a; cases a
    | external _ b =>
      have h := b.2
      rw [done] at h
      cases h

theorem sound {n : Nat} (h : execute e f n x = some out) :
    Run e (serve e f) (.done (.returned out)) x := by
  induction n generalizing x with
  | zero => cases h
  | succ n ih =>
    rw [execute.eq_def] at h
    dsimp only at h
    split at h
    · rename_i done
      cases h
      exact .stop done
    · rename_i step
      exact .more step (ih h)
    · rename_i stuck
      split at h
      · rename_i next
        split at h
        · rename_i ok
          exact .leaf (called ok) ⟨next, stuck⟩ (ih h)
        · cases h
      · cases h
    · cases h

theorem finite (run : Run e (serve e f) (.done (.returned out)) x) :
    ∃ n, ∀ k, execute e f (n+k) x = some out := by
  generalize last : (StepResult.done (TerminalOut.returned out) : StepResult σ TerminalOut) = r at run
  induction run with
  | stop done =>
    cases last
    refine ⟨1, fun k => ?_⟩
    rw [Nat.succ_add, execute, done]
  | more step _ ih =>
    obtain ⟨n, tail⟩ := ih last
    refine ⟨n+1, fun k => ?_⟩
    rw [Nat.succ_add, execute, step]
    exact tail k
  | leaf call service _ ih =>
    obtain ⟨n, tail⟩ := ih last
    refine ⟨n+1, fun k => ?_⟩
    rw [Nat.succ_add, execute, service.2]
    simp only [service.1, accepts call, ite_true]
    exact tail k
  | direct => cases last

theorem replay : Replay e :=
  fun _ _ _ => ⟨fun _ => sound, finite⟩

end Update.Machine.Caller
