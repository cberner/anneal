-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ForwardClientSpec
import PublicGuard

namespace Update.Machine.Memory
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public

variable {σ τ : Type} {e : Engine σ} {a : Adapter σ τ}
  {id : Nat} {m : Call.Method} {b : Direct.Instance} {init : Regs}
  {db : Direct.Backend τ} {before : τ} {q : Schedule} {input : Query}
  {pages : Pages} {x : σ} {post : τ → Result → Prop}

theorem begin (entry : Here e id 0 0 x) (depth : e.depth x = 1) :
    first e id x = true := by
  obtain ⟨f, active, frame, body, pc, stmt⟩ := entry
  simp only [first, active, depth, body, pc, stmt, frame, Nat.beq_refl]
  rfl

theorem finalStep {c fixed writes} :
    Complete e (view e id c fixed a pages input writes) id := by
  intro z depth _ ok
  change (if Nat.beq (e.depth z) 1 then
    first e id z = false ∧ ∃ out, e.tick z = .done (.returned out)
    else a.validExit z) at ok
  simp only [depth, Nat.beq_refl, ite_true] at ok
  obtain ⟨endOfFrame, out, returned⟩ := ok
  refine ⟨out, returned, ?_, ?_, ?_⟩ <;>
    simp only [view, endOfFrame, last, returned, Layout.returned, Bool.false_eq_true,
      ite_false]

theorem ready (h : Start e id m b init db before q a pages input x) :
    Ready e (view e id m.config m.fixed a pages input q.requests) id m b init db before q input x := by
  obtain ⟨boot, depth, dbAt, entry, owner, args, rootCell, uniq, blocks⟩ := h
  have here := begin entry depth
  refine ⟨boot, depth, ?_, entry, ?_, uniq, finalStep, blocks⟩
  · dsimp only [view]
    rw [here]
    exact dbAt
  · refine ⟨?_, ?_, ?_⟩
    · dsimp only [view]
      rw [here, owner]
      rfl
    · dsimp only [view]
      rw [here]
      exact rootCell
    · intro i v hv
      dsimp only [view]
      rw [here]
      change ((inputs input m.fixed).bind fun xs => xs[i]?) = some v
      rw [args]
      exact hv

theorem serves (h : Drives e id m b init db before q post) :
    Serves e id m b init db before q post := by
  intro a pages input s start
  obtain ⟨go, all⟩ := h.2 _ input s (ready start)
  refine ⟨go, ?_⟩
  intro out run
  have r := all out run
  exact ⟨r.1, r.2, observe _ _ _ _ _ _ _⟩

end Update.Machine.Memory
