-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import StoreCheckSpec
import EditFrame
import EditPrefix

namespace EditCheck
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Update Update.Machine
open Machine.StoreFlow

variable {σ : Type} {x y z : σ} {e : Engine σ} {l : Layout σ}
    {f : Field} {s : Regs} {v : Data} {w : Worker σ} {a next : AtBlock σ}
    {op : Direct.Transfer} {b : Direct.Instance}

private theorem targetOf {p} (h : assigns s p f = true) : target s p f := by
  unfold assigns at h
  split at h
  · rename_i path
    exact ⟨path, Nat.beq_eq.mp h⟩
  · rename_i path
    exact ⟨path, matched h⟩
  · cases h

private theorem stored {op} (h : assignsValue s f op = some v) :
    ∃ p rhs, op = .bind p rhs ∧ target s p f ∧ Direct.evaluate s rhs = some v := by
  cases op <;> try cases h
  rw [assignsValue] at h
  split at h
  · rename_i to
    exact ⟨_, _, rfl, targetOf to, h⟩
  · cases h

private theorem wrote {ops} (h : written e l f y v ops x s = true) :
    Written e l f y v ops x s := by
  induction ops generalizing x s with
  | nil => cases h
  | cons op tail ih =>
    rw [written] at h
    split at h
    · rename_i tick
      split at h
      · rename_i found
        obtain ⟨p, rhs, rfl, dst, val⟩ := stored found
        simp only [Bool.and_eq_true] at h
        cases matched h.1.1
        exact .bind dst val tick (matched h.1.2) (consistent h.2)
      · split at h
        · rename_i updated
          exact .more tick updated (ih h)
        · cases h
    · cases h

private theorem located (h : origin e l b a next f = true) :
    Origin e l b a.pc a.state a.regs next.state next.regs f := by
  intro v value
  unfold origin at h
  rw [value] at h
  dsimp only at h
  split at h
  · rename_i old
    exact .inl ⟨matched old, consistent h⟩
  · split at h
    · cases h
    · rename_i code
      exact .inr ⟨_, code, wrote h⟩

theorem linksOk (h : w.links a next op = true) :
    (a.pc = 0 → Initial w.t.view.abi a.state a.regs) ∧
    Cross w.t.e w.t.view.abi w.b a.pc a.state a.regs next.state next.regs op := by
  unfold Worker.links at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  refine ⟨?_, located h.1.2, ?_⟩
  · intro first
    have start := h.1.1
    rw [first] at start
    change ((a.regs 0).isNone && _) = true at start
    rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at start
    exact ⟨start.1, consistent start.2⟩
  · cases op with
    | finish =>
      intro eq
      rw [eq] at h
      cases h.2
    | _ => exact located h.2

private theorem oneStep {id pc} (h : lead e id pc 1 0 x = some y) : x = y := by
  rw [lead] at h
  repeat' first | exact Option.some.inj h | cases h; done | split at h

theorem exitOk (h : w.emptyExit a = true)
    (pre : Lead w.t.e w.id a.pc 0 a.state z) :
    a.pc ≠ 0 ∧ w.b.code[a.pc]? = some ⟨[], .return_⟩ ∧ a.state = z := by
  unfold Worker.emptyExit at h
  split at h
  · rename_i code
    rw [Bool.and_eq_true] at h
    cases ran : lead w.t.e w.id a.pc 1 0 a.state with
    | none =>
      have no := h.2
      rw [ran] at no
      cases no
    | some last =>
      refine ⟨?_, code, (oneStep ran).trans (Witness.sameEnd (leading ran) pre)⟩
      intro eq
      have no := h.1
      rw [eq] at no
      cases no
  · cases h

end EditCheck
