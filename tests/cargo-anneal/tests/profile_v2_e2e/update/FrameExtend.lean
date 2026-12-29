-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FrameStep
import Init.RCases

namespace Update.Frame
open Trusted.MirAst Dispatch

def Continues (x y : Next) :=
  x.pc = y.pc ∧ Extends x.regs y.regs ∧ (x.guard → y.guard)

namespace Extends
variable {s t : Regs}

private theorem goStep (h : Extends s t) (e : Exit) :
    Follows Continues (go s e) (go t e) := by
  cases e with
  | jump | assert_ => exact Follows.done ⟨rfl, h, fun ok => ok⟩
  | index vs i dst pc =>
    rw [go, go]
    exact Follows.seq (Keeps.same vs[i]?) fun v =>
      Follows.done ⟨rfl, h.set _ _, fun ok => ok⟩
  | last vs dst pc =>
    rw [go, go]
    exact Follows.seq (Keeps.same vs.getLast?) fun v =>
      Follows.done ⟨rfl, h.set _ _, fun ok => ok⟩
  | range lo hi it dst pc =>
    rw [go, go]
    cases Decidable.em (lo < hi) with
    | inl lt =>
      rw [ite_eq_left lt, ite_eq_left lt]
      exact Follows.done ⟨rfl, (h.set _ _).set _ _, fun ok => ok⟩
    | inr ge =>
      rw [ite_eq_right ge, ite_eq_right ge]
      exact Follows.done ⟨rfl, h.set _ _, fun ok => ok⟩
  | _ => exact Follows.none

private theorem message (h : Extends s t) (a : Event) (e : Exit) :
    Follows Continues (event a s e) (event a t e) := by
  cases e <;> cases a <;>
    first | exact Follows.none |
      exact Follows.done ⟨rfl, h.set _ _, fun ok => ok⟩ |
      exact Follows.done ⟨rfl, ((h.set _ _).set _ _).set _ _, fun ok => ok⟩

private theorem reply (h : Extends s t) (term : TerminatorKind) (a : Input) :
    Follows Continues (respond s term a) (respond t term a) := by
  induction term, a using respond.fun_cases with
  | case1 =>
    rw [respond, respond]
    exact Follows.done ⟨rfl, h.set _ _,
      fun ok => ⟨ok.1, h.args _ ok.2.1, ok.2.2⟩⟩
  | case2 =>
    rw [respond, respond]
    exact Follows.done ⟨rfl, h.set _ _, fun ok => ⟨ok.1, h.args _ ok.2⟩⟩
  | case3 =>
    rw [respond, respond]
    exact Follows.done ⟨rfl, h.set _ _, fun ok => h.place _ ok⟩
  | case4 => simp only [respond, *]; exact Follows.none

private theorem supply (h : Extends s t) (b : Body) (pc : Nat) (a : Input) :
    Follows Continues (resume b pc s a) (resume b pc t a) := by
  rw [resume, resume]
  apply Follows.seq (Keeps.same b.basicBlocks[pc]?)
  intro block r ran
  cases read : statements s block.statements with
  | none => rw [read] at ran; cases ran
  | some u =>
    obtain ⟨v, eq, ext⟩ := h.block _ read
    rw [read] at ran
    rw [eq]
    exact ext.reply block.terminator a ran

private theorem after {a a' : Block} (h : Follows SameExit a a')
    {f : Regs × Exit → Option Next}
    (more : ∀ {s t : Regs}, Extends s t → ∀ e,
      Follows Continues (f (s, e)) (f (t, e))) :
    Follows Continues (a.bind f) (a'.bind f) := by
  intro r ran
  cases hit : a with
  | none => rw [hit] at ran; cases ran
  | some p =>
    obtain ⟨s, e⟩ := p
    obtain ⟨⟨t, v⟩, eq, ext, same⟩ := h hit
    change e = v at same
    subst v
    rw [hit] at ran
    rw [eq]
    exact more ext e ran

theorem move (h : Extends s t) (b : Body) (pc : Nat) (a : Action) :
    Follows Continues (next b pc s a) (next b pc t a) := by
  cases a with
  | advance =>
    rw [next, next]
    exact after (h.step b pc) fun e => e.goStep
  | branch bit =>
    rw [next, next]
    apply after (h.step b pc)
    intro s t e ex
    cases ex with
    | choice => exact Follows.done ⟨rfl, e, fun ok => ok⟩
    | _ => exact Follows.none
  | supply a =>
    cases a with
    | event a =>
      rw [next, next]
      exact after (h.step b pc) fun e => e.message a
    | _ => exact h.supply b pc _

theorem trim (s : Regs) (ids : List Nat) : Extends (keep s ids) s := by
  induction ids with
  | nil => intro _ _ h; cases h
  | cons i ids ih =>
    intro j
    rw [keep, put]
    cases Decidable.em (j = i) with
    | inl eq =>
      subst j
      rw [ite_eq_left rfl]
      exact Keeps.same _
    | inr ne =>
      rw [ite_eq_right ne]
      exact ih _

theorem run (h : Extends s t) {b : Body} {pc : Nat} {v : Data} {xs : List Action}
    (exec : Runs b v xs pc s) : Runs b v xs pc t := by
  induction xs generalizing s t pc with
  | nil =>
    obtain ⟨_, stop⟩ := exec
    obtain ⟨⟨r, e⟩, eq, _, same⟩ := h.step b pc stop
    cases same
    exact ⟨r, eq⟩
  | cons a xs ih =>
    obtain ⟨q, op, ok, rest⟩ := exec
    obtain ⟨r, eq, pcEq, ext, allowed⟩ := h.move b pc a op
    rw [pcEq] at rest
    exact ⟨r, eq, allowed ok, ih ext rest⟩

end Extends
end Update.Frame
