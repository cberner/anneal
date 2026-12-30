-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CheckedExitClient
import EditProof
import ExitRead

namespace MVCC.CheckedExit
open Update Update.Machine EditCheck
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

variable {σ : Type} {t : Case σ} {x z : σ} {out : Out}
  {w : Worker σ} {m : Call.Method} {init : Dispatch.Regs}

-- Peel the two public wrappers without proposing an intermediate
-- return or a block number. The call checked inside each wrapper is
-- exactly the one consumed when it advances past the invocation.
theorem exit {r : Reply σ} (target : m.inner.target = w.id)
    (ran : w.visit m init x = some r) : r.exits w.t w.t.id x := by
  refine (wrapped (enter := fun _ => True) ?_ ran).1
  intro y a inner
  refine ⟨(wrapped (enter := fun _ => True) ?_ inner).1, trivial⟩
  intro q b called
  split at called
  · rw [target]
    exact ⟨(Worker.walked called).1, trivial⟩
  · cases called

theorem reader {id} {e : Engine σ} (installed : Plan.Installed id e) :
    ∃ read, Caller.ReturnSlot.Installed id e read := by
  cases installed with
  | ordinary => exact ⟨_, .ordinary⟩
  | tagged => exact ⟨_, .borrows⟩

theorem start (depth : t.e.depth x = 1) (here : atStart t.e t.id x)
    (initial : t.posted x = 0) : t.visible x = 0 := by
  obtain ⟨f, active, sys, owner, block, index⟩ := started here
  have first : Memory.first t.e t.id x = true := by
    simp only [Memory.first, active, depth, sys, owner, block, index]
    rw [Nat.beq_eq.mpr (show t.id = t.id from rfl)]
    rfl
  have view := Case.account t (fun i => i) (fun _ => []) x
  change (if Memory.first t.e t.id x then t.posted x else _) = t.visible x at view
  rw [first, ite_eq_left rfl] at view
  exact view.symm.trans initial

theorem finalCount (depth : t.e.depth z = 1) (valid : t.view.validExit z)
    (done : t.e.tick z = .done (.returned out)) : t.visible z = t.saved out.callerMem := by
  have no : Memory.first t.e t.id z = false := by
    change (if Nat.beq (t.e.depth z) 1 then
      Memory.first t.e t.id z = false ∧ ∃ v, t.e.tick z = .done (.returned v) else _) at valid
    rw [depth, ite_eq_left (show Nat.beq 1 1 = true from rfl)] at valid
    exact valid.1
  have view := Case.account t (fun i => i) (fun _ => []) z
  change (if Memory.first t.e t.id z then t.posted z else
    match Memory.last t.e z with
    | some v => t.saved v.callerMem
    | none => t.posted z) = t.visible z at view
  rw [no, ite_eq_right (by decide), Memory.last, done] at view
  exact view.symm

theorem span {e : Engine σ} {h} (path : Caller.Past e h x z) : Span e h 0 x z := by
  induction path with
  | first => exact .nil
  | step _ next before => exact before.join (.cons next (Nat.zero_le _) .nil)

-- An arbitrary observed prefix ending in a return cannot go beyond
-- the checked execution, or stop at another copy of that return.
theorem last {e : Engine σ} {h : Service σ} {d y v}
    (one : Determinate e h) (checked : Span e h d x z)
    (done : e.tick z = .done (.returned out))
    (other : Span e h 0 x y) (stop : e.tick y = .done (.returned v)) : y = z := by
  induction checked with
  | nil =>
    cases other with
    | nil => rfl
    | cons next => exact False.elim (one.2 _ _ _ done next)
  | cons next _ _ tail =>
    cases other with
    | nil => exact False.elim (one.2 _ _ _ stop next)
    | cons edge _ rest =>
      cases one.1 _ _ _ next edge
      exact tail done rest

theorem actual {fuel n r}
    (installed : Plan.Installed t.id t.e) (init : t.e.boot t.q = .ok x)
    (height : t.e.depth x = 1) (first : atStart t.e t.id x) (zero : t.posted x = 0)
    (exit : Reply.exits r t t.id x)
    (ends : t.e.tick r.exit = .done (.returned out))
    (saved : t.saved out.callerMem = n)
    {v} (called : Caller.invoke t.e t.f t.q fuel = some v) : Observation t v n := by
  obtain ⟨walk, equal, here, valid, _, _⟩ := exit
  have depth := equal.trans height
  rw [Caller.invoke, init] at called
  have one : Determinate t.e (Caller.serve t.e t.f) := Caller.one
  cases walk.unique one ends (Caller.sound called)
  obtain ⟨read, slot⟩ := reader installed
  have atEnd := Caller.ReturnSlot.checkedExit _ _ _ read slot (Caller.serve t.e t.f)
    _ _ here depth (.stop ends)
  refine ⟨⟨read, slot, x, r.exit, init, Caller.Past.follow .first walk,
    here, depth, atEnd.2, ends⟩, ?_, saved⟩
  intro a z boot path ret
  rw [init] at boot
  cases boot
  have eq := last one walk ends (span path) ret
  rw [eq]
  exact ⟨start height first zero, (finalCount depth valid ends).trans saved⟩

theorem law : Law := by
  intro σ w m init installed target checked fuel out called
  unfold Worker.check at checked
  split at checked
  · rename_i x vs boot args
    simp only [Bool.and_eq_true, Nat.beq_eq] at checked
    obtain ⟨⟨⟨⟨⟨height, first⟩, _⟩, _⟩, zero⟩, ret⟩ := checked
    unfold Worker.returned at ret
    split at ret
    · rename_i r ran
      split at ret
      · rename_i value ends
        exact actual installed boot height first zero (exit target ran) ends
          (Nat.beq_eq.mp ret) called
      · cases ret
    · cases ret
  · cases checked

end MVCC.CheckedExit
