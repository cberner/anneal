-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ForwardFrameSpec
import MachineTrace
import Init.Data.Nat.Basic

namespace Update.Machine
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch

variable {σ : Type} {e : Engine σ} {service : Service σ}
    {x y z : σ} {id pc i d : Nat}

theorem Span.join (h : Span e service d x y)
    (tail : Span e service d y z) : Span e service d x z := by
  induction h with
  | nil => exact tail
  | cons step depth _ ih => exact .cons step depth (ih tail)

theorem Span.lower {n} (h : Span e service d x y) (bound : n ≤ d) :
    Span e service n x y := by
  induction h with
  | nil => exact .nil
  | cons step depth _ ih => exact .cons step (Nat.le_trans bound depth) ih

theorem Span.finish {out} (h : Span e service d x z)
    (done : e.tick z = .done (.returned out)) :
    Run e service (.done (.returned out)) x := by
  induction h with
  | nil => exact .stop done
  | cons step _ _ ih => exact step.run.thenStep (ih done)

theorem Lead.reach (h : Lead e id pc i x z) (service : Service σ) :
    Span e service (e.depth x) x z ∧ e.depth z = e.depth x := by
  induction h with
  | stop => exact ⟨.nil, rfl⟩
  | more _ step depth _ ih =>
    rw [depth]
    exact ⟨.cons (.tick step) (Nat.le_refl _) ih.1, ih.2⟩

theorem Segment.reach {path} (h : Segment e service d x z path) :
    Span e service d x z ∧ e.depth z = d := by
  induction h with
  | stop step dep => exact ⟨.cons step (Nat.le_of_eq dep.symm) .nil, dep⟩
  | more step dep _ ih => exact ⟨.cons step (Nat.le_of_lt dep) ih.1, ih.2⟩

theorem Lead.cross {path} (h : Lead e id pc i x z)
    (run : Segment e service (e.depth z) z y path) :
    Span e service (e.depth x) x y ∧ e.depth y = e.depth x := by
  have pre := h.reach service
  have post := run.reach
  rw [pre.2] at post
  exact ⟨pre.1.join post.1, post.2⟩

-- External choices are fixed at each step, independently of the
-- proof of progress. Thus the result covers any successful execution
-- of the same input and services.
private theorem advance {out} (h : Determinate e service)
    (step : Next e service x y)
    (run : Run e service (.done (.returned out)) x) :
    Run e service (.done (.returned out)) y := by
  cases run with
  | stop endAt => exact False.elim (h.2 _ _ _ endAt step)
  | more tick tail =>
    cases h.1 _ _ _ step (.tick tick)
    exact tail
  | leaf called ok tail =>
    cases h.1 _ _ _ step (.external called ok)
    exact tail

theorem Span.unique {out v} (h : Span e service d x z)
    (rules : Determinate e service) (done : e.tick z = .done (.returned out))
    (other : Run e service (.done (.returned v)) x) : v = out := by
  induction h with
  | nil =>
    cases other with
    | stop last => rw [done] at last; cases last; rfl
    | more tick _ => exact False.elim (rules.2 _ _ _ done (.tick tick))
    | leaf called ok _ => exact False.elim (rules.2 _ _ _ done (.external called ok))
  | cons step _ _ ih => exact ih done (advance rules step other)

end Update.Machine
