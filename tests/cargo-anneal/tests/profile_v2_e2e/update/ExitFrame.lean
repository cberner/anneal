-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ExitSeen
import PublicAdapter
import PlanSpec

namespace Update.Machine.Caller.ReturnSlot
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

variable {σ τ : Type} {e : Engine σ} {a : Adapter σ τ} {id : Nat}
    {c : Config} {fixed : Bool} {pages : Memory.Pages} {query : Query}
    {m : Call.Method} {start : σ} {out : Out} {reader : σ → Option Out}

theorem engine (installed : Installed id e reader) : Plan.Installed id e := by
  cases installed with
  | ordinary => exact .ordinary
  | borrows => exact .tagged

theorem frame {writes : List Request} (run : Execution e a.service start out) (depth : e.depth start = 1)
    (installed : Installed id e reader)
    (raw : Frame e (Memory.view e id c fixed a pages query writes) id m
      (fun y => y = start) reader) :
    FrameABI e (Memory.view e id c fixed a pages query writes) id m m.outer
      (fun y => y = start) := by
  refine ⟨raw.jump, raw.other, raw.child, raw.back, ?_⟩
  intro pc s due x t v z seen act lead
  obtain ⟨closed, atEnd, later, reads⟩ :=
    raw.close _ _ _ _ _ _ _ seen act lead
  obtain ⟨p, before⟩ := prefixAt raw seen
  obtain ⟨path, eq⟩ := lead.reach a.service
  have d := eq.trans (before.trans depth)
  obtain ⟨tick, ok⟩ := checkedExit id _ _ reader installed _ _ out atEnd d
    (run.suffix (p.follow path))
  obtain ⟨held, value, header⟩ := reads out ok
  refine ⟨closed, atEnd, ?_, ?_, ?_, ?_⟩
  · change (if Nat.beq (e.depth z) 1 then
      Memory.first e id z = false ∧ ∃ w, e.tick z = .done (.returned w)
      else a.validExit z)
    rw [d, Nat.beq_refl, ite_eq_left rfl]
    exact ⟨later, out, tick⟩
  · suffices (Memory.view e id c fixed a pages query writes).state z = a.held out.callerMem
        from this.trans held
    simp only [Memory.view, later, Memory.last, tick, Bool.false_eq_true, ite_false]
  · simp only [Memory.view, later, Memory.last, tick, Layout.returned,
      Bool.false_eq_true, ite_false] at value ⊢
    exact value
  · simp only [Memory.view, later, Memory.last, tick, Bool.false_eq_true, ite_false]
      at header ⊢
    exact header

end Update.Machine.Caller.ReturnSlot
