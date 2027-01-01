-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import VersionedEnd
import PlanSpec
import ExitFrame
import VersionedFilter
import VersionedFinish
import ServiceEnd

namespace Update.Descent.Versioned
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Public Machine.Caller
open Machine.Payment (History ordered charges)
open Machine.Publications (Arrived Complete writes)
open Physical (Matches)

variable {σ τ : Type}

variable {fixed : Bool} {k : Bytes} {d : Subcall}
    {e : Engine σ} {a : Adapter σ τ} {db : Direct.Backend τ}
    {c : Config} {id : Nat} {b : Direct.Instance} {init : Regs}
    {q : Schedule} {input : σ → Prop} {pc : Nat} {s : Regs}
    {es : List Event} {ds : List Data} {x : σ}
    {h : History τ} {pos : σ → Nat}

theorem machine (installed : Plan.Installed id e) :
    Rooted e id ∧ Statements e ∧ Stack.Sound e := by
  cases installed with
  | ordinary => exact ⟨initialSeq, sequentialSteps id, Stack.sequential id⟩
  | tagged => exact ⟨initialTb, borrowSteps id, Stack.borrows id⟩

-- Compute the accounting from the captured recursive returns and
-- actual private images. Restrict only after checking the original
-- service. The target is a machine state, since the same caller
-- memory can arise at different positions in a private history.
def restricted (e : Engine σ) (a : Adapter σ τ) (q : Schedule)
    (pos : σ → Nat) (z : σ) :=
  Restrict.view (instrument a q pos) (Restrict.toState e a.service z)

theorem observed {reader : Option (σ → Option Out)}
    {finisher : Option Finisher.Supply} {m : Call.Method}
    {before : τ} {pages : Memory.Pages} {query : Query} {z : σ} {out : Out}
    (known : Direct.Constructors (!m.fixed) q.events)
    (all : Publications.Complete q)
    (explains : Explains m.fixed m.config k q d)
    (law : Physical.Law m.fixed m.config k q d)
    (plan : Projected m b init q) (ends : ReturnBlocks.Checked e id m b)
    (installed : Plan.Installed id e)
    (selected : ∀ r, reader = some r → ReturnSlot.Installed id e r)
    (ready : ∀ src, finisher = some src → src.Ready m.fixed m.config q)
    (valid : h.Valid db) (boot : e.initial query x)
    (boundary : External e a.service)
    (localABI : OnHistory k d e id m b init db h pos before q a pages query x reader finisher)
    (path : Restrict.toState e a.service z x)
    (last : e.tick z = .done (.returned out)) :
    let limited := restricted e a q pos z
    Publications.Connected e id m b init db before q limited pages query x ∧
      Run e limited.service (.done (.returned out)) x ∧
      Returned db m.config q h (a.held out.callerMem) ∧
      pos x = 0 ∧ pos z = q.requests.length ∧ ReturnsAt e id z ∧ e.depth z = 1 ∧
      ∀ r, ReturnSlot.Installed id e r → r z = some out := by
  obtain ⟨entry, steps, bounds⟩ := machine installed
  obtain ⟨level, frame⟩ := entry _ _ boot
  let limited := restricted e a q pos z
  let active := Memory.view e id m.config m.fixed limited pages query q.requests
  have bodies : Header.Ready e active.service m.fixed q :=
    ⟨⟨id, installed⟩, fun i u v site reply => boundary i u v site reply.1, known⟩
  have run : Execution e limited.service x out :=
    Restrict.follows steps bounds boundary path last
  have here : Current e limited.service x id 0 x :=
    ⟨.first, level.symm ▸ Nat.zero_lt_one, frame⟩
  obtain ⟨state, owner, args, root, rules⟩ := localABI
  have smaller : Local k d e active db h pos id m b init q x reader finisher :=
    narrowedLocal (ok := Restrict.toState e a.service z) rules
  have obs : Local k d e active db h pos id m b init q x := by
    obtain ⟨ext, inside, top, mid, work⟩ := smaller
    refine ⟨?_, inside, top, mid, ?_⟩
    · cases reader with
      | none => exact ext
      | some r =>
        exact WrapperStore.keptAt (WrapperStore.linked ext.1 ends.outer)
          (ReturnSlot.frame run level (selected r rfl) (WrapperStore.Read.complete ext ends.outer))
    · cases finisher with
      | none => exact work
      | some src => exact finishWorker (ready src rfl) work
  obtain ⟨y, _, _, ⟨span, height, atEnd, ok, _, _⟩, held, zero, count⟩ :=
    exiting (a := active) (pos := pos) bodies all explains law rfl valid plan ends
      (run.route id m) here obs
  have finish : Machine.Complete e active id := Memory.finalStep
  obtain ⟨_, done, same, _, _⟩ := finish y (height.trans level) atEnd ok
  have eq : y = z := Restrict.exactEnd boundary path last span done
  subst y
  rw [last] at done
  cases done
  rw [← same] at held
  refine ⟨?_, run.run, held, zero, count, atEnd, height.trans level, ?_⟩
  · obtain ⟨outer, inner, _, _, work⟩ := obs
    exact ⟨state, owner, args, root, outer.complete ends.outer,
      inner.complete ends.inner,
      Descent.toWorker explains (toWorker bodies all law rfl valid ends.worker work)⟩
  · intro r actual
    exact (ReturnSlot.checkedExit _ _ _ r actual _ _ _
      atEnd (height.trans level) (run.suffix (Past.follow .first span))).2

end Update.Descent.Versioned
