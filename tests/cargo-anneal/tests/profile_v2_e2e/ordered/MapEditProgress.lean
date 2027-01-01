-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MapEditSteps
import TableRecursive

namespace Ordered.Edit
open Trusted.MirSemantics
open Spec Dispatch TreeFlow Update Update.Machine Update.Table

variable {σ τ : Type} {fixed : Bool} {c : Config} {cmp : Compare}
    {db : Direct.Backend τ} {s : Snapshot τ} {k : Bytes} {value : Option Bytes}
    {ins del : Direct.Instance} {q : Schedule} {task : Descent.Subcall}
    {i : Invocation σ τ} {h : Payment.History τ} {x : σ} {pos : σ → Nat}

-- Obtain the next step at each reached block. Recurse only inside
-- a helper when looking for the first step back to caller depth.
private theorem route (installed : Plan.Installed (entry fixed value) i.e)
    (ok : Available fixed c s k value i x) :
    Caller.Route i.e (Caller.serve i.e i.handler) x (entry fixed value)
      (method fixed c s k value) (Below i.e (Caller.serve i.e i.handler)) := by
  obtain ⟨_, steps, stack⟩ := Descent.Versioned.machine installed
  exact ⟨guide steps stack ok.1, ok.2.1, ok.2.2.1, ok.2.2.2⟩

-- Use the issued controller execution to traverse the worker and
-- both wrappers. Read the actual public result and held version at
-- the final instruction. This direction has no invocation premise.
private theorem finish {id : Nat} {m : Call.Method} {b : Direct.Instance}
    {init : Regs} {before : τ}
    (constructors : Direct.Constructors (!m.fixed) q.events)
    (all : Publications.Complete q)
    (explains : Descent.Explains m.fixed m.config k q task)
    (plan : Projected m b init q) (ends : ReturnBlocks.Checked i.e id m b)
    (installed : Plan.Installed id i.e) (initial : i.e.initial i.input x)
    (valid : h.Valid db)
    (localABI : Descent.Versioned.OnHistory k task i.e id m b init db h pos before q
      i.serviceCall.adapter i.pages i.input x)
    (run : Caller.Route i.e (Caller.serve i.e i.handler) x id m
      (Below i.e (Caller.serve i.e i.handler))) :
    ∃ out, Machine.Run i.e (Caller.serve i.e i.handler) (.done (.returned out)) x ∧
      Descent.Versioned.Returned db m.config q h (i.adapter.held out.callerMem) := by
  obtain ⟨entry, _, _⟩ := Descent.Versioned.machine installed
  obtain ⟨level, frame⟩ := entry _ _ initial
  let a := Memory.view i.e id m.config m.fixed
    (Descent.Versioned.instrument i.serviceCall.adapter q pos) i.pages i.input q.requests
  have bodies : Header.Ready i.e a.service m.fixed q :=
    ⟨⟨id, installed⟩, fun _ _ _ _ reply => reply.2, constructors⟩
  have here : Caller.Current i.e a.service x id 0 x :=
    ⟨.first, level.symm ▸ Nat.zero_lt_one, frame⟩
  obtain ⟨z, _, _, ⟨span, height, returns, exit, _, _⟩, paid, _⟩ :=
    Descent.Versioned.exiting (a := a) (pos := pos) bodies all explains
      (Descent.Physical.replay explains) rfl valid plan ends run here localABI.2.2.2.2
  have last : Machine.Complete i.e a id := Memory.finalStep
  obtain ⟨out, done, held, _⟩ := last z (height.trans level) returns exit
  rw [← held] at paid
  exact ⟨out, span.finish done, paid⟩

theorem returned (known : Direct.Constructors (!fixed) q.events)
    (all : Publications.Complete q) (explains : Descent.Explains fixed c k q task)
    (plan : WorkerPlan fixed c ins del s k value q)
    (installed : Plan.Installed (entry fixed value) i.e) (initial : i.e.initial i.input x)
    (valid : h.Valid db)
    (localABI : FromHistory task fixed c ins del db s k value q i.serviceCall x h pos)
    (ok : Available fixed c s k value i x) :
    ∃ out, Machine.Run i.e (Caller.serve i.e i.handler) (.done (.returned out)) x ∧
      Descent.Versioned.Returned db c q h (i.adapter.held out.callerMem) := by
  have run := route installed ok
  cases value with
  | none =>
    change OnCode _ (Call.cut fixed c s.header k) _ _ _ at plan
    exact finish (m := Call.cut fixed c s.header k) (i := i) known all explains
      plan.1 (ReturnBlocks.cut installed (plan.2 installed)) installed initial valid localABI run
  | some v =>
    change OnCode _ (Call.put fixed c s.header k v) _ _ _ at plan
    exact finish (m := Call.put fixed c s.header k v) (i := i) known all explains
      plan.1 (ReturnBlocks.put installed (plan.2 installed)) installed initial valid localABI run

end Ordered.Edit
