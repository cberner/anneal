-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicAdapter
import ServiceSuffix
import ForwardFrame
import MachineResult

namespace Update.Machine
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

theorem Schedule.eq_of_fields {q r : Schedule}
    (events : q.events = r.events) (drops : q.drops = r.drops)
    (finish : q.finish = r.finish) (effect : q.effect = r.effect)
    (sub : q.subtree = r.subtree) (top : q.root = r.root) :
    q = r := by
  cases q
  cases r
  cases events
  cases drops
  cases finish
  cases effect
  cases sub
  cases top
  rfl

variable {σ τ : Type} {e : Engine σ} {a : Adapter σ τ}
    {db : Direct.Backend τ} {m : Call.Method} {id : Nat}
    {b : Direct.Instance} {init : Regs} {x : σ} {v : Call.Visit}
    {stack : Option (List Data → Prop)} {calls : Data → List Event}
    {publish : Option Data} {finish : List Event} {sub upper : List Request}

-- Only the finish call consumes the effect. Its answer contract
-- supplies exactly the publication cell, so the scheduler need not
-- preserve an arbitrary unobserved value when there was no finish.
private theorem scheduled {c code effect pc t es ds v root byte localCalls}
    (ran : Direct.Execute c code effect pc t es ds v root)
    (ok : Direct.Answers byte localCalls publish es effect) :
    Direct.Execute c code publish pc t es ds v root := by
  induction ran with
  | jump step _ ih => exact .jump step (ih ok)
  | check step yes _ ih => exact .check step yes (ih ok)
  | drop step _ ih => exact .drop step (ih ok)
  | call step _ ih =>
    exact .call step (ih (fun id args v h => ok id args v (.tail _ h)))
  | finish step set write _ ih =>
    have same := (ok _ _ _ (.head _)).1 rfl
    exact .finish step (same.symm.trans set) write
      (ih (fun id args v h => ok id args v (.tail _ h)))
  | done step => exact .done step

-- Retain the local service observations. There are no wrapper or
-- controller return values in the resulting schedule.
def ticket (v : Call.Visit) (publish : Option Data) (finish : List Event)
    (sub upper : List Request) : Schedule :=
  ⟨v.controller.events, v.controller.drops, finish, publish, sub, upper⟩

-- Transfer a property of the last worker block through both
-- continuations. No intermediate or public return value is supplied.
theorem retained {q : Schedule} {pos : σ → Nat} {keep : Nat → τ → Prop}
    {outer inner : WrapperInv σ} {worker : WorkerInv σ}
    (plan : m.run b init stack calls q.effect v)
    (events : q.events = v.controller.events) (drops : q.drops = v.controller.drops)
    (here : beginAt m m.outer outer x)
    (publicStep : Wrapper e a id m m.outer outer (beginAt m m.inner inner))
    (forward : Wrapper e a m.outer.target m m.inner inner
      (worker 0 init q.events q.drops q.requests))
    (control : Controller e a db m.config m.inner.target b q worker)
    (external : FrameClock e a id m m.outer outer pos)
    (middle : FrameClock e a m.outer.target m m.inner inner pos)
    (zero : ∀ y, worker 0 init q.events q.drops q.requests y → pos y = 0)
    (finishAt : ∀ pc s x t v root z, worker pc s [] [] [] x →
      Direct.step b.code pc s = some (t, .done v root) →
      Lead e m.inner.target pc 0 x z → keep (pos z) (a.state x)) :
    ∃ z, AtExit e a id x z v.outer.value v.outer.cell ∧
      Direct.Run db m.config (a.state x) q.requests (a.state z) ∧
        pos x = 0 ∧ keep (pos z) (a.state z) := by
  obtain ⟨_, body, answers, helper, cell, save, wrapper⟩ := plan
  have executed : Direct.Execute m.config b.code q.effect 0 init q.events q.drops
      v.controller.result v.controller.root := by
    rw [events, drops]
    exact scheduled body answers
  have workerRun : Invoked e a db m m.inner.target
      (worker 0 init q.events q.drops q.requests)
      v.controller.result v.controller.root q.requests pos keep :=
    fun y start => by
      obtain ⟨z, last, paid, kept⟩ := control.run finishAt executed start
      exact ⟨z, last, paid, zero y start, kept⟩
  have helperRun : Invoked e a db m m.outer.target
      (beginAt m m.inner inner) v.inner.value cell q.requests pos keep := by
    intro s start
    obtain ⟨z, atReturn, paid, holds⟩ := forward.run middle workerRun helper start
    rw [save] at atReturn
    exact ⟨z, atReturn, paid, holds⟩
  obtain ⟨z, exit, paid, holds⟩ := publicStep.run external helperRun wrapper here
  exact ⟨z, exit, paid, holds⟩

theorem Started.run
    (rules : Started m init b (ticket v publish finish sub upper) e a id db x)
    (plan : m.run b init stack calls publish v) :
    ∃ z, AtExit e a id x z v.outer.value v.outer.cell ∧
      Direct.Run db m.config (a.state x) (sub ++ upper) (a.state z) := by
  obtain ⟨outer, inner, worker, here, publicStep, forward, control⟩ := rules
  obtain ⟨z, done, paid, _⟩ := retained (keep := fun _ _ => True)
    (v := v) plan rfl rfl here publicStep forward control .constant .constant
    (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => True.intro)
  exact ⟨z, done, paid⟩

variable {before : τ} {post : τ → Result → Prop}

-- Relate the complete invocation to a successful *raw* return. No
-- callback schedule or final state is recovered from the postcondition.
theorem drive (code : Installed e id m b)
    (plan : m.run b init stack calls publish v)
    (check : ∀ y r, Direct.Run db m.config before (sub ++ upper) y →
      Actual v r → post y r) :
    Drives e id m b init db before (ticket v publish finish sub upper) post := by
  refine ⟨code, ?_⟩
  intro a input s start
  obtain ⟨_, dep, first, _, _, unique, finishAt, blocks⟩ := start
  obtain ⟨z, ⟨span, height, last, ok, val, root⟩, issued⟩ := blocks.run plan
  obtain ⟨out, done, store, value, header⟩ :=
    finishAt z (height.trans dep) last ok
  rw [first, ← store] at issued
  refine ⟨⟨out, span.finish done⟩, ?_⟩
  intro other run
  have eq := span.unique unique done run
  subst other
  exact ⟨issued, check _ _ issued ⟨value.trans val, header.trans root⟩⟩

-- The same local rules work for a relation of permitted service
-- choices. For each observed return, follow only transitions that
-- can still produce it. The rules have to hold before this selection.
theorem byService (rooted : Caller.Rooted e id) (steps : Caller.Statements e)
    (bounds : Caller.Stack.Sound e)
    (plan : m.run b init stack calls publish v)
    (check : ∀ y r, Direct.Run db m.config before (sub ++ upper) y →
      Actual v r → post y r) :
    Caller.ByService e id m b init db before (ticket v publish finish sub upper) post := by
  intro a pages input start boot external connected out ran
  obtain ⟨depth, here⟩ := rooted input start boot
  obtain ⟨state, _, _, _, rules⟩ := connected
  let possible := Caller.Restrict.reaches e a.service out
  let limited := Caller.Restrict.view a possible
  let view := Memory.view e id m.config m.fixed limited pages input
    (ticket v publish finish sub upper).requests
  have current : Caller.Current e view.service start id 0 start :=
    ⟨.first, depth.symm ▸ Nat.zero_lt_one, here⟩
  have valid : Started m init b (ticket v publish finish sub upper) e view id db start :=
    Caller.derive (Caller.Restrict.returning steps bounds external ran) current
      (Caller.Restrict.localRules (ok := possible) rules)
  obtain ⟨z, ⟨span, height, last, ok, val, root⟩, issued⟩ := valid.run plan
  have close : Complete e view id := Memory.finalStep
  obtain ⟨answer, done, held, value, header⟩ := close z (height.trans depth) last ok
  have same := Caller.Restrict.lastReturn external ran span done
  subst answer
  have first : view.state start = before := by
    dsimp only [view, Memory.view]
    rw [Memory.begin here depth]
    exact state
  rw [first, ← held] at issued
  exact ⟨issued, check _ _ issued ⟨value.trans val, header.trans root⟩,
    Memory.observe _ _ _ _ _ _ _⟩

theorem launch (code : Both id m b)
    (plan : m.run b init stack calls publish v)
    (check : ∀ y r, Direct.Run db m.config before (sub ++ upper) y →
      Actual v r → post y r) :
    Launch id m b init db before (ticket v publish finish sub upper) post := by
  have seq := drive (finish := finish) code.1.1 plan check
  have tb := drive (finish := finish) code.2.1 plan check
  have fromSeq := Memory.serves seq
  have fromTb := Memory.serves tb
  have one := Caller.certified Caller.initialSeq fromSeq
  have two := Caller.certified Caller.initialTb fromTb
  exact ⟨⟨⟨⟨seq, stack, calls, v, plan, rfl, rfl⟩, tb,
    Caller.fromReturn Caller.initialSeq (Caller.sequentialSteps id)
      (Caller.Stack.sequential id) one,
    Caller.fromReturn Caller.initialTb (Caller.borrowSteps id)
      (Caller.Stack.borrows id) two⟩, one, two⟩, fromSeq, fromTb,
    byService Caller.initialSeq (Caller.sequentialSteps id)
      (Caller.Stack.sequential id) plan check,
    byService Caller.initialTb (Caller.borrowSteps id)
      (Caller.Stack.borrows id) plan check⟩

end Update.Machine
