-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineStep
import Init.Data.List.Lemmas

namespace Update.Machine
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Dispatch TreeFlow Public

variable {σ : Type} {e : Engine σ} {a : Layout σ}
  {service : Service σ} {last : StepResult σ TerminalOut}
  {pc id : Nat} {x y : σ} {s : Regs} {links : List (Edge σ)}
  {b : Body} {env : Bindings} {r : Call.Return}

theorem Run.thenStep (first : Run e service (.step y) x)
    (next : Run e service last y) : Run e service last x := by
  generalize eq : StepResult.step y = out at first
  induction first with
  | stop h => exact .more (h.trans eq.symm) next
  | more h _ ih => exact .more h (ih eq)
  | leaf h p _ ih => exact .leaf h p (ih eq)
  | direct h p =>
    cases eq
    exact .leaf h p next

theorem Next.run (h : Next e service x y) : Run e service (.step y) x := by
  cases h with
  | tick step => exact .stop step
  | external called ok => exact .direct called ok

theorem Segment.run {depth path} (h : Segment e service depth x y path) :
    Run e service (.step y) x := by
  induction h with
  | stop step _ => exact step.run
  | more step _ _ ih => exact step.run.thenStep ih

def Supplied (e : Engine σ) (service : Service σ) (links : List (Edge σ)) :=
  ∀ k, k ∈ links → Run e service (.step k.resumed) k.entry

theorem Boundary.run {ctl callee change}
    (child : Boundary e a service ctl x y callee change links)
    (given : Supplied e service links) : Run e service (.step y) x := by
  cases child with
  | child _ call =>
    obtain ⟨step, _, rfl, _⟩ := call
    exact .more step (given _ (.head _))
  | other _ h _ => exact h.run

theorem Steps.run (h : Steps e a service id b env last pc x s links r)
    (given : Supplied e service links) : Run e service last x := by
  induction h with
  | jump _ pre step _ _ ih => exact pre.run (.more step (ih given))
  | invoke _ pre _ _ _ _ _ _ _ called _ ih =>
    have one := called.run (fun k hk => given k (List.mem_append_left _ hk))
    exact pre.run (one.thenStep (ih (fun k hk => given k (List.mem_append_right _ hk))))
  | done _ pre _ _ _ _ _ step => exact pre.run (.stop step)

private theorem blockStep {bb t}
    (block : b.basicBlocks[pc]? = some bb)
    (prefixRun : statements s bb.statements = some t) :
    step b pc s = Dispatch.finish t bb.terminator := by
  unfold step
  rw [block]
  change (do
    let u ← statements s bb.statements
    Dispatch.finish u bb.terminator) = _
  rw [prefixRun]
  rfl

theorem Steps.project (h : Steps e a service id b env last pc x s links r) :
    Walk b env pc s r.calls r.value r.owner r.cell := by
  induction h with
  | jump block pre _ op _ ih =>
    refine .jump ?_ ih
    rw [blockStep block pre.statements]
    exact op.finish
  | invoke block pre term ops plain vals _ reply _ _ _ ih =>
    refine .call ?_ reply ih
    rw [blockStep block pre.statements, term]
    exact Machine.invoke ops plain vals
  | done block pre term value _ receiver root _ =>
    dsimp only
    rw [receiver, root]
    apply Walk.done
    rw [blockStep block pre.statements, term]
    simp only [Dispatch.finish, transfer, Transfer.run, value]
    rfl

end Update.Machine
