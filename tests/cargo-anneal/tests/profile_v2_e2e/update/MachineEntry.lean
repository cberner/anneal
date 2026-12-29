-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineEntrySpec
import MachineTrace

namespace Update.Machine
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow

variable {σ : Type} {e : Engine σ} {a : Layout σ}
  {service : Service σ} {last : StepResult σ TerminalOut}
  {pc id i : Nat} {x y z resumed : σ} {s t : Regs} {c : Config}
  {b : Direct.Instance} {effect : Option Data}

theorem BodySteps.instructions {ops}
    (h : BodySteps e a id pc i ops x s z t) :
    Direct.instructions s ops = some t := by
  induction h with
  | nil => rfl
  | cons _ _ write _ ih =>
    cases write with
    | bind value store _ =>
      simp only [Direct.instructions, value, store, Option.bind_eq_bind,
        Option.bind_some]
      exact ih
    | _ => exact ih

theorem BodySteps.run {ops}
    (h : BodySteps e a id pc i ops x s z t) (tail : Run e service last z) :
    Run e service last x := by
  induction h with
  | nil => exact tail
  | cons _ step _ _ ih => exact .more step (ih tail)

theorem Resume.run {op j es ds log} (h : Resume e a service c effect z t op y j s es ds log) :
    Run e service (.step y) z := by
  cases h with
  | jump step _ | check step _ => exact .stop step
  | drop _ run | call _ run _ | finish _ run _ _ _ _ => exact run.run

theorem Path.run {events drops log v root}
    (h : Path e a service c id b effect resumed pc x s events drops log v root) :
    Run e service (.step resumed) x := by
  induction h with
  | done _ pre _ _ _ _ _ step => exact pre.run (.stop step)
  | next _ pre _ called _ ih => exact pre.run (called.run.thenStep ih)

private theorem blockStep {bb}
    (block : b.code[pc]? = some bb)
    (prefixRun : Direct.instructions s bb.code = some t) :
    Direct.step b.code pc s = Direct.exit t bb.exit := by
  unfold Direct.step
  rw [block]
  change (do
    let u ← Direct.instructions s bb.code
    Direct.exit u bb.exit) = _
  rw [prefixRun]
  rfl

theorem Path.project {events drops log v root}
    (h : Path e a service c id b effect resumed pc x s events drops log v root) :
    Direct.Execute c b.code effect pc s events drops v root := by
  induction h with
  | @next i bb x s z t u op y j q es ds _ calls drops _ v root block pre term reply _ ih =>
    have step : Direct.step b.code i s = some (u, op) := by
      rw [blockStep block pre.instructions]
      exact term
    cases reply with
    | jump _ _ => exact .jump step ih
    | check _ yes => exact .check step yes ih
    | drop _ _ => exact .drop step ih
    | call _ _ _ => exact .call step ih
    | finish _ _ _ _ _ published write => exact .finish step published ⟨_, write⟩ ih
  | @done _ _ _ _ _ u v _ block pre term value header _ _ _ =>
    refine .done (t := u) ?_
    rw [blockStep block pre.instructions, term]
    rw [Direct.exit, value]
    change (do
      let root ← u 1000
      some (u, Direct.Transfer.done v root)) = _
    rw [header]
    rfl

end Update.Machine
