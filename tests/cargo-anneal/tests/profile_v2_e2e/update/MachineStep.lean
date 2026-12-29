-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineTraceSpec

namespace Update.Machine
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Dispatch TreeFlow Public

variable {σ : Type} {e : Engine σ} {a : Layout σ}
  {service : Service σ} {last : StepResult σ TerminalOut}
  {pc id i : Nat} {x z : σ} {s t : Regs}

theorem Prefix.statements {ops}
    (h : Prefix e a id pc i ops x s z t) : Dispatch.statements s ops = some t := by
  induction h with
  | nil => rfl
  | cons _ _ write _ ih =>
    cases write with
    | assign value _ => simp only [Dispatch.statements, value]; exact ih
    | _ => exact ih

theorem Prefix.run {ops}
    (h : Prefix e a id pc i ops x s z t) (tail : Run e service last z) :
    Run e service last x := by
  induction h with
  | nil => exact tail
  | cons _ step _ _ ih => exact .more step (ih tail)

theorem Jump.finish {kind next}
    (h : Jump a z s kind next t) :
    Dispatch.finish s kind = some (t, .jump next) := by
  cases h with
  | go => rfl
  | switch read =>
    simp only [Dispatch.finish, transfer, Transfer.run, read]
    rfl
  | core inputs op _ =>
    cases op <;> simp only [Dispatch.finish, transfer, Transfer.run, inputs] <;> rfl

-- Separate the operand order from resolving references in the caller.
theorem invoke {ctl ops dst next vs args}
    (inputs : operands t ops = some vs) (plain : Ordinary vs)
    (values : actuals t vs = some args) :
    Dispatch.finish t (.call ctl ops ⟨dst, []⟩ (some next) .unreachable) =
      some (t, .invoke ctl args dst next) := by
  simp only [Dispatch.finish, transfer, Transfer.run, inputs,
    Option.bind_eq_bind, Option.bind_some]
  split
  · cases plain
  · simp only [Transfer.run, values, Option.bind_eq_bind, Option.bind_some]

end Update.Machine
