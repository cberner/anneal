-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineCallSpec
import MachineEntry

namespace Update.Machine
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public

variable {σ : Type} {e : Engine σ} {a : Layout σ}
  {service : Service σ} {pc id i : Nat} {x z : σ} {s t : Regs}
  {b : Body} {env : Bindings} {links : List (Edge σ)} {r : Call.Return}

private theorem endpoint {ops} (h : Prefix e a id pc i ops x s z t) :
    ∃ n, Here e id pc n z := by
  induction h with
  | nil here => exact ⟨_, here⟩
  | cons _ _ _ _ ih => exact ih

private theorem observed {out}
    (h : Steps e a service id b env (.done (.returned out)) pc x s links r)
    (abi : Leave e a id) :
    a.returned out = some r.value ∧ a.header out.callerMem = r.cell := by
  induction h with
  | jump _ _ _ _ _ ih | invoke _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | done _ pre _ _ saved _ _ result =>
    obtain ⟨_, here⟩ := endpoint pre
    have pair := abi _ _ _ _ here result
    exact ⟨pair.1.trans saved, pair.2⟩

private theorem supply {edge : Edge σ} (h : Run e service (.step edge.resumed) edge.entry) :
    Supplied e service [edge] := by
  intro k hk
  cases List.mem_singleton.mp hk
  exact h

theorem bridge {m : Call.Method} {worker : Direct.Instance}
    (code : Installed e id m worker) : Bridge e id m worker := by
  refine ⟨code, ?_⟩
  intro a service init r visit abi path
  obtain ⟨initial, _, _, _, ⟨cell, saved, outer⟩, inner, ctl⟩ := path
  have child := inner.run (supply ctl.run)
  exact ⟨⟨initial, outer.run (supply child), observed outer abi⟩,
    fun _ _ _ replies =>
      ⟨replies.1, ctl.project, replies.2, inner.project, cell, saved, outer.project⟩⟩

end Update.Machine
