-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TraceGuard
import TableInput
import TableChoice

namespace Hit
open WriterPage (page)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog PlanDelete Update Update.Machine
open Direct.Example (backend)
open Descent.Client

theorem interpreted {d : Descent.Subcall}
    (link : Descent.BoundTo true c compareWords pick backend TableExample.start
      supply key none d) :
    d = .cut saved (.tip job) ∧ d.Runs true c key values [] ∧
    Descent.Charges.Each true c key values [[], [], []] d := by
  cases d with
  | idle | put => cases link
  | miss =>
    exact False.elim (Table.exclusive (Table.succeeded link)
      (submit (fun _ => True) trivial))
  | cut g route =>
    obtain ⟨j, w, a, i, v, ret, ids, old, guard, ⟨ps, cuts⟩, accounts⟩ := link
    have eq : (j, w, a) = (job, .leaf, root) :=
      (ret (fun z => z = (job, .leaf, root))).mp (submit _ rfl)
    obtain ⟨rfl, rest⟩ := Prod.mk.inj eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
    have ix : [1] = [i] := ids
    cases (List.cons.inj ix).1
    have entry : some (key, little 8 9) = some (key, v) := old
    cases (Prod.mk.inj (Option.some.inj entry)).2
    have same : g = saved := by
      rw [guard]
      redb_kernel_refl
    cases same
    have ran : Publish.charged false c key saved route values [] :=
      (accounts.charges ps cuts values []).1.mpr ⟨continued cuts, rfl⟩
    cases accounts.issued
    exact ⟨rfl, ran, .tip ran.1 ran.2⟩

theorem witnessed {d : Descent.Subcall}
    (link : Descent.BoundTo true c compareWords pick backend TableExample.start
      supply key none d) : Descent.Client.Audit key d
    engine 11 method body init schedule (adapter held) resolve resume input := by
  obtain ⟨ids, _, each⟩ := interpreted link
  apply audited (w := task) rfl rfl rfl read
  refine ⟨values, [[], [], []], ⟨?_, rfl⟩, rfl, rfl, each⟩
  rw [ids]
  rfl

end Hit
