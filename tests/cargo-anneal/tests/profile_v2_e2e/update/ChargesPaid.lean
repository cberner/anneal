-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ChargesInsert
import ChargesDelete
import ChargesUnique

namespace Update.Descent.Charges
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}
variable {fixed : Bool} {c : Config} {k : Bytes} {d : Subcall}
    {ys : List Data} {bills : List (List Request)}

private theorem issued {ctx : List Publish.Context} {ps : List Frame.Code}
    (h : Insert ctx ps ys bills) :
    Publish.writes ctx ps ys = some (total bills) := by
  induction h with
  | leaf result =>
    rw [Publish.writes, later]
    exact result
  | branch _ value upper ih =>
    rw [Publish.writes, later, value]
    -- Reduce the child bind before rewriting under its continuation.
    -- Rewriting the function itself would require funext.
    rw [Option.bind_eq_bind, Option.bind_some, ih]
    rw [Option.bind_eq_bind, Option.bind_some, upper]
    rfl

private theorem removed {g : Data} {route : Publish.Route}
    (h : Erase fixed c k g route ys bills) :
    Publish.charged fixed c k g route ys (total bills) := by
  induction h with
  | tip path result =>
    rw [later, later, later, List.append_nil, List.append_nil]
    exact ⟨path, result⟩
  | branch _ ran leaf pass ih =>
    rw [later, later, List.append_nil]
    exact ⟨_, ih, _, _, ran, leaf, pass, rfl⟩

theorem runs (ok : Each fixed c k ys bills d) :
    d.Runs fixed c k ys (total bills) := by
  cases d with
  | idle => cases ok
  | put => exact ⟨ok.1, issued ok.2⟩
  | miss =>
    obtain ⟨path, rfl⟩ := ok
    exact ⟨path, noWrites _⟩
  | cut => exact removed ok

private theorem assign : Assigned fixed c k d := by
  intro values rs ran
  suffices ∃ bs, Each fixed c k values bs d ∧ total bs = rs by
    obtain ⟨bs, once, paid⟩ := this
    exact ⟨bs, once, paid, fun _ => unique once⟩
  cases d with
  | idle => cases ran
  | put =>
    obtain ⟨bs, charged, eq⟩ := billsForInsert ran.2
    exact ⟨bs, ⟨ran.1, charged⟩, eq⟩
  | miss =>
    obtain ⟨forward, rfl⟩ := ran
    exact ⟨_, ⟨forward, rfl⟩, noWrites _⟩
  | cut => exact billsForDelete ran

theorem checked : Law fixed c k d := by
  refine ⟨assign, ?_⟩
  intro σ τ e a path dst y localRead
  obtain ⟨ys, bills, entered, returned, grouped, each⟩ := localRead
  refine ⟨ys, entered, returned, ?_⟩
  rw [all grouped]
  exact runs each

end Update.Descent.Charges
