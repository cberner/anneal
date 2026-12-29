-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TraceSplit

namespace SplitEdit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend Cache)
open Hit (c row pick)
open WriterPage (page)


open Descent
noncomputable def received := success (Call.response path (Call.slotValue path)).arg

private theorem one {d : Subcall} {ys bills}
    (bound : BoundTo true c compareWords pick backend start feed key (some value) d)
    (legal : Charges.Each true c key ys bills d) :
    ∃ y bill, ys = [y] ∧ bills = [bill] := by
  cases d with
  | idle | miss | cut => cases bound
  | put ctx ps es =>
    obtain ⟨w, g, ret, rfl, _⟩ := bound
    have eq : (w, g) = (path, grant 2) :=
      (ret (fun z => z = (path, grant 2))).mp (submit _ rfl)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    obtain ⟨_, charged⟩ := legal
    cases charged with
    | leaf => exact ⟨_, _, rfl, rfl⟩

theorem oneBill {d : Subcall}
    (bound : BoundTo true c compareWords pick backend start feed key (some value) d)
    (answers : Explains true c key plan.q d)
    (law : Charges.Law true c key d) :
    Charges.Each true c key [received] [plan.q.subtree] d ∧
    ∀ other, Charges.Each true c key [received] other d → other = [plan.q.subtree] := by
  obtain ⟨_, ⟨ys, ran⟩, all⟩ := answers Site.descendInsert
    (Grow.Source.call { path.up.a with n := 3 } true) received (.tail _ (.head _)) rfl
  obtain ⟨bs, assigned, paid, unique⟩ := law.1 _ _ ran
  obtain ⟨y, bill, rfl, rfl⟩ := one bound assigned
  have head : y = received := Option.some.inj (all _ _ ran).1
  have same : bill = plan.q.subtree := by
    rw [Charges.total, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.flatten_cons, List.flatten_nil, List.append_nil] at paid
    exact paid
  subst y bill
  exact ⟨assigned, unique⟩

end SplitEdit
