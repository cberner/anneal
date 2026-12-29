-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TraceRepaired
import EmptyCase

namespace MergeEdit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend Cache)
open Hit (c row pick)
open SplitEdit (target leafBytes key value)
open PlanDelete Descent.Client

open Descent

noncomputable def rowsByFrame :=
  [[], plan.q.subtree.drop 1, [], [], leafCharge]

private theorem short {g route bills} (x : Data)
    (h : Charges.Erase false c key g route [x] bills) : False := by
  cases h with
  | tip path => cases path

-- The forwarding windows are empty. The innermost window
-- contains the retirement of the small leaf. The parent's window
-- contains the merge and both remaining retirements. Check the
-- publishing stack separately in MergeEditCheck.
theorem ordered {g route bills}
    (h : Charges.Erase false c key g route cascade bills)
    (eq : Charges.total bills = plan.q.subtree) :
    (Subcall.cut g route).frames = [191, 190, 191, 181, 180] ∧
    bills = rowsByFrame := by
  cases h with
  | tip path =>
    obtain ⟨no, _⟩ := path
    cases no
  | @branch w op child _ _ _ bill bills answer lower _ _ _ =>
    cases lower with
    | branch twice => exact False.elim (short _ twice)
    | @tip j _ cost _ slotAt =>
      have paid : some [Request.mk j.a.p .retire] = some cost := slotAt
      cases Option.some.inj paid
      have same : Request.mk j.a.p .retire :: bill =
          Request.mk right.root .retire :: plan.q.subtree.drop 1 := by
        unfold Charges.total at eq
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.flatten_cons, List.flatten_nil,
          List.append_nil] at eq
        exact eq
      obtain ⟨first, rest⟩ := List.cons.inj same
      rw [first, rest]
      exact ⟨rfl, rfl⟩

-- Move the same retirement to the forwarding window.
-- Flattening the windows alone cannot detect this change.
noncomputable def shifted :=
  [[], plan.q.subtree.drop 1, [], leafCharge, []]

example : Charges.total shifted = plan.q.subtree := rfl

theorem groups {d : Subcall}
    (link : BoundTo true c compareWords pick backend start supply key none d)
    (law : Charges.Law true c key d) :
    Sample.Valid true c key d (completed.sample (some promoted)) ∧
    ¬ Charges.Each true c key cascade shifted d := by
  obtain ⟨ran, rfl⟩ := paid link
  obtain ⟨bills, perFrame, eq, unique⟩ := law.1 _ _ ran
  obtain ⟨frames, rfl⟩ := ordered (g := retained)
    (route := .branch parent (repairWith blank) (.tip job)) perFrame eq
  refine ⟨⟨cascade, rowsByFrame, ⟨?_, rfl⟩, rfl, rfl, perFrame⟩, ?_⟩
  · rw [frames]
    rfl
  · intro misplaced
    cases unique shifted misplaced

noncomputable def caller : Table.Invocation State Cache :=
  ⟨engine, resume, input, task.adapter history, test.pages⟩

def ReturnedAll :=
  ∀ n out, Caller.invoke engine resume input n = some out →
    Table.Result true c compareWords backend start key none plan.q caller out

theorem replay {x y}
    (entered : Descent.Client.locate task method init = some (x, 11))
    (worker : CallPause.Observed task watch x y Journal.start journal)
    (slot : view.abi.reg y 11 = some promoted)
    (passed : check = true) : ReturnedAll := by
  have ok : task.Prepared method backend history :=
    ⟨rfl, rfl, rfl, rfl, valid, issued⟩
  obtain ⟨ready, _⟩ := EmptyEdit.checker.2 _ _ task method init _ _ ok passed
  obtain ⟨q, ret, _, _, rule⟩ :=
    EmptyEdit.tables.1 Hit.base _ backend (Direct.Example.Pages.validBackend true)
      start supply key none current room
  have eq : q = plan.q :=
    (ret (· = plan.q)).mp (Or.inr (submit _ ⟨plan, selected, rfl⟩))
  rw [eq] at rule
  obtain ⟨d, bound, _, law, _, call⟩ := rule
  have observed : Sample.Valid true c key d (completed.sample (view.abi.reg y 11)) := by
    rw [slot]
    exact (groups bound law).1
  have audit := fromCuts (w := task) (a := task.adapter history) (m := method)
    (init := init) (k := key) (d := d) rfl rfl rfl entered
    (projections (w := task) (a := view) worker).1 observed
  have installed : Plan.Installed 11 engine := by
    change Plan.Installed 11 (SlotScan.run 11)
    rw [SlotScan.engine]
    exact .ordinary
  exact deliver (w := task) (h := history) (db := backend)
    (m := method) (k := key) (d := d) (init := init)
    law ready audit (call State caller installed)

end MergeEdit
