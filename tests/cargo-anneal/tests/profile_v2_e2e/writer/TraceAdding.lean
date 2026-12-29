-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TraceBatches
import SplitEditLayout
import TraceSites

namespace SplitEdit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend Cache)
open Hit (c row pick)
open WriterPage (page)

open Descent Descent.Client

noncomputable def view := localView task method (task.adapter history)
noncomputable def watch := monitor true test.e view

-- The split publishes both private buffers and the old leaf's
-- retirement together in conditional_free. Read the stack with the
-- active frame first, then its callers, down to the public wrapper.
def onSplit : CallStack :=
  [(162, 0, 7), (172, 1, 5), (137, 259, 7),
   (84, 5, 10), (34, 4, 2), (7, 1, 15)]

noncomputable def posts : List Posting := [(onSplit, plan.q.subtree)]

noncomputable def checkpoint (_ : Nat) (s : State) : Journal :=
  let pos := test.visible s
  ⟨⟨[], Payment.batch plan.q 0 pos, []⟩, if pos == 0 then [] else posts⟩

noncomputable def completed : Ledger :=
  ⟨[(137, some received)], [], [plan.q.subtree]⟩

noncomputable def journal : Journal := ⟨completed, posts⟩

noncomputable def caller : Table.Invocation State Cache :=
  ⟨engine, resume, input, task.adapter history, test.pages⟩

def ReturnedAll :=
  ∀ n out, Caller.invoke engine resume input n = some out →
    Table.Result true c compareWords backend start key (some value) plan.q caller out

theorem replay {x y}
    (entered : Descent.Client.locate task method init = some (x, 14))
    (worker : CallPause.Observed task watch x y Journal.start journal)
    (slot : view.abi.reg y 14 = some received)
    (passed : check = true) : ReturnedAll := by
  have ok : task.Prepared method backend history :=
    ⟨rfl, rfl, rfl, rfl, valid, issued⟩
  obtain ⟨ready, _⟩ := EmptyEdit.checker.2 _ _ task method init _ _ ok passed
  obtain ⟨q, ret, _, _, rule⟩ :=
    EmptyEdit.tables.1 Hit.base _ backend (Direct.Example.Pages.validBackend true)
      start feed key (some value) current room
  have eq : q = plan.q := (ret (· = plan.q)).mp (submit _ rfl)
  rw [eq] at rule
  obtain ⟨d, bound, answers, law, _, call⟩ := rule
  have observed : Sample.Valid true c key d (completed.sample (view.abi.reg y 14)) := by
    rw [slot]
    exact (checked bound answers law).1
  have audit := fromCuts (w := task) (a := task.adapter history) (m := method)
    (init := init) (k := key) (d := d) rfl rfl rfl entered
    (projections (w := task) (a := view) worker).1 observed
  have installed : Plan.Installed 7 engine := by
    change Plan.Installed 7 (SlotScan.run 7)
    rw [SlotScan.engine]
    exact .ordinary
  exact deliver (w := task) (h := history) (db := backend)
    (m := method) (k := key) (d := d) (init := init)
    law ready audit (call State caller installed)

end SplitEdit
