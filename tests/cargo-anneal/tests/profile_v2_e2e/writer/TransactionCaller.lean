-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionSource

namespace TransactionReplace
open MVCC Update Update.Machine TreeFlow
open Trusted.MirSemantics
open TransactionInsert (file)
open TransactionDirectory (page key)
open TransactionCreate (view)

-- With no deferred removal the old value has no pending page to
-- compare against the end of the transaction's write history.
theorem clear {p : Memory.Pages} {db : Spec.Store} {out : Out}
    (paid : Memory.owed p out = some none) : Memory.agrees p db out = true := by
  unfold Memory.agrees
  split
  · rename_i raw ret
    rw [Memory.owed, ret] at paid
    change (Memory.loan p out.callerMem raw).bind Memory.Loan.owed = some none at paid
    cases loan : Memory.loan p out.callerMem raw with
    | none => rw [loan] at paid; cases paid
    | some g =>
      rw [loan, Option.bind_some] at paid
      change g.backing.agrees db = true
      cases b : g.backing with
      | pending =>
        unfold Memory.Loan.owed at paid
        rw [b] at paid
        split at paid <;> cases paid
        rename_i excluded
        exact False.elim (excluded _ _ rfl)
      | _ => rfl
  · rfl

theorem installed : Plan.Installed update.id update.test.e := by
  change Plan.Installed (insertId false) engine
  rw [engine, SlotScan.engine]
  exact .ordinary

theorem applicable : update.trial.Valid false file.format (insertId false) :=
  ⟨installed, rfl, rfl, rfl, PageHistory.valid _ _ _⟩

def Returned (out : Out) :=
  Memory.root engine.program (insertId false) input out.callerMem =
    some (some ⟨page, 999, 1⟩) ∧ Memory.owed pages out = some none

-- Consume the insertion plan at the original leaf. The checker gives
-- an owned old value and a unique answer at all returning budgets.
theorem call (ran : check = true) :
    Table.confirms update.trial Direct.Calls.insertBytes method init plan = true ∧
    ∀ n out, FiniteTable.Returned update n out → Returned out := by
  have ok := (EmptyEdit.plans.2 file.layout).2.2.2.1
  obtain ⟨w, g, ret, _, complete⟩ := ok _ _ update.trial dir 0 view supply 999 key value
    applicable (PageEvents.contract _ _) table.live
    ⟨table.pages, table.valid, (table.budget view rfl).1⟩ (issue _ (paid ran))
  have eq : (w, g) = (path, grant) :=
    (ret (fun z => z = (path, grant))).mp (issue _ rfl)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  obtain ⟨out, _, _, only, _, _, _, ⟨_, root, _, due⟩, _⟩ := complete
  have prepared : task.Prepared method update.db update.log :=
    ⟨rfl, rfl, rfl, rfl, applicable.service, ready.2⟩
  obtain ⟨_, x, v, start, path, _, report⟩ := EditCheck.Worker.accepted prepared ran
  obtain ⟨n, works⟩ := Caller.finite path
  have raw : Caller.invoke task.t.e task.t.f task.t.q (n+0) = some v := by
    rw [Caller.invoke, start]
    exact works 0
  constructor
  · change (task.report method init).any _ = true
    rw [report, only _ _ raw]
    exact clear due
  · intro fuel y actual
    rw [only fuel y actual]
    exact ⟨root, due⟩

theorem accepted {s} (live : Loaded s) (ran : check = true) :
    FiniteTable.Accepted file s TransactionCreate.root update := by
  refine ⟨rfl, consistent live, table, ?_, installed, rfl, rfl, rfl, ?_⟩
  · change Table.Space false file.format Spec.compareBytes (Spec.byteSeparator none)
      update.db source supply key (some (TableBytes.encode (TableBytes.decode value)))
    rw [TableBytes.bytes]
    exact enough
  · have normalized : update.value.map TableBytes.encode = some value :=
      congrArg some (TableBytes.bytes value)
    unfold FiniteTable.Input.issue FiniteTable.Input.validate
    rw [normalized]
    exact issue _ ⟨paid ran, (call ran).1⟩

end TransactionReplace
