-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LastInput
import LastClock
import LastSlot
import LastMeasure
import LastClient
import ExitChanges

namespace Last
open WriterPage (page)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend Cache)
open Hit (engine c body pick supply)
open FirstInsert (key value image)
open Descent.Client Update.Descent

noncomputable def invocation : Table.Invocation State Cache :=
  ⟨engine, resume, input, adapter, resolve⟩

def Cleared := Finisher.Replayed source true c gone 0 sample []

private theorem invoke {i : Table.Invocation State Cache} {out : Out}
    {r : State → Option Out}
    (law : Table.Recursive true c compareWords pick Direct.Calls.insertWord
      body backend initial supply (key true) none schedule)
    (mode : Caller.ReturnSlot.Installed 11 i.e r)
    (valid : history.Valid backend ∧ Table.FromVersions descent true c
      Direct.Calls.insertWord body backend initial (key true) none schedule
      i history test.visible (some r) (some source))
    (run : Caller.invoke i.e i.handler i.input 3600 = some out) :
    Cleared ∧ Caller.ReturnSlot.Law ∧
    Table.Result true c compareWords backend initial (key true) none schedule i out ∧
    Versioned.Returned backend c schedule history (i.adapter.held out.callerMem) ∧
    Versioned.Counted i.e i.handler i.input out test.visible 1 ∧
    Caller.ReturnSlot.AtReturn 11 i.e r i.handler i.input out := by
  have hit : lookup (key true) tree.rows ≠ none := by
    intro miss
    have present : lookup (key true) tree.rows = some (value true) := by redb_kernel_refl
    cases miss.symm.trans present
  obtain ⟨prepared, result⟩ := Finisher.invoke (i := i) (reader := r) (t := tree) (h := history)
    (job := job) (cuts := .leaf) (g := Hit.root) (d := descent)
    law (fun _ => selected) rfl hit (submit _ rfl) mode valid run
  refine ⟨?_, result⟩
  have event : Driver.finish c gone 0 ∈ schedule.events :=
    .tail _ (.tail _ (.head _))
  exact Finisher.replayed (src := source) (r := sample) prepared event rfl rfl rfl

-- A single retirement occurs at the slot helper. Both ancestors
-- preserve that version. The guard retains its snapshot, with no
-- more page changes owed when the caller releases the guard.
def Final :=
  Caller.invoke engine resume input 3600 = some published ∧
  Cleared ∧ Versioned.Counted engine resume input published test.visible 1 ∧
  Caller.ReturnSlot.AtReturn 11 engine reader resume input published ∧
  Caller.ReturnSlot.Preserves 11 engine reader resume input published ∧
  Physical.Matches backend c history 0 1 [⟨page, .retire⟩] ∧
  adapter.held published.callerMem = retired ∧
  Direct.Run backend c prior [⟨page, .retire⟩] retired ∧
  Memory.value resolve retired.read published = some (some (value true)) ∧
  Memory.owed resolve published = some none ∧
  (∃ raw g, published.ret = .adtVal 0 (.tuple [.adtVal 1 (.tuple [raw])]) ∧
    (Memory.loan resolve published.callerMem raw).map Memory.Loan.data = some g ∧
    Guard.Quiet true g) ∧
  Memory.root engine.program 11 input published.callerMem = some none ∧
  ∃ t : Table.Snapshot Cache, t.version = retired ∧ t.root = none ∧
    Table.Ready backend c t ∧ Update.rows t.tree = []

theorem finalCall : Final := by
  obtain ⟨q, ret, _, _, law⟩ := EmptyEdit.tables.1 Hit.base _ backend
    (Direct.Example.Pages.validBackend true) initial supply (key true) none ready room
  have eq : q = schedule := (ret (· = schedule)).mp
    (Or.inr (submit _ ⟨⟨schedule, some .empty⟩, rfl, rfl⟩))
  subst q
  obtain ⟨_, _, raw, _, _, _, actual, post⟩ := exercise
  have done := raw.2.2.1
  have valid : history.Valid backend ∧ Table.FromVersions descent true c
      Direct.Calls.insertWord body backend initial (key true) none schedule
      invocation history test.visible (some reader) (some source) :=
    observed measured clocked inspected
  obtain ⟨cleared, exit, ⟨trace, old, root, n, due, header, _, _, debt, ⟨_, drop⟩, next⟩,
    ⟨paid, held⟩, clock, frame⟩ :=
    invoke (i := invocation) (r := reader) (out := published) law .ordinary valid done
  obtain ⟨_, empty, _, clear, _⟩ := post published actual
  cases Option.some.inj (debt.symm.trans clear)
  have noRoot : root = none := by
    have result := Option.some.inj (header.symm.trans empty)
    cases root with
    | none => rfl
    | some => cases result
  subst root
  have privateStore : invocation.serviceCall.adapter.held published.callerMem =
      retired := held
  rw [privateStore] at old trace next
  obtain ⟨_, t, _, _, _, state, head, ok, _, rows, _⟩ := next retired rfl
  have kept := Caller.ReturnSlot.preserves exit
    (r := reader) .ordinary frame resolve clear (by intro bad; cases bad)
  have lookupEq : lookup (key true) (Update.rows initial.tree) =
      some (value true) := by redb_kernel_refl
  rw [lookupEq] at old
  refine ⟨done, cleared, clock, frame, kept, paid, privateStore, trace, old, clear,
    ?_, empty, t, state, head, ok, rows.trans ?_⟩
  · rcases drop with absent | quiet
    · unfold Memory.value Memory.readWith at old
      rw [absent] at old
      cases old
    · exact quiet
  · redb_kernel_refl

end Last
