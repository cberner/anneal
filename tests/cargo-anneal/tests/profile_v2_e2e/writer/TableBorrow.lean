-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableBytes
import SlotEmpty

namespace TableBytes
open Trusted.MirSemantics Trusted.Framework Spec Dispatch TreeFlow Update Update.Machine
open Direct.Example (Cache backend dir initialCache)
open EmptyEdit (base bytes sliceTb)

noncomputable def config := Direct.slices base

private theorem law : backend.Contract config := by
  intro x _ p out _ _
  exact ⟨⟨⟨_, _, false⟩, rfl, rfl⟩, fun _ change => change⟩

-- The handler trace supplies a successful invocation directly. It
-- does not use any wrapper ABI or proof about the returned table.
private theorem rawCall {e : Engine StateTb} {f : EmptyEdit.Merge StateTb}
    {q : Query} {out : Out} (h : EmptyEdit.evaluate e f q = some out) :
    ∃ n, Caller.invoke e (EmptyEdit.mergeOnly e f) q n = some out := by
  obtain ⟨s, boot, run⟩ := EmptyEdit.runs h
  obtain ⟨n, all⟩ := (Caller.replay (e := e) (EmptyEdit.mergeOnly e f) s out).2 run
  refine ⟨n + 0, ?_⟩
  unfold Caller.invoke
  change e.boot q = .ok s at boot
  rw [boot]
  exact all 0

private def HistoryAt (i : Table.Invocation StateTb Cache)
    (reader : StateTb → Option Out) :=
  Descent.Versioned.Recorded bytes i.e 10
    (Call.cut false config absent bytes) Direct.Calls.deleteBytes
    (Driver.initial config bytes true absent) backend (Hit.history initialCache)
    sliceTb.visible initialCache Plan.idle.q i.adapter i.pages i.handler i.input (some reader)

-- Infer the absence of a deferred erase from the empty prior table.
-- No observation of the returned guard is an input to this argument.
private theorem noDebt {i : Table.Invocation StateTb Cache} {n : Nat} {out : Out}
    {reader : StateTb → Option Out}
    (run : Table.Recursive false config compareBytes (byteSeparator none)
      Direct.Calls.insertBytes Direct.Calls.deleteBytes backend empty grant
      bytes none Plan.idle.q)
    (engine : Caller.ReturnSlot.Installed 10 i.e reader) (h : HistoryAt i reader)
    (raw : Caller.invoke i.e i.handler i.input n = some out) :
    Table.Result false config compareBytes backend empty bytes none Plan.idle.q i out ∧
    Memory.owed i.pages out = some none ∧
      i.adapter.held out.callerMem = initialCache ∧
      Descent.Physical.Matches backend config (Hit.history initialCache) 0 0 [] ∧
      Descent.Versioned.Counted i.e i.handler i.input out sliceTb.visible 0 ∧
      Caller.ReturnSlot.AtReturn 10 i.e reader i.handler i.input out := by
  obtain ⟨d, _, _, _, ⟨_, _, _, ⟨_, versions⟩, _⟩, _⟩ := run
  obtain ⟨result, ⟨paid, held⟩, clock, frame⟩ :=
    versions StateTb i (Hit.history initialCache) sliceTb.visible reader engine
      (fun _ _ _ eq => by cases eq) (h.aligned d)
      n out raw
  refine ⟨result, ?_⟩
  obtain ⟨_, _, root, size, owed, _, _, _, debt, ⟨⟨after, done⟩, _⟩, next⟩ := result
  cases owed with
  | none => exact ⟨debt, held, paid, clock, frame⟩
  | some r =>
    obtain ⟨_, _, ⟨_, _, _, old, _⟩, _⟩ := next after done
    cases old

-- The empty removal owes no page. Use the same Tree Borrows call as
-- the empty-table example, now with a backend that permits publication.
example : ∃ out n, Caller.invoke sliceTb.e sliceTb.f sliceTb.q n = some out ∧
    Memory.root sliceTb.e.program 10 sliceTb.q out.callerMem = some none ∧
    Memory.owed sliceTb.pages out = some none ∧
    Descent.Versioned.Counted sliceTb.e sliceTb.f sliceTb.q out sliceTb.visible 0 ∧
    Caller.ReturnSlot.AtReturn 10 sliceTb.e (Caller.ReturnSlot.tagged sliceTb.e.program)
      sliceTb.f sliceTb.q out ∧
    Caller.ReturnSlot.Preserves 10 sliceTb.e (Caller.ReturnSlot.tagged sliceTb.e.program)
      sliceTb.f sliceTb.q out ∧
    Descent.Physical.Matches backend config (Hit.history initialCache) 0 0 [] ∧
    ∃ t : Table.Snapshot Cache, t.version = initialCache ∧
      Table.Ready backend config t ∧ Update.rows t.tree = [] := by
  have valid : TreeFlow.RemovePath.Inputs config dir (backend.read initialCache) :=
    ⟨⟨by decide, fun _ h => (by cases h), fun _ h => by cases h⟩,
      fun _ _ _ _ h => (by cases h), fun _ _ h => by cases h⟩
  have typed : Point.typed false bytes := fun h => by cases h
  obtain ⟨q, ret, _, _, run⟩ := EmptyEdit.tables.2 base _ backend law empty
    grant bytes none (fresh valid) typed
  have choice : q = Plan.idle.q := (ret (· = Plan.idle.q)).mp rfl
  subst q
  let w := EmptyEdit.idle sliceTb Direct.Calls.deleteBytes
  let history := Hit.history initialCache
  have ok : w.Prepared (Call.cut false config absent bytes) backend history :=
    ⟨rfl, rfl, rfl, rfl, (fun _ _ _ eq => by cases eq), rfl⟩
  let i : Table.Invocation StateTb Cache :=
    ⟨sliceTb.e, sliceTb.f, sliceTb.q, w.adapter history, sliceTb.pages⟩
  have account : HistoryAt i (Caller.ReturnSlot.tagged sliceTb.e.program) := by
    exact Descent.Versioned.Slot.ready (w := w)
      (init := Driver.initial config bytes true absent)
      (reader := Caller.ReturnSlot.tagged sliceTb.e.program) (k := bytes)
      ok EmptyEdit.slotCheck rfl
  obtain ⟨n, raw⟩ := rawCall EmptyEdit.sliceTbRecord
  let out : Out := ⟨EmptyEdit.success, sliceTb.q.callerMem⟩
  have actual : Caller.invoke sliceTb.e sliceTb.f sliceTb.q n = some out := raw
  obtain ⟨⟨_, _, root, size, owed, head, _, _, debt, _, next⟩, clear, call, paid, clock, frame⟩ :=
    noDebt (i := i) (reader := Caller.ReturnSlot.tagged sliceTb.e.program)
      (out := out) (n := n) run .borrows account actual
  cases Option.some.inj (debt.symm.trans clear)
  obtain ⟨_, t, _, _, _, version, _, ready, _, rows, _⟩ := next initialCache call.symm
  have returned : Memory.root sliceTb.e.program 10 sliceTb.q out.callerMem =
      some none := by
    change Memory.root sliceTb.e.program 10 sliceTb.q sliceTb.q.callerMem = some none
    redb_kernel_refl
  have live : out.callerMem ≠ ⟨[]⟩ := by
    intro empty
    have absent : Memory.root sliceTb.e.program 10 sliceTb.q ⟨[]⟩ = none := rfl
    rw [empty, absent] at returned
    cases returned
  have kept := Caller.ReturnSlot.preserves Caller.ReturnSlot.checkedExit
    .borrows frame sliceTb.pages debt live
  exact ⟨out, n, actual, returned, debt, clock, frame, kept, paid, t, version, ready, rows⟩

end TableBytes
