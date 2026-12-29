-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineCode
import PlanSmall
import TableRunSpec
import VersionedClient
import VersionedCases
import ExitChanges
import HitStart

namespace TableBytes
open Trusted.MirSemantics Trusted.Framework Spec Dispatch Update Update.Machine
open WriterPage (page)
open Direct.Example (Cache backend dir cfg initialCache)

def empty : Table.Snapshot Cache := ⟨initialCache, dir, 0, none, 0⟩

theorem fresh {c : Config} (h : TreeFlow.RemovePath.Inputs c dir
    (backend.read initialCache)) : Table.Ready backend c empty :=
  ⟨fun _ => rfl, h, rfl, by decide, fun _ e => by cases e⟩

-- The byte-slice call must compute the allocation sizes. A request
-- for any size other than 21 would get a zero-length buffer.
def grant : Feed.Supply :=
  ⟨fun _ => false, fun _ n => ⟨page, if n = 21 then FirstInsert.spare else []⟩⟩

open FirstInsert

-- Use the schedule-based rule for the old value. Reconstruct the
-- resulting table independently from observed physical versions.
private theorem oldValue {p : Prop} {query : Query} {out : Out}
    (run : Table.Run false (c false) compareBytes Direct.Calls.insertBytes
      Direct.Calls.deleteBytes backend empty (key false) (some (value false))
        (schedule false))
    (ready : p ∧ Caller.Aligned (engine false) (insertId false) (method false)
      (body false) (init false) backend initialCache (schedule false) (adapter false)
      FirstInsert.grantPages (resume false) query)
    (raw : Caller.invoke (engine false) (resume false) query 3600 = some out) :
    Memory.value FirstInsert.grantPages
      (backend.read ((adapter false).held out.callerMem)) out = some none :=
  (run State ⟨engine false, resume false, query, adapter false, FirstInsert.grantPages⟩
    .ordinary (Publications.forget ready.2) _ _ raw).2.1

private def Recorded (b : Bool) (e : Engine State) (q : Query) :=
  Descent.Versioned.Recorded (key b) e (insertId b) (method b) (body b) (init b)
    backend (history b) (test b).visible initialCache (schedule b) (adapter b)
    FirstInsert.grantPages (resume b) q

private theorem aligned (b : Bool) (ok : check b = true) :
    Recorded b (engine b) (input b) :=
  Descent.Versioned.ready (w := task b) (init := init b) (prepared b) ok rfl

-- Take the return block from the program installed for this reader.
private theorem outer {σ : Type} {e : Engine σ}
    (entry : Plan.Installed (insertId false) e) :
    ReturnBlocks.Wrapper e (insertId false) (method false)
      (method false).outer := by
  have both := Machine.variableWidth.1 (c false) TreeFlow.absent
    (key false) (value false)
  have code : Machine.Installed e (insertId false) (method false)
      Direct.Calls.insertBytes := by
    cases entry with
    | ordinary => exact both.1.1
    | tagged => exact both.2.1
  exact (ReturnBlocks.put entry code).outer

-- Here the worker starts at zero and one particular callback
-- advances the version by one. Reconstruct the page run and full
-- output using the local history rule on the captured invocation.
private theorem applyBytes {e : Engine State} {reader : State → Option Out}
    {q : Query} {fuel : Nat} {out : Out}
    (run : Table.Recursive false (c false) compareBytes (byteSeparator none)
      Direct.Calls.insertBytes Direct.Calls.deleteBytes backend empty grant
      (key false) (some (value false)) (schedule false))
    (installed : Caller.ReturnSlot.Installed (insertId false) e reader)
    (seen : Recorded false e q)
    (raw : Caller.invoke e (resume false) q fuel = some out) :
    Table.Result false (c false) compareBytes backend empty (key false)
      (some (value false)) (schedule false)
      ⟨e, resume false, q, adapter false, FirstInsert.grantPages⟩ out ∧
      Descent.Versioned.Returned backend (c false) (schedule false) (history false)
        ((adapter false).held out.callerMem) ∧
      Descent.Versioned.Counted e (resume false) q out (test false).visible 1 ∧
      Caller.ReturnSlot.AtReturn (insertId false) e reader (resume false) q out := by
  obtain ⟨d, _, _, _, ⟨_, _, _, ⟨slots, versions⟩, _⟩, _⟩ := run
  let i : Table.Invocation State Cache :=
    ⟨e, resume false, q, adapter false, FirstInsert.grantPages⟩
  have code := outer (Caller.ReturnSlot.engine installed)
  exact versions State i (history false) (test false).visible reader installed
    (prepared false).physical
    (Caller.ReturnSlot.observed slots installed code (seen.aligned d))
    fuel out raw

-- Repeat the projection on this same call with a later retirement
-- already in the supplied log. Its returned memory must identify
-- version one, even though the transaction continues to version two.
private theorem earlier {e : Engine State} {query : Query} {out : Out}
    (run : Table.Recursive false (c false) compareBytes (byteSeparator none)
      Direct.Calls.insertBytes Direct.Calls.deleteBytes backend empty grant
      (key false) (some (value false)) (schedule false))
    (installed : Plan.Installed (insertId false) e)
    (seen : Descent.Versioned.Recorded (key false) e (insertId false) (method false)
      (body false) (init false) backend extended (test false).visible initialCache
      (schedule false) ((task false).adapter extended) FirstInsert.grantPages (resume false) query)
    (raw : Caller.invoke e (resume false) query 3600 = some out) :
    let held := ((task false).adapter extended).held out.callerMem
    Descent.Versioned.Returned backend (c false) (schedule false) extended held ∧
      Descent.Versioned.Counted e (resume false) query out (test false).visible 1 ∧
      held = extended.state 1 ∧ held ≠ extended.state 2 := by
  obtain ⟨d, _, _, _, ⟨_, _, versions, _⟩, _⟩ := run
  let i : Table.Invocation State Cache :=
    ⟨e, resume false, query, (task false).adapter extended, FirstInsert.grantPages⟩
  obtain ⟨returned, clock⟩ := (versions State i extended (test false).visible installed
    retiredAfter.1 (seen.aligned d) 3600 out raw).2
  refine ⟨returned, clock, returned.2, ?_⟩
  intro eq
  apply retiredAfter.2.2
  exact ⟨returned.1, eq.symm.trans returned.2⟩

-- Use the returned caller's transaction for the new one-row table.
example : ∃ out,
    Caller.invoke (engine false) (resume false) (input false) 3600 = some out ∧
    Memory.value FirstInsert.grantPages
      (backend.read ((adapter false).held out.callerMem)) out = some none ∧
    Memory.owed FirstInsert.grantPages out = some none ∧
    Descent.Versioned.Counted (engine false) (resume false)
      (input false) out (test false).visible 1 ∧
    Caller.ReturnSlot.AtReturn (insertId false) (engine false)
      (Caller.ReturnSlot.plain (engine false).program) (resume false) (input false) out ∧
    Caller.ReturnSlot.Preserves (insertId false) (engine false)
      (Caller.ReturnSlot.plain (engine false).program) (resume false) (input false) out ∧
    (adapter false).held out.callerMem = store false true ∧
    (let held := ((task false).adapter extended).held out.callerMem
     Descent.Versioned.Returned backend (c false) (schedule false) extended held ∧
       Descent.Versioned.Counted (engine false) (resume false)
         (input false) out (test false).visible 1 ∧
       held = extended.state 1 ∧ held ≠ extended.state 2) ∧
    Descent.Physical.Matches backend (c false) (history false) 0 1 [request false] ∧
    (schedule false).events.flatMap (Publications.writes (schedule false)) = [request false] ∧
    ∃ t : Table.Snapshot Cache, t.version = (adapter false).held out.callerMem ∧
      t.root = some (page, 999) ∧ Table.Ready backend (c false) t ∧
      Update.rows t.tree = [(key false, value false)] := by
  obtain ⟨pages, valid, room⟩ := available false
  have space : Table.Space false (c false) compareBytes (byteSeparator none)
      backend empty grant (key false) (some (value false)) := ⟨valid, room⟩
  obtain ⟨q, ret, complete, flat, run⟩ := EmptyEdit.tables.2 cfg _ backend
    (Direct.Example.Pages.validBackend false) empty grant _ _ (fresh pages) space
  have eq : q = schedule false := (ret (· = schedule false)).mp rfl
  subst q
  obtain ⟨_, facts, _, ⟨out, actual⟩, see⟩ := exercise.2
  obtain ⟨raw, _, _, _, noDebt, returned, _⟩ := see out actual
  let i : Table.Invocation State Cache :=
    ⟨engine false, resume false, input false, adapter false, FirstInsert.grantPages⟩
  have old := oldValue flat.1.1 facts raw.2.2.1
  obtain ⟨⟨_, _, root, n, owed, head, _, _, due, _, next⟩, ⟨paid, held⟩, clock, frame⟩ :=
    applyBytes (e := engine false) (q := input false) run .ordinary
      (aligned false checkedSlices) raw.2.2.1
  cases Option.some.inj (due.symm.trans noDebt)
  have header : Plan.Trial.headerAt root n = some ⟨page, 999, 1⟩ :=
    Option.some.inj (head.symm.trans returned)
  have here : root = some (page, 999) := by
    cases root with
    | none => cases header
    | some x => cases x; cases header; rfl
  obtain ⟨_, t, _, _, _, version, atRoot, ready, _, rows, _⟩ :=
    next (i.adapter.held out.callerMem) rfl
  have live : out.callerMem ≠ ⟨[]⟩ := by
    intro empty
    have absent : Memory.root (engine false).program (insertId false)
        (input false) ⟨[]⟩ = none := rfl
    rw [empty, absent] at returned
    cases returned
  have kept := Caller.ReturnSlot.preserves Caller.ReturnSlot.checkedExit
    .ordinary frame FirstInsert.grantPages due live
  have prefixOnly := earlier (e := engine false) (query := input false) run .ordinary
    (Descent.Versioned.through (w := task false) (init := init false) (h := extended)
      (ws := (history false).writes) prefixReady ⟨[(page, none)], rfl⟩ checkedSlices rfl)
    raw.2.2.1
  exact ⟨out, raw.2.2.1, old, due, clock, frame, kept, held, prefixOnly,
    paid, complete.symm, t, version, atRoot.trans here, ready, rows⟩

open TreeFlow

-- Removing or repeating the builder changes the number of writes.
-- The handle constructor alone cannot publish this page.
private def service (id : Nat) := Event.call id [] unit

example : ¬ Publications.Complete { schedule false with events := [] } := by
  intro bad
  have impossible : [request false] = [] := bad
  cases impossible

example : ¬ Publications.Complete { schedule false with
    events := [service Site.buildLeaf, service Site.buildLeaf] } := by
  intro bad
  have impossible : [request false] = [request false, request false] := bad
  cases impossible

example : ¬ Publications.Complete { schedule false with
    events := [service Site.newRoot] } := by
  intro bad
  have impossible : [request false] = [] := bad
  cases impossible

end TableBytes
