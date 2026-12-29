-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TaggedWordEnd
import TaggedSliceEnd
import CheckedCalls

namespace FirstInsert.Tagged
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update Update.Machine
open Spec Dispatch TreeFlow TreeEdit PageLog
open WriterPage (page)
open Direct.Example (backend initialCache cfg Cache)
open Direct.Example.Pages (cmp)
open TableBytes (empty fresh)

variable (fixed : Bool)

private def grant : Feed.Supply :=
  ⟨fun _ => false, fun _ n => ⟨page, if n = required fixed then spare else []⟩⟩

def Finite {σ : Type} (t : EditCheck.Case σ) :=
  CheckedCalls.Covers fixed (c fixed) (cmp fixed) empty (key fixed) (some (value fixed))
    (schedule fixed) t (history fixed) (grant fixed) 3600

private theorem operation {σ : Type} (t : EditCheck.Case σ)
    (valid : (Plan.Trial.mk t backend (history fixed) 3600).Valid fixed (c fixed)
      (insertId fixed))
    (ok : (EditCheck.Worker.mk t (workerId fixed) (body fixed) (schedule fixed) 3600 none).check
      (method fixed) (init fixed) = true)
    (invoked : Caller.invoke t.e t.f t.q 3600 = some (firstReturn fixed)) :
    Finite fixed t := by
  obtain ⟨pages, sizes, space⟩ := available fixed
  let w := Plan.spawn (c fixed) page spare (key fixed) (value fixed)
  refine CheckedCalls.covered (fixed := fixed) (v := some (value fixed))
    (k := key fixed) (s := empty) (cmp := cmp fixed) (c := c fixed)
    (f := grant fixed) (h := history fixed) (fuel := 3600) (t := t)
    w ?_ (Direct.Example.Pages.validBackend fixed) (fresh pages) ?_
    ?_ valid rfl ?_ ⟨3600, _, invoked, rfl⟩
  · cases fixed
    · exact EmptyEdit.tables.2 cfg
    · exact EmptyEdit.tables.1 cfg
  · cases fixed <;> exact ⟨sizes, space⟩
  · intro post h
    cases fixed <;> exact h
  · change (Plan.Trial.mk t backend (history fixed) 3600).adding fixed (c fixed)
      (body fixed) absent (key fixed) (value fixed) w = true
    rw [Plan.Trial.adding, Plan.Trial.check, Bool.and_eq_true]
    cases fixed <;> exact ⟨(FirstInsert.prepared _).checked, ok⟩

-- Only the observed results are shared between the two machines.
-- Each run must account for every service in the same order.
def Agreement :=
  let t := test fixed
  let out := firstReturn fixed
  let q := schedule fixed
  Caller.invoke (engine fixed) (FirstInsert.resume fixed) (input fixed) 3600 = some out ∧
    EmptyEdit.Invoked t.e t.f t.q out ∧
    (∃ x, t.e.initial t.q x ∧ EmptyEdit.Calls t.e t.f out calls x) ∧
    (task fixed).check (method fixed) (init fixed) = true ∧
    Finite fixed (FirstInsert.test fixed) ∧ Finite fixed t ∧
    t.saved out.callerMem = 1 ∧
    out.ret = EmptyEdit.success ∧
    Memory.root t.e.program t.id t.q out.callerMem = some (some ⟨page, 999, 1⟩) ∧
    Memory.buffer out.callerMem (EmptyEdit.ptr 14) 64 = some (image fixed) ∧
    Table.Result fixed (c fixed) (cmp fixed) backend empty (key fixed) (some (value fixed))
      q (Table.invocation t (history fixed) q) out

private theorem observed {σ : Type} {e : Engine σ} {h : EmptyEdit.Stub σ}
    {q : Query} {out : Out} (seen : EmptyEdit.record e h q calls = some out) :
    EmptyEdit.Invoked e h q out ∧
      ∃ x, e.initial q x ∧ EmptyEdit.Calls e h out calls x := by
  unfold EmptyEdit.record at seen
  split at seen
  · rename_i x boot
    obtain ⟨events, got, levels⟩ := EmptyEdit.inspect seen
    refine ⟨?_, x, boot, events⟩
    unfold EmptyEdit.Invoked Caller.invoke Caller.heights
    rw [boot]
    obtain ⟨m, sufficient⟩ := Caller.finite (Caller.sound got)
    refine ⟨⟨m, sufficient⟩, ?_, got, levels⟩
    intro n v actual
    exact events.agrees (Caller.sound actual)
  · cases seen

-- Derive the finite table result for each machine from its own
-- public check. Then compare the entire surviving caller memory.
private theorem agreement
    (plain : EmptyEdit.record (engine fixed) (FirstInsert.resume fixed)
      (input fixed) calls = some (firstReturn fixed))
    (ordinary : FirstInsert.check fixed = true)
    (tagged : EmptyEdit.record (machine fixed) (resume fixed)
      (input fixed) calls = some (firstReturn fixed))
    (checked : (task fixed).check (method fixed) (init fixed) = true) :
    Agreement fixed := by
  have ready := FirstInsert.prepared fixed
  have actual := (observed plain).1.2.2.1
  obtain ⟨returned, callsAt⟩ := observed tagged
  have seq := operation fixed (FirstInsert.test fixed)
    ⟨.ordinary, rfl, rfl, rfl, ready.physical⟩ ordinary actual
  have tb := operation fixed (test fixed)
    ⟨.tagged, rfl, rfl, rfl, ready.physical⟩ checked returned.2.2.1
  refine ⟨actual, returned, callsAt, checked, seq, tb, ?_⟩
  obtain ⟨out, _, _, unique, paid, _, _, _, _, result⟩ := tb
  have eq := unique 3600 _ returned.2.2.1
  subst out
  refine ⟨paid, rfl, ?_, ?_, result⟩
  · cases fixed <;> redb_kernel_refl
  · cases fixed <;> redb_kernel_refl

theorem checked : Agreement true ∧ Agreement false :=
  ⟨agreement true returnedWord checkedWord Word.recorded Word.verified,
    agreement false returnedSlices checkedSlices Slice.recorded Slice.verified⟩

end FirstInsert.Tagged
