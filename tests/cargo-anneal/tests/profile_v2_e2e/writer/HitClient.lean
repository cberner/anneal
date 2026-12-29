-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HitCheck
import HitDropCheck
import HitTree
import OrderedVerify

namespace Hit
open WriterPage (page readPage fromTable)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend Cache)

private theorem backing {cm : CallerMemory} {v : Val} {p : Page} {bs : Bytes}
    (h : Memory.source resolve cm v = some (.pending p bs)) :
    Memory.buffer cm (EmptyEdit.ptr 14) 64 = some image := by
  unfold Memory.source at h
  split at h
  · rename_i handle
    split at h
    · cases read : resolve.pinned cm handle <;> rw [read] at h <;> cases h
    · cases h
  · split at h
    · simp only [resolve] at h
      split at h
      · split at h
        · exact ‹Memory.buffer cm (EmptyEdit.ptr 14) 64 = some image›
        · cases h
      · cases h
    · cases h
  · rename_i ptr _ len
    split at h
    · cases b : Memory.buffer cm ptr len.toNat <;> rw [b] at h <;> cases h
    · cases h
  · split at h <;> cases h
  · cases h

private theorem unchanged {out : Out} {v : Bytes}
    (seen : (Memory.result resolve engine.program 11 input out).Delivers
      (Guard.payload c page image 1 v .pending)) :
    Memory.buffer out.callerMem (EmptyEdit.ptr 14) 64 = some image := by
  obtain ⟨raw, _, hit⟩ := seen
  change (Memory.loan resolve out.callerMem raw).map Memory.Loan.data = _ at hit
  unfold Memory.loan at hit
  split at hit
  · rename_i source lo n action _
    cases link : Memory.source resolve out.callerMem source with
    | none => rw [link] at hit; cases hit
    | some src =>
      rw [link] at hit
      cases drop : Memory.onDrop src action with
      | none => simp only [Option.bind_eq_bind, Option.bind_some, drop] at hit; cases hit
      | some data =>
        simp only [Option.bind_eq_bind, Option.bind_some, drop] at hit
        cases src with
        | pending p bs => exact backing link
        | pinned | owned | shared => cases hit
  · cases hit

-- Inspect all 64 bytes in the caller's memory at public return.
-- Run the captured destructor on that same guard and check that
-- the page it returns agrees with every backend release. The other
-- key holding the duplicate value must survive.
def ExampleRun :=
  ∃ x, (Memory.Start engine 11 method body init backend held schedule
      (adapter held) resolve input x ∧
    Caller.Aligned engine 11 method body init backend held schedule
      (adapter held) resolve resume input) ∧
    Caller.Shape engine (adapter held).service x ∧
    (∃ out, Run engine (adapter held).service (.done (.returned out)) x) ∧
    ∀ out, Run engine (adapter held).service (.done (.returned out)) x →
      EmptyEdit.Invoked engine resume input out ∧
      EmptyEdit.Calls engine resume out calls x ∧
      Memory.buffer out.callerMem (EmptyEdit.ptr 14) 64 = some image ∧
      Memory.value resolve db out = some (some (little 8 9)) ∧
      Memory.root engine.program 11 input out.callerMem =
        some (some ⟨page, 999, 2⟩) ∧
      Memory.owed resolve out = some (some ⟨page, 1, some 8⟩) ∧
      (∃ y, Direct.Release backend c held job y) ∧
      ∀ y, Direct.Release backend c held job y →
        Guard.Pending c job db (backend.read y) ∧
        Released out (backend.read y page) ∧
        Direct.Example.Pages.Contains true (backend.read y) page [row 0 8, row 2 9]

private theorem applyLaw
    (law : Delete true c compareWords pick body (Output true c compareWords)) :
    ExampleRun := by
  have success : Direct.Primitive.Success action := submit _ trivial
  obtain ⟨j, w, g, q, ret, sub, top, finish, cut, ⟨⟨_, _, back, _⟩, launch, _⟩, _⟩ :=
    law Cache backend held dir (Direct.Example.Pages.validBackend true)
      (fun _ => rfl) 0 tree supply key 5 starts (fun _ => rfl) success
  have eq : (j, w, g) = (job, .leaf, root) :=
    (ret (fun z => z = (job, .leaf, root))).mp (submit _ rfl)
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj eq
  obtain ⟨i, v, slot, item, events, drops, effect⟩ := cut
  change [1] = [i] at slot
  cases (List.cons.inj slot).1
  change some (key, little 8 9) = some (key, v) at item
  cases Option.some.inj item
  have eq : q = schedule := Schedule.eq_of_fields events drops finish effect sub top
  subst q
  obtain ⟨x, witness⟩ := ready backend held checked
  have start := witness.1
  obtain ⟨progress, shape, all⟩ :=
    EmptyEdit.invoke resume launch witness rfl back (congrArg Option.isSome sequence)
  refine ⟨x, witness, shape, progress, ?_⟩
  intro out raw
  obtain ⟨ran, _, ⟨old, header, removed, next, post⟩, value, rootAt, releases⟩ := all out raw
  obtain ⟨i, v, slot, _, _, seen, _⟩ := removed
  change [1] = [i] at slot
  cases (List.cons.inj slot).1
  obtain ⟨calls, reply⟩ := EmptyEdit.recordedOut sequence start.1 raw
  refine ⟨ran, calls, unchanged seen, value _ old,
    (rootAt (some ⟨page, 999, 2⟩) header).1, releases.2 _ _ _ _ _ _ seen, next, ?_⟩
  intro y released
  obtain ⟨_, _, later, map⟩ := post y released
  have pending := later rfl
  refine ⟨pending, ?_, Direct.Example.Pages.contains (w := true) map rfl⟩
  obtain ⟨idx, slot, _, _, _, wrote, _⟩ := pending
  change [1] = [idx] at slot
  cases (List.cons.inj slot).1
  rw [reply, wrote]
  change Released publicReturn (PageLog.put db page (some (Guard.erased c image 1)) page)
  rw [PageLog.here]
  exact Hit.released Drop.closed

theorem exercise : ExampleRun := by
  obtain ⟨_, _, _, _, _, _, _, updates, _⟩ := Ordered.verify
  obtain ⟨_, _, _, _, _, words, _⟩ := updates
  exact applyLaw (words base).2.2.2.2

end Hit
