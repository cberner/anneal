-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FirstInsertCheck
import SliceInsertCheck
import OrderedVerify

namespace FirstInsert
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update Update.Machine
open Spec Dispatch TreeFlow TreeEdit PageLog PlanDelete
open WriterPage (page readPage)
open EmptyEdit (ptr byteValue)
open Direct.Example (backend Cache initialCache dir)

variable (fixed : Bool)

-- Observe both the bytes in the returned private page and the
-- singleton tree in the transaction. The input reserve is all zero.
def ExampleRun :=
  let e := engine fixed
  let id := insertId fixed
  let a := adapter fixed
  let q := input fixed
  ∃ x, (Memory.Start e id (method fixed) (body fixed) (init fixed) backend
      initialCache (schedule fixed) a FirstInsert.grantPages q x ∧
    Caller.Aligned e id (method fixed) (body fixed) (init fixed) backend
      initialCache (schedule fixed) a FirstInsert.grantPages (resume fixed) q) ∧
    Caller.Shape e a.service x ∧
    (∃ out, Run e a.service (.done (.returned out)) x) ∧
    ∀ out, Run e a.service (.done (.returned out)) x →
      EmptyEdit.Invoked e (resume fixed) q out ∧
      EmptyEdit.Calls e (resume fixed) out calls x ∧
      out.ret = EmptyEdit.success ∧
      Memory.value FirstInsert.grantPages (backend.read (a.held out.callerMem)) out =
        some none ∧
      Memory.owed FirstInsert.grantPages out = some none ∧
      Memory.root e.program id q out.callerMem = some (some ⟨page, 999, 1⟩) ∧
      Memory.buffer out.callerMem (ptr 14) 64 = some (image fixed) ∧
      Direct.Run backend (c fixed) initialCache (schedule fixed).requests
        (a.held out.callerMem) ∧
      Direct.Example.Pages.Contains fixed (backend.read (a.held out.callerMem))
        page [(key fixed, value fixed)]

-- The private version seen in the returned caller memory is one
-- precisely when the page contains the complete new image.
private theorem posted {m : CallerMemory}
    (count : (test fixed).saved m = (schedule fixed).requests.length) :
    Memory.buffer m (ptr 14) 64 = some (image fixed) := by
  change (saved fixed m).toNat = 1 at count
  cases got : saved fixed m with
  | true => exact of_decide_eq_true got
  | false => rw [got] at count; cases count

private theorem fixedSchedule {q : Schedule}
    (sub : q.subtree = []) (top : q.root = [request fixed])
    (calls : q.Straight
      (Direct.spawn (c fixed) page (key fixed) (value fixed) (image fixed)) []) :
    q = schedule fixed := by
  obtain ⟨events, drops, finish, effect⟩ := calls
  exact Schedule.eq_of_fields events drops finish effect sub top

theorem available :
    RemovePath.Inputs (c fixed) dir (backend.read initialCache) ∧
    Grow.Input (c fixed) (key fixed) (value fixed) ∧
    Storage (c fixed) dir page spare (leafSize (c fixed) [(key fixed, value fixed)]) := by
  have valid : RemovePath.Inputs (c fixed) dir (backend.read initialCache) :=
    ⟨Direct.Example.Pages.supported fixed, fun _ _ _ _ h => (by cases h),
      fun _ _ h => by cases h⟩
  have bytes : Grow.Input (c fixed) (key fixed) (value fixed) := by
    cases fixed <;> refine ⟨?_, ?_, by decide, by decide⟩ <;> intro _ h <;> cases h <;> rfl
  have vacant : Storage (c fixed) dir page spare
      (leafSize (c fixed) [(key fixed, value fixed)]) := by
    cases fixed <;>
      exact ⟨fun _ _ h => (by cases h), ⟨⟨by decide, by decide, by decide⟩,
        by decide, rfl, by decide, by decide⟩⟩
  exact ⟨valid, bytes, vacant⟩

private theorem applyLaw
    (law : Create fixed (c fixed) (body fixed)
      (Output fixed (c fixed) (Direct.Example.Pages.cmp fixed)))
    (checked : check fixed = true) (sequence : observed fixed = true) :
    ExampleRun fixed := by
  obtain ⟨valid, bytes, vacant⟩ := available fixed
  obtain ⟨q, sub, top, calls, ⟨⟨_, _, back, _⟩, launch, _⟩, _⟩ :=
    law Cache backend initialCache dir (Direct.Example.Pages.validBackend fixed)
      (fun _ => rfl) page spare (key fixed) (value fixed) valid bytes vacant
  cases fixedSchedule fixed sub top calls
  obtain ⟨⟨x, witness⟩, audit⟩ := EmptyEdit.checker.2 _ _ (task fixed)
    (method fixed) (init fixed) backend (history fixed) (prepared fixed) checked
  obtain ⟨v, n, works, only, count, issued, ⟨old, installed, map⟩, valueAt, root, release⟩ :=
    audit _ launch
  unfold observed at sequence
  obtain ⟨progress, shape, all⟩ :=
    EmptyEdit.invoke (resume fixed) launch witness rfl back sequence
  refine ⟨x, witness, shape, progress, ?_⟩
  intro out raw
  obtain ⟨ran, _⟩ := all out raw
  have same := only _ _ ran.2.2.1
  subst out
  have held : (adapter fixed).held v.callerMem =
      (history fixed).state (schedule fixed).requests.length :=
    congrArg (history fixed).state count
  rw [held]
  exact ⟨⟨⟨n, works⟩, only, ran.2.2⟩, EmptyEdit.recorded sequence witness.1.1 raw,
    old, valueAt _ old, release.1 old, (root (some ⟨page, 999, 1⟩) installed).1,
    posted fixed count, issued, Direct.Example.Pages.contains (w := fixed) map rfl⟩

theorem exercise : ExampleRun true ∧ ExampleRun false := by
  obtain ⟨_, _, _, _, _, _, _, updates, _⟩ := Ordered.verify
  obtain ⟨_, _, _, _, _, words, slices⟩ := updates
  exact ⟨applyLaw true (words Direct.Example.cfg).2.1 checkedWord sequenceWord,
    applyLaw false (slices Direct.Example.cfg).2.1 checkedSlices sequenceSlices⟩

end FirstInsert
