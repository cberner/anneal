-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FirstInsertStart
import RedbKernel
import SlotStep

namespace FirstInsert

-- Evaluate the actual public call in the kernel, including the
-- allocator, both page loans, queue merge and mutable-page drop.
theorem checkedWord : check true = true := by
  unfold check task test engine
  rw [← SlotScan.engine]
  redb_kernel_refl

theorem returnedWord : EmptyEdit.record (engine true) (resume true)
    (input true) calls = some (firstReturn true) := by
  unfold EmptyEdit.record engine
  simp only [← SlotScan.execute]
  redb_kernel_refl

theorem sequenceWord : observed true = true :=
  congrArg Option.isSome returnedWord

-- Read the same invocation, hiding just the observation immediately
-- after a store. Check the root and result in worker block 57, then
-- the result assignment in public block 14. The values are still
-- available at the next block and the final return. Leave every
-- adapter response unchanged. Only the memory or active frame
-- supplied for inspection is incomplete.
private def afterStore (s : Trusted.MirSemantics.State) (id pc idx : Nat) :=
  match s.frames with
  | f :: _ => Nat.beq f.defId id && Nat.beq f.blockIdx pc &&
    Nat.beq f.stmtIdx idx
  | [] => false

private noncomputable def hidden (root outer : Bool) :=
  let t := test true
  let memory := fun x => if afterStore x (workerId true) 57 15 then
    { x.mem with allocations := [] } else x.mem
  let unobserved := fun x =>
    if outer then afterStore x t.id 14 5
    else afterStore x (workerId true) 57 25
  let active := fun x => (t.e.active x).map fun f =>
    if unobserved x then { f with locals := f.locals.set 0 .dead } else f
  let e := if root then { t.e with memory := memory }
    else { t.e with active := active }
  let missing := { t with e := e }
  EditCheck.Worker.check { task true with raw := missing } (method true) (init true)

theorem rootWrite : hidden true false = false := by
  unfold hidden task test engine
  rw [← SlotScan.engine]
  redb_kernel_refl

theorem resultWrite : hidden false false = false := by
  unfold hidden task test engine
  rw [← SlotScan.engine]
  redb_kernel_refl

theorem wrapperWrite : hidden false true = false := by
  unfold hidden task test engine
  rw [← SlotScan.engine]
  redb_kernel_refl

end FirstInsert
