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

private noncomputable def hidden (root outer : Bool)
    (source : Update.Machine.Caller.FrameSource := .installed) :=
  let t := { test true with source := source }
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

-- Both routes still require the root at the actual store.
theorem observedRootWrite : hidden true false .observed = false := by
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

-- Preserve every real step and response. For the first check hide
-- the discriminant only at the switch. For the second move only
-- the saved public program counter, leaving the active child and
-- the actual continuation intact.
private noncomputable def missingControl (back : Bool) (atPc : Nat)
    (source : Update.Machine.Caller.FrameSource := .installed) :=
  let t := { test true with source := source }
  let active := fun x => (t.e.active x).map fun f =>
    if afterStore x t.id 5 3 then { f with locals := f.locals.set 28 .dead } else f
  let suspended := fun x => (t.e.suspended x).map fun f =>
    if Nat.beq f.defId t.id && Nat.beq f.blockIdx atPc then
      { f with blockIdx := f.blockIdx + 1 } else f
  let e := if back then { t.e with suspended := suspended }
    else { t.e with active := active }
  let missing := { t with e := e }
  EditCheck.Worker.check { task true with raw := missing } (method true) (init true)

theorem missingDiscriminant : missingControl false 0 = false := by
  unfold missingControl task test engine
  rw [← SlotScan.engine]
  redb_kernel_refl

-- Block zero constructs a helper before the edit. Block one calls
-- that helper to edit the tree. Keep the two checks independent.
theorem shiftedPassive : missingControl true 0 = false := by
  unfold missingControl task test engine
  rw [← SlotScan.engine]
  redb_kernel_refl

theorem shiftedCaller : missingControl true 1 = false := by
  unfold missingControl task test engine
  rw [← SlotScan.engine]
  redb_kernel_refl

-- The observer still sees the actual continuation at the next block.
theorem observedCaller : missingControl true 1 .observed = true := by
  unfold missingControl task test engine
  rw [← SlotScan.engine]
  redb_kernel_refl

-- Retain the active callee, the transition and the exact reply.
-- Change only the block saved by a callback inside insert_bytes.
private noncomputable def displaced :=
  let t := test true
  let suspended := fun x => (t.e.suspended x).map fun f =>
    if Nat.beq f.defId (workerId true) then { f with blockIdx := f.blockIdx + 1 } else f
  let changed := { t with e := { t.e with suspended := suspended } }
  EditCheck.Worker.check { task true with raw := changed } (method true) (init true)

theorem shiftedWorker : displaced = false := by
  unfold displaced task test engine
  rw [← SlotScan.engine]
  redb_kernel_refl

-- Hide only the header discriminant at the first switch of
-- insert_bytes. The engine still takes the original edge.
private noncomputable def missingWorker :=
  let t := test true
  let active := fun x => (t.e.active x).map fun f =>
    if afterStore x (workerId true) 0 14 then
      { f with locals := f.locals.set 8 .dead } else f
  let missing := { t with e := { t.e with active := active } }
  EditCheck.Worker.check { task true with raw := missing } (method true) (init true)

theorem missingWorkerDiscriminant : missingWorker = false := by
  unfold missingWorker task test engine
  rw [← SlotScan.engine]
  redb_kernel_refl

-- Keep the real constructor steps and caller result. Hide the count
-- at entry or the aggregate after the final StorageDead, at the
-- return terminator. No other frame or argument changes.
private noncomputable def missingHeader (stmt slot : Nat)
    (source : Update.Machine.Caller.FrameSource := .installed) :=
  let t := { test true with source := source }
  let active := fun x => (t.e.active x).map fun f =>
    if afterStore x 51 0 stmt then { f with locals := f.locals.set slot .dead } else f
  let missing := { t with e := { t.e with active := active } }
  EditCheck.Worker.check { task true with raw := missing } (method true) (init true)

theorem missingHeaderCount : missingHeader 0 3 = false := by
  unfold missingHeader task test engine
  rw [← SlotScan.engine]
  redb_kernel_refl

-- The observation-based guarantee still covers this same call.
-- The caller can see the result despite the hidden constructor input.
theorem observedHeaderCount : missingHeader 0 3 .observed = true := by
  unfold missingHeader task test engine
  rw [← SlotScan.engine]
  redb_kernel_refl

theorem missingHeaderReturn : missingHeader 10 0 = false := by
  unfold missingHeader task test engine
  rw [← SlotScan.engine]
  redb_kernel_refl

end FirstInsert
