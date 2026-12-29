-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HitLayout
import RedbKernel

namespace Hit.Logs
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Update.Machine
open WriterPage (page raw rawPage)

private noncomputable def state (fs : List FrameState) : State :=
  { frames := fs, mem := entryMemoryWithCaller input.callerMem }

private noncomputable def observe (a : Memory.Pages) (s t : List FrameState) :=
  Memory.Finish.record engine 11 c true a input (state s, state t)

-- Block 6 constructs the header from the promoted page and the new
-- count. The checksum is an immediate operand in the captured call.
private noncomputable def caller : FrameState :=
  { defId := 144, blockIdx := 6
    stmtIdx := ((WriteSeq.body_144.basicBlocks[6]?).map
      (·.statements.length)).getD 0
    locals := List.replicate 8 .dead ++
      [.immediate (some rawPage), .immediate (some (raw .i64 2))] }

private def child : FrameState :=
  { defId := 51, blockIdx := 0, stmtIdx := 0, locals := []
    retDst? := some ⟨7, []⟩, retTarget? := some 7 }

private noncomputable def log := Direct.Publish.set page 999 2

example : observe resolve [caller] [child, caller] =
    some ([log], [setRoot page 999 2]) := by
  redb_kernel_refl

example : observe resolve [caller] [{ child with defId := 50 }, caller] = none := by
  redb_kernel_refl

example : observe resolve [caller] [{ child with retDst? := some ⟨6, []⟩ }, caller] =
    none := by
  redb_kernel_refl

example : observe resolve [caller] [{ child with retTarget? := some 8 }, caller] =
    none := by
  redb_kernel_refl

example : observe resolve [{ caller with locals := [] }] [child, caller] = none := by
  redb_kernel_refl

example : EditCheck.Worker.events [log, log] [log] = false := by
  rfl

private def reply (k : UInt8) : LocalSlot :=
  .immediate (some (.adtVal 0 (.tuple [.bytes (List.replicate 48 (.init k none))])))

private noncomputable def builder : FrameState :=
  { defId := 54, blockIdx := 21
    stmtIdx := ((WriteSeq.body_54.basicBlocks[21]?).map
      (·.statements.length)).getD 0
    locals := [reply 2], retDst? := some ⟨41, []⟩, retTarget? := some 20 }

private def resumed (k : UInt8) : FrameState :=
  { defId := 144, blockIdx := 20, stmtIdx := 0
    locals := List.replicate 41 .dead ++ [reply k] }

example : observe resolve [builder, caller] [resumed 2] =
    some ([.call 162 [leafBuilder] (success (writable page))],
      [.call Site.buildLeaf [leafBuilder] (success (writable page))]) := by
  redb_kernel_refl

example : observe resolve [{ builder with retTarget? := none }, caller] [resumed 2] =
    none := by
  redb_kernel_refl

-- Even if two handles denote the very same page, the transferred
-- handle must equal the one returned from the builder.
private noncomputable def aliases : Memory.Pages :=
  { resolve with writable := fun _ _ => some (page, image) }

example : observe aliases [builder, caller] [resumed 3] = none := by
  redb_kernel_refl

end Hit.Logs
