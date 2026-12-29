-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HitRelease
import RedbKernel
import WriterCut

namespace Hit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Update Update.Machine
open EmptyEdit (ptr encode)
open WriterPage (raw rawPage)

-- A concrete output keeps the caller and destructor checks separate.
-- The page is still unchanged and the header already counts two rows.
noncomputable def publicReturn : Out :=
  let loan := Val.bytes (List.replicate 48 (.init 2 none))
  let action := Val.adtVal 1 (.tuple [usizeScalarVal 1,
    .optionVal (some (usizeScalarVal 8))])
  let guard := Val.tuple [.adtVal 1 (.tuple [loan]), usizeScalarVal 36,
    usizeScalarVal 8, action, .unit]
  let header := Val.adtVal 1 (.tuple [.tuple [rawPage, raw .i128 999, raw .i64 2]])
  let q := EmptyEdit.call WriteSeq.body_11 true header
  ⟨.adtVal 0 (.tuple [.adtVal 1 (.tuple [guard])]),
    ⟨q.callerMem.allocations ++ [⟨14, 3, .mut, inputBytes, true⟩]⟩⟩

namespace Drop

-- Split execute at the call of LeafMutator::remove, after the
-- one external mutable loan. Keep the full original continuation.
noncomputable def query : Option Query := do
  let .adtVal 0 (.tuple [.adtVal 1 (.tuple [g])]) := publicReturn.ret | none
  receiver publicReturn.callerMem g

noncomputable def advance : Option State := do
  let q ← query
  match destructor.boot q with
  | .ok s => EmptyEdit.first destructor onDrop 88 [64] s
  | _ => none

private def imm (v : Val) := LocalSlot.immediate (some v)
private noncomputable def size := Val.optionVal (some (usizeScalarVal 8))

-- The suspended destructor holds the guard, its page field and a
-- reference to the leaf mutator, which is stored at allocation 17.
private noncomputable def caller : FrameState :=
  { defId := 139, blockIdx := 7, stmtIdx := 9, locals := [
      imm .unit, imm (.ptr (ptr 15)), .immediate none, imm (usizeScalarVal 1),
      imm size, .immediate none, imm (.ptr ⟨some 15, 32, .isize⟩), .indirect ⟨17, 0⟩,
      .dead, .dead, .dead, .dead, .dead, imm .unit, .immediate none,
      .immediate none, .dead, .immediate none, .dead] }

noncomputable def args := [Val.ptr (ptr 17), usizeScalarVal 1]

noncomputable def atRemove (slots : List LocalSlot) : State :=
  let cm := (query.getD ⟨[], ⟨[]⟩⟩).callerMem
  let mutator := Val.tuple [.slicePtr (ptr 14) 64, size, size]
  let data := encode WriteSeq.ty_198 mutator
  let mem := [Allocation.mk 16 0 .shared [.init 1 none] true] ++
    cm.allocations ++ [⟨17, 3, .mut, data, true⟩]
  let leaf : FrameState :=
    { defId := 136, blockIdx := 0, stmtIdx := 0, locals := slots,
      retDst? := some ⟨13, []⟩, retTarget? := some 8 }
  { frames := [leaf, caller], callerMem := cm, mem := ⟨18, mem, []⟩ }

noncomputable def initial :=
  initLocalsLoop WriteSeq.body_136 args 0 WriteSeq.body_136.locals

theorem reached : advance = some (atRemove initial) := by
  redb_kernel_refl

end Drop
end Hit
