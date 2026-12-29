-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HitStorage
import FirstInsertStorage
import SlotStep

namespace Last
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update.Machine
open WriterPage (raw rawPage token)
open EmptyEdit (ptr)

-- Begin with the 64 bytes of the word insertion. Freeing the
-- uncommitted page retires it in the table. The Arc snapshot
-- must still serve the same bytes through the returned guard.
noncomputable def query (root : Val) (generation : UInt8) : Query :=
  let q := EmptyEdit.call WriteSeq.body_11 true root FirstInsert.keyWord
  let bs := (FirstInsert.image true).map fun b =>
    AllocByte.init (UInt8.ofNat b.toNat) none
  ⟨q.args, ⟨q.callerMem.allocations ++
    [⟨14, 3, .mut, bs, true⟩, ⟨15, 0, .mut, [.init generation none], true⟩]⟩⟩

noncomputable def input :=
  query (.adtVal 1 (.tuple [.tuple [rawPage, raw .i128 999, raw .i64 1]])) 0

def snapshot := List.replicate 16 (AllocByte.init 7 none)

noncomputable def resolve : Memory.Pages :=
  ⟨Hit.pinned, fun _ _ => none, fun cm h =>
    if token 16 7 h then Memory.buffer cm (ptr 14) 64 else none⟩

noncomputable def answer (m : MemoryState) (id : Nat)
    (xs : List (MirTy × Val)) : Option Val :=
  match id, argValues xs with
  | 115, [v] => do
    let (.ref .shared ty, _) ← xs.head? | none
    let arg ← Memory.load ⟨m.allocations⟩ ty v
    if Hit.handle arg && FirstInsert.saved true ⟨m.allocations⟩ then
      some (.bytes snapshot)
    else none
  | 116, [a, p, .ptr ⟨some 8, 16, .isize⟩] =>
    if WriterPage.fromTable a && WriterPage.readPage p then some .unit else none
  | _, _ => Hit.supplyPage m id xs

-- Allocation 15 is one byte of service-private bookkeeping. Only
-- service 116 may advance it. After retirement the allocation with
-- the shared snapshot is still live, but a new page loan is refused.
noncomputable def version (cm : CallerMemory) : Nat :=
  match findAllocation 15 cm.allocations with
  | some ⟨_, 0, .mut, [.init n none], true⟩ => n.toNat
  | _ => 2

noncomputable def position (s : State) := version ⟨s.mem.allocations⟩

noncomputable def resume (s : State) : Option (Nat × State) := do
  let (id, next) ← WriterPage.resume Hit.engine answer s
  match position s, id with
  | 0, 116 =>
    let .ok mem := writeBytes next.mem ⟨15, 0⟩ 0 [.init 1 none] | none
    some (id, { next with mem })
  | 0, _ | 1, 15 => some (id, next)
  | _, _ => none

noncomputable def published : Out :=
  let guard := Val.tuple [.adtVal 3 (.tuple [.bytes snapshot]), usizeScalarVal 12,
    usizeScalarVal 8, EmptyEdit.noneVal, .unit]
  ⟨.adtVal 0 (.tuple [.adtVal 1 (.tuple [guard])]),
    (query EmptyEdit.noneVal 1).callerMem⟩

def calls := [47, 40, 40, 40, 104, 106, 104, 115, 14, 116, 15]

end Last
