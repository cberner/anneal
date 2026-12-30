-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionGrant
import FirstInsertStart

namespace TransactionDirectory
open MVCC MVCC.TableBytes MVCC.FirstWrite
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update.Machine
open TransactionInsert (file)
open EmptyEdit (ptr)

-- Insert an actual empty-table descriptor. Its 76-byte value needs
-- a larger grant than a single 64-byte base page. Use the pair at
-- base pages two and three. Page one will hold the first data row.
def page : Spec.Page := ⟨0, 1, 1⟩
def spare := List.replicate 128 (0 : BitVec 8)
def key := MVCC.TableBytes.encode file.name
def value := MVCC.TableBytes.empty
noncomputable def image := TreeFlow.Grow.written file.format spare key value

noncomputable def input : Query :=
  let t := EmptyEdit.call WriteSeq.body_6 false
  let reserve : Allocation := ⟨14, 3, .mut, List.replicate 128 (.init 0 none), true⟩
  ⟨[.ptr (ptr 9), .ptr (ptr 11), .ptr (ptr 13)],
    ⟨t.callerMem.allocations.take 3 ++ FirstInsert.bytesAt 10 key ++
      FirstInsert.bytesAt 12 value ++ [reserve]⟩⟩

noncomputable def saved (m : CallerMemory) :=
  decide (Memory.buffer m (ptr 14) 128 = some image)

-- Check the size on allocation, the name of the mutable loan and
-- the complete page at the point where the worker drops it.
noncomputable def answer (m : MemoryState) (id : Nat)
    (xs : List (MirTy × Val)) : Option Val := do
  match id, argValues xs with
  | 59, [a, .scalar ⟨.isize, false, n⟩, .ptr ⟨some 8, 16, .isize⟩] =>
    if WriterPage.fromTable a && Nat.beq n.toNat 89 &&
        decide (Memory.buffer ⟨m.allocations⟩ (ptr 14) 128 = some spare) then
      some (.adtVal 0 (.tuple [FirstInsert.loan]))
    else none
  | 56, [v] | 57, [v] | 64, [v] =>
    let (.ref _ ty, _) ← xs.head? | none
    let .bytes h ← Memory.load ⟨m.allocations⟩ ty v | none
    if WriterPage.token 48 2 h then
      if Nat.beq id 56 then
        some (.tuple [WriterPage.raw .i32 0, WriterPage.raw .i32 1, WriterPage.raw .i8 1])
      else some (.slicePtr (ptr 14) 128)
    else none
  | 17, [.bytes h] =>
    if WriterPage.token 48 2 h && saved ⟨m.allocations⟩ then some .unit else none
  | _, _ => none

noncomputable def pages : Memory.Pages :=
  { EmptyEdit.closed with
    writable := fun cm h => do
      if WriterPage.token 48 2 h then some (page, ← Memory.buffer cm (ptr 14) 128)
      else none }

-- The last byte of the descriptor is ']'. Until that byte is set,
-- the page cannot be the complete image.
noncomputable def position (s : State) :=
  match findAllocation 14 s.mem.allocations with
  | some a =>
    match a.bytes[(88 : Nat)]? with
    | some (.init b none) => if b == 93 then (saved ⟨s.mem.allocations⟩).toNat else 0
    | _ => 0
  | none => 0

noncomputable def test : EditCheck.Case State :=
  let e := sequential (insertId false)
  ⟨e, insertId false, false, file.format, input, WriterPage.resume e answer, pages,
    some (position, fun m => (saved m).toNat), [], .installed⟩

noncomputable def directory : Seed :=
  ⟨page, spare, file.name, decode value, _, test, 3600⟩

noncomputable def task : EditCheck.Worker State :=
  ⟨test, FirstInsert.workerId false, Direct.Calls.insertBytes, (directory.plan file).q,
    3600, none⟩

noncomputable def check :=
  task.check (Update.Call.put false file.format blank.header key value)
    (TreeFlow.Grow.initial file.format (.bytes key) (.bytes value) blank.header)

end TransactionDirectory
