-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionImage
import SlotStep

namespace TransactionReplace
open MVCC
open TransactionInsert (file)
open TransactionDirectory (page key image)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update.Machine
open EmptyEdit (ptr)
open WriterPage (token raw fromTable)

-- Keep the newly created directory private. Once the first row is
-- present, flush its data root through the public byte-slice insert.
-- The same name and schema occupy the same slots in the larger leaf.
def value := TableBytes.live 1 WriterPage.page 0 1
noncomputable def result := image.take 13 ++ value ++ image.drop 89

def number := Val.tuple [raw .i32 0, raw .i32 1, raw .i8 1]
def original := Val.adtVal 1 (.tuple [.tuple [number, raw .i128 999, raw .i64 1]])

def directory : Val → Bool
  | .tuple [.scalar ⟨.i32, false, a⟩, .scalar ⟨.i32, false, b⟩,
      .scalar ⟨.i8, false, d⟩] =>
    Nat.beq a.toNat 0 && Nat.beq b.toNat 1 && Nat.beq d.toNat 1
  | _ => false

noncomputable def input : Query :=
  let t := EmptyEdit.call WriteSeq.body_6 false original
  let src : Allocation := ⟨14, 3, .mut,
    image.map (fun b => .init (UInt8.ofNat b.toNat) none), true⟩
  ⟨[.ptr (ptr 9), .ptr (ptr 11), .ptr (ptr 13)],
    ⟨t.callerMem.allocations.take 3 ++ FirstInsert.bytesAt 10 key ++
      FirstInsert.bytesAt 12 value ++ [src]⟩⟩

noncomputable def saved (m : CallerMemory) :=
  decide (Memory.buffer m (ptr 14) 128 = some result)

def handle : Val → Bool
  | .bytes h => token 32 1 h
  | _ => false

-- Page 1 at order zero is the data leaf. Uncommitted, get_page and
-- get_page_mut here must all refer to order one. Both loans expose
-- the same allocation, and the last drop checks the entire image.
noncomputable def answer (m : MemoryState) (id : Nat)
    (xs : List (MirTy × Val)) : Option Val :=
  match id, argValues xs with
  | 47, [a, p, .enumVal _ 0] =>
    if fromTable a && directory p then
      some (.adtVal 0 (.tuple [.bytes (List.replicate 32 (.init 1 none))]))
    else none
  | 40, [v] | 104, [v] => do
    let (.ref .shared ty, _) ← xs.head? | none
    let h ← Memory.load ⟨m.allocations⟩ ty v
    if handle h then
      if Nat.beq id 40 then some (.slicePtr (ptr 14) 128) else some number
    else none
  | 106, [a, p] => if fromTable a && directory p then some (.bool true) else none
  | 14, [h] => if handle h then some .unit else none
  | 108, [a, p] =>
    if fromTable a && directory p then some (.adtVal 0 (.tuple [FirstInsert.loan])) else none
  | 17, [.bytes h] =>
    if token 48 2 h && saved ⟨m.allocations⟩ then some .unit else none
  | 57, _ | 64, _ => TransactionDirectory.answer m id xs
  | _, _ => none

noncomputable def pages : Memory.Pages :=
  { TransactionDirectory.pages with
    pinned := fun cm h => do
      if token 32 1 h then some (page, ← Memory.buffer cm (ptr 14) 128)
      else none }

-- The low byte of the new row count is the last byte to differ
-- from the old descriptor. Never accept a partial page as final.
noncomputable def position (s : State) :=
  match findAllocation 14 s.mem.allocations with
  | some a =>
    match a.bytes[(47 : Nat)]? with
    | some (.init b none) => if b == 1 then (saved ⟨s.mem.allocations⟩).toNat else 0
    | _ => 0
  | none => 0

noncomputable def engine := SlotScan.run (insertId false)
noncomputable def test : EditCheck.Case State :=
  ⟨engine, insertId false, false, file.format, input, WriterPage.resume engine answer, pages,
    some (position, fun m => (saved m).toNat), [], .installed⟩

noncomputable def tip : TreeFlow.Cascade.Tip :=
  ⟨⟨file.format, page, image, 999, 0, key, value⟩, true, true, true,
    (key, TransactionDirectory.value), [], []⟩

noncomputable def plan :=
  Update.Plan.insert 1 (.leaf tip .edit) ⟨page, []⟩

def budget := 7200

noncomputable def task : EditCheck.Worker State :=
  ⟨test, FirstInsert.workerId false, Direct.Calls.insertBytes, plan.q, budget, plan.edit⟩

def before := TreeFlow.present (TreeFlow.header page 999 1)
noncomputable def method := Update.Call.put false file.format before key value
noncomputable def init := TreeFlow.Grow.initial file.format (.bytes key) (.bytes value) before
noncomputable def check := task.check method init

end TransactionReplace
