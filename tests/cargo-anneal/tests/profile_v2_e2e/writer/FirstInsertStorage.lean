-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterPage
import UpdateMerge

namespace FirstInsert
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update.Machine
open EmptyEdit (ptr)

variable (fixed : Bool)

-- Distinct nonzero bytes expose truncation, byte swaps and missing
-- stores on the zeroed reserve. Variable columns require two offsets.
def keyWord := 0x0807060504030201
def valueWord := 0x1817161514131211
def key : Spec.Bytes := if fixed then Spec.little 8 keyWord else [145, 2, 222]
def value : Spec.Bytes :=
  if fixed then Spec.little 8 valueWord else [18, 35, 52, 69, 86, 103]

def required : Nat := if fixed then 20 else 21
def valueStart : Nat := if fixed then 12 else 15
def helperId : Nat := if fixed then 34 else 31
def workerId : Nat := if fixed then 84 else 46

noncomputable def engine := sequential (insertId fixed)

noncomputable def bytesAt (id : Nat) (xs : Spec.Bytes) : List Allocation :=
  let address := EmptyEdit.encode (.ref .shared (.slice (.int .i8 false)))
    (.slicePtr (ptr id) (UInt64.ofNat xs.length))
  [⟨id, 3, .shared, xs.map (fun b => .init (UInt8.ofNat b.toNat) none), true⟩,
    ⟨id + 1, 3, .shared, address, true⟩]

noncomputable def input : Query :=
  let reserve : Allocation := ⟨14, 3, .mut, List.replicate 64 (.init 0 none), true⟩
  if fixed then
    let t := EmptyEdit.call WriteSeq.body_7 true EmptyEdit.noneVal keyWord
    let v := EmptyEdit.encode (.int .i64 false)
      (.scalar ⟨.i64, false, BitVec.ofNat 128 valueWord⟩)
    ⟨t.args ++ [.ptr (ptr 12)],
      ⟨t.callerMem.allocations ++ [⟨12, 3, .shared, v, true⟩, reserve]⟩⟩
  else
    let t := EmptyEdit.call WriteSeq.body_6 false
    ⟨[.ptr (ptr 9), .ptr (ptr 11), .ptr (ptr 13)],
      ⟨t.callerMem.allocations.take 3 ++ bytesAt 10 (key fixed) ++
        bytesAt 12 (value fixed) ++ [reserve]⟩⟩

-- The input reserves a zeroed page at allocation 14. The allocator
-- checks the size and original bytes before granting a handle.
def spare := List.replicate 64 (0 : BitVec 8)
def loan := Val.bytes (List.replicate 48 (.init 2 none))

noncomputable def c := Direct.Example.Pages.config fixed
noncomputable def image := TreeFlow.Grow.written (c fixed) spare (key fixed) (value fixed)

noncomputable def saved (m : CallerMemory) : Bool :=
  decide (Memory.buffer m (ptr 14) 64 = some (image fixed))

noncomputable def answer (m : MemoryState) (id : Nat)
    (xs : List (MirTy × Val)) : Option Val := do
  match id, argValues xs with
  | 59, [a, .scalar ⟨.isize, false, n⟩, .ptr ⟨some 8, 16, .isize⟩] =>
    if WriterPage.fromTable a && Nat.beq n.toNat (required fixed) &&
        decide (Memory.buffer ⟨m.allocations⟩ (ptr 14) 64 = some spare) then
      some (.adtVal 0 (.tuple [loan]))
    else none
  | 56, [v] | 57, [v] | 64, [v] =>
    let (.ref _ ty, _) ← xs.head? | none
    let .bytes h ← Memory.load ⟨m.allocations⟩ ty v | none
    if WriterPage.token 48 2 h then
      if Nat.beq id 56 then some WriterPage.rawPage else some (.slicePtr (ptr 14) 64)
    else none
  -- Observe the complete loan at release. Allocator bookkeeping
  -- remains behind the drop contract.
  | 17, [.bytes h] =>
    if WriterPage.token 48 2 h && saved fixed ⟨m.allocations⟩ then some .unit else none
  | _, _ => none

noncomputable def resume := WriterPage.resume (engine fixed) (answer fixed)

end FirstInsert
