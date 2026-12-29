-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReplacePage

namespace Replace
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open WriterPage (raw rawPage)
open EmptyEdit (ptr)

-- Describe only the slots that differ from a fresh frame with
-- dead argument slots. Every unlisted slot retains its marker.
private def put : List LocalSlot → Nat → List (Nat × LocalSlot) → List LocalSlot
  | [], _, _ => []
  | x :: rest, i, edits =>
    match edits with
    | [] => x :: rest
    | (j, v) :: tail =>
      if Nat.beq i j then v :: put rest (i + 1) tail
      else x :: put rest (i + 1) edits

private def imm (v : Val) := LocalSlot.immediate (some v)
private def nil := LocalSlot.immediate none
private def ref (i : Nat) := LocalSlot.indirect ⟨i, 0⟩
private def borrow (i : Nat) := imm (.ptr (ptr i))
private def bytes (i : Nat) := imm (.slicePtr (ptr i) 8)
private def alloc := imm (.ptr ⟨some 9, 88, .isize⟩)
private def flags (start n : Nat) (live : Nat → Bool) :=
  (List.range n).map fun i => (start + i, imm (.bool (live (start + i))))

-- The old guard is an owned copy of the previous value, stored
-- separately from the exclusive loan of the original leaf.
noncomputable def guard : Val :=
  .tuple [.adtVal 2 (.tuple [.vec (ptr 27) 8 8]), usizeScalarVal 0,
    usizeScalarVal 8, EmptyEdit.noneVal, .unit]

private noncomputable def helper : FrameState :=
  let saved := imm (.adtVal 1 (.tuple [guard]))
  let taken := imm (.adtVal 0 (.tuple [FirstInsert.loan]))
  let slots := put (SlotScan.start WriteSeq.body_137 []) 0
    ([(1, borrow 15), (2, ref 18), (3, imm (raw .i128 5)), (4, bytes 16),
      (5, bytes 17), (6, imm (.bool true)), (7, imm (.slicePtr (ptr 14) 64)),
      (9, nil), (10, imm (usizeScalarVal 0)), (11, imm (usizeScalarVal 64)),
      (13, ref 19), (19, ref 23), (20, ref 22), (106, ref 24), (112, imm .unit),
      (113, nil), (117, nil), (121, imm rawPage), (123, saved), (137, nil),
      (138, nil), (139, taken), (140, nil), (141, nil), (878, alloc), (879, alloc)]
      ++ flags 904 28 (Nat.beq 911))
  ⟨137, 65, 0, slots, none, some ⟨14, []⟩, some 8⟩

private noncomputable def worker : FrameState :=
  let slots := put (SlotScan.start WriteSeq.body_84 []) 0
    ([(1, borrow 15), (2, bytes 16), (3, bytes 17), (7, nil), (9, imm rawPage),
      (10, imm (raw .i128 5)), (11, imm (raw .i64 3)), (12, nil), (13, nil),
      (14, nil), (15, nil), (16, nil), (17, .movedEnumDiscr 0),
      (27, nil), (28, nil), (29, nil), (124, borrow 9), (125, borrow 9),
      (126, borrow 9), (127, borrow 9), (128, borrow 9), (129, alloc)] ++
      flags 135 9 (fun i => i == 137 || i == 138))
  ⟨84, 5, 10, slots, none, some ⟨0, []⟩, some 5⟩

private noncomputable def inner : FrameState :=
  let slots := put (SlotScan.start WriteSeq.body_34 []) 0
    [(1, borrow 15), (2, borrow 10), (3, borrow 12), (4, nil), (5, nil),
      (6, bytes 16), (8, ref 16), (10, nil), (11, bytes 17), (13, ref 17)]
  ⟨34, 4, 2, slots, none, some ⟨13, []⟩, some 2⟩

private noncomputable def outer : FrameState :=
  let slots := put (SlotScan.start WriteSeq.body_7 []) 0
    [(1, borrow 9), (2, borrow 10), (3, borrow 12), (4, ref 15), (13, nil),
      (14, nil), (15, nil), (16, nil), (34, imm (.bool false))]
  ⟨7, 1, 15, slots, none, none, none⟩

private def word (b : UInt8) := AllocByte.init b none ::
  List.replicate 7 (.init 0 none)
private def address (id : Nat) (off : UInt8 := 0) :=
  AllocByte.init off (some id) :: List.replicate 7 (.init 0 (some id))

-- Include dead allocations so that reuse of a retired address or
-- a change to a saved pointer cannot be hidden at the boundary.
private def stack : List Allocation :=
  let views := address 9 ++ address 9 88 ++ address 9 64 ++ address 9 128
  let column := word 1 ++ word 8
  let leaf := column ++ column ++ address 14 ++ word 64 ++ word 3
  let check := address 22 ++ address 18 ++ address 23 ++ address 17 ++
    word 8 ++ address 16 ++ word 8
  let row := address 14 12 ++ word 8 ++ address 14 36 ++ word 8
  [⟨15, 3, .mut, views, true⟩, ⟨16, 0, .mut, word 1, true⟩,
    ⟨17, 0, .mut, (List.range 8).map (fun i => .init (UInt8.ofNat (17+i)) none), true⟩,
    ⟨18, 3, .mut, List.replicate 32 .uninit, true⟩, ⟨19, 3, .mut, leaf, true⟩,
    ⟨20, 3, .mut, word 1, false⟩, ⟨21, 3, .mut, word 1, false⟩,
    ⟨22, 0, .mut, [.init 1 none], true⟩, ⟨23, 3, .mut, word 1, true⟩,
    ⟨24, 3, .mut, check, true⟩, ⟨25, 3, .mut, leaf, false⟩,
    ⟨26, 3, .mut, row, false⟩, ⟨27, 0, .mut, word 9, true⟩,
    ⟨28, 3, .mut, List.replicate 24 .uninit, false⟩]

noncomputable def taken : State :=
  ⟨[helper, worker, inner, outer], input.callerMem,
    ⟨29, input.callerMem.allocations ++ stack, []⟩⟩

end Replace
