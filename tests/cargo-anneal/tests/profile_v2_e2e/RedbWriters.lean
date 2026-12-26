-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Captured
import Trusted.MirSemantics.Boundary
import RedbTb
import Anneal.Redb.EncodeBranch

/-!
Connect selected executions of the raw builders to the layout used in
the round-trip proofs. Compare every byte, including the unused flag,
reserved space, input slices, and tail. The page starts one
byte into its allocation.
-/

namespace RedbWriters

open RedbTb Trusted.MirAst Trusted.MirSemantics Anneal.Redb Anneal.Redb.Encode Captured

private def bytes (id : Nat) (xs : Bytes) : Allocation :=
  ⟨id, 0, .mut, xs.map (fun b => .init b none), true⟩

private def view (id : Nat) (xs : Bytes) : Val :=
  .slicePtr ⟨some id, 0, .isize⟩ (UInt64.ofNat xs.length)

private def page (raw : Bytes) := bytes 2 (91 :: raw)
private def pointer (n : Nat) : Val := .slicePtr ⟨some 2, 1, .isize⟩ (UInt64.ofNat n)
private noncomputable def w := usizeScalarVal
private noncomputable def width (n : Option Nat) := Val.optionVal (n.map w)

private noncomputable def holder (t : MirTy) (v : Val) : Allocation :=
  ⟨1, 3, .mut, encode t v, true⟩

private noncomputable def init (raw : Bytes) (args : List Val) : Query :=
  { args := pointer raw.length :: args, callerMem := ⟨[page raw]⟩ }

private noncomputable def created (id : Nat) (q : Query) (t : MirTy)
    (size : Nat) (expected : Val) (raw : Bytes) : Bool :=
  match run id q 300 with
  | .done (.returned ⟨v, m⟩) =>
    Nat.beq (encode t v).length size && same (holder t v) (holder t expected) &&
      sameAllocations m.allocations [page raw]
  | _ => false

private noncomputable def wrote (id : Nat) (q : Query) (after : List Allocation) : Bool :=
  match run id q 900 with
  | .done (.returned ⟨.unit, m⟩) => sameAllocations m.allocations after
  | _ => false

private def key : Bytes := [2, 7]
private def value : Bytes := [11, 17, 19]
private def tail : Bytes := [87, 66]

private noncomputable def leafState (n written : Nat) : Val :=
  .tuple [pointer n, width none, width none, w 1, w key.length, w written]

private def reserve : Bytes := List.replicate 13 0 ++ tail
private def blank : Bytes := [253, 115, 251, 250] ++ reserve
private def emptyLeaf : Bytes := header 1 115 1 ++ reserve
private noncomputable def leafInit := init blank [w 1, width none, width none, w key.length]

private noncomputable def leafMemory (raw : Bytes) (written : Nat) : List Allocation :=
  [holder ty_2 (leafState raw.length written), page raw, bytes 3 key, bytes 4 value]

private noncomputable def append : Query :=
  { args := [.ptr (ptr 1), view 3 key, view 4 value]
    callerMem := ⟨leafMemory emptyLeaf 0⟩ }

example : ValidEntryArgsTb body_1 leafInit := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : created 1 leafInit ty_2 72 (leafState blank.length 0) emptyLeaf = true :=
  by decide +kernel

example : ValidEntryArgsTb body_5 append := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : wrote 5 append (leafMemory (leaf variableWidth 115 [(key, value)] ++ tail) 1) = true :=
  by decide +kernel

private def pad : Bytes := [25, 24, 23, 22]
private def poison : Bytes := List.replicate 54 232 ++ tail
private def blankBranch := [9, 115, 4, 8] ++ (pad ++ poison)
private def emptyBranch := header 2 115 1 ++ (pad ++ poison)

private def child (idx : Nat) : Val :=
  .tuple [.scalar ⟨.i32, false, 3⟩, .scalar ⟨.i32, false, BitVec.ofNat 128 idx⟩,
    .scalar ⟨.i8, false, 0⟩]

private def number (idx : Nat) := 3 * 1048576 + idx
private def sumLeft := 2^101 + 9
private def sumRight := 2^99 + 17
private def digest (v : Nat) : Val := .scalar ⟨.i128, false, BitVec.ofNat 128 v⟩

private noncomputable def branchState (n written : Nat) : Val :=
  .tuple [pointer n, width none, w 1, w written]

private noncomputable def branchInit := init blankBranch [w 1, width none]

private noncomputable def branchMemory (raw : Bytes) (written : Nat) : List Allocation :=
  [holder ty_13 (branchState raw.length written), page raw]

private def firstPage : Bytes :=
  header 2 115 1 ++ (pad ++ (word 16 sumLeft ++ (List.replicate 16 232 ++
    (word 8 (number 2) ++ (List.replicate 14 232 ++ tail)))))

private noncomputable def left : Query :=
  { args := [.ptr (ptr 1), child 2, digest sumLeft]
    callerMem := ⟨branchMemory emptyBranch 0⟩ }

private noncomputable def right (i : Nat) : Query :=
  { args := [.ptr (ptr 1), view 3 key, child 5, digest sumRight, w i]
    callerMem := ⟨branchMemory firstPage 0 ++ [bytes 3 key]⟩ }

private def result : Bytes :=
  branch variableWidth 115 pad [sumLeft, sumRight] [number 2, number 5] [key] ++ tail

example : ValidEntryArgsTb body_7 branchInit := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : created 7 branchInit ty_13 48 (branchState blankBranch.length 0) emptyBranch = true :=
  by decide +kernel

example : ValidEntryArgsTb body_8 left := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : wrote 8 left (branchMemory firstPage 0) = true := by decide +kernel

example : ValidEntryArgsTb body_11 (right 0) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : wrote 11 (right 0) (branchMemory result 1 ++ [bytes 3 key]) = true := by decide +kernel

-- An out-of-bounds write cannot silently overwrite a child.
private noncomputable def invalidIndex : Bool :=
  let q := right 1
  match run 11 q 160 with
  | .done (.aborted m) => sameAllocations m.allocations q.callerMem.allocations
  | _ => false

example : invalidIndex = true := by decide +kernel

end RedbWriters
