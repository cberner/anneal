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
import RedbKernel
import SingleMir

namespace RawViews
open Trusted.MirAst Trusted.MirSemantics Captured

private def pointer (i : Nat) (off : UInt64 := 0) : PtrVal :=
  ⟨some i, off, .isize⟩

private def word (n : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

private noncomputable def slot (t : MirTy) (fields : List Val) : Allocation :=
  let bs := match encodeValV2 profileV2TargetEndian t (.tuple fields) with
    | .ok data => data
    | .error _ => []
  ⟨1, 3, .mut, bs, true⟩

private def bytes (xs : List UInt8) := xs.map fun x => AllocByte.init x none

-- The page starts one byte into a larger allocation. The two shared
-- one-byte slices are adjacent and can also read the same byte.
private def memory (record : Allocation) (page : List UInt8)
    (k v : UInt8) : CallerMemory :=
  ⟨[record, ⟨2, 0, .mut, bytes (75 :: (page ++ [92])), true⟩,
    ⟨3, 0, .shared, bytes [k, v], true⟩]⟩

private noncomputable def run (p : Program) : Nat → State → StepResult State TerminalOut
  | 0, s => .step s
  | n + 1, s =>
    match evalStepV2 p s with
    | .step next => run p n next
    | result => result

private noncomputable def call (i : Nat) (q : Query) : StepResult State TerminalOut :=
  let p := entryProgForBody program i
  match initStateV2 p q with
  | .ok s => run p 550 s
  | .error k => .fault k

theorem admitted : program.bodies.all (BodyStaticAdmittedV2 program) = true :=
  by decide +kernel

private noncomputable def leaf (n : Nat) (id : Nat := 2) : Allocation :=
  slot ty_2 [.slicePtr (pointer id 1) 14, .optionVal none, .optionVal none,
    word 1, word 1, word n]

private def initial : List UInt8 := [1, 93, 1, 0] ++ List.replicate 10 87

private def complete (k v : UInt8) : List UInt8 :=
  [1, 93, 1, 0, 13, 0, 0, 0, 14, 0, 0, 0, k, v]

private def args (key : PtrVal) : List Val :=
  [.ptr (pointer 1), .slicePtr key 1, .slicePtr (pointer 3 1) 1]

private noncomputable def append (k v : UInt8) : Query :=
  ⟨args (pointer 3), memory (leaf 0) initial k v⟩

example : ValidEntryArgsV2 body_5 (append 7 9) := by
  unfold ValidEntryArgsV2 argsFitTargetV2
  decide +kernel

-- Check both offsets and every allocation, including padding, metadata,
-- provenance and the bytes surrounding the caller's page.
theorem appended : ∀ k v : UInt8, call 5 (append k v) =
    .done (.returned ⟨.unit, memory (leaf 1) (complete k v) k v⟩) :=
  by redb_kernel_refl

private noncomputable def accepted (q : Query) : Bool :=
  match initStateV2 (entryProgForBody program 5) q with
  | .ok _ => true
  | .error _ => false

private noncomputable def invalid (q : Query) : Bool :=
  match initStateV2 (entryProgForBody program 5) q with
  | .error .undefined => true
  | _ => false

-- The backing loan covers [1, 15), including the unused bytes.
example : accepted ⟨args (pointer 2), (append 5 7).callerMem⟩ = true := by decide +kernel
example : accepted ⟨args (pointer 2 15), (append 5 7).callerMem⟩ = true := by decide +kernel
example : accepted ⟨args (pointer 3 1), (append 5 7).callerMem⟩ = true := by decide +kernel
example : invalid ⟨args (pointer 2 1), (append 5 7).callerMem⟩ = true := by decide +kernel
example : invalid ⟨args (pointer 2 14), (append 5 7).callerMem⟩ = true := by decide +kernel

private noncomputable def withPage (id : Nat) (mu : Mutability) (live : Bool)
    (bs : List AllocByte) : Query :=
  ⟨args (pointer 3), ⟨[leaf 0 id, ⟨2, 0, mu, bs, live⟩,
    ⟨3, 0, .shared, bytes [5, 7], true⟩]⟩⟩

private def page := bytes (75 :: initial)
example : invalid (withPage 4 .mut true page) = true := by decide +kernel
example : invalid (withPage 2 .shared true page) = true := by decide +kernel
example : invalid (withPage 2 .mut false page) = true := by decide +kernel
example : invalid (withPage 2 .mut true (bytes initial)) = true := by decide +kernel
example : invalid (withPage 2 .mut true (.uninit :: .uninit :: page)) = true :=
  by decide +kernel

private noncomputable def branch (written : Nat) : Allocation :=
  slot ty_13 [.slicePtr (pointer 2 1) 61, .optionVal none, word 1, word written]

private def child (i : Nat) : Val :=
  .tuple [.scalar ⟨.i32, false, 3⟩, .scalar ⟨.i32, false, BitVec.ofNat 128 i⟩,
    .scalar ⟨.i8, false, 0⟩]

private def checksum (n : Nat) : Val := .scalar ⟨.i128, false, BitVec.ofNat 128 n⟩

private def head : List UInt8 := [2, 77, 1, 0, 4, 3, 2, 1]

private def left := head ++ [9] ++ List.replicate 15 0

private def firstPage :=
  left ++ List.replicate 16 88 ++ [2, 0, 48, 0, 0, 0, 0, 0] ++ List.replicate 13 88

private def finished (k : UInt8) :=
  left ++ [17] ++ List.replicate 15 0 ++ [2, 0, 48, 0, 0, 0, 0, 0] ++
    [5, 0, 48, 0, 0, 0, 0, 0] ++ [61, 0, 0, 0, k]

private noncomputable def first (k : UInt8) : Query :=
  ⟨[.ptr (pointer 1), child 2, checksum 9],
    memory (branch 0) (head ++ List.replicate 53 88) k 0⟩

private noncomputable def next (k : UInt8) : Query :=
  ⟨[.ptr (pointer 1), .slicePtr (pointer 3) 1, child 5, checksum 17, word 0],
    memory (branch 0) firstPage k 0⟩

example : ValidEntryArgsV2 body_8 (first 42) := by
  unfold ValidEntryArgsV2 argsFitTargetV2
  decide +kernel

example : ValidEntryArgsV2 body_11 (next 42) := by
  unfold ValidEntryArgsV2 argsFitTargetV2
  decide +kernel

-- Feed the new left child into the write of the right child and check
-- that the separator starts immediately after the offset table.
theorem writeFirst : ∀ k : UInt8, call 8 (first k) =
    .done (.returned ⟨.unit, (next k).callerMem⟩) := by redb_kernel_refl

theorem writeKey : ∀ k : UInt8, call 11 (next k) =
    .done (.returned ⟨.unit, memory (branch 1) (finished k) k 0⟩) :=
  by redb_kernel_refl

#print axioms writeFirst
#print axioms writeKey

#print axioms appended

-- On a one-row leaf, this predicate uses the end of the last value.
-- Its offset table is read with get(range) followed by '?'.
private noncomputable def reader (page : List UInt8) (n : Nat)
    (kw vw : Option Nat) : CallerMemory :=
  let recd := slot SingleMir.ty_0
    [.slicePtr (pointer 2 1) (UInt64.ofNat page.length),
      .optionVal (kw.map word), .optionVal (vw.map word), word n]
  ⟨[recd, ⟨2, 0, .shared, bytes (75 :: page ++ [92]), true⟩]⟩

private noncomputable def sizeQuery (m : CallerMemory) (size : Nat) : Query :=
  ⟨[.ptr (pointer 1), word size], m⟩

private noncomputable def single (id : Nat) (m : CallerMemory)
    (n : Nat) : StepResult State TerminalOut :=
  let p := entryProgForBody SingleMir.program id
  match initStateV2 p (sizeQuery m n) with
  | .ok s => run p 600 s
  | .error k => .fault k

private noncomputable def variableLeaf := reader (complete 5 7) 1 none none
private noncomputable def fixedLeaf :=
  reader ([1, 93, 1, 0] ++ List.replicate 16 0) 1 (some 8) (some 8)

private noncomputable def large (m : CallerMemory) (size : Nat) (b : Bool) :=
  single 0 m size = .done (.returned ⟨.bool b, m⟩)

example : SingleMir.program.bodies.all (BodyStaticAdmittedV2 SingleMir.program) =
    true := by decide +kernel

example : ValidEntryArgsV2 SingleMir.body_0 (sizeQuery variableLeaf 14) := by
  unfold ValidEntryArgsV2 argsFitTargetV2
  decide +kernel

example : large variableLeaf 13 true := by unfold large; redb_kernel_refl
example : large variableLeaf 14 true := by unfold large; redb_kernel_refl
example : large variableLeaf 15 false := by unfold large; redb_kernel_refl
example : large fixedLeaf 20 true := by unfold large; redb_kernel_refl
example : large fixedLeaf 21 false := by unfold large; redb_kernel_refl

-- The offset field ends at byte 12, one beyond the slice. A valid byte
-- just outside the slice must not allow this read. value_end returns
-- None, and the unwrap in total_length then aborts.
private noncomputable def shortLeaf := reader ((complete 5 7).take 11) 1 none none

example : single 3 shortLeaf 0 =
    .done (.returned ⟨.optionVal none, shortLeaf⟩) := by redb_kernel_refl
example : single 0 shortLeaf 14 =
    .done (.aborted shortLeaf) := by redb_kernel_refl

end RawViews
