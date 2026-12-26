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

/-!
Both builders have an 88-byte rustc layout and pointers to a 24-byte
allocator and a 48-byte tracker. The unread storage may contain padding.
Use distinct uninitialized allocations and compare the result memory,
including all pointer bytes in the owner, on return and abort.
-/

namespace RedbBuilders

open RedbTb Captured Trusted.MirAst Trusted.MirSemantics

private def service (id size : Nat) : Allocation :=
  ⟨id, 3, .mut, List.replicate size .uninit, true⟩

private noncomputable def query (t : MirTy) (fields args : List Val) : Query :=
  let owner := encode t (.tuple (fields ++ [.ptr (ptr 2), .ptr (ptr 3)]))
  { args := .ptr (ptr 1) :: args
    callerMem := ⟨[⟨1, 3, .mut, owner, true⟩, service 2 24, service 3 48]⟩ }

private noncomputable def word := usizeScalarVal
private noncomputable def emptyVec (align : Nat) : Val := .vec (danglingAligned align) 0 0

private noncomputable def leaf (n total : Nat) (k v : Option Nat) : Query :=
  query ty_3 [emptyVec 3, .optionVal (k.map word), .optionVal (v.map word),
    word 0, word 0] [word n, word total]

private noncomputable def branch : Query :=
  query ty_9 [emptyVec 4, emptyVec 3, word 0, .optionVal none] []

private noncomputable def size (id : Nat) (q : Query) (expected : Option Nat) : Bool :=
  match run id q 160, expected with
  | .done (.returned ⟨.scalar ⟨.isize, false, b⟩, mem⟩), some n =>
    Nat.beq b.toNat n && sameAllocations mem.allocations q.callerMem.allocations
  | .done (.aborted mem), none =>
    sameAllocations mem.allocations q.callerMem.allocations
  | _, _ => false

example : ValidEntryArgsTb body_0 (leaf 2 7 none none) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : ValidEntryArgsTb body_1 branch := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

-- Four header bytes, seven payload bytes, plus four offsets.
example : size 0 (leaf 2 7 none none) (some 27) = true := by decide +kernel

-- Two eight-byte keys, seven value bytes and just the two value offsets.
example : size 0 (leaf 2 23 (some 8) none) (some 35) = true := by decide +kernel

-- A length table this large cannot fit in usize.
example : size 0 (leaf 4611686018427387904 0 none none) none = true := by decide +kernel

-- An empty branch reserves one child pointer and checksum.
example : size 1 branch (some 32) = true := by decide +kernel

end RedbBuilders
