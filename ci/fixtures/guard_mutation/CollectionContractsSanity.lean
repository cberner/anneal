-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.CollectionContracts

/-!
# Leaf Positive Sanity Check for `Trusted.MirSemantics.CollectionContracts`

Holds shared helpers and anti-overreach positive canaries for
`CollectionRefutations.lean` importing only
`Trusted.MirSemantics.CollectionContracts` (zero `Step`/`Boundary`
dependency).
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

-- The machine on which these guards are checked.
attribute [instance] littleEndian
attribute [instance] lp64Layout

/-- `u8`. -/
noncomputable def ccU8Ty : MirTy := .int .i8 false

/-- `BTreeSet<elem>`. -/
noncomputable def ccSetTy (elem : MirTy) : MirTy :=
  .struct_ ⟨5, 24, 3, [0]⟩ [.vec elem]

/-- `u8` value `n`. -/
noncomputable def ccU8 (n : Nat) : Val :=
  .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩

/-- Initialized byte `b` without provenance. -/
noncomputable def ccB (b : UInt8) : AllocByte := .init b none

/-- Live mutable byte-aligned allocation `aid` holding `bs`. -/
noncomputable def ccBuf (aid : AllocId) (bs : List AllocByte) : Allocation :=
  { allocId := aid, alignLog2 := 0, mutability := .mut, bytes := bs,
    live := true }

/-- Allocation `aid` holding a `Vec` handle that owns buffer `buf`: `cap`, the
pointer, and `len` (little-endian `usize` words, in `rustc`'s order). It also
stands for a `BTreeSet` of the same elements. -/
noncomputable def ccHandle (aid buf : AllocId) (cap len : UInt8) :
    Allocation :=
  { allocId := aid, alignLog2 := 3, mutability := .mut, live := true,
    bytes := (ccB cap :: List.replicate 7 (ccB 0)) ++
      List.replicate 8 (.init 0 (some buf)) ++
      (ccB len :: List.replicate 7 (ccB 0)) }

/-- Pointer to the start of allocation `aid`. -/
noncomputable def ccPtr (aid : AllocId) : PtrVal := ⟨some aid, 0, .isize⟩

/-- The set `{2, 5}` in allocation `1`, whose elements are in allocation `2`,
and the byte `x` in allocation `3`. -/
noncomputable def ccMem (x : UInt8) : MemoryState :=
  { nextAllocId := 4,
    allocations := [ccHandle 1 2 4 2,
      ccBuf 2 [ccB 2, ccB 5, .uninit, .uninit], ccBuf 3 [ccB x]] }

/-- What `set.contains(&x)` returns for the set of `ccMem x`. -/
noncomputable def ccContains (x : UInt8) : CoreCallOutcome :=
  execBTreeSetOpOutcome (ccMem x) (.contains ccU8Ty)
    [(.ref .shared (ccSetTy ccU8Ty), .ptr (ccPtr 1)),
      (.ref .shared ccU8Ty, .ptr (ccPtr 3))] .bool

/-- What `set.insert(x)` returns for the set of `ccMem 0`, and the elements
that it leaves in the set. -/
noncomputable def ccInsert (x : Nat) :
    Option (Val × Except FaultKind (List Val)) :=
  match execBTreeSetOpOutcome (ccMem 0) (.insert ccU8Ty)
      [(.ref .mut (ccSetTy ccU8Ty), .ptr (ccPtr 1)), (ccU8Ty, ccU8 x)]
      .bool with
  | .ok v m =>
    match readVecFromRef m false ccU8Ty (ccPtr 1) with
    | .ok h => some (v, heapElemsOfV2 m ccU8Ty h.ptr h.len.toNat)
    | .error _ => none
  | _ => none

/-- `BTreeSet::new()` is empty, and `{2, 5}` has two elements. -/
theorem collection_sanity_new_len :
    execBTreeSetOpOutcome (ccMem 0) (.new ccU8Ty) [] (ccSetTy ccU8Ty) =
        .ok (.tuple [.vec ⟨none, 1, .isize⟩ 0 0]) (ccMem 0) ∧
      execBTreeSetOpOutcome (ccMem 0) (.len ccU8Ty)
        [(.ref .shared (ccSetTy ccU8Ty), .ptr (ccPtr 1))]
        (.int .isize false) = .ok (usizeScalarVal 2) (ccMem 0) :=
  ⟨rfl, rfl⟩

/-- `{2, 5}` contains `2`. -/
theorem collection_sanity_contains :
    ccContains 2 = .ok (.bool true) (ccMem 2) :=
  rfl

end GuardMutation
