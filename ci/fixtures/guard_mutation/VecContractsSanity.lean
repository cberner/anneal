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
import Trusted.MirSemantics.VecContracts

/-!
# Leaf Positive Sanity Check for `Trusted.MirSemantics.VecContracts`

Holds shared helpers and anti-overreach positive canaries for
`VecRefutations.lean` importing only `Trusted.MirSemantics.VecContracts` (zero
`Step`/`Boundary` dependency).
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

-- The machine on which these guards are checked.
attribute [instance] littleEndian
attribute [instance] lp64Layout

/-- `u8`. -/
noncomputable def vsU8Ty : MirTy := .int .i8 false

/-- `Vec<u8>`. -/
noncomputable def vsVecU8Ty : MirTy := .vec vsU8Ty

/-- `u8` value `n`. -/
noncomputable def vsU8 (n : Nat) : Val :=
  .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩

/-- `usize` argument `n`. -/
noncomputable def vsUsize (n : Nat) : MirTy × Val :=
  (.int .isize false, .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩)

/-- Initialized byte `b` without provenance. -/
noncomputable def vsB (b : UInt8) : AllocByte := .init b none

/-- Live mutable byte-aligned heap buffer `aid` holding `bs`. -/
noncomputable def vsBuf (aid : AllocId) (bs : List AllocByte) : Allocation :=
  { allocId := aid, alignLog2 := 0, mutability := .mut, bytes := bs,
    live := true }

/-- Allocation `aid` holding a `Vec` handle that owns buffer `buf`: `cap`, the
pointer, and `len` (little-endian `usize` words, in `rustc`'s order). -/
noncomputable def vsVecHandle (aid buf : AllocId) (cap len : UInt8) :
    Allocation :=
  { allocId := aid, alignLog2 := 3, mutability := .mut, live := true,
    bytes := (vsB cap :: List.replicate 7 (vsB 0)) ++
      List.replicate 8 (.init 0 (some buf)) ++
      (vsB len :: List.replicate 7 (vsB 0)) }

/-- Memory holding `allocs`, with next allocation id `4`. -/
noncomputable def vsMem (allocs : List Allocation) : MemoryState :=
  { nextAllocId := 4, allocations := allocs }

/-- Pointer to the start of allocation `aid`. -/
noncomputable def vsPtr (aid : AllocId) : PtrVal := ⟨some aid, 0, .isize⟩

/-- `Vec<u8>` handle in allocation `1` with `cap = 4` and `len = 3`, owning the
buffer `[7, 8, 9, _]` in allocation `2`. -/
noncomputable def vsVecMem : MemoryState :=
  vsMem [vsVecHandle 1 2 4 3, vsBuf 2 [vsB 7, vsB 8, vsB 9, .uninit]]

/-- `&mut Vec<u8>` argument for allocation `1`. -/
noncomputable def vsVecMut : MirTy × Val :=
  (.ref .mut vsVecU8Ty, .ptr (vsPtr 1))

/-- `&Vec<u8>` argument for allocation `1`. -/
noncomputable def vsVecRef : MirTy × Val :=
  (.ref .shared vsVecU8Ty, .ptr (vsPtr 1))

/-- What a call leaves behind: its result, and the `Vec<u8>` behind allocation
`1` with the elements in its buffer. -/
noncomputable def vsAfter (o : CoreCallOutcome) :
    Option (Val × UInt64 × Except FaultKind (List Val)) :=
  match o with
  | .ok v m =>
    match readVecFromRef m false vsU8Ty (vsPtr 1) with
    | .ok h => some (v, h.cap, heapElemsOfV2 m vsU8Ty h.ptr h.len.toNat)
    | .error _ => none
  | _ => none

/-- Whether allocation `aid` is live after a call that returned. -/
noncomputable def vsLive (o : CoreCallOutcome) (aid : AllocId) : Option Bool :=
  match o with
  | .ok _ m =>
    match findAllocation aid m.allocations with
    | none => none
    | some a => some a.live
  | _ => none

/-- The value that a call returns. -/
noncomputable def vsRet (o : CoreCallOutcome) : Option Val :=
  match o with
  | .ok v _ => some v
  | _ => none

theorem vec_sanity_len_and_clear :
    execVecOpOutcome vsVecMem .isEmpty [vsVecRef] .bool =
        .ok (.bool false) vsVecMem ∧
      vsAfter (execVecOpOutcome vsVecMem .clear [vsVecMut] .unit) =
        some (.unit, 4, .ok []) ∧
      vsAfter (execVecOpOutcome vsVecMem .truncate [vsVecMut, vsUsize 1]
        .unit) = some (.unit, 4, .ok [vsU8 7]) :=
  ⟨rfl, rfl, rfl⟩

/-- `vsVecMem` with a second `Vec<u8>` in allocation `3`, owning the buffer
`[5, 6]` in allocation `4`. -/
noncomputable def vsTwoVecMem : MemoryState :=
  { nextAllocId := 5, allocations := vsVecMem.allocations ++
      [vsVecHandle 3 4 2 2, vsBuf 4 [vsB 5, vsB 6]] }

/-- `v.swap_remove(2)` returns the last of three elements. -/
theorem vec_sanity_swap_remove :
    vsRet (execVecOpOutcome vsVecMem .swapRemove [vsVecMut, vsUsize 2]
        vsU8Ty) = some (vsU8 9) :=
  rfl

/-- `v.extend(&w)` appends the elements of `w`. -/
theorem vec_sanity_extend_vec :
    vsAfter (execVecOpOutcome vsTwoVecMem .extendVec
      [vsVecMut, (.ref .shared vsVecU8Ty, .ptr (vsPtr 3))] .unit) =
      some (.unit, 8, .ok [vsU8 7, vsU8 8, vsU8 9, vsU8 5, vsU8 6]) :=
  rfl

/-- `v.insert(3, 5)` appends, and `remove` and `pop` return the element. -/
theorem vec_sanity_insert_remove_pop :
    vsAfter (execVecOpOutcome vsVecMem .insert
        [vsVecMut, vsUsize 3, (vsU8Ty, vsU8 5)] .unit) =
        some (.unit, 4, .ok [vsU8 7, vsU8 8, vsU8 9, vsU8 5]) ∧
      vsRet (execVecOpOutcome vsVecMem .remove [vsVecMut, vsUsize 0]
        vsU8Ty) = some (vsU8 7) ∧
      vsRet (execVecOpOutcome vsVecMem .pop [vsVecMut] (.option vsU8Ty)) =
        some (.optionVal (some (vsU8 9))) :=
  ⟨rfl, rfl, rfl⟩

/-- The slice that `v[range]` selects. -/
noncomputable def vsIndex (range : MirTy × Val) : Option (PtrVal × UInt64) :=
  match execVecOpOutcome vsVecMem (.indexRange .shared) [vsVecRef, range]
      (.ref .shared (.slice vsU8Ty)) with
  | .ok (.slicePtr p len) _ => some (p, len)
  | _ => none

theorem vec_sanity_index_range :
    vsIndex (.range (.int .isize false), .range 1 3) =
        some (⟨some 2, 1, .isize⟩, 2) ∧
      vsIndex (.rangeFrom (.int .isize false), .rangeFrom 3) =
        some (⟨some 2, 3, .isize⟩, 0) ∧
      vsIndex (.rangeTo (.int .isize false), .rangeTo 2) =
        some (vsPtr 2, 2) :=
  ⟨rfl, rfl, rfl⟩

/-- The indices that `0..=1`, `..=1`, and `..` select from three elements. -/
theorem vec_sanity_range_structs :
    sliceRangeBoundsV2 3
        (.struct_ ⟨1, 24, 3, [0, 8, 16]⟩
          [.int .isize false, .int .isize false, .bool])
        (.tuple [(vsUsize 0).2, (vsUsize 1).2, .bool false]) =
        .ok (some (0, 2)) ∧
      sliceRangeBoundsV2 3 (.struct_ ⟨2, 8, 3, [0]⟩ [.int .isize false])
        (.tuple [(vsUsize 1).2]) = .ok (some (0, 2)) ∧
      sliceRangeBoundsV2 3 (.struct_ ⟨3, 0, 0, []⟩ []) (.tuple []) =
        .ok (some (0, 3)) :=
  ⟨rfl, rfl, rfl⟩

theorem vec_sanity_create :
    (match execVecOpOutcome vsVecMem (.fromElem vsU8Ty true false)
        [(vsU8Ty, vsU8 6), vsUsize 2] vsVecU8Ty with
     | .ok (.vec p cap len) m =>
       some (p, cap, heapElemsOfV2 m vsU8Ty p len.toNat)
     | _ => none) = some (vsPtr 4, 2, .ok [vsU8 6, vsU8 6]) ∧
      (match execVecOpOutcome vsVecMem (.fromSlice vsU8Ty true)
          [(.ref .shared (.slice vsU8Ty), .slicePtr (vsPtr 2) 3)]
          vsVecU8Ty with
       | .ok (.vec p cap len) m =>
         some (p, cap, heapElemsOfV2 m vsU8Ty p len.toNat)
       | _ => none) = some (vsPtr 4, 3, .ok [vsU8 7, vsU8 8, vsU8 9]) :=
  ⟨rfl, rfl⟩

/-- A call may panic while it owns an integer or a `Vec` without a buffer. -/
theorem vec_sanity_panic_owning :
    panicOwningV2 vsU8Ty (vsU8 1) = .panicked ∧
      panicOwningV2 vsVecU8Ty (.vec ⟨none, 1, .isize⟩ 0 0) = .panicked :=
  ⟨rfl, rfl⟩

/-- `core::mem::take` returns the old `Vec` and leaves an empty one. -/
theorem vec_sanity_mem_take :
    vsAfter (execVecOpOutcome vsVecMem (.memTake vsVecU8Ty) [vsVecMut]
      vsVecU8Ty) = some (.vec (vsPtr 2) 4 3, 0, .ok []) :=
  rfl

/-- A `Vec<u8>` of `len` elements in the buffer `bs`, as `powerpc` stores it.
The handle is three big-endian words of 4 bytes. -/
noncomputable def vsPowerpcMem (len : UInt8) (bs : List AllocByte) :
    MemoryState :=
  vsMem [
    { allocId := 1, alignLog2 := 2, mutability := .mut, live := true,
      bytes := [vsB 0, vsB 0, vsB 0, vsB 4] ++
        List.replicate 4 (.init 0 (some 2)) ++
        [vsB 0, vsB 0, vsB 0, vsB len] },
    vsBuf 2 bs]

/-- `v.insert(3, 5)` appends on `powerpc`, too. -/
theorem vec_sanity_powerpc_insert :
    @execVecOpOutcome bigEndian arm32Layout
        (vsPowerpcMem 3 [vsB 7, vsB 8, vsB 9, .uninit]) .insert
        [vsVecMut, vsUsize 3, (vsU8Ty, vsU8 5)] .unit =
      .ok .unit (vsPowerpcMem 4 [vsB 7, vsB 8, vsB 9, vsB 5]) :=
  rfl

end GuardMutation
