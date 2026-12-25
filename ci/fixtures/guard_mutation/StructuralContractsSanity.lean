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
import Trusted.MirSemantics.StructuralContracts

/-!
# Leaf Positive Sanity Check for `Trusted.MirSemantics.StructuralContracts`

Holds shared helpers and anti-overreach positive canaries for
`StructuralRefutations.lean` importing only
`Trusted.MirSemantics.StructuralContracts` (zero `Step`/`Boundary`
dependency).
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

-- The machine on which these guards are checked.
attribute [instance] littleEndian
attribute [instance] lp64Layout

/-- `u8`. -/
noncomputable def scU8Ty : MirTy := .int .i8 false

/-- `Vec<u8>`. -/
noncomputable def scVecU8Ty : MirTy := .vec scU8Ty

/-- Layout of `u8`. -/
noncomputable def scU8Lay : LayoutData := ⟨1, 0⟩

/-- `u8` value `n`. -/
noncomputable def scU8 (n : Nat) : Val :=
  .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩

/-- Initialized byte `b` without provenance. -/
noncomputable def scB (b : UInt8) : AllocByte := .init b none

/-- Live mutable byte-aligned heap buffer `aid` holding `bs`. -/
noncomputable def scBuf (aid : AllocId) (bs : List AllocByte) : Allocation :=
  { allocId := aid, alignLog2 := 0, mutability := .mut, bytes := bs,
    live := true }

/-- Allocation `aid` holding a `Vec` handle that owns buffer `buf`: `cap`, the
pointer, and `len` (little-endian `usize` words, in `rustc`'s order). -/
noncomputable def scVecHandle (aid buf : AllocId) (cap len : UInt8) :
    Allocation :=
  { allocId := aid, alignLog2 := 3, mutability := .mut, live := true,
    bytes := (scB cap :: List.replicate 7 (scB 0)) ++
      List.replicate 8 (.init 0 (some buf)) ++
      (scB len :: List.replicate 7 (scB 0)) }

/-- Memory holding `allocs`, with next allocation id `4`. -/
noncomputable def scMem (allocs : List Allocation) : MemoryState :=
  { nextAllocId := 4, allocations := allocs }

/-- Pointer to the start of allocation `aid`. -/
noncomputable def scPtr (aid : AllocId) : PtrVal := ⟨some aid, 0, .isize⟩

/-- Provenance-free non-null pointer `8`, aligned for every type below. -/
noncomputable def scDangling : PtrVal := ⟨none, 8, .isize⟩

/-- `Vec<u8>` handle in allocation `1` with `cap = len = 2`, owning the buffer
`[7, 9]` in allocation `2`. -/
noncomputable def scVecMem : MemoryState :=
  scMem [scVecHandle 1 2 2 2, scBuf 2 [scB 7, scB 9]]

/-- The first `n` bytes of allocation `aid` in `m`, when they are readable. -/
noncomputable def scBytes (m : MemoryState) (aid : AllocId) (n : Nat) :
    Option (List AllocByte) :=
  match readBytes m ⟨aid, 0⟩ n 0 with
  | .ok bs => some bs
  | .error _ => none

/-- Cloning `vec![7, 9]` copies the elements into the fresh allocation `4`, of
exactly two bytes, and leaves the original's buffer alone. -/
theorem structural_sanity_clone_vec :
    (match evalStructuralClone scVecMem scVecU8Ty true (scPtr 1) with
     | .ok (v, m) => some (v, scBytes m 2 2, scBytes m 4 2)
     | .error _ => none) =
      some (.vec (scPtr 4) 2 2, some [scB 7, scB 9], some [scB 7, scB 9]) :=
  rfl

/-- The same clone on `powerpc`, where the handle is three big-endian words of 4
bytes. -/
theorem structural_sanity_powerpc_clone :
    (match @evalStructuralClone bigEndian arm32Layout
        (scMem [
          { allocId := 1, alignLog2 := 2, mutability := .mut, live := true,
            bytes := [scB 0, scB 0, scB 0, scB 2] ++
              List.replicate 4 (.init 0 (some 2)) ++
              [scB 0, scB 0, scB 0, scB 2] },
          scBuf 2 [scB 7, scB 9]]) scVecU8Ty true (scPtr 1) with
     | .ok (v, m) => some (v, scBytes m 2 2, scBytes m 4 2)
     | .error _ => none) =
      some (.vec (scPtr 4) 2 2, some [scB 7, scB 9], some [scB 7, scB 9]) :=
  rfl

/-- The value and the first two bytes of allocation `4` after cloning `v : ty`
in `scVecMem`. -/
noncomputable def scClone (ty : MirTy) (v : Val) :
    Option (Val × Option (List AllocByte)) :=
  match cloneValV2 true scVecMem ty v with
  | .ok (v1, m) => some (v1, scBytes m 4 2)
  | .error _ => none

/-- The clone of a `Box<[u8]>`, a `Box<[u8; 2]>`, and of a `Vec<u8>` in an
`Option`, a tuple, a struct, an enum, and an array owns the fresh allocation
`4`, not the buffer of the original (allocation `2`). -/
theorem structural_sanity_clone_owned_parts :
    scClone (.box (.slice scU8Ty)) (.boxPtr (scPtr 2) (some 2)) =
        some (.boxPtr (scPtr 4) (some 2), some [scB 7, scB 9]) ∧
      scClone (.box (.array scU8Ty 2)) (.boxPtr (scPtr 2) none) =
        some (.boxPtr (scPtr 4) none, some [scB 7, scB 9]) ∧
      scClone (.option scVecU8Ty) (.optionVal (some (.vec (scPtr 2) 2 2))) =
        some (.optionVal (some (.vec (scPtr 4) 2 2)), some [scB 7, scB 9]) ∧
      scClone (.tuple [.bool, scVecU8Ty])
          (.tuple [.bool true, .vec (scPtr 2) 2 2]) =
        some (.tuple [.bool true, .vec (scPtr 4) 2 2], some [scB 7, scB 9]) ∧
      scClone (.struct_ ⟨1, 24, 3, [0]⟩ [scVecU8Ty])
          (.tuple [.vec (scPtr 2) 2 2]) =
        some (.tuple [.vec (scPtr 4) 2 2], some [scB 7, scB 9]) ∧
      scClone
          (.adtEnum ⟨2, 24, 3, .isize, true, [0, 1], 0, .i64, false, 0, 1,
            .direct⟩ [.unit, scVecU8Ty]) (.adtVal 1 (.vec (scPtr 2) 2 2)) =
        some (.adtVal 1 (.vec (scPtr 4) 2 2), some [scB 7, scB 9]) ∧
      scClone (.array scVecU8Ty 1) (.array [.vec (scPtr 2) 2 2]) =
        some (.array [.vec (scPtr 4) 2 2], some [scB 7, scB 9]) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A clone of `(true, [1, 2])` is the value itself. -/
theorem structural_sanity_clone_data :
    cloneValV2 true MemoryState.empty (.tuple [.bool, .array scU8Ty 2])
        (.tuple [.bool true, .array [scU8 1, scU8 2]]) =
      .ok (.tuple [.bool true, .array [scU8 1, scU8 2]], MemoryState.empty) :=
  rfl

/-- `[1, 2]` is equal to itself, and `true` is greater than `false`. -/
theorem structural_sanity_cmp_data :
    structCmpV2 MemoryState.empty (.array scU8Ty 2)
        (.array [scU8 1, scU8 2]) (.array [scU8 1, scU8 2]) = .ok .equal ∧
      structCmpV2 MemoryState.empty .bool (.bool true) (.bool false) =
        .ok .greater :=
  ⟨rfl, rfl⟩

/-- `v == v` for the `Vec<u8>` in allocation `1`. -/
theorem structural_sanity_eq_vec :
    execStructuralOpOutcome scVecMem (.eq scVecU8Ty false)
      [(.ref .shared scVecU8Ty, .ptr (scPtr 1)),
        (.ref .shared scVecU8Ty, .ptr (scPtr 1))] .bool =
      .ok (.bool true) scVecMem :=
  rfl

end GuardMutation
