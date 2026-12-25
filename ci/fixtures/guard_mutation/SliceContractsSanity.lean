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
import Trusted.MirSemantics.SliceContracts

/-!
# Leaf Positive Sanity Check for `Trusted.MirSemantics.SliceContracts`

Holds shared helpers and anti-overreach positive canaries for
`SliceRefutations.lean` importing only `Trusted.MirSemantics.SliceContracts`
(zero `Step`/`Boundary` dependency).
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

-- The machine on which these guards are checked.
attribute [instance] littleEndian
attribute [instance] lp64Layout

/-- `u8`. -/
noncomputable def ssU8Ty : MirTy := .int .i8 false

/-- `u8` value `n`. -/
noncomputable def ssU8 (n : Nat) : Val :=
  .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩

/-- `usize` argument `n`. -/
noncomputable def ssUsize (n : Nat) : MirTy × Val :=
  (.int .isize false, .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩)

/-- Initialized byte `b` without provenance. -/
noncomputable def ssB (b : UInt8) : AllocByte := .init b none

/-- Live mutable byte-aligned allocation `aid` holding `bs`. -/
noncomputable def ssBuf (aid : AllocId) (bs : List AllocByte) : Allocation :=
  { allocId := aid, alignLog2 := 0, mutability := .mut, bytes := bs,
    live := true }

/-- Memory with the slice `[2, 5, 9]` in allocation `1` and the integer `1` in
allocation `2`. -/
noncomputable def ssMem : MemoryState :=
  { nextAllocId := 3,
    allocations := [ssBuf 1 [ssB 2, ssB 5, ssB 9], ssBuf 2 [ssB 1]] }

/-- Pointer to the start of allocation `aid`. -/
noncomputable def ssPtr (aid : AllocId) : PtrVal := ⟨some aid, 0, .isize⟩

/-- `Result<usize, usize>`. -/
noncomputable def ssSearchTy : MirTy :=
  .adtEnum ⟨7, 16, 3, .isize, true, [0, 1], 0, .i64, false, 0, 1, .direct⟩
    [.struct_ ⟨71, 16, 3, [8]⟩ [.int .isize false],
     .struct_ ⟨72, 16, 3, [8]⟩ [.int .isize false]]

/-- The elements that a call leaves in allocation `1`. -/
noncomputable def ssAfter (o : CoreCallOutcome) :
    Option (Except FaultKind (List Val)) :=
  match o with
  | .ok .unit m => some (heapElemsOfV2 m ssU8Ty (ssPtr 1) 3)
  | _ => none

/-- `a.swap(2, 2)` changes nothing. -/
theorem slice_sanity_swap :
    ssAfter (execSliceOpOutcome ssMem (.swap ssU8Ty)
      [(.ref .mut (.slice ssU8Ty), .slicePtr (ssPtr 1) 3), ssUsize 2,
        ssUsize 2] .unit) = some (.ok [ssU8 2, ssU8 5, ssU8 9]) :=
  rfl

/-- `a[..1].reverse()` changes nothing. -/
theorem slice_sanity_reverse :
    ssAfter (execSliceOpOutcome ssMem (.reverse ssU8Ty)
      [(.ref .mut (.slice ssU8Ty), .slicePtr (ssPtr 1) 1)] .unit) =
      some (.ok [ssU8 2, ssU8 5, ssU8 9]) :=
  rfl

/-- `[2, 5, 9].binary_search(&1)` is `Err(0)`. -/
theorem slice_sanity_binary_search :
    execSliceOpOutcome ssMem (.binarySearch .i8 false)
      [(.ref .shared (.slice ssU8Ty), .slicePtr (ssPtr 1) 3),
        (.ref .shared ssU8Ty, .ptr (ssPtr 2))] ssSearchTy =
      .ok (.adtVal 1 (.tuple [usizeScalarVal 0])) ssMem :=
  rfl

/-- `Result<usize, usize>` with 32-bit pointers. -/
noncomputable def ssSearchTy32 : MirTy :=
  .adtEnum ⟨7, 8, 2, .isize, true, [0, 1], 0, .i32, false, 0, 1, .direct⟩
    [.struct_ ⟨71, 8, 2, [4]⟩ [.int .isize false],
     .struct_ ⟨72, 8, 2, [4]⟩ [.int .isize false]]

/-- The `u16`s `[256, 512]` in allocation `1` and `255` in allocation `2`, as
`powerpc` stores them. -/
noncomputable def ssPowerpcMem : MemoryState :=
  { nextAllocId := 3,
    allocations := [
      { ssBuf 1 [ssB 1, ssB 0, ssB 2, ssB 0] with alignLog2 := 1 },
      { ssBuf 2 [ssB 0, ssB 255] with alignLog2 := 1 }] }

/-- `[256, 512].binary_search(&255)` is `Err(0)` on `powerpc`. -/
theorem slice_sanity_powerpc_binary_search :
    @execSliceOpOutcome bigEndian arm32Layout ssPowerpcMem
        (.binarySearch .i16 false)
        [(.ref .shared (.slice (.int .i16 false)), .slicePtr (ssPtr 1) 2),
          (.ref .shared (.int .i16 false), .ptr (ssPtr 2))] ssSearchTy32 =
      .ok (.adtVal 1 (.tuple [@usizeScalarVal arm32Layout 0])) ssPowerpcMem :=
  rfl

end GuardMutation
