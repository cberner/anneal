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
import Trusted.MirSemantics.AllocContracts
import AllocContractsSanity

/-!
# Leaf Guard Refutations for `Trusted.MirSemantics.AllocContracts`

Direct-call negative refutations decoupled from `Boundary.lean` and
`GuardRefuteBase.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Refutation-local `Except` projection over `CoreCallOutcome`, mapping
`.panicked` to `corePanicTrap`. -/
private noncomputable def coreOutcomeToExcept :
    CoreCallOutcome → Except FaultKind (Val × MemoryState)
  | .ok v m => .ok (v, m)
  | .panicked => .error corePanicTrap
  | .fault k => .error k

/-- Refutation-local `Except` projection over `execCoreContractOpOutcome`. -/
private noncomputable def execCoreContractOp (m : MemoryState)
    (op : CoreCallOp) (args : List (MirTy × Val)) (dstTy : MirTy) :
    Except FaultKind (Val × MemoryState) :=
  coreOutcomeToExcept (execCoreContractOpOutcome m op args dstTy)

/-- Helper memory holding a live outer `&u32` slot (allocId 2) pointing to a
live initialized `u32` (allocId 1, value `7`) and a second outer slot
(allocId 3) pointing to a dead `u32` allocation (allocId 4). -/
private noncomputable def nestedU32Mem : MemoryState :=
  let liveInnerPtrBytes : List AllocByte :=
    [.init 0 (some 1), .init 0 (some 1), .init 0 (some 1), .init 0 (some 1),
     .init 0 (some 1), .init 0 (some 1), .init 0 (some 1), .init 0 (some 1)]
  let deadInnerPtrBytes : List AllocByte :=
    [.init 0 (some 4), .init 0 (some 4), .init 0 (some 4), .init 0 (some 4),
     .init 0 (some 4), .init 0 (some 4), .init 0 (some 4), .init 0 (some 4)]
  { allocations := [
      { allocId := 1, alignLog2 := 2, mutability := .shared,
        bytes := [.init 7 none, .init 0 none, .init 0 none, .init 0 none],
        live := true },
      { allocId := 2, alignLog2 := 3, mutability := .mut,
        bytes := liveInnerPtrBytes, live := true },
      { allocId := 3, alignLog2 := 3, mutability := .shared,
        bytes := deadInnerPtrBytes, live := true },
      { allocId := 4, alignLog2 := 2, mutability := .shared,
        bytes := [.init 7 none, .init 0 none, .init 0 none, .init 0 none],
        live := false }
    ],
    nextAllocId := 5 }



/-! ## Profile v2 Drop Glue

Heap buffers for the `Vec`/`Box` drop-glue guards: allocation `1` holds a
4-byte `Vec<u8>` buffer, `2` a 2-byte buffer, and `3` a 1-byte `Box<u8>`
pointee. Allocation `4` is a 24-byte stack slot for an indirect `Vec<u8>`
local or a `&mut Vec<u8>` pointee. -/

noncomputable def dropHeap (aid : AllocId) (n : Nat) : Allocation :=
  { allocId := aid, alignLog2 := 0, mutability := .mut,
    bytes := List.replicate n (.init 7 none) }

noncomputable def dropStack : Allocation :=
  { allocId := 4, alignLog2 := 3, mutability := .mut,
    bytes := List.replicate 24 .uninit }

noncomputable def dropMem : MemoryState :=
  { nextAllocId := 5,
    allocations := [dropHeap 1 4, dropHeap 2 2, dropHeap 3 1, dropStack] }

noncomputable def dropU8 : MirTy := .int .i8 false

noncomputable def dropVec1 : Val := .vec ⟨some 1, 0, .isize⟩ 4 4

noncomputable def dropVec2 : Val := .vec ⟨some 2, 0, .isize⟩ 2 1

/-- Liveness of allocations `a` and `b` after a drop-glue run. -/
noncomputable def dropLive (r : Except FaultKind MemoryState) (a b : AllocId) :
    Except FaultKind (Option Bool × Option Bool) :=
  r.map (fun m =>
    ((findAllocation a m.allocations).map (·.live),
      (findAllocation b m.allocations).map (·.live)))

/-- Guard `alloc_v2_drop_vec_retire`: dropping a `Vec<u8>` with a nonzero
capacity frees its buffer, so pointers into it dangle afterwards. -/
theorem refute_alloc_v2_drop_vec_retire :
    dropLive (dropGlueV2 dropMem (.vec dropU8) dropVec1) 1 2 =
      .ok (some false, some true) := rfl

/-- Guard `alloc_v2_drop_box_retire`: dropping a non-zero-sized `Box<u8>`
frees its allocation. -/
theorem refute_alloc_v2_drop_box_retire :
    dropLive (dropGlueV2 dropMem (.box dropU8)
      (.boxPtr ⟨some 3, 0, .isize⟩ none)) 3 1 = .ok (some false, some true) :=
    rfl

/-- Guard `alloc_v2_drop_vec_valid`: dropping a `Vec` handle whose capacity
disagrees with its buffer (8 elements claimed, 4 bytes allocated) faults with
`.undefined` instead of freeing the buffer. -/
theorem refute_alloc_v2_drop_vec_valid :
    dropLive (dropGlueV2 dropMem (.vec dropU8) (.vec ⟨some 1, 0, .isize⟩ 8 4))
      1 2 = .error .undefined := rfl

/-- Guard `alloc_v2_drop_box_valid`: dropping a `Box<u8>` whose allocation is
not one `u8` (allocation `2` holds 2 bytes) faults with `.undefined`. -/
theorem refute_alloc_v2_drop_box_valid :
    dropLive (dropGlueV2 dropMem (.box dropU8)
      (.boxPtr ⟨some 2, 0, .isize⟩ none)) 2 1 = .error .undefined := rfl

/-- Guard `alloc_v2_drop_fields`: a tuple drops every field in order, so both
`Vec` buffers of `(Vec<u8>, Vec<u8>)` are freed. -/
theorem refute_alloc_v2_drop_fields :
    dropLive (dropGlueV2 dropMem (.tuple [.vec dropU8, .vec dropU8])
      (.tuple [dropVec1, dropVec2])) 1 2 = .ok (some false, some false) := rfl

/-- Guard `alloc_v2_drop_array_elems`: an array with drop glue drops every
element (checked on `dropGlueV2` directly; no admitted local type is an array
of `Vec`s yet). -/
theorem refute_alloc_v2_drop_array_elems :
    dropLive (dropGlueV2 dropMem (.array (.vec dropU8) 2)
      (.array [dropVec1, dropVec2])) 1 2 = .ok (some false, some false) := rfl

/-- Guard `alloc_v2_drop_shape_mismatch_refused`: dropping a value whose shape
does not match a type with drop glue (a scalar as a `Vec<u8>`) faults with
`.unsupported` instead of skipping the glue. -/
theorem refute_alloc_v2_drop_shape_mismatch_refused :
    dropLive (dropGlueV2 dropMem (.vec dropU8) (.scalar ⟨.i8, false, 0⟩)) 1 2 =
      .error .unsupported := rfl

/-- Guard `alloc_v2_drop_option_some`: dropping `Some(v)` of an
`Option<Vec<u8>>` drops `v` and frees its buffer. -/
theorem refute_alloc_v2_drop_option_some :
    dropLive (dropGlueV2 dropMem (.option (.vec dropU8))
      (.optionVal (some dropVec1))) 1 2 = .ok (some false, some true) := rfl

/-- `struct Node { v: u8, next: Option<Box<Node>> }`: 16 bytes, `next` at 0
and `v` at 8. -/
noncomputable def drNodeTy : MirTy :=
  .recAdt 71 (.struct_ ⟨71, 16, 3, [8, 0]⟩ [dropU8, .option (.box (.recSelf 71))])

/-- The `Node` with `v` and a `next` box to allocation `next`. -/
noncomputable def drNode (v : Nat) (next : Option AllocId) : Val :=
  .tuple [.scalar ⟨.i8, false, BitVec.ofNat 128 v⟩,
    .optionVal (next.map fun a => .boxPtr ⟨some a, 0, .isize⟩ none)]

/-- A heap allocation `aid` holding `drNode v next`. -/
noncomputable def drNodeAlloc (aid : AllocId) (v : Nat) (next : Option AllocId) :
    Allocation :=
  { allocId := aid, alignLog2 := 3, mutability := .mut,
    bytes :=
      match encodeValV2 profileV2TargetEndian drNodeTy (drNode v next) with
      | .ok bs => bs
      | .error _ => [] }

/-- Allocation 6 is a `Node` whose `next` owns allocation 5, the last
`Node`. -/
noncomputable def drChainMem : MemoryState :=
  { nextAllocId := 7, allocations := [drNodeAlloc 5 2 none, drNodeAlloc 6 1 (some 5)] }

/-- Guards `alloc_v2_rec_needs_drop`, `alloc_rec_drop_arm`,
`alloc_rec_drop_self`, and `alloc_rec_drop_box_pointee`: a self-recursive
struct has drop glue, and dropping a `Node` that owns a two-node chain frees
both nodes' buffers, inner first, instead of leaving one live. -/
theorem refute_alloc_v2_rec_needs_drop :
    dropLive (dropGlueV2 drChainMem drNodeTy (drNode 0 (some 6))) 6 5 =
      .ok (some false, some false) := rfl

/-- Guard `alloc_rec_drop_fuel`: the fuel bounds the depth of nested buffers,
and running out faults with `.unsupported` rather than skipping the glue of
the innermost buffer; enough fuel drops the whole chain. -/
theorem refute_alloc_rec_drop_fuel :
    dropLive (dropGlueFuelV2 2 drChainMem drNodeTy (drNode 0 (some 6))) 6 5 =
      .error .unsupported ∧
    dropLive (dropGlueFuelV2 3 drChainMem drNodeTy (drNode 0 (some 6))) 6 5 =
      .ok (some false, some false) :=
  ⟨rfl, rfl⟩

/-- `struct Tree { v: u8, kids: Vec<Tree> }`: 32 bytes, `kids` at 0 and `v`
at 24. -/
noncomputable def drTreeTy : MirTy :=
  .recAdt 81 (.struct_ ⟨81, 32, 3, [24, 0]⟩ [dropU8, .vec (.recSelf 81)])

/-- Allocation 8 holds one `Tree` whose empty `kids` owns allocation 9 (a
one-element buffer); the root's `kids` owns allocation 8. -/
noncomputable def drTreeMem : MemoryState :=
  { nextAllocId := 10,
    allocations := [
      { allocId := 8, alignLog2 := 3, mutability := .mut,
        bytes :=
          match encodeValV2 profileV2TargetEndian drTreeTy
              (.tuple [.scalar ⟨.i8, false, BitVec.ofNat 128 1⟩,
                .vec ⟨some 9, 0, .isize⟩ 1 0]) with
          | .ok bs => bs
          | .error _ => [] },
      { allocId := 9, alignLog2 := 3, mutability := .mut,
        bytes := List.replicate 32 .uninit }] }

/-- Guard `alloc_rec_drop_vec_elems`: dropping a `Tree` drops each element of
its `kids` buffer, so the child's own `kids` buffer is freed too. -/
theorem refute_alloc_rec_drop_vec_elems :
    dropLive (dropGlueV2 drTreeMem drTreeTy
      (.tuple [.scalar ⟨.i8, false, 0⟩, .vec ⟨some 8, 0, .isize⟩ 1 1])) 8 9 =
      .ok (some false, some false) := rfl

/-- Guard `alloc_copied_data_no_handle`: a copy of the bytes of a `Vec`, a
`Box`, or a boxed error would own the same buffer, so it is no copy.
`Option<u8>` and a pair with one are data, as `u8` is. -/
theorem refute_alloc_copied_data :
    isCopiedDataTyV2 (.vec (.int .i8 false)) = false ∧
    isCopiedDataTyV2 (.option (.box .bool)) = false ∧
    isCopiedDataTyV2 (.struct_ ⟨1, 16, 3, [0]⟩ [.opaqueBoxedError]) = false ∧
    isCopiedDataTyV2 (.ref .shared (.int .i8 false)) = false ∧
    isCopiedDataTyV2 (.int .i8 false) = true ∧
    isCopiedDataTyV2 (.option (.int .i8 false)) = true ∧
    isCopiedDataTyV2 (.struct_ ⟨1, 3, 0, [0, 1]⟩
      [.int .i8 false, .option (.int .i8 false)]) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `alloc_resize_data_only`: `Vec::resize` on `Box` elements would copy
an owned handle, so it is `.unsupported` before any memory access. -/
theorem refute_alloc_resize_data_only :
    (match evalVecResizeOutcome emptyMemory (.box .bool) ⟨none, 8, .isize⟩ 0
        (.boxPtr ⟨some 1, 0, .isize⟩ none) with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `alloc_extend_from_slice_data_only`: `Vec::extend_from_slice` on
`Box` elements would copy owned handles, so it is `.unsupported`. -/
theorem refute_alloc_extend_from_slice_data_only :
    (match evalVecExtendFromSliceOutcome emptyMemory (.box .bool)
        ⟨none, 8, .isize⟩ ⟨none, 8, .isize⟩ 0 with
     | .fault .unsupported => True
     | _ => False) :=
  trivial

/-- `&Box<Box<bool>>` at allocation 1: the outer box's buffer (allocation 2)
holds an inner box pointing at the `bool` in allocation 3. -/
def boxOfBoxMem : MemoryState := {
  allocations := [
    { allocId := 1, alignLog2 := 3, mutability := .shared,
      bytes := List.replicate 8 (.init 0 (some 2)), live := true },
    { allocId := 2, alignLog2 := 3, mutability := .mut,
      bytes := List.replicate 8 (.init 0 (some 3)), live := true },
    { allocId := 3, alignLog2 := 0, mutability := .mut,
      bytes := [.init 1 none], live := true }]
  nextAllocId := 4
}

/-- `&Box<[Box<bool>]>` at allocation 1 (pointer to allocation 2, length 1),
with allocations 2 and 3 as in `boxOfBoxMem`. -/
def boxedSliceOfBoxMem : MemoryState := {
  allocations := [
    { allocId := 1, alignLog2 := 3, mutability := .shared,
      bytes := List.replicate 8 (.init 0 (some 2)) ++
        (.init 1 none :: List.replicate 7 (.init 0 none)), live := true },
    { allocId := 2, alignLog2 := 3, mutability := .mut,
      bytes := List.replicate 8 (.init 0 (some 3)), live := true },
    { allocId := 3, alignLog2 := 0, mutability := .mut,
      bytes := [.init 1 none], live := true }]
  nextAllocId := 4
}

/-- Guard `alloc_box_clone_data_only`: cloning a `Box<Box<bool>>` would copy
the inner owned handle, so it is `.unsupported` even though the outer box is
valid. -/
theorem refute_alloc_box_clone_data_only :
    (match evalBoxClone boxOfBoxMem (.box .bool) ⟨some 1, 0, .isize⟩ with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `alloc_box_clone_slice_data_only`: cloning a `Box<[Box<bool>]>`
would copy owned handles, so it is `.unsupported`. -/
theorem refute_alloc_box_clone_slice_data_only :
    (match evalBoxClone boxedSliceOfBoxMem (.slice (.box .bool))
        ⟨some 1, 0, .isize⟩ with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `alloc_v2_drop_owned_struct`: `dropGlueV2` drops the fields of a
`.struct_` owning heap buffers (`Vec<u8>` + `Box<u8>`), retiring both heap
allocations rather than returning `.ok m` unchanged. -/
theorem refute_step_v2_drop_owned_struct_frees_buffers :
    let structTy : MirTy := .struct_ { id := 0, size := 32, alignLog2 := 3, fieldOffsets := [0, 24] } [.vec (.int .i8 false), .box (.int .i8 false)]
    let structVal : Val := .tuple [dropVec1, .boxPtr ⟨some 3, 0, .isize⟩ none]
    (match dropGlueV2 dropMem structTy structVal with
     | .ok m' =>
       match (m'.allocations.find? (fun a => Nat.beq a.allocId 1)).map (·.live),
             (m'.allocations.find? (fun a => Nat.beq a.allocId 3)).map (·.live) with
       | some false, some false => true
       | _, _ => false
     | .error _ => false) = true :=
  rfl

/-- The state of a `vec::IntoIter<Box<u8>>`. -/
private noncomputable def dropIntoIterTy : MirTy :=
  .struct_ ⟨4294967296, 32, 3, [0, 24, 32]⟩
    [.vec (.struct_ ⟨1, 8, 3, []⟩ []), .int .isize false, .array (.box dropU8) 0]

/-- The iterator over the two boxes in allocation 1, which own allocations 3 and
5, after the first has moved out. -/
private noncomputable def dropIntoIter : Val :=
  .tuple [.vec ⟨some 1, 0, .isize⟩ 2 2,
    .scalar ⟨.isize, false, BitVec.ofNat 128 1⟩, .array []]

private noncomputable def dropIntoIterMem : MemoryState :=
  { nextAllocId := 6,
    allocations := [
      { allocId := 1, alignLog2 := 3, mutability := .mut
        bytes := List.replicate 8 (.init 0 (some 3)) ++
          List.replicate 8 (.init 0 (some 5)) },
      dropHeap 3 1, dropHeap 5 1] }

/-- Guards `alloc_v2_drop_into_iter_items` and `alloc_v2_drop_into_iter_first`:
dropping a `vec::IntoIter` frees the buffer and drops the items that are left in
it, but not those that have moved out. -/
theorem refute_alloc_v2_drop_into_iter :
    dropLive (dropGlueV2 dropIntoIterMem dropIntoIterTy dropIntoIter) 3 5 =
      .ok (some true, some false) ∧
    dropLive (dropGlueV2 dropIntoIterMem dropIntoIterTy dropIntoIter) 1 1 =
      .ok (some false, some false) :=
  ⟨rfl, rfl⟩

/-- Guards `alloc_v2_drop_drain_refused` and
`alloc_v2_drop_rec_iterator_refused`: drop glue never runs on the state of a
`vec::Drain`, whose `Drop` impl capture calls, nor on that of a `vec::IntoIter`
in a recursive type. -/
theorem refute_alloc_v2_drop_iterator_refused :
    dropLive (dropGlueV2 dropMem
      (.struct_ ⟨4294967297, 32, 3, [0, 8, 16, 24]⟩ [.ref .mut (.vec dropU8),
        .int .isize false, .int .isize false, .int .isize false])
      (.tuple [.ptr ⟨some 4, 0, .isize⟩, .scalar ⟨.isize, false, 0⟩,
        .scalar ⟨.isize, false, 0⟩, .scalar ⟨.isize, false, 0⟩])) 1 2 =
      .error .unsupported ∧
    dropLive (dropGlueRecV2 (fun m _ _ => .ok m) none dropIntoIterMem
      dropIntoIterTy dropIntoIter) 3 5 = .error .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `alloc_vec_with_capacity_zero_bytes_cap`: `Vec::<()>::with_capacity`
of `2^63` allocates nothing and stores capacity `0`, not the requested value
(which is the `None` niche of `Option<Vec<()>>`). -/
theorem refute_alloc_vec_with_capacity_zero_bytes_cap :
    (match evalVecWithCapacityOutcome emptyMemory .unit
        (UInt64.ofNat (Nat.pow 2 63)) with
     | .ok (.vec _ c _) _ => Nat.beq c.toNat 0
     | _ => false) = true :=
  rfl

/-- Guard `alloc_vec_valid_unsupported_elem`: `vecValidInMem` refuses a
`Vec<(u8, bool)>` with `.unsupported`, even though its empty dangling buffer
would otherwise pass the heap-buffer checks. -/
theorem refute_alloc_vec_valid_unsupported_elem :
    vecValidInMem MemoryState.empty false ⟨acPairTy, acDangling, 0, 0⟩ =
      .error .unsupported :=
  rfl

/-- Guard `alloc_vec_valid_zst_cap_high_bit`: `vecValidInMem` enforces
`cap < 2^63` (`RawVecInner.cap : UsizeNoHighBit`) even for ZST elements
(`Vec<()>`), rejecting `cap = 2^63` while accepting `cap = 2^63 - 1` and
`cap = 0, len = 2^63`. -/
theorem refute_alloc_vec_valid_zst_cap_high_bit :
    vecValidInMem MemoryState.empty false
        ⟨.unit, acDangling, UInt64.ofNat (Nat.pow 2 63), 0⟩ =
      .error .undefined ∧
    vecValidInMem MemoryState.empty false
        ⟨.unit, acDangling, UInt64.ofNat (Nat.pow 2 63 - 1), 0⟩ = .ok () ∧
    vecValidInMem MemoryState.empty false
        ⟨.unit, acDangling, 0, UInt64.ofNat (Nat.pow 2 63)⟩ = .ok () :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `alloc_ensure_vec_cap_zst_unbounded`: for ZST elements
(`lay.size = 0`), `ensureVecCapacityOutcome` allows `minCap < 2^64` without
mutating `self.cap` (matching `RawVecInner::capacity(0) = usize::MAX`) and
panics (`none`) at `2^64`. -/
theorem refute_alloc_ensure_vec_cap_zst_unbounded :
    ensureVecCapacityOutcome MemoryState.empty ⟨0, 0⟩
        ⟨.unit, acDangling, 0, UInt64.ofNat (Nat.pow 2 63)⟩
        (Nat.pow 2 63 + 1) =
      some (.ok (MemoryState.empty,
        ⟨.unit, acDangling, 0, UInt64.ofNat (Nat.pow 2 63)⟩)) ∧
    ensureVecCapacityOutcome MemoryState.empty ⟨0, 0⟩
        ⟨.unit, acDangling, 0, UInt64.ofNat (Nat.pow 2 64 - 1)⟩
        (Nat.pow 2 64) = none :=
  ⟨rfl, rfl⟩

/-- Guard `alloc_box_valid_unsupported_slice_elem`: `boxValidInMem` refuses
an empty `Box<[(u8, bool)]>` with `.unsupported`. -/
theorem refute_alloc_box_valid_unsupported_slice_elem :
    boxValidInMem MemoryState.empty false
        ⟨.slice acPairTy, acDangling, some 0⟩ = .error .unsupported :=
  rfl

/-- Guard `alloc_vec_grow_cap_doubled_overflow`: from capacity `2^62 + 1`,
the doubled capacity `2^63 + 2` of a `Vec<u8>` exceeds `isize::MAX` bytes,
so `vecGrowCap` fails even though `minCap = 2^62 + 2` itself fits. -/
theorem refute_alloc_vec_grow_cap_doubled_overflow :
    vecGrowCap 1 (Nat.pow 2 62 + 1) (Nat.pow 2 62 + 2) = none :=
  rfl

/-- Guard `alloc_vec_with_capacity_overflow`:
`Vec::<u64>::with_capacity(2^62)` needs `2^65` bytes, more than `isize::MAX`,
so it panics (capacity overflow) instead of allocating. -/
theorem refute_alloc_vec_with_capacity_overflow :
    (match evalVecWithCapacityOutcome MemoryState.empty (.int .i64 false)
        (UInt64.ofNat (Nat.pow 2 62)) with
     | .panicked => true
     | _ => false) = true :=
  rfl

/-- Guard `alloc_vec_with_capacity_overflow_panics`: the same capacity
overflow is a panic, which aborts under `--panic abort`, not a fault. -/
theorem refute_alloc_vec_with_capacity_overflow_panics :
    (match evalVecWithCapacityOutcome MemoryState.empty (.int .i64 false)
        (UInt64.ofNat (Nat.pow 2 62)) with
     | .fault _ => false
     | _ => true) = true :=
  rfl

/-- Guard `alloc_vec_index_oob`: indexing a `Vec<u8>` with `len = 1` at index
`1` panics, even though capacity slot `1` holds an initialized byte. -/
theorem refute_alloc_vec_index_oob :
    (match evalVecIndexOutcome (acMem [acVecHandle 2 1, acBuf [acB 7, acB 9]])
        .shared acU8Ty acVecPtr 1 with
     | .panicked => true
     | _ => false) = true :=
  rfl

/-- Guard `alloc_vec_index_oob_panics`: the same out-of-bounds index is a
panic, not a fault. -/
theorem refute_alloc_vec_index_oob_panics :
    (match evalVecIndexOutcome (acMem [acVecHandle 2 1, acBuf [acB 7, acB 9]])
        .shared acU8Ty acVecPtr 1 with
     | .fault _ => false
     | _ => true) = true :=
  rfl

/-- Guard `alloc_vec_grow_capacity_overflow_panics`: growing a `Vec<u8>` from
capacity `2^62 + 1` to `2^62 + 2` overflows the doubled capacity, which
`ensureVecCapacityOutcome` reports as a panic (`none`), not a fault. -/
theorem refute_alloc_vec_grow_capacity_overflow_panics :
    (ensureVecCapacityOutcome MemoryState.empty { size := 1, alignLog2 := 0 }
        ⟨acU8Ty, acBufPtr, UInt64.ofNat (Nat.pow 2 62 + 1),
          UInt64.ofNat (Nat.pow 2 62 + 1)⟩ (Nat.pow 2 62 + 2)).isNone =
      true :=
  rfl

/-- Guard `alloc_vec_reserve_len_overflow_panics`: reserving `2^64 - 1` more
elements on a `Vec<u8>` with `len = 1` overflows `len + additional`, which is a
capacity-overflow panic, not a fault. -/
theorem refute_alloc_vec_reserve_len_overflow_panics :
    (match evalVecReserveOutcome (acMem [acVecHandle 2 1, acBuf [acB 7, acB 9]])
        acU8Ty acVecPtr (UInt64.ofNat (Nat.pow 2 64 - 1)) with
     | .panicked => true
     | _ => false) = true :=
  rfl

/-- Guard `alloc_vec_extend_len_overflow_panics`: extending a `Vec<()>` with
`len = 1` by a `2^64 - 1`-element zero-sized slice overflows `len + srcLen`,
which is a capacity-overflow panic, not a fault. -/
theorem refute_alloc_vec_extend_len_overflow_panics :
    (match evalVecExtendFromSliceOutcome
        (acMem [{ acVecHandle 0 1 with
          bytes := (acB 1 :: List.replicate 7 (acB 0)) ++
            (acB 1 :: List.replicate 7 (acB 0)) ++
            (acB 1 :: List.replicate 7 (acB 0)) }])
        .unit acVecPtr ⟨none, 1, .isize⟩ (UInt64.ofNat (Nat.pow 2 64 - 1)) with
     | .panicked => true
     | _ => false) = true :=
  rfl

/-- Guard `alloc_retire_heap_buffer`: `Box<[u8]>::from` on a `Vec<u8>` with
`cap = 8` and `len = 2` reallocates the buffer and retires the old
allocation, so a read through the old pointer faults with `.undefined`. -/
theorem refute_alloc_retire_heap_buffer :
    (match evalBoxFromVec acStaleMem acU8Ty acBufPtr 8 2 with
     | .ok (_, m') => readBytes m' ⟨2, 0⟩ 2 0
     | .error _ => .ok []) = .error .undefined :=
  rfl

/-- A one-variant payload enum holding a `Vec<u8>`. -/
noncomputable def allocAdtVecTy : MirTy :=
  .adtEnum ⟨7, 24, 3, .isize, true, [0], 0, .i8, false, 0, 0, .single⟩
    [.struct_ ⟨71, 24, 3, [0]⟩ [.vec (.int .i8 false)]]

/-- Guard `alloc_adt_needs_drop`: a payload enum holding a `Vec` has drop
glue. -/
theorem refute_alloc_adt_needs_drop :
    tyNeedsDropV2 allocAdtVecTy = true := rfl

/-- Guard `alloc_drain_needs_drop`: a plain `Drop` of a `vec::Drain`, alone or
in another value, does not skip its `Drop` impl. It runs the glue, which
faults. -/
theorem refute_alloc_drain_needs_drop :
    let usize := MirTy.int .isize false
    let drain := MirTy.struct_ ⟨4294967297, 32, 3, [0, 8, 16, 24]⟩
      [.ref .mut (.vec (.int .i8 false)), usize, usize, usize]
    let zero := Val.scalar ⟨.isize, false, 0⟩
    [drain, .option drain, .tuple [usize, drain]].all tyNeedsDropV2 = true ∧
    dropGlueV2 MemoryState.empty drain
      (.tuple [.ptr ⟨none, 8, .isize⟩, zero, zero, zero]) =
      .error .unsupported :=
  ⟨rfl, rfl⟩

/-- `Result<Vec<u8>, u8>` with `rustc`'s layout: `Ok` is untagged, and `Err`
is the niche value `2^63` of the `Vec` capacity at offset 0. -/
noncomputable def drResVecTy : MirTy :=
  .adtEnum ⟨31, 24, 3, .isize, true, [0, 1], 0, .i64, false, 0,
    9223372036854775808, .niche 0 1 1 9223372036854775808⟩
    [.struct_ ⟨32, 24, 3, [0]⟩ [.vec dropU8],
     .struct_ ⟨33, 24, 3, [8]⟩ [dropU8]]

/-- `Result<u8, Vec<u8>>`: `Err` is untagged and `Ok` is the niche. -/
noncomputable def drResU8Ty : MirTy :=
  .adtEnum ⟨34, 24, 3, .isize, true, [0, 1], 0, .i64, false, 0,
    9223372036854775808, .niche 1 0 0 9223372036854775808⟩
    [.struct_ ⟨35, 24, 3, [8]⟩ [dropU8],
     .struct_ ⟨36, 24, 3, [0]⟩ [.vec dropU8]]

/-- Guard `alloc_adt_drop_active_variant`: dropping `Ok(v)` of a
`Result<Vec<u8>, u8>` drops `v` and frees its buffer. -/
theorem refute_alloc_adt_drop_active_variant :
    dropLive (dropGlueV2 dropMem drResVecTy (.adtVal 0 (.tuple [dropVec1])))
      1 2 = .ok (some false, some true) := rfl

/-- Guard `alloc_adt_drop_nth_variant`: the glue of variant 1 is the glue of
variant 1's payload, so dropping `Err(v)` of a `Result<u8, Vec<u8>>` frees
`v`'s buffer rather than running the (empty) glue of `Ok`'s `u8`. -/
theorem refute_alloc_adt_drop_nth_variant :
    dropLive (dropGlueV2 dropMem drResU8Ty (.adtVal 1 (.tuple [dropVec1])))
      1 2 = .ok (some false, some true) := rfl

/-- Anti-overreach canaries: dropping `Err(u8)` of a `Result<Vec<u8>, u8>`
touches no buffer, a variant index past the variants faults, and a payload
enum under a recursive binder drops its active variant through the fuelled
glue. -/
theorem canary_alloc_adt_drop_glue :
    dropLive (dropGlueV2 dropMem drResVecTy
      (.adtVal 1 (.tuple [.scalar ⟨.i8, false, 0⟩]))) 1 2 =
      .ok (some true, some true) ∧
    dropLive (dropGlueV2 dropMem drResVecTy (.adtVal 2 (.tuple [dropVec1])))
      1 2 = .error .unsupported ∧
    dropLive (dropGlueV2 dropMem (.recAdt 31 drResVecTy)
      (.adtVal 0 (.tuple [dropVec1]))) 1 2 = .ok (some false, some true) :=
  ⟨rfl, rfl, rfl⟩

noncomputable def dropVecEmpty : Val := .vec ⟨none, 1, .isize⟩ 0 0

/-- `dropMem` plus allocation `5`, the buffer of a one-element
`Vec<Vec<u8>>` (24 bytes), holding the handle `dropVec2`. -/
noncomputable def dropNestedMem : MemoryState :=
  let m : MemoryState :=
    { nextAllocId := 6,
      allocations := dropMem.allocations ++
        [{ allocId := 5, alignLog2 := 3, mutability := .mut,
           bytes := List.replicate 24 .uninit }] }
  match storeIndirectV2 m (.vec dropU8) ⟨5, 0⟩ dropVec2 with
  | .ok m1 => m1
  | .error _ => m

/-- Anti-overreach canaries: a double free through a tuple faults, an empty
`Vec` and a `Box<[u8]>` drop without fault, a type without drop glue and a
`None` are no-ops, and a nested `Vec<Vec<u8>>` frees the inner buffer and
then the outer one. -/
theorem canary_alloc_v2_drop_glue :
    dropLive (dropGlueV2 dropMem (.tuple [.vec dropU8, .vec dropU8])
      (.tuple [dropVec1, dropVec1])) 1 2 = .error .undefined ∧
    dropLive (dropGlueV2 dropMem (.vec dropU8) dropVecEmpty) 1 2 =
      .ok (some true, some true) ∧
    dropLive (dropGlueV2 dropMem (.box (.slice dropU8))
      (.boxPtr ⟨some 1, 0, .isize⟩ (some 4))) 1 2 =
      .ok (some false, some true) ∧
    dropLive (dropGlueV2 dropMem dropU8 (.scalar ⟨.i8, false, 0⟩)) 1 2 =
      .ok (some true, some true) ∧
    dropLive (dropGlueV2 dropMem (.option (.vec dropU8)) (.optionVal none))
      1 2 = .ok (some true, some true) ∧
    dropLive (dropGlueV2 dropNestedMem (.vec (.vec dropU8))
      (.vec ⟨some 5, 0, .isize⟩ 1 1)) 2 5 = .ok (some false, some false) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Memory after dropping `dropVec1` (allocation `1` retired). -/
noncomputable def dropMemAfterVec1 : MemoryState :=
  match dropGlueV2 dropMem (.vec dropU8) dropVec1 with
  | .ok m => m
  | .error _ => dropMem

/-- Canary: after a `Vec<u8>` is dropped, a `&[u8]` into its old buffer is
invalid, and loads through a `&u8` or `*const u8` into it fault with
`.undefined`, while the same accesses succeed before the drop. -/
theorem canary_alloc_v2_dangling_after_drop :
    refValidInMem dropMemAfterVec1 .shared (.slice dropU8)
      (.slicePtr ⟨some 1, 0, .isize⟩ 4) = .error .undefined ∧
    loadIndirectV2 dropMemAfterVec1 dropU8 ⟨1, 0⟩ = .error .undefined ∧
    refValidInMem dropMem .shared (.slice dropU8)
      (.slicePtr ⟨some 1, 0, .isize⟩ 4) = .ok () ∧
    loadIndirectV2 dropMem dropU8 ⟨1, 0⟩ =
      .ok (some (.scalar ⟨.i8, false, BitVec.ofNat 128 7⟩)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Canary: a zero-sized `Box<()>` and an empty `Box<[u8]>` (neither owns an
allocation) drop without fault and leave memory unchanged. -/
theorem canary_alloc_v2_drop_zst_boxes :
    dropLive (dropGlueV2 dropMem (.box .unit) (.boxPtr ⟨none, 1, .isize⟩ none))
      1 3 = .ok (some true, some true) ∧
    dropLive (dropGlueV2 dropMem (.box (.slice dropU8))
      (.boxPtr ⟨none, 1, .isize⟩ (some 0))) 1 3 =
      .ok (some true, some true) :=
  ⟨rfl, rfl⟩

/-- Guard `bytes_zero_cap_ptr_null`: `zeroCapPtrValidInMem` rejects the null
pointer for an empty buffer, even with alignment `1`. -/
theorem refute_bytes_zero_cap_ptr_null :
    zeroCapPtrValidInMem MemoryState.empty 0 ⟨none, 0, .isize⟩ =
      .error .undefined :=
  rfl

/-- Guard `bytes_heap_buf_len_gt_cap`: `heapBufValidInMem` rejects
`len = 2 > cap = 1`, even when two initialized bytes follow the pointer. -/
theorem refute_bytes_heap_buf_len_gt_cap :
    heapBufValidInMem (acMem [acBuf [acB 7, acB 9]]) false acU8Ty acBufPtr
        1 2 = .error .undefined :=
  rfl

/-- Guard `bytes_heap_buf_dead_alloc`: `heapBufValidInMem` rejects a buffer
in a deallocated (`live = false`) allocation. -/
theorem refute_bytes_heap_buf_dead_alloc :
    heapBufValidInMem (acMem [{ acBuf [acB 7] with live := false }]) false
        acU8Ty acBufPtr 1 1 = .error .undefined :=
  rfl

/-- Guard `bytes_heap_buf_cap_oob`: `heapBufValidInMem` rejects `cap = 4`
over a 2-byte allocation, even though the `len = 1` initialized prefix is in
bounds. -/
theorem refute_bytes_heap_buf_cap_oob :
    heapBufValidInMem (acMem [acBuf [acB 7, acB 9]]) false acU8Ty acBufPtr
        4 1 = .error .undefined :=
  rfl

/-- Guard `bytes_heap_buf_uninit`: `heapBufValidInMem` rejects an
uninitialized byte inside the `len = 1` prefix of a `u8` buffer. -/
theorem refute_bytes_heap_buf_uninit :
    heapBufValidInMem (acMem [acBuf [.uninit]]) false acU8Ty acBufPtr 1 1 =
      .error .undefined :=
  rfl

/-- Guard `bytes_owned_heap_buf_size`: `ownedHeapBufValidInMem` rejects a
`cap = 2` buffer in a 4-byte allocation, whose layout the buffer could not
have been allocated with. -/
theorem refute_bytes_owned_heap_buf_size :
    ownedHeapBufValidInMem (acMem [acBuf [acB 7, acB 9, acB 1, acB 2]])
        false acU8Ty acBufPtr 2 1 = .error .undefined :=
  rfl

/-- Guard `bytes_box_pointee_slice_owned`: `boxPointeeValidInMem` requires a
`Box<[u8]>` of length `1` to own its whole allocation, so it rejects one
pointing into a 2-byte allocation. -/
theorem refute_bytes_box_pointee_slice_owned :
    boxPointeeValidInMem (acMem [acBuf [acB 7, acB 9]]) false (.slice acU8Ty)
        acBufPtr (some 1) = .error .undefined :=
  rfl

private def pagePtr (id : Nat) : PtrVal := ⟨some id, 0, .isize⟩

private def pageCow : MirTy :=
  .adtEnum ⟨1, 24, 3, .isize, true, [0, 1], 0, .i64, false,
    18446744073709551615, 9223372036854775807, .niche 1 0 0 18446744073709551615⟩
    [.struct_ ⟨2, 24, 3, [8]⟩ [.ref .shared (.slice (.int .i8 false))],
     .struct_ ⟨3, 24, 3, [0]⟩ [.vec (.int .i8 false)]]

private noncomputable def bufferBytes (ty : MirTy) (v : Val) : List AllocByte :=
  match encodeValV2 profileV2TargetEndian ty v with
  | .ok bs => bs
  | .error _ => []

private def slice : MirTy := .ref .shared (.slice (.int .i8 false))

private def bytes : MirTy := .vec (.int .i8 false)

private def borrowed : Val := .adtVal 0 (.tuple [.slicePtr (pagePtr 2) 1])

private def owned : Val := .adtVal 1 (.tuple [.vec (pagePtr 2) 2 1])

private noncomputable def input (v : Val) : MemoryState :=
  let a : Allocation :=
    { allocId := 1, alignLog2 := 3, mutability := .mut, bytes := bufferBytes pageCow v }
  let b : Allocation :=
    { allocId := 2, alignLog2 := 0, mutability := .mut, bytes := [.init 41 none, .uninit] }
  { allocations := [a, b], nextAllocId := 3 }

private noncomputable def copied : CoreCallOutcome → Bool
  | .ok (.vec p 1 1) m =>
    match p.allocId, findAllocation 3 m.allocations with
    | some 3, some a =>
      match a.bytes with
      | [.init 41 none] => true
      | _ => false
    | _, _ => false
  | _ => false

/-- Moving a slice keeps its offset, length, and original allocation.
The extra byte is uninitialized and must stay outside the view. -/
theorem refute_page_cow_from_slice :
    let m := input borrowed
    let run := fun n =>
      execAllocCoreCallOutcome m .cowFromSlice [(slice, .slicePtr (pagePtr 2) n)] pageCow
    let shifted := Val.slicePtr ⟨some 2, 1, .isize⟩ 1
    let m' : MemoryState := { nextAllocId := 3, allocations :=
      [⟨2, 0, .mut, [.init 12 none, .init 41 none], true⟩] }
    run 1 = some (.ok borrowed m) ∧ run 2 = some (.fault .undefined) ∧
    execAllocCoreCallOutcome m' .cowFromSlice [(slice, shifted)] pageCow =
      some (.ok (.adtVal 0 (.tuple [shifted])) m') ∧
    execAllocCoreCallOutcome m .cowClone [(.ref .shared pageCow, .ptr (pagePtr 1))]
      pageCow = some (.ok borrowed m) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The Vec keeps its spare capacity through both moves. -/
theorem refute_page_cow_from_vec :
    let m := input owned
    let v := Val.vec (pagePtr 2) 2 1
    execAllocCoreCallOutcome m .cowFromVec [(bytes, v)] pageCow = some (.ok owned m) ∧
    execAllocCoreCallOutcome m .cowIntoOwned [(pageCow, owned)] bytes = some (.ok v m) ∧
    execAllocCoreCallOutcome m .cowAsBytes [(.ref .shared pageCow, .ptr (pagePtr 1))]
      slice = some (.ok (.slicePtr (pagePtr 2) 1) m) :=
  ⟨rfl, rfl, rfl⟩

/-- Make a distinct one-byte buffer for either kind of copy. -/
theorem refute_page_cow_into_owned :
    (match execAllocCoreCallOutcome (input borrowed) .cowIntoOwned
        [(pageCow, borrowed)] bytes with
     | some o => copied o
     | _ => false) = true ∧
    (match execAllocCoreCallOutcome (input owned) .cowClone
        [(.ref .shared pageCow, .ptr (pagePtr 1))] pageCow with
     | some (.ok (.adtVal 1 (.tuple [v])) m) => copied (.ok v m)
     | _ => false) = true :=
  ⟨rfl, rfl⟩

/-- A shared separator exposes the slot and one active buffer. The Vec
owns its spare capacity. A borrowed slice covers only its length. -/
theorem refute_page_cow_receiver_spans :
    let addr := Val.ptr (pagePtr 1)
    let spans := fun v => valueAccessSpans (input v) (.ref .shared pageCow) addr
    let empty := Val.adtVal 0 (.tuple [.slicePtr (danglingAligned 0) 0])
    spans borrowed = [(false, 2, 0, 1), (false, 1, 0, 24)] ∧
    spans owned = [(false, 2, 0, 2), (false, 1, 0, 24)] ∧
    spanDisjointWith (true, 2, 0, 1) (spans borrowed) = false ∧
    refValidInMem (input owned) .shared pageCow addr = .ok () ∧
    refValidInMem (input borrowed) .shared pageCow addr = .ok () ∧
    execAllocCoreCallOutcome (input empty) .cowIntoOwned [(pageCow, empty)] bytes =
      some (.ok (.vec (danglingAligned 0) 0 0) (input empty)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private def keyBound (t : MirTy) (size : Nat) : MirTy :=
  .adtEnum ⟨11, size, 3, .isize, true, [0, 1, 2], 0, .i64, false, 0, 2, .direct⟩
    [.struct_ ⟨12, size, 3, [8]⟩ [t], .struct_ ⟨13, size, 3, [8]⟩ [t],
     .struct_ ⟨14, size, 3, []⟩ []]

private noncomputable def keyMemory (ty : MirTy) (v : Val) : MemoryState :=
  let a : Allocation :=
    { allocId := 1, alignLog2 := 3, mutability := .mut, bytes := bufferBytes ty v }
  let b : Allocation :=
    { allocId := 2, alignLog2 := 0, mutability := .mut, bytes := [.init 5 none, .uninit] }
  let c : Allocation :=
    { allocId := 3, alignLog2 := 3, mutability := .mut,
      bytes := bufferBytes bytes (.vec (pagePtr 2) 2 1) }
  { allocations := [a, b, c], nextAllocId := 4 }

/-- Empty keys have disjoint byte spans even when their allocation
identities conflict through a shared Bound. Profile v2 rejects a
mutable receiver. Tree Borrows admits that receiver and uses these same
ownership predicates. The key behind the mutable slot remains shared. -/
theorem refute_page_bound_key_roots :
    let ty := keyBound (.ref .shared bytes) 16
    let v := Val.adtVal 1 (.tuple [.ptr (pagePtr 3)])
    let slot := Val.ptr (pagePtr 1)
    let empty := fun id => Val.vec (pagePtr id) 0 0
    let m := keyMemory ty v
    let a := fun id => Allocation.mk id 0 .mut [] true
    let vec := { (a 3) with alignLog2 := 3, bytes := bufferBytes bytes (empty 2) }
    let mem := { m with
      allocations := m.allocations.take 1 ++ [a 2, vec, a 4]
      nextAllocId := 5 }
    let tys := [MirTy.ref .shared ty, bytes]
    let vs := fun id => [slot, empty id]
    refValidInMem mem .shared ty slot = .ok () ∧
    spansPairwiseDisjoint (valueAccessSpansList mem tys (vs 2)) = true ∧
    ownedTreeOkV2 mem tys (vs 4) = true ∧
    ownedTreeOkV2 mem tys (vs 2) = false ∧
    ownedTreeOkWithVTablesV2 [] mem tys (vs 2) = false ∧
    let rangeTy := keyBound slice 24
    let key := Val.adtVal 0 (.tuple [.slicePtr (pagePtr 2) 0])
    let m' := keyMemory rangeTy key
    let mem' := { mem with allocations := m'.allocations.take 1 ++ [a 2, a 4] }
    let rangeTys := [MirTy.ref .shared rangeTy, bytes]
    refValidInMem mem' .shared rangeTy slot = .ok () ∧
    refValidInMem mem' .mut rangeTy slot = .error .unsupported ∧
    refValidInMemWithVTables [] mem' .mut rangeTy slot = .error .unsupported ∧
    refValidInMem mem .mut ty slot = .error .unsupported ∧
    ownedTreeOkV2 mem' rangeTys (vs 4) = true ∧
    ownedTreeOkV2 mem' rangeTys (vs 2) = false ∧
    let mutTys := [MirTy.ref .mut rangeTy, bytes]
    ownedTreeOkV2 mem' mutTys (vs 4) = true ∧
    ownedTreeOkV2 mem' mutTys (vs 2) = false ∧
    ownedTreeOkWithVTablesV2 [] mem' mutTys (vs 2) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Check the key as well as the Bound. For a slice, a separate exclusive
loan may use bytes after the key. A shared Vec reaches its spare capacity.
A key that leaves its allocation is behind a reference, so it has no verdict. -/
theorem refute_page_bound_key_spans :
    let slot := Val.ptr (pagePtr 1)
    let arg := keyBound slice 24
    let vecArg := keyBound (.ref .shared bytes) 16
    let vecKey := Val.adtVal 1 (.tuple [.ptr (pagePtr 3)])
    let bad := Val.adtVal 0 (.tuple [.slicePtr (pagePtr 2) 2])
    let bs := valueAccessSpans (keyMemory arg borrowed) (.ref .shared arg) slot
    let vs := valueAccessSpans (keyMemory vecArg vecKey) (.ref .shared vecArg) slot
    bs = [(false, 2, 0, 1), (false, 1, 0, 24)] ∧
    spanDisjointWith (true, 2, 0, 1) bs = false ∧
    spanDisjointWith (true, 2, 1, 1) bs = true ∧
    spanDisjointWith (true, 2, 1, 1) vs = false ∧
    spanDisjointWith (true, 3, 0, 1) vs = false ∧
    refValidInMem (keyMemory arg borrowed) .shared arg slot = .ok () ∧
    refValidInMem (keyMemory arg bad) .shared arg slot = .error .unsupported ∧
    refValidInMem (keyMemory vecArg vecKey) .shared vecArg slot = .ok () :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A full-range view stops at the length, before uninitialized storage.
The index must be the empty RangeFull value. -/
theorem refute_page_vec_index_full :
    let m := keyMemory (keyBound slice 24) borrowed
    let arg := (MirTy.ref .shared bytes, Val.ptr (pagePtr 3))
    let view := fun index =>
      execAllocCoreCallInfallible m .vecIndexFull [arg, index] slice
    view (.struct_ ⟨16, 0, 0, []⟩ [], .tuple []) =
      some (.ok (.slicePtr (pagePtr 2) 1, m)) ∧
    view (.int .isize false, usizeScalarVal 0) = some (.error .unsupported) :=
  ⟨rfl, rfl⟩

/-- A scalar index borrows an element. A range borrows a slice.
The allocation has a spare byte, but only one initialized byte. -/
theorem refute_m2_vec_index_range :
    let m := keyMemory (keyBound slice 24) borrowed
    let arg := (MirTy.ref .shared bytes, Val.ptr (pagePtr 3))
    let word := MirTy.int .isize false
    let span := fun a b => (MirTy.range word, Val.range a b)
    let call := fun op index dst => execAllocCoreCallOutcome m op [arg, index] dst
    let first := (word, usizeScalarVal 0)
    let item := MirTy.ref .shared (.int .i8 false)
    call .vecIndex first item = some (.ok (.ptr (pagePtr 2)) m) ∧
    call .vecIndexRange (span 0 1) slice = some (.ok (.slicePtr (pagePtr 2) 1) m) ∧
    call .vecIndexRange (span 1 1) slice =
      some (.ok (.slicePtr ⟨some 2, 1, .isize⟩ 0) m) ∧
    call .vecIndexRange (span 1 0) slice = some .panicked ∧
    call .vecIndexRange (span 0 2) slice = some .panicked ∧
    call .vecIndexRange first slice = some (.fault .unsupported) ∧
    call .vecIndexRange (span 0 1) item = some (.fault .unsupported) ∧
    call .vecIndex (span 0 1) slice = some (.fault .unsupported) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def messageTy : MirTy :=
  .struct_ ⟨8589934592, 24, 3, [0]⟩ [bytes]

/-- Stub tokens can move or be borrowed. Their identity includes the
local nominal key. A token cannot be forged from exposed field offsets,
a partial write, or bytes with pointer provenance. -/
theorem refute_page_stub_handle :
    let t := MirTy.opaqueHandle ⟨7, 4, 2, []⟩
    let b := AllocByte.init 5 none
    let v := Val.bytes [b, b, b, b]
    let endian := profileV2TargetEndian
    isSupportedV2LocalTy t = true ∧
    isSupportedV2LocalTy (.ref .shared t) = true ∧
    isSupportedV2LocalTy (.rawPtr .shared t) = false ∧
    isSupportedV2LocalTy (.opaqueHandle ⟨7, 4, 2, [0]⟩) = false ∧
    isSupportedV2LocalTy (.opaqueHandle ⟨7, 3, 2, []⟩) = false ∧
    isSupportedV2LocalTy (.opaqueHandle ⟨7, 0, 0, []⟩) = false ∧
    MirTy.beq t (.opaqueHandle ⟨8, 4, 2, []⟩) = false ∧
    checkValV2 v t = true ∧
    checkValV2 (.bytes [b]) t = false ∧
    checkValV2 (.bytes [b, b, .uninit, b]) t = false ∧
    checkValV2 (.bytes [b, b, .init 0 (some 1), b]) t = false ∧
    encodeValV2 endian t v = .ok [b, b, b, b] ∧
    decodeValV2 endian t [b, b, b, b] = .ok (some v) ∧
    decodeValV2 endian t [b, b, b] = .error .unsupported ∧
    decodeValV2 endian t [b, .uninit, b, b] = .ok none ∧
    dropGlueV2 (input owned) t v = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Only externally named, nonzero handles of the right shape pass.
The box cannot be duplicated, even under a new metadata id. Locations
are shared. Neither handle can reach a byte codec or an unknown drop. -/
theorem refute_page_error_handles :
    let p : PtrVal := ⟨some 0, 7, .isize⟩
    let box := Val.dynPtr p 3
    let loc := Val.ptr p
    let m := input owned
    let footprint := fun v => ownedFootprintV2 m true []
      (.tuple [.opaqueBoxedError, .opaqueBoxedError]) (.tuple [box, v])
    checkValV2 box .opaqueBoxedError = true ∧
    checkValV2 loc .opaquePanicLocation = true ∧
    checkValV2 box .opaquePanicLocation = false ∧
    checkValV2 loc .opaqueBoxedError = false ∧
    checkValV2 (.ptr (pagePtr 0)) .opaquePanicLocation = false ∧
    checkValV2 (.dynPtr ⟨some 1, 7, .isize⟩ 3) .opaqueBoxedError = false ∧
    footprint (.dynPtr p 4) = none ∧
    footprint (.dynPtr ⟨some 0, 8, .isize⟩ 3) = some [10, 9] ∧
    tyHasHeapHandleV2 .opaqueBoxedError = true ∧
    tyHasHeapHandleV2 .opaquePanicLocation = false ∧
    dropGlueV2 m .opaqueBoxedError box = .error .unsupported ∧
    dropGlueV2 m .opaquePanicLocation loc = .ok m ∧
    encodeValV2 profileV2TargetEndian .opaquePanicLocation loc =
      .error .unsupported ∧
    encodeValV2 profileV2TargetEndian .opaqueBoxedError box =
      .error .unsupported ∧
    decodeValV2 profileV2TargetEndian .opaqueBoxedError
      (List.replicate 16 (.init 1 none)) = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The validity invariant covers the initialized prefix, including at
entry to a function taking a String by value. A local wrapper with the
same layout still accepts arbitrary bytes. -/
theorem refute_page_error_utf8 :
    let v := Val.tuple [.vec (pagePtr 2) 2 1]
    let other := MirTy.struct_ ⟨9, 24, 3, [0]⟩ [bytes]
    let invalid : Allocation :=
      { allocId := 2, alignLog2 := 0, mutability := .mut,
        bytes := [.init 255 none, .uninit] }
    let bad : MemoryState := { nextAllocId := 3, allocations := [invalid] }
    let arg := (MirTy.ref .shared .str, Val.slicePtr (pagePtr 2) 1)
    ownedValidInMem (input owned) true messageTy v = .ok () ∧
    ownedValidInMem bad true messageTy v = .error .undefined ∧
    ownedValidInMem bad true other v = .ok () ∧
    execAllocCoreCallOutcome bad .strToString [arg] messageTy =
      some (.fault .undefined) ∧
    execAllocCoreCallOutcome (input owned) .strToString [arg] other =
      some (.fault .unsupported) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Allocate a fresh buffer exactly as long as the valid input and
borrow it without exposing the spare capacity. -/
theorem refute_page_error_string :
    let v := Val.tuple [.vec (pagePtr 2) 2 1]
    let m := input owned
    let arg := (MirTy.ref .shared .str, Val.slicePtr (pagePtr 2) 1)
    let slot : Allocation :=
      { allocId := 1, alignLog2 := 3, mutability := .mut,
        bytes := bufferBytes messageTy v }
    let m1 := { m with allocations := slot :: m.allocations.tail }
    let recv := (MirTy.ref .shared messageTy, Val.ptr (pagePtr 1))
    (match execAllocCoreCallOutcome m .strToString [arg] messageTy with
      | some (.ok (.tuple [buf]) m2) => copied (.ok buf m2)
      | _ => false) = true ∧
    execAllocCoreCallOutcome m1 .stringAsStr [recv] (.ref .shared .str) =
      some (.ok arg.2 m1) :=
  ⟨rfl, rfl⟩

private def loanPair : MirTy :=
  .struct_ ⟨30064771072, 32, 3, [16, 0]⟩ [slice, slice]

private def loans (p : PtrVal) : Val :=
  .tuple [.slicePtr (pagePtr 2) 1, .slicePtr p 1]

private noncomputable def loanMemory (elem : MirTy) (v : Val) (n : UInt64) :
    MemoryState :=
  let bs := bufferBytes elem v
  let a : Allocation :=
    { allocId := 1, alignLog2 := 3, mutability := .mut
      bytes := bs ++ List.replicate bs.length .uninit }
  let b : Allocation :=
    { allocId := 2, alignLog2 := 0, mutability := .mut, bytes := [.init 5 none, .uninit] }
  let c : Allocation :=
    { allocId := 3, alignLog2 := 3, mutability := .mut
      bytes := bufferBytes (.vec elem) (.vec (pagePtr 1) 2 n) }
  { allocations := [a, b, c], nextAllocId := 4 }

/-- The existing pair may share both inputs with the new element.
Neither the mutable header nor an expired allocation can be borrowed
by the incoming value. A Cow can transfer an independent owner. The Vec holds
references, so the model has no verdict when one of the loans is stale
(`refsFaultV2`). -/
theorem refute_m2_push_loans :
    let good := loans (pagePtr 2)
    let m := loanMemory loanPair good 1
    let call := fun v => evalVecPushOutcome m loanPair (pagePtr 3) v
    let transfer := fun n => evalVecPushOutcome
      (loanMemory pageCow borrowed n) pageCow (pagePtr 3) owned
    (match call good with | .ok .unit _ => true | _ => false) = true ∧
    call (loans (pagePtr 8)) = .fault .unsupported ∧
    call (loans (pagePtr 3)) = .fault .unsupported ∧
    (match transfer 0 with | .ok .unit _ => true | _ => false) = true ∧
    transfer 1 = .fault .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Bounded indexing uses the stride of a pair. Validate both loans
of the source even for an empty result. A stale one has no verdict. -/
theorem refute_m2_pair_range :
    let mem := fun i => loanMemory loanPair (loans (pagePtr i)) 1
    let arg := (MirTy.ref .shared (.vec loanPair), Val.ptr (pagePtr 3))
    let get := fun i a b => execAllocCoreCallOutcome (mem i) .vecIndexRange
      [arg, (.range (.int .isize false), .range a b)] (.ref .shared (.slice loanPair))
    get 2 0 1 = some (.ok (.slicePtr (pagePtr 1) 1) (mem 2)) ∧
    get 2 1 1 = some (.ok (.slicePtr ⟨some 1, 32, .isize⟩ 0) (mem 2)) ∧
    get 2 1 0 = some .panicked ∧ get 2 0 2 = some .panicked ∧
    get 8 0 0 = some (.fault .unsupported) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem refute_m2_constructor_reserve :
    let slice := MirTy.ref .shared (.slice (.int .i8 false))
    let pair := MirTy.struct_ ⟨30064771072, 32, 3, [0, 16]⟩ [slice, slice]
    evalVecWithCapacityOutcome entryMemory pair 0 =
      .ok (.vec (danglingAligned 3) 0 0) entryMemory ∧
    evalVecWithCapacityOutcome entryMemory slice 0 = .fault .unsupported :=
  ⟨rfl, rfl⟩

/-- In-place collection consumes the initialized prefix. An owned
key retains its allocation, while a borrowed one gets a fresh copy. -/
theorem refute_m2_collect_slots :
    let mapper := MirTy.struct_ ⟨4294967297, 32, 3, [0, 24]⟩
      [.vec pageCow, .fnDef 8]
    let v := Val.vec (pagePtr 1) 1 1
    let run := fun key => execAllocCoreCallOutcome (input key) .vecCollectOwned
      [(mapper, .tuple [v, .unit])] (.vec bytes)
    run owned = some (.ok v (input owned)) ∧
      (match run borrowed with
       | some (.ok (.vec _ 1 1) m) =>
         match loadIndirectV2 m bytes ⟨1, 0⟩ with
         | .ok (some elem) => copied (.ok elem m)
         | _ => false
       | _ => false) = true :=
  ⟨rfl, rfl⟩

private def wordTy := MirTy.int .isize false
private def planRange := MirTy.range wordTy
private def rangePair := MirTy.struct_ ⟨8, 32, 3, [0, 16]⟩ [planRange, planRange]
private def dequeTy :=
  let slot := MirTy.union_ ⟨22, 32, 3, [0, 0]⟩ [.unit, .array wordTy 4]
  MirTy.struct_ ⟨8589934594, 32, 3, [0, 24]⟩ [.vec slot, wordTy]

private noncomputable def stored (ty : MirTy) (v : Val)
    (payload : List AllocByte) (align : Nat := 3) : MemoryState :=
  let hdr := Allocation.mk 1 3 .mut (bufferBytes ty v) true
  let data := Allocation.mk 2 align .mut payload true
  { allocations := [hdr, data], nextAllocId := 3 }

/-- Borrowed bytes keep the old allocation. Cloning must copy the
one initialized byte to a new allocation and exclude spare capacity. -/
theorem refute_m2_option_vec :
    let ty := MirTy.option bytes
    let m := stored ty (.optionVal (some (.vec (pagePtr 2) 2 1)))
      [.init 41 none, .uninit] 0
    let call := fun op dst => execAllocCoreCallOutcome m op
      [(.ref .shared ty, .ptr (pagePtr 1))] dst
    let clone := match call .optionCloneVec ty with
      | some (.ok (.optionVal (some v)) mem) => copied (.ok v mem)
      | _ => false
    call .optionVecAsDeref (.option slice) =
        some (.ok (.optionVal (some (.slicePtr (pagePtr 2) 1))) m) ∧
      clone = true ∧
      call .optionVecAsDeref ty = some (.fault .unsupported) ∧
      call .optionCloneVec (.option slice) = some (.fault .unsupported) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Word copies need the entire initialized word, even if byte zero
is valid. Neither byte slices nor byte-vector results match. -/
theorem refute_m2_slice_to_vec_usize :
    let src := MirTy.ref .shared (.slice wordTy)
    let p := Val.slicePtr (pagePtr 2) 1
    let call := fun m t dst => execAllocCoreCallOutcome m .sliceToVecUsize [(t, p)] dst
    let item := usizeScalarVal 1025
    let good := stored .unit .unit (bufferBytes wordTy item)
    let copied := match call good src (.vec wordTy) with
      | some (.ok (.vec _ 1 1) mem) =>
        loadIndirectV2 mem wordTy ⟨3, 0⟩
      | _ => .error .unsupported
    copied = .ok (some item) ∧
      call (stored .unit .unit [.init 1 none]) src (.vec wordTy) =
        some (.fault .undefined) ∧
      call good src bytes = some (.fault .unsupported) ∧
      call good slice (.vec wordTy) = some (.fault .unsupported) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The last element, including both endpoints, moves to Some.
The length decreases by one, keeping the same buffer and capacity. -/
theorem refute_m2_vec_pop :
    let opt := MirTy.adtEnum ⟨7, 24, 3, .isize, true, [0, 1], 0, .i64,
      false, 0, 1, .direct⟩
      [.struct_ ⟨8, 24, 3, []⟩ [], .struct_ ⟨9, 24, 3, [8]⟩ [planRange]]
    let v := MirTy.vec planRange
    let hdr := fun n => Val.vec (pagePtr 2) 2 n
    let buf := bufferBytes planRange (.range 1 4) ++ bufferBytes planRange (.range 8 9)
    let m := stored v (hdr 2) buf
    let call := fun t => execAllocCoreCallOutcome m .vecPop
      [(.ref .mut v, .ptr (pagePtr 1))] t
    let result := match call opt with
      | some (.ok (.adtVal 1 (.tuple [.range 8 9])) mem) =>
        loadIndirectV2 mem v ⟨1, 0⟩
      | _ => .error .unsupported
    result = .ok (some (hdr 1)) ∧ call .unit = some (.fault .unsupported) :=
  ⟨rfl, rfl⟩

/-- An empty extension moves a vector with spare capacity and retires
its allocation. Reserving one more slot leaves the length at zero. -/
theorem refute_m2_deque :
    let buf := Val.vec (danglingAligned 3) 0 0
    let m := stored dequeTy (.tuple [buf, usizeScalarVal 0])
      (List.replicate 32 .uninit)
    let recvr := (MirTy.ref .mut dequeTy, Val.ptr (pagePtr 1))
    let extra := (wordTy, usizeScalarVal 1)
    let source := (MirTy.vec rangePair, Val.vec (pagePtr 2) 1 0)
    let call := fun op arg dst => execAllocCoreCallOutcome m op [recvr, arg] dst
    let reserve := match call .dequeReserve extra .unit with
      | some (.ok .unit mem) =>
        match readDequeV2 mem .shared dequeTy (pagePtr 1) with
        | .ok (v, 0) => Nat.blt 0 v.cap.toNat
        | _ => false
      | _ => false
    let moved := match call .dequeExtend source .unit with
      | some (.ok .unit mem) =>
        match findAllocation 2 mem.allocations with
        | some a => !a.live
        | _ => false
      | _ => false
    reserve = true ∧ moved = true ∧
      call .dequeReserve extra wordTy = some (.fault .unsupported) ∧
      call .dequeExtend source wordTy = some (.fault .unsupported) :=
  ⟨rfl, rfl, rfl, rfl⟩

private def recordCursor (e : MirTy) :=
  MirTy.struct_ ⟨4294967297, 32, 3, [0, 24]⟩ [.vec e, wordTy]

/-- A reversed cursor takes the last pair and decrements the
exclusive upper bound. The lower bound stays put. -/
theorem refute_m2_vec_into_iter_next_back :
    let ty := recordCursor rangePair
    let hdr := fun (last : UInt64) (first : Nat) =>
      Val.tuple [.vec (pagePtr 2) 2 last, usizeScalarVal first]
    let x := Val.tuple [.range 1 2, .range 2 4]
    let y := Val.tuple [.range 4 8, .range 8 9]
    let m := stored ty (hdr 2 0) (bufferBytes rangePair x ++ bufferBytes rangePair y)
    let step := fun op => execAllocCoreCallOutcome m op
      [(.ref .mut ty, .ptr (pagePtr 1))] (.option rangePair)
    let state := fun op => match step op with
      | some (.ok (.optionVal (some v)) mem) =>
        some (v, loadIndirectV2 mem ty ⟨1, 0⟩)
      | _ => none
    state .vecIntoIterNext = some (x, .ok (some (hdr 2 1))) ∧
      state .vecIntoIterNextBack = some (y, .ok (some (hdr 1 0))) :=
  ⟨rfl, rfl⟩

/-- A path owns the allocation until its interval is empty. A
lower bound beyond the end cannot release even a zero-capacity buffer. -/
theorem refute_m2_vec_into_iter_retire :
    let elem := MirTy.struct_ ⟨30, 16, 3, [0, 8]⟩
      [.opaqueHandle ⟨31, 8, 3, []⟩, wordTy]
    let call := fun first => dropGlueV2 entryMemory (recordCursor elem)
      (.tuple [.vec (danglingAligned 3) 0 0, usizeScalarVal first])
    call 0 = .ok entryMemory ∧ call 1 = .error .unsupported :=
  ⟨rfl, rfl⟩

private noncomputable def indexQueue (v : Val) : MemoryState :=
  let word := MirTy.int .isize false
  let header := bufferBytes (.vec word) v
  let data := bufferBytes word (usizeScalarVal 4)
  { allocations := [⟨1, 3, .mut, header, true⟩, ⟨2, 3, .mut, data, true⟩],
    nextAllocId := 3 }

/-- Clearing retains capacity. Taking the vector transfers its entire
allocation and installs a fresh empty vector. An empty vector can thus
still have capacity. Reject a result with the wrong type in each case. -/
theorem refute_cursor_index_queue :
    let word := MirTy.int .isize false
    let v := Val.vec (pagePtr 2) 1 1
    let m := indexQueue v
    let cleared := indexQueue (.vec (pagePtr 2) 1 0)
    let fresh := indexQueue (.vec (danglingAligned 3) 0 0)
    let call := fun op dst => execIndexVectorV2 m op word (pagePtr 1) dst
    call .vecIsEmpty .bool = .ok (.bool false, m) ∧
    call .vecClearWord .unit = .ok (.unit, cleared) ∧
    execIndexVectorV2 cleared .vecIsEmpty word (pagePtr 1) .bool =
      .ok (.bool true, cleared) ∧
    call .vecTakeWord (.vec word) = .ok (v, fresh) ∧
    call .vecIsEmpty .unit = .error .unsupported ∧
    call .vecClearWord .bool = .error .unsupported ∧
    call .vecTakeWord .unit = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `vec_panic_owned_value`: a call that panics while it owns a `Vec<u8>`
with a buffer is refused, since the model would leave the buffer allocated. -/
theorem refute_vec_panic_owned_value :
    let byte := MirTy.int .i8 false
    panicOwningV2 (.vec byte) (.vec ⟨some 4, 0, .isize⟩ 1 1) =
        .fault .unsupported ∧
      panicOwningV2 (.vec byte) (.vec ⟨none, 1, .isize⟩ 0 0) = .panicked ∧
      panicOwningV2 byte (.scalar ⟨.i8, false, 5⟩) = .panicked :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `vec_push_owned_value`: when `Vec::push` cannot grow the buffer, it
panics and drops the value. So it has no verdict if the value owns a buffer. The
smallest full buffer with such values has 16 KiB, which is too much to run here
(the evaluator has a test for it). -/
theorem refute_vec_push_owned_value {m : MemoryState} {elem : MirTy} {p : PtrVal}
    {v : Val} {old : VecModel} {lay : LayoutData} {bytes : List AllocByte}
    (valid : checkValV2 v elem = true)
    (loans : pushLoansOkV2 m elem p v = true)
    (read : readVecFromRef m true elem p = .ok old)
    (layout : layoutOfTyV2 elem = some lay)
    (encoded : encodeValV2 profileV2TargetEndian elem v = .ok bytes)
    (full : ensureVecCapacityOutcome m lay old (old.len.toNat + 1) = none)
    (owner : panicOwningV2 elem v = .fault .unsupported) :
    evalVecPushOutcome m elem p v = .fault .unsupported := by
  unfold evalVecPushOutcome
  rw [valid, loans, read, layout, encoded]
  dsimp only
  rw [full]
  exact owner

end GuardMutation
