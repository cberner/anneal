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
import VecContractsSanity

/-!
# Leaf Guard Refutations for `Trusted.MirSemantics.VecContracts`

Direct-call negative refutations decoupled from `Boundary.lean` and
`GuardRefuteBase.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Refute by computation that a call returns or panics. -/
noncomputable def vrFault (o : CoreCallOutcome) : Option FaultKind :=
  match o with
  | .fault k => some k
  | _ => none

/-- Whether a call panics. -/
noncomputable def vrPanics (o : CoreCallOutcome) : Bool :=
  match o with
  | .panicked => true
  | _ => false

/-- `Vec<Vec<u8>>` handle in allocation `1` with one element, whose buffer
(allocation `2`) holds a handle that owns the byte `7` in allocation `3`. -/
noncomputable def vrNestedMem : MemoryState :=
  vsMem [vsVecHandle 1 2 1 1, vsVecHandle 2 3 1 1, vsBuf 3 [vsB 7]]

/-! ## Creating a `Vec` -/

/-- Guard `vec_to_vec_valid_slice`: a null `&[u8]` is `.undefined`, even when
it has no elements to clone. -/
theorem refute_vec_to_vec_valid_slice :
    evalSliceToVec vsVecMem vsU8Ty true ⟨none, 0, .isize⟩ 0 =
      .error .undefined :=
  rfl

/-- Guard `vec_from_elem_owned_elem`: `vec![r; 1]` of a reference is refused. -/
theorem refute_vec_from_elem_owned_elem :
    vrFault (evalVecFromElemOutcome vsVecMem (.ref .shared vsU8Ty) true false
      (.ptr (vsPtr 2)) 1) = some .unsupported :=
  rfl

/-- Guard `vec_from_elem_checks_value`: a value of another type is refused,
even when it is only dropped. -/
theorem refute_vec_from_elem_checks_value :
    vrFault (evalVecFromElemOutcome vsVecMem vsU8Ty true true (.bool true)
      0) = some .unsupported :=
  rfl

/-- Guard `vec_from_elem_overflow_panics`: `vec![x; n]` of `2^63` bytes
panics, and so does one of `2^31` bytes on a target with 32-bit pointers. -/
theorem refute_vec_from_elem_overflow_panics :
    vrPanics (evalVecFromElemOutcome vsVecMem vsU8Ty true true (vsU8 1)
        (UInt64.ofNat (Nat.pow 2 63))) = true ∧
      vrPanics (@evalVecFromElemOutcome littleEndian arm32Layout vsVecMem
        vsU8Ty true true (vsU8 1) (UInt64.ofNat (Nat.pow 2 31))) = true :=
  ⟨rfl, rfl⟩

/-- Guard `vec_from_elem_zero_drops_value`: `vec![v; 0]` drops `v`, which frees
its buffer (allocation `2`). -/
theorem refute_vec_from_elem_zero_drops_value :
    vsLive (evalVecFromElemOutcome vsVecMem vsVecU8Ty true false
      (.vec (vsPtr 2) 4 3) 0) 2 = some false :=
  rfl

/-- Guard `vec_from_elem_clones`: the elements of `vec![v; 2]` own different
buffers. The first is a clone (allocation `5`) and the last is `v` itself. -/
theorem refute_vec_from_elem_clones :
    (match evalVecFromElemOutcome vsVecMem vsVecU8Ty true false
         (.vec (vsPtr 2) 4 3) 2 with
     | .ok (.vec p _ _) m => some (heapElemsOfV2 m vsVecU8Ty p 2)
     | _ => none) =
      some (.ok [.vec (vsPtr 5) 3 3, .vec (vsPtr 2) 4 3]) :=
  rfl

/-- `#[repr(C)] struct S(u8, u16)`, whose second byte is padding. -/
noncomputable def vrPaddedTy : MirTy :=
  .struct_ ⟨1, 4, 1, [0, 2]⟩ [vsU8Ty, .int .i16 false]

/-- The `S` of `vrPaddedTy` whose first field is `n` and whose second is `0`. -/
noncomputable def vrPadded (n : Nat) : Val :=
  .tuple [vsU8 n, .scalar ⟨.i16, false, 0⟩]

/-- The first four bytes of the buffer of the `Vec` that a call returns, if it
is allocation `4`. -/
noncomputable def vrBytes (o : CoreCallOutcome) : Option (List AllocByte) :=
  match o with
  | .ok _ m =>
    match readBytes m ⟨4, 0⟩ 4 0 with
    | .ok bs => some bs
    | .error _ => none
  | _ => none

/-- Guard `vec_from_elem_zero_fill`: if the library fills the buffer with zero
bytes, the padding of the elements is zero, too. -/
theorem refute_vec_from_elem_zero_fill :
    vrBytes (evalVecFromElemOutcome vsVecMem vrPaddedTy true true
      (vrPadded 0) 1) = some [vsB 0, vsB 0, vsB 0, vsB 0] :=
  rfl

/-- Guard `vec_from_elem_zero_fill_flag`: otherwise it has no value. -/
theorem refute_vec_from_elem_zero_fill_flag :
    vrBytes (evalVecFromElemOutcome vsVecMem vrPaddedTy true false
      (vrPadded 0) 1) = some [vsB 0, .uninit, vsB 0, vsB 0] :=
  rfl

/-- Guard `vec_from_elem_zero_fill_value`: only a zero value fills the buffer
with zero bytes. -/
theorem refute_vec_from_elem_zero_fill_value :
    vrBytes (evalVecFromElemOutcome vsVecMem vrPaddedTy true true
      (vrPadded 1) 1) = some [vsB 1, .uninit, vsB 0, vsB 0] :=
  rfl

/-- Guard `vec_from_elem_zero_fill_provenance`: `Some(b)` for a `b: Box<u8>` is
not zero. The bytes of the pointer to the start of an allocation are zeros with
its provenance. -/
theorem refute_vec_from_elem_zero_fill_provenance :
    vrBytes (evalVecFromElemOutcome vsVecMem (.option (.box vsU8Ty)) true true
      (.optionVal (some (.boxPtr (vsPtr 2) none))) 1) =
      some (List.replicate 4 (.init 0 (some 2))) :=
  rfl

/-- Guard `vec_to_vec_copies_padding`: `to_vec` copies the padding of its
elements if the library copies their bytes. -/
theorem refute_vec_to_vec_copies_padding :
    vrBytes (CoreCallOutcome.ofExcept (evalSliceToVec
      (vsMem [{ vsBuf 2 [vsB 7, vsB 8, vsB 9, vsB 0] with alignLog2 := 1 }])
      vrPaddedTy true (vsPtr 2) 1)) = some [vsB 7, vsB 8, vsB 9, vsB 0] :=
  rfl

/-! ## Removing Elements -/

/-- Guard `vec_read_elem_init`: reading an uninitialized element is
`.undefined`. -/
theorem refute_vec_read_elem_init :
    readBufElemV2 vsVecMem vsU8Ty ⟨1, 0⟩ (vsPtr 2) 3 = .error .undefined :=
  rfl

/-- Guard `vec_option_inner_type`: `Vec::<u8>::pop` cannot write an
`Option<bool>`. -/
theorem refute_vec_option_inner_type :
    optionOfV2 vsU8Ty (.option .bool) none = .error .unsupported :=
  rfl

/-- `Result<(), u8>`: a payload enum that is not shaped like `Option<u8>`,
because its first variant has a field. -/
noncomputable def vrResultTy : MirTy :=
  .adtEnum ⟨7, 2, 0, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨71, 2, 0, [0]⟩ [.unit], .struct_ ⟨72, 2, 0, [1]⟩ [vsU8Ty]]

/-- Guard `vec_option_adt_shape`: `Vec::<u8>::pop` writes a payload enum only
when it is shaped like `Option<u8>`. -/
theorem refute_vec_option_adt_shape :
    optionOfV2 vsU8Ty vrResultTy none = .error .unsupported :=
  rfl

/-- Guard `vec_truncate_keeps_len`: truncating to at least `len` elements
changes nothing, so the uninitialized slot past the last element stays outside
the `Vec`. -/
theorem refute_vec_truncate_keeps_len :
    vsAfter (execVecOpOutcome vsVecMem .truncate [vsVecMut, vsUsize 4]
      .unit) = some (.unit, 4, .ok [vsU8 7, vsU8 8, vsU8 9]) :=
  rfl

/-- Guard `vec_truncate_drops_tail`: `Vec::clear` runs the drop glue of the
elements, which frees the buffer of the inner `Vec` (allocation `3`) and keeps
the outer buffer (allocation `2`). -/
theorem refute_vec_truncate_drops_tail :
    let after := execVecOpOutcome vrNestedMem .clear
      [(.ref .mut (.vec vsVecU8Ty), .ptr (vsPtr 1))] .unit
    (vsLive after 2, vsLive after 3) = (some true, some false) :=
  rfl

/-- Guard `vec_pop_empty`: popping from an empty `Vec` is `None`. -/
theorem refute_vec_pop_empty :
    vsAfter (execVecOpOutcome
      (vsMem [vsVecHandle 1 2 1 0, vsBuf 2 [.uninit]]) .pop [vsVecMut]
      (.option vsU8Ty)) = some (.optionVal none, 1, .ok []) :=
  rfl

/-- Guard `vec_pop_unique_receiver`: a `&mut Vec` in read-only memory is
`.undefined`, even when there is nothing to pop. -/
theorem refute_vec_pop_unique_receiver :
    vrFault (execVecOpOutcome
      (vsMem [{ vsVecHandle 1 2 1 0 with mutability := .shared },
        vsBuf 2 [.uninit]]) .pop [vsVecMut] (.option vsU8Ty)) =
      some .undefined :=
  rfl

/-- Guard `vec_pop_shrinks`: the popped element leaves the `Vec`, so an owned
element does not get a second owner. -/
theorem refute_vec_pop_shrinks :
    vsAfter (execVecOpOutcome vsVecMem .pop [vsVecMut] (.option vsU8Ty)) =
      some (.optionVal (some (vsU8 9)), 4, .ok [vsU8 7, vsU8 8]) :=
  rfl

/-- Guard `vec_remove_oob_panics`: `v.remove(v.len())` panics instead of
reading the uninitialized slot past the last element. -/
theorem refute_vec_remove_oob_panics :
    vrPanics (execVecOpOutcome vsVecMem .remove [vsVecMut, vsUsize 3]
      vsU8Ty) = true :=
  rfl

/-- Guard `vec_remove_shrinks`: the removed element leaves the `Vec`. -/
theorem refute_vec_remove_shrinks :
    vsAfter (execVecOpOutcome vsVecMem .remove [vsVecMut, vsUsize 1]
        vsU8Ty) = some (vsU8 8, 4, .ok [vsU8 7, vsU8 9]) ∧
      vsAfter (execVecOpOutcome vsVecMem .swapRemove [vsVecMut, vsUsize 2]
        vsU8Ty) = some (vsU8 9, 4, .ok [vsU8 7, vsU8 8]) :=
  ⟨rfl, rfl⟩

/-- Guard `vec_remove_keeps_order`: `v.remove(0)` moves every element down by
one. -/
theorem refute_vec_remove_keeps_order :
    vsAfter (execVecOpOutcome vsVecMem .remove [vsVecMut, vsUsize 0]
      vsU8Ty) = some (vsU8 7, 4, .ok [vsU8 8, vsU8 9]) :=
  rfl

/-- Guard `vec_swap_remove_moves_last`: `v.swap_remove(0)` puts the last
element first. -/
theorem refute_vec_swap_remove_moves_last :
    vsAfter (execVecOpOutcome vsVecMem .swapRemove [vsVecMut, vsUsize 0]
      vsU8Ty) = some (vsU8 7, 4, .ok [vsU8 9, vsU8 8]) :=
  rfl

/-! ## Extending a `Vec` by Another -/

/-- Guard `vec_extend_vec_disjoint`: `v.extend(&*v)` needs a `&mut` and a `&` to
the same `Vec`, which is refused, even with room for the elements. -/
theorem refute_vec_extend_vec_disjoint :
    vrFault (execVecOpOutcome
      (vsMem [vsVecHandle 1 2 2 1, vsBuf 2 [vsB 7, .uninit]]) .extendVec
      [vsVecMut, vsVecRef] .unit) = some .unsupported :=
  rfl

/-- Guard `vec_extend_vec_source_len`: `v.extend(&w)` appends the elements of
`w`, but not its spare capacity. -/
theorem refute_vec_extend_vec_source_len :
    vsAfter (execVecOpOutcome
      { nextAllocId := 5,
        allocations := [vsVecHandle 1 2 2 1, vsBuf 2 [vsB 7, .uninit],
          vsVecHandle 3 4 2 1, vsBuf 4 [vsB 5, .uninit]] } .extendVec
      [vsVecMut, (.ref .shared vsVecU8Ty, .ptr (vsPtr 3))] .unit) =
      some (.unit, 2, .ok [vsU8 7, vsU8 5]) :=
  rfl

/-! ## Inserting Elements -/

/-- Guard `vec_insert_oob_panics`: `v.insert(3, x)` panics when `v` has two
elements, although its buffer has a slot `3`. -/
theorem refute_vec_insert_oob_panics :
    vrPanics (execVecOpOutcome
      (vsMem [vsVecHandle 1 2 4 2, vsBuf 2 [vsB 7, vsB 8, .uninit, .uninit]])
      .insert [vsVecMut, vsUsize 3, (vsU8Ty, vsU8 5)] .unit) = true :=
  rfl

/-- Guard `vec_insert_grows`: inserting into a full `Vec` moves the elements to
a larger buffer first. -/
theorem refute_vec_insert_grows :
    vsAfter (execVecOpOutcome
      (vsMem [vsVecHandle 1 2 2 2, vsBuf 2 [vsB 7, vsB 8]])
      .insert [vsVecMut, vsUsize 0, (vsU8Ty, vsU8 5)] .unit) =
      some (.unit, 8, .ok [vsU8 5, vsU8 7, vsU8 8]) :=
  rfl

/-- Guard `vec_insert_keeps_tail`: the elements from the index on move up by
one. -/
theorem refute_vec_insert_keeps_tail :
    vsAfter (execVecOpOutcome vsVecMem .insert
      [vsVecMut, vsUsize 1, (vsU8Ty, vsU8 5)] .unit) =
      some (.unit, 4, .ok [vsU8 7, vsU8 5, vsU8 8, vsU8 9]) :=
  rfl

/-! ## Indexing by a Range -/

/-- Guard `vec_range_order_panics`: the range `2..1` panics. -/
theorem refute_vec_range_order_panics :
    sliceRangeBoundsV2 3 (.range (.int .isize false)) (.range 2 1) =
      .ok none :=
  rfl

/-- Guard `vec_range_end_panics`: the range `1..4` of three elements panics. -/
theorem refute_vec_range_end_panics :
    sliceRangeBoundsV2 3 (.range (.int .isize false)) (.range 1 4) =
      .ok none :=
  rfl

/-- Guard `vec_range_exhausted`: an exhausted `0..=1` selects the empty slice
at index `2`. -/
theorem refute_vec_range_exhausted :
    sliceRangeBoundsV2 3
        (.struct_ ⟨1, 24, 3, [0, 8, 16]⟩
          [.int .isize false, .int .isize false, .bool])
        (.tuple [(vsUsize 0).2, (vsUsize 1).2, .bool true]) =
      .ok (some (2, 2)) :=
  rfl

/-- Guard `vec_range_type`: an index of any other type is refused. -/
theorem refute_vec_range_type :
    sliceRangeBoundsV2 3 (.range (.int .i8 false)) (.range 1 2) =
      .error .unsupported :=
  rfl

/-- Guard `vec_index_range_mutability`: `&Vec<u8>` cannot be indexed for a
`&mut [u8]`. -/
theorem refute_vec_index_range_mutability :
    vrFault (execVecOpOutcome vsVecMem (.indexRange .mut)
      [vsVecRef, (.range (.int .isize false), .range 0 1)]
      (.ref .mut (.slice vsU8Ty))) = some .unsupported :=
  rfl

/-- Guard `vec_index_range_receiver`: `&mut v[0..1]` of a `Vec` in read-only
memory is `.undefined`, although its buffer is writable. -/
theorem refute_vec_index_range_receiver :
    vrFault (execVecOpOutcome
      (vsMem [{ vsVecHandle 1 2 1 1 with mutability := .shared },
        vsBuf 2 [vsB 7]]) (.indexRange .mut)
      [vsVecMut, (.range (.int .isize false), .range 0 1)]
      (.ref .mut (.slice vsU8Ty))) = some .undefined :=
  rfl

/-- Guard `vec_index_range_dest`: the selected slice has the element type of
the `Vec`. -/
theorem refute_vec_index_range_dest :
    vrFault (execVecOpOutcome vsVecMem (.indexRange .shared)
      [vsVecRef, (.range (.int .isize false), .range 0 1)]
      (.ref .shared (.slice .bool))) = some .unsupported :=
  rfl

/-! ## `core::mem::take` -/

/-- Guard `vec_mem_take_default`: `core::mem::take` is refused at a type whose
`Default` is not modeled. -/
theorem refute_vec_mem_take_default :
    defaultOwnedValV2 (.box vsU8Ty) = .error .unsupported :=
  rfl

/-- Guard `vec_mem_take_enum_shape`: the default of a payload enum is modeled
only when the enum is shaped like `Option`. -/
theorem refute_vec_mem_take_enum_shape :
    defaultOwnedValV2 vrResultTy = .error .unsupported :=
  rfl

/-- Guard `vec_mem_take_type`: `.memTake ty` refuses a reference to another
type. -/
theorem refute_vec_mem_take_type :
    vrFault (execVecOpOutcome vsVecMem (.memTake vsU8Ty)
      [(.ref .mut (.int .i8 true), .ptr (vsPtr 2))] vsU8Ty) =
      some .unsupported :=
  rfl

/-- Guard `vec_mem_take_dest_type`: `.memTake ty` writes only a `ty`. -/
theorem refute_vec_mem_take_dest_type :
    vrFault (execVecOpOutcome vsVecMem (.memTake vsU8Ty)
      [(.ref .mut vsU8Ty, .ptr (vsPtr 2))] (.int .i8 true)) =
      some .unsupported :=
  rfl

/-! ## Panics -/

/-- Guard `vec_insert_owned_value`: when `Vec::insert` panics while it owns a
`Vec<u8>` with a buffer (allocation `4`), it is refused, since the model would
leave the buffer allocated. -/
theorem refute_vec_insert_owned_value :
    vrFault (execVecOpOutcome
      { nextAllocId := 5, allocations := vsBuf 4 [vsB 9] ::
          [vsVecHandle 1 2 1 1, vsVecHandle 2 3 1 1, vsBuf 3 [vsB 7]] } .insert
      [(.ref .mut (.vec vsVecU8Ty), .ptr (vsPtr 1)), vsUsize 2,
        (vsVecU8Ty, .vec (vsPtr 4) 1 1)] .unit) = some .unsupported :=
  rfl

/-- A `Vec<()>` with `len` elements in allocation `1`. -/
noncomputable def vrUnitsMem (len : UInt8) : MemoryState :=
  vsMem [{ vsVecHandle 1 2 0 0 with
    bytes := List.replicate 8 (vsB 0) ++ (vsB 1 :: List.replicate 7 (vsB 0)) ++
      List.replicate 8 (vsB len) }]

/-- Guard `vec_push_drop_overflow`: a `Vec` with `usize::MAX` values of size
zero is full. `.pushDrop` has no verdict then, and is the same as `push`
otherwise. -/
theorem refute_vec_push_drop_overflow :
    let args := [(.ref .mut (.vec .unit), .ptr (vsPtr 1)), (.unit, .unit)]
    vrPanics (evalVecPushOutcome (vrUnitsMem 255) .unit (vsPtr 1) .unit) = true ∧
      vrFault (execVecOpOutcome (vrUnitsMem 255) .pushDrop args .unit) =
        some .unsupported ∧
      (match execVecOpOutcome (vrUnitsMem 0) .pushDrop args .unit with
        | .ok .unit m => (match readVecFromRef m false .unit (vsPtr 1) with
          | .ok v => Nat.beq v.len.toNat 1
          | .error _ => false)
        | _ => false) = true :=
  ⟨rfl, rfl, rfl⟩

/-! ## Operand Types -/

/-- Guard `vec_insert_value_type`: the inserted value has the element type. -/
theorem refute_vec_insert_value_type :
    vrFault (execVecOpOutcome vsVecMem .insert
      [vsVecMut, vsUsize 1, (.int .i8 true, vsU8 5)] .unit) =
      some .unsupported :=
  rfl

/-- Guard `vec_push_drop_value_type`: the pushed value has the element type. -/
theorem refute_vec_push_drop_value_type :
    vrFault (execVecOpOutcome vsVecMem .pushDrop
      [vsVecMut, (.int .i8 true, vsU8 5)] .unit) = some .unsupported :=
  rfl

/-- Guard `vec_push_drop_path_elem`: a path element is moved by an operation of
its own, which checks the operand. -/
theorem refute_vec_push_drop_path_elem :
    let elem := MirTy.struct_ ⟨5, 24, 3, [0, 16]⟩
      [.opaqueHandle ⟨4, 16, 3, []⟩, .int .isize false]
    let path := Val.tuple
      [.bytes (List.replicate 16 (vsB 7)), .scalar ⟨.isize, false, 0⟩]
    let m := vsMem [vsVecHandle 1 2 1 0,
      { vsBuf 2 (List.replicate 24 .uninit) with alignLog2 := 3 }]
    vrFault (evalVecPushDropOutcome m elem (vsPtr 1) path) = none ∧
      vrFault (execVecOpOutcome m .pushDrop
        [(.ref .mut (.vec elem), .ptr (vsPtr 1)), (elem, path)] .unit) =
        some .unsupported :=
  ⟨rfl, rfl⟩

/-- Guard `vec_remove_dest_type`: the removed element has the element type. -/
theorem refute_vec_remove_dest_type :
    vrFault (execVecOpOutcome vsVecMem .remove [vsVecMut, vsUsize 1]
      (.int .i8 true)) = some .unsupported :=
  rfl

/-- Guard `vec_swap_remove_dest_type`: so does the one that `swap_remove`
returns. -/
theorem refute_vec_swap_remove_dest_type :
    vrFault (execVecOpOutcome vsVecMem .swapRemove [vsVecMut, vsUsize 1]
      (.int .i8 true)) = some .unsupported :=
  rfl

/-- Guard `vec_extend_vec_dest_type`: `.extendVec` returns only `()`. -/
theorem refute_vec_extend_vec_dest_type :
    vrFault (execVecOpOutcome vsTwoVecMem .extendVec
      [vsVecMut, (.ref .shared vsVecU8Ty, .ptr (vsPtr 3))] .bool) =
      some .unsupported :=
  rfl

/-- Guard `vec_extend_vec_source_type`: `.extendVec` refuses a `Vec` of other
elements. -/
theorem refute_vec_extend_vec_source_type :
    vrFault (execVecOpOutcome vsTwoVecMem .extendVec
      [vsVecMut, (.ref .shared (.vec (.int .i8 true)), .ptr (vsPtr 3))]
      .unit) = some .unsupported :=
  rfl

/-- Guard `vec_from_elem_type`: `.fromElem elem` refuses a value of another
type. -/
theorem refute_vec_from_elem_type :
    vrFault (execVecOpOutcome vsVecMem (.fromElem vsU8Ty true true)
      [(.int .i8 true, vsU8 5), vsUsize 1] vsVecU8Ty) =
      some .unsupported :=
  rfl

/-- Guard `vec_from_slice_type`: `.fromSlice elem` refuses a slice of another
element type. -/
theorem refute_vec_from_slice_type :
    vrFault (execVecOpOutcome vsVecMem (.fromSlice vsU8Ty true)
      [(.ref .shared (.slice (.int .i8 true)), .slicePtr (vsPtr 2) 1)]
      vsVecU8Ty) = some .unsupported :=
  rfl

/-- Guard `vec_from_elem_dest_type`: `.fromElem elem` returns only a `Vec` of
`elem`. -/
theorem refute_vec_from_elem_dest_type :
    vrFault (execVecOpOutcome vsVecMem (.fromElem vsU8Ty true true)
      [(vsU8Ty, vsU8 5), vsUsize 1] (.vec (.int .i8 true))) =
      some .unsupported :=
  rfl

/-- Guard `vec_from_slice_dest_type`: `.fromSlice elem` returns only a `Vec` of
`elem`. -/
theorem refute_vec_from_slice_dest_type :
    vrFault (execVecOpOutcome vsVecMem (.fromSlice vsU8Ty true)
      [(.ref .shared (.slice vsU8Ty), .slicePtr (vsPtr 2) 1)]
      (.vec (.int .i8 true))) = some .unsupported :=
  rfl

/-- Guard `vec_truncate_dest_type`: `.truncate` returns only `()`. -/
theorem refute_vec_truncate_dest_type :
    vrFault (execVecOpOutcome vsVecMem .truncate [vsVecMut, vsUsize 1]
      .bool) = some .unsupported :=
  rfl

/-- Guard `vec_clear_dest_type`: `.clear` returns only `()`. -/
theorem refute_vec_clear_dest_type :
    vrFault (execVecOpOutcome vsVecMem .clear [vsVecMut] .bool) =
      some .unsupported :=
  rfl

/-- Guard `vec_is_empty_dest_type`: `Vec::is_empty` writes only a `bool`. -/
theorem refute_vec_is_empty_dest_type :
    vrFault (execVecOpOutcome vsVecMem .isEmpty [vsVecRef] vsU8Ty) =
      some .unsupported :=
  rfl

end GuardMutation
