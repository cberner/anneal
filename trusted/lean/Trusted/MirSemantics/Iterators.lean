-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_semantics
module
prelude
public import Init.NotationExtra
public import Init.Data.Nat.Div.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Enum
public import Trusted.MirSemantics.Layout
public import Trusted.MirSemantics.Memory
public import Trusted.MirSemantics.Bytes
public import Trusted.MirSemantics.CoreContracts
public import Trusted.MirSemantics.AllocContracts
public import Trusted.MirSemantics.SliceSort

/-!
# Iterator Operations

The meaning of `CoreCallOp.iterator op` (`execIteratorOp`): the operations of
`core::slice::Iter`, `core::slice::IterMut`, `core::array::IntoIter`,
`alloc::vec::IntoIter`, and `alloc::vec::Drain` that have no constructor of
their own in `CoreCallOp`. The others, among them `Iterator::next` of a slice
iterator, are in `Trusted.MirSemantics.CoreContracts` (`execSliceIterator`).
Every citation of `library/` is to `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`.

Capture can expand adapter methods such as `Skip` from the library's
own MIR. A reversible range cursor uses dedicated operations instead.
`vecIntoIterRev` transfers the cursor and `nextRecordV2` advances the
appropriate end of the remaining interval.

Capture rejects projections into private iterator fields. For ordinary
iterator states, `bodyIteratorsOpaqueV2` also checks this in Lean. The
private range and page-bound cursors rely on the capture check.

- `Iter` and `IterMut` hold the slice that is left (`isSliceIteratorState`).
- `array::IntoIter` holds the indices of its next item and of the end of its
  items, and the array (`arrayIterItemsV2`).
- `vec::IntoIter` holds its `Vec` and the index of the next item
  (`vecIterItemV2`). In the two private 64-bit forms, a range cursor
  keeps its position next to the original buffer and a page-bound
  cursor transfers the whole vector to collection. Collection calls
  the mapper once per element.
- `Drain` holds the `Vec` that it drains and the indices of its items
  (`drainItemV2`).
-/

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

variable [ByteOrder]
variable [tp : TargetLayoutProfile]

/-- The number of items that the iterator `v` has left, or `none` if `v` is not
the private state of an iterator. `Windows` has other items than its state looks
like (`execIteratorOp`):

- `Iter`, `IterMut` (`library/core/src/slice/iter/macros.rs:219`):
  "let exact = len!(self);"
- `Enumerate`, over `Iter`, `IterMut`, or `ChunksExact`
  (`library/core/src/iter/adapters/enumerate.rs:88`): "self.iter.size_hint()"
- `Zip`, whose `len` and `index` start as the smaller size and 0
  (`library/core/src/iter/adapters/zip.rs:320`):
  "let len = self.len - self.index;"
- `ChunksExact` (`library/core/src/slice/iter.rs:1903`):
  "let n = self.v.len() / self.chunk_size;"
- `array::IntoIter` (`library/core/src/ops/index_range.rs:52`, for the range of
  the items that are left):
  "unsafe { crate::intrinsics::unchecked_sub(self.end, self.start) }"
- `vec::IntoIter` (`library/alloc/src/vec/into_iter.rs:277`):
  "unsafe { non_null!(self.end, T).offset_from_unsigned(self.ptr) }"
- `Drain` (`library/alloc/src/vec/drain.rs:160`): "self.iter.size_hint()" -/
noncomputable def iteratorItemsLeft : Val → Option Nat
  | .tuple [.slicePtr _ n] | .tuple [.slicePtr _ n, .scalar _] => some n.toNat
  | .tuple [.slicePtr _ a, .slicePtr _ b] => some (Nat.min a.toNat b.toNat)
  | .tuple [.slicePtr _ a, .slicePtr _ b, .slicePtr _ c] =>
    some (Nat.min (Nat.min a.toNat b.toNat) c.toNat)
  | .tuple [.slicePtr _ n, .scalar width, .unit]
  | .tuple [.slicePtr _ n, .scalar width, .scalar _] =>
    if Nat.beq width.bits.toNat 0 then none
    else some (Nat.div n.toNat width.bits.toNat)
  | .tuple [.scalar next, .scalar stop, .array _] =>
    some (stop.bits.toNat - next.bits.toNat)
  -- The private page-bound cursor transfers the entire buffer to
  -- collect. The reversible range cursor tracks both ends. As for the
  -- ordinary IntoIter below, stop represents end and next represents ptr.
  | .tuple [.vec _ _ stop] => some stop.toNat
  | .tuple [.vec _ _ stop, .scalar next] =>
    if Nat.ble next.bits.toNat stop.toNat then some (stop.toNat - next.bits.toNat)
    else none
  | .tuple [.vec _ _ stop, .scalar next, .array []] =>
    some (stop.toNat - next.bits.toNat)
  | .tuple [.ptr _, .scalar next, .scalar stop, .scalar _] =>
    some (stop.bits.toNat - next.bits.toNat)
  | _ => none

/-- Execute `size_hint`, which returns the number of items twice:

> "(exact, Some(exact))"
> (`library/core/src/slice/iter/macros.rs:220`,
> `library/alloc/src/vec/into_iter.rs:279`) -/
noncomputable def execSizeHint (m : MemoryState) (ty : MirTy) (p : PtrVal) :
    CoreCallOutcome :=
  match refValidInMem m .shared ty (.ptr p), p.allocId with
  | .error k, _ => .fault k
  | _, none => .fault .unsupported
  | .ok (), some aid =>
    match loadIndirectV2 m ty ⟨aid, p.offsetBytes.toNat⟩ with
    | .error k => .fault k
    | .ok none => .fault .unsupported
    | .ok (some v) =>
      if !refsValidInMem m ty v then .fault .unsupported
      else
        match iteratorItemsLeft v with
        | none => .fault .unsupported
        | some n =>
          .ok (.tuple [iteratorUsize n, .optionVal (some (iteratorUsize n))]) m

/-- Whether the slice that a cursor of type `ty` keeps is valid and overlaps
nothing else that the caller passes, as `sliceNextValue` requires. `v` is the
cursor that `p` points to. -/
noncomputable def sliceCursorValid (m : MemoryState) (ty : MirTy) (p : PtrVal)
    (v : Val) : Bool :=
  refsValidInMem m ty v &&
    spansPairwiseDisjoint (valueAccessSpansList m [.ref .mut ty, ty] [.ptr p, v])

/-- The last element and the slice before it:

> "if is_empty!(self) {
>      None
>  } else {
>      Some(self.next_back_unchecked())
>  }"
> (`library/core/src/slice/iter/macros.rs:444-448`) -/
noncomputable def sliceIteratorTakeBack (m : MemoryState) (elem : MirTy)
    (s : Val) : Except FaultKind (Option (Val × Val)) :=
  match s, layoutOfTyV2 elem with
  | .slicePtr p len, some lay =>
    match sliceIteratorStep len.toNat 1 with
    | none => .ok none
    | some remaining =>
      match ptrAddInMem m lay.size p remaining with
      | .error k => .error k
      | .ok last => .ok (some (.ptr last, .slicePtr p (UInt64.ofNat remaining)))
  | _, _ => .error .unsupported

/-- The slice after the first `n` elements, or the empty slice at its end:

> "if n >= len!(self) {
>      // This iterator is now empty.
>      if_zst!(mut self,
>          len => *len = 0,
>          end => self.ptr = *end,
>      );
>      return None;
>  }
>  // SAFETY: We are in bounds. `post_inc_start` does the right thing even for
>  // ZSTs.
>  unsafe {
>      self.post_inc_start(n);
>      Some(self.post_inc_start(1).$into_ref())
>  }"
> (`library/core/src/slice/iter/macros.rs:230-243`)

`nth` then takes the first element of this slice, if there is one. -/
noncomputable def sliceIteratorSkip (m : MemoryState) (elem : MirTy) (s : Val)
    (n : Nat) : Except FaultKind Val :=
  match s, layoutOfTyV2 elem with
  | .slicePtr p len, some lay =>
    let skipped := if Nat.ble len.toNat n then len.toNat else n
    match ptrAddInMem m lay.size p skipped with
    | .error k => .error k
    | .ok q => .ok (.slicePtr q (UInt64.ofNat (len.toNat - skipped)))
  | _, _ => .error .unsupported

/-- The item, if any, and the new cursor of `next_back` on the cursor `v`. -/
noncomputable def sliceNextBackValue (m : MemoryState) (elem : MirTy) (v : Val) :
    Except FaultKind (Val × Val) :=
  match v with
  | .tuple [s] =>
    match sliceIteratorTakeBack m elem s with
    | .error k => .error k
    | .ok none => .ok (.optionVal none, v)
    | .ok (some (x, front)) => .ok (.optionVal (some x), .tuple [front])
  | _ => .error .unsupported

/-- The item, if any, and the new cursor of `nth(n)` on the cursor `v`. -/
noncomputable def sliceNthValue (m : MemoryState) (elem : MirTy) (v : Val)
    (n : Nat) : Except FaultKind (Val × Val) :=
  match v with
  | .tuple [s] =>
    match sliceIteratorSkip m elem s n with
    | .error k => .error k
    | .ok rest =>
      match sliceIteratorTake m elem rest 1 false with
      | .error k => .error k
      | .ok none => .ok (.optionVal none, .tuple [rest])
      | .ok (some (x, tail)) => .ok (.optionVal (some x), .tuple [tail])
  | _ => .error .unsupported

/-- Replace the cursor that `p` points to by the result of `step`. Unlike
`execIteratorNext`, this also stores the cursor when `step` yields no item. -/
noncomputable def execIteratorUpdate (m : MemoryState) (ty : MirTy) (p : PtrVal)
    (step : Val → Except FaultKind (Val × Val)) :
    Except FaultKind (Val × MemoryState) :=
  match refValidInMem m .mut ty (.ptr p), layoutOfTyV2 ty with
  | .error k, _ => .error k
  | _, none => .error .unsupported
  | .ok (), some lay =>
    match loadMutSwapEndpointV2 m ty lay p with
    | .error k => .error k
    | .ok (none, _) => .error .unsupported
    | .ok (some place, v) =>
      match step v with
      | .error k => .error k
      | .ok (item, updated) =>
        match storeIndirectV2 m ty place updated with
        | .error k => .error k
        | .ok m1 => .ok (item, m1)

/-- Make the state of an iterator over the `n` elements `items` of an array
(`library/core/src/array/iter.rs:70-74`):

> "let data: [MaybeUninit<T>; N] = unsafe { transmute_unchecked(self) };
>  // SAFETY: The original array was entirely initialized and the alive
>  // range we're passing here represents that fact.
>  let inner =
>      unsafe { InnerSized::new_unchecked(IndexRange::zero_to(N), data) };
>  IntoIter { inner: ManuallyDrop::new(inner) }" -/
noncomputable def makeArrayIter (n : Nat) (items : List Val) : Val :=
  .tuple [iteratorUsize 0, iteratorUsize n, .array items]

/-- The item, if any, and the new state of `next` on the `array::IntoIter` `v`
(`library/core/src/array/iter/iter_inner.rs:212-220`):

> "self.alive.next().map(|idx| {
>  ...
>      unsafe { self.data.get_unchecked(idx).assume_init_read() }
>  })"

`alive` is the range of the items that are left
(`library/core/src/ops/index_range.rs:131-136`):

> "if self.len() > 0 {
>      // SAFETY: We just checked that the range is non-empty
>      unsafe { Some(self.next_unchecked()) }
>  } else {
>      None
>  }" -/
noncomputable def arrayIterNextValue (v : Val) : Except FaultKind (Val × Val) :=
  match v with
  | .tuple [.scalar next, .scalar stop, .array items] =>
    let i := next.bits.toNat
    if Nat.ble stop.bits.toNat i then .ok (.optionVal none, v)
    else
      match getElem? items i with
      | none => .error .unsupported
      | some item =>
        .ok (.optionVal (some item),
          .tuple [iteratorUsize (i + 1), .scalar stop, .array items])
  | _ => .error .unsupported

/-- Make the state of type `ty` for an `IntoIter` of the `Vec` `(p, cap, len)`:

> "let buf = me.buf.non_null();
>  let begin = buf.as_ptr();
>  let end = if T::IS_ZST {
>      begin.wrapping_byte_add(me.len())
>  } else {
>      begin.add(me.len()) as *const T
>  };
>  let cap = me.buf.capacity();
>  IntoIter { buf, phantom: PhantomData, cap, alloc, ptr: buf, end }"
> (`library/alloc/src/vec/mod.rs:3963-3971`)

The library counts zero-sized items in the address of `end`, which has no
counterpart here. It reads no item, so it does no harm if an item is not valid.
But `begin.add(me.len())` is undefined behavior if the buffer is freed or
shorter than the length. `vecValidInMem` does not tell the two apart, so there
is no verdict about any `Vec` that it rejects. -/
noncomputable def makeVecIter (m : MemoryState) (ty elem : MirTy) (p : PtrVal)
    (cap len : UInt64) : CoreCallOutcome :=
  match ty, layoutOfTyV2 elem with
  | .struct_ _ [.vec slot, _, _], some lay =>
    match layoutOfTyV2 slot with
    | none => .fault .unsupported
    | some slotLay =>
      if Nat.beq lay.size 0 || !Nat.beq slotLay.size lay.size ||
          !Nat.beq slotLay.alignLog2 lay.alignLog2 then
        .fault .unsupported
      else
        match vecValidInMem m true ⟨elem, p, cap, len⟩ with
        | .error _ => .fault .unsupported
        | .ok () => .ok (.tuple [.vec p cap len, iteratorUsize 0, .array []]) m
  | _, _ => .fault .unsupported

/-- Move item `i` out of the buffer at `p`, whose items have the layout `lay`.
The item takes everything that it owns with it, so it must be a valid value
whose own buffers are apart from this one. Its bytes stay behind, and no later
operation reads them.

Bytes without a value are undefined behavior, because "`ptr.read()`" makes a
value of them. So far, no captured program has such items in a `Vec`. That takes
`Vec::set_len`, which has no contract. An item that has a value may own a buffer
that is not valid. That is undefined behavior if the item is a `Box`, which must
not dangle, and none if it is a `Vec`. There is no verdict about either. -/
noncomputable def takeVecItem (m : MemoryState) (elem : MirTy)
    (lay : LayoutData) (p : PtrVal) (i : Nat) : Except FaultKind Val :=
  match p.allocId with
  | none => .error .unsupported
  | some aid =>
    match loadIndirectV2 m elem ⟨aid, p.offsetBytes.toNat + i * lay.size⟩ with
    | .error k => .error k
    | .ok none => .error .undefined
    | .ok (some item) =>
      match recOwnedValidFromV2 m true [aid] elem item with
      | .error _ => .error .unsupported
      | .ok () => .ok item

/-- The item, if any, and the new state of `next` on the `IntoIter` `v`:

> "if self.ptr == non_null!(self.end, T) {
>      return None;
>  }
>  let old = self.ptr;
>  self.ptr = unsafe { old.add(1) };
>  old
>  ...
>  Some(unsafe { ptr.read() })"
> (`library/alloc/src/vec/into_iter.rs:261-269`) -/
noncomputable def vecIterNextValue (m : MemoryState) (elem : MirTy) (v : Val) :
    Except FaultKind (Val × Val) :=
  match v, layoutOfTyV2 elem with
  | .tuple [.vec p cap stop, .scalar next, .array []], some lay =>
    let i := next.bits.toNat
    if Nat.ble stop.toNat i then .ok (.optionVal none, v)
    else
      match takeVecItem m elem lay p i with
      | .error k => .error k
      | .ok item =>
        .ok (.optionVal (some item),
          .tuple [.vec p cap stop, iteratorUsize (i + 1), .array []])
  | _, _ => .error .unsupported

/-- Shorten the `Vec` at `self` and make the state of a `Drain` of its elements
`first..stop` (`library/alloc/src/vec/mod.rs:2996-3009`):

> "let len = self.len();
>  let Range { start, end } = slice::range(range, ..len);
>
>  unsafe {
>      // set self.vec length's to start, to be safe in case Drain is leaked
>      self.set_len(start);
>      let range_slice =
>          slice::from_raw_parts(self.as_ptr().add(start), end - start);
>      Drain {
>          tail_start: end,
>          tail_len: len - end,
>          iter: range_slice.iter(),
>          vec: NonNull::from(self),
>      }
>  }"

`slice::range` panics if the range does not lie in the `Vec`
(`library/core/src/slice/index.rs:1020,1031`):

> "ops::Bound::Excluded(end) if end > len => slice_index_fail(0, end, len),
>  ...
>  ops::Bound::Included(start) if start > end =>
>      slice_index_fail(start, end, len)," -/
noncomputable def makeDrain (m : MemoryState) (elem : MirTy) (self : PtrVal)
    (first stop : UInt64) : CoreCallOutcome :=
  match readVecFromRef m true elem self, layoutOfTyV2 elem with
  | .error k, _ => .fault k
  | _, none => .fault .unsupported
  | .ok vec, some lay =>
    if Nat.beq lay.size 0 then .fault .unsupported
    else if !Nat.ble first.toNat stop.toNat ||
        !Nat.ble stop.toNat vec.len.toNat then
      .panicked
    else
      match writeVecToRef m self { vec with len := first } with
      | .error k => .fault k
      | .ok m1 =>
        .ok (.tuple [.ptr self, iteratorUsize first.toNat,
          iteratorUsize stop.toNat,
          iteratorUsize (vec.len.toNat - stop.toNat)]) m1

/-- The item, if any, and the new state of `next` on the `Drain` `v`:

> "self.iter.next().map(|elt| unsafe { ptr::read(elt as *const _) })"
> (`library/alloc/src/vec/drain.rs:156`) -/
noncomputable def drainNextValue (m : MemoryState) (elem : MirTy) (v : Val) :
    Except FaultKind (Val × Val) :=
  match v, layoutOfTyV2 elem with
  | .tuple [.ptr self, .scalar next, .scalar stop, .scalar tail], some lay =>
    let i := next.bits.toNat
    if Nat.ble stop.bits.toNat i then .ok (.optionVal none, v)
    else
      match readVecFromRef m true elem self with
      | .error k => .error k
      | .ok vec =>
        match takeVecItem m elem lay vec.ptr i with
        | .error k => .error k
        | .ok item =>
          .ok (.optionVal (some item),
            .tuple [.ptr self, iteratorUsize (i + 1), .scalar stop,
              .scalar tail])
  | _, _ => .error .unsupported

/-- Execute `Drop::drop` of the `Drain` `v`. It drops the items that are left,
and then the guard gives the `Vec` its last elements back
(`library/alloc/src/vec/drain.rs:180,184-191,215-216,218-220,235-236`):

> "if self.0.tail_len > 0 {
>  ...
>  let start = source_vec.len();
>  let tail = self.0.tail_start;
>  if tail != start {
>      let src = source_vec.as_ptr().add(tail);
>      let dst = source_vec.as_mut_ptr().add(start);
>      ptr::copy(src, dst, self.0.tail_len);
>  }
>  source_vec.set_len(start + self.0.tail_len);
>  ...
>  // ensure elements are moved back into their appropriate places, even when
>  // drop_in_place panics
>  let _guard = DropGuard(self);
>
>  if drop_len == 0 {
>      return;
>  }
>  ...
>  let to_drop =
>      ptr::slice_from_raw_parts_mut(vec_ptr.add(drop_offset), drop_len);
>  ptr::drop_in_place(to_drop);"

With no items and no last elements, neither touches the buffer, which a `Vec`
without capacity does not have. Last elements that already have their place are
copied onto themselves here, which changes nothing. -/
noncomputable def execDrainDrop (m : MemoryState) (elem : MirTy) (v : Val) :
    Except FaultKind MemoryState :=
  match v, layoutOfTyV2 elem with
  | .tuple [.ptr self, .scalar next, .scalar stop, .scalar tail], some lay =>
    match readVecFromRef m true elem self with
    | .error k => .error k
    | .ok vec =>
      match vec.ptr.allocId with
      | none =>
        if Nat.ble stop.bits.toNat next.bits.toNat &&
            Nat.beq tail.bits.toNat 0 then
          .ok m
        else
          .error .unsupported
      | some aid =>
        let element := fun i => vec.ptr.offsetBytes.toNat + i * lay.size
        let i := next.bits.toNat
        let left := stop.bits.toNat - i
        match dropOwnedElemsV2 (fun m' v' => dropGlueV2 m' elem v') m elem lay
            { vec.ptr with offsetBytes := UInt64.ofNat (element i) } left with
        | .error k => .error k
        | .ok m1 =>
          if Nat.beq tail.bits.toNat 0 then .ok m1
          else
            let bytes := tail.bits.toNat * lay.size
            match readBytes m1 ⟨aid, element stop.bits.toNat⟩ bytes
                lay.alignLog2 with
            | .error k => .error k
            | .ok bs =>
              match writeBytes m1 ⟨aid, element vec.len.toNat⟩ lay.alignLog2
                  bs with
              | .error k => .error k
              | .ok m2 =>
                writeVecToRef m2 self
                  { vec with
                    len := UInt64.ofNat (vec.len.toNat + tail.bits.toNat) }
  | _, _ => .error .unsupported

/-- The value `item : Option<elem>` as one of type `ty`, which is
`MirTy.option elem` or a payload enum of that shape (`adtOptionShapeV2`).

"`ptr.read()`" makes a typed copy of the item, as `decodeValV2` does. -/
noncomputable def optionItemV2 (ty elem : MirTy) (item : Val) :
    Except FaultKind Val :=
  match ty, item with
  | .option t, _ => if MirTy.beq t elem then .ok item else .error .unsupported
  | .adtEnum _ vs, .optionVal x =>
    if !adtOptionShapeV2 elem vs || optionTyIsNativeV2 elem then
      .error .unsupported
    else
      match x with
      | none => .ok (.adtVal 0 (.tuple []))
      | some x => .ok (.adtVal 1 (.tuple [x]))
  | _, _ => .error .unsupported

/-- Execute `CoreCallOp.iterator op`. -/
noncomputable def execIteratorOp (m : MemoryState) (op : IteratorOp)
    (args : List (MirTy × Val)) (dstTy : MirTy) : CoreCallOutcome :=
  match op, args with
  | .sizeHint, [(.ref .shared ty, .ptr p)] =>
    match dstTy with
    -- Capture represents `(usize, Option<usize>)`, like every tuple of owned
    -- data, as a struct with the layout of `rustc`.
    | .struct_ _ [.int .isize false, .option (.int .isize false)] =>
      match ty with
      | .struct_ _ [.vec _] =>
        if !Nat.beq tp.ptrBytes 8 || !isBoundCursorV2 ty then .fault .unsupported
        else execSizeHint m ty p
      | .struct_ _ [.vec e, .int .isize false] =>
        if !Nat.beq tp.ptrBytes 8 || !(isRecordIntoIter ty && isRangePairV2 e) then
          .fault .unsupported
        else execSizeHint m ty p
      -- A `Windows` has "self.v.len() - self.size.get() + 1" items left
      -- (`library/core/src/slice/iter.rs:1369`), which `iteratorItemsLeft` does
      -- not say.
      | .struct_ _ [_, .nonZero _ _] => .fault .unsupported
      | _ =>
        if !isIteratorStateV2 ty then .fault .unsupported
        else execSizeHint m ty p
    | _ => .fault .unsupported
  | .sliceNextBack, [(.ref .mut (.struct_ l [.ref mu (.slice elem)]), .ptr p)] =>
    let ty : MirTy := .struct_ l [.ref mu (.slice elem)]
    if !isSliceIteratorState ty || !MirTy.beq dstTy (.option (.ref mu elem)) then
      .fault .unsupported
    else
      CoreCallOutcome.ofExcept
        (execIteratorNext m ty p
          (fun v =>
            if sliceCursorValid m ty p v then sliceNextBackValue m elem v
            else .error .unsupported)
          (storeIndirectV2 m ty))
  | .sliceNth, [(.ref .mut (.struct_ l [.ref mu (.slice elem)]), .ptr p),
      (.int .isize false, .scalar n)] =>
    let ty : MirTy := .struct_ l [.ref mu (.slice elem)]
    if !isSliceIteratorState ty || !MirTy.beq dstTy (.option (.ref mu elem)) then
      .fault .unsupported
    else
      CoreCallOutcome.ofExcept
        (execIteratorUpdate m ty p
          (fun v =>
            if sliceCursorValid m ty p v then
              sliceNthValue m elem v n.bits.toNat
            else .error .unsupported))
  | .arrayIntoIter, [(.array elem n, .array items)] =>
    match arrayIterItemsV2 dstTy with
    | none => .fault .unsupported
    | some (item, len) =>
      if !MirTy.beq item elem || !Nat.beq len n then .fault .unsupported
      else .ok (makeArrayIter n items) m
  | .arrayNext, [(.ref .mut ty, .ptr p)] =>
    match arrayIterItemsV2 ty with
    | none => .fault .unsupported
    | some (elem, _) =>
      match execIteratorNext m ty p arrayIterNextValue (storeIndirectV2 m ty) with
      | .error k => .fault k
      | .ok (item, m1) =>
        match optionItemV2 dstTy elem item with
        | .error k => .fault k
        | .ok v => .ok v m1
  | .vecIntoIter, [(.vec elem, .vec p cap len)] =>
    match vecIterItemV2 dstTy with
    | none => .fault .unsupported
    | some item =>
      if !MirTy.beq item elem then .fault .unsupported
      else makeVecIter m dstTy elem p cap len
  | .vecNext, [(.ref .mut ty, .ptr p)] =>
    match vecIterItemV2 ty with
    | none => .fault .unsupported
    | some elem =>
      match execIteratorNext m ty p (vecIterNextValue m elem)
          (storeIndirectV2 m ty) with
      | .error k => .fault k
      | .ok (item, m1) =>
        match optionItemV2 dstTy elem item with
        | .error k => .fault k
        | .ok v => .ok v m1
  | .vecDrain, [(.ref .mut (.vec elem), .ptr self),
      (.range (.int .isize false), .range first stop)] =>
    match drainItemV2 dstTy with
    | none => .fault .unsupported
    | some item =>
      if !MirTy.beq item elem then .fault .unsupported
      else makeDrain m elem self first stop
  | .drainNext, [(.ref .mut ty, .ptr p)] =>
    match drainItemV2 ty with
    | none => .fault .unsupported
    | some elem =>
      match execIteratorNext m ty p (drainNextValue m elem)
          (storeIndirectV2 m ty) with
      | .error k => .fault k
      | .ok (item, m1) =>
        match optionItemV2 dstTy elem item with
        | .error k => .fault k
        | .ok v => .ok v m1
  | .drainDrop, [(.ref .mut ty, .ptr p)] =>
    match drainItemV2 ty, dstTy with
    | some elem, .unit =>
      match refValidInMem m .mut ty (.ptr p), layoutOfTyV2 ty with
      | .error k, _ => .fault k
      | _, none => .fault .unsupported
      | .ok (), some lay =>
        match loadMutSwapEndpointV2 m ty lay p with
        | .error k => .fault k
        | .ok (_, v) => unitOutcomeOfExcept (execDrainDrop m elem v)
    | _, _ => .fault .unsupported
  | _, _ => .fault .unsupported

end Trusted.MirSemantics

end
