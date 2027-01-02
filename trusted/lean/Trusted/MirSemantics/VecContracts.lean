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
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Enum
public import Trusted.MirSemantics.Layout
public import Trusted.MirSemantics.Memory
public import Trusted.MirSemantics.Bytes
public import Trusted.MirSemantics.CoreContracts
public import Trusted.MirSemantics.AllocContracts
public import Trusted.MirSemantics.StructuralContracts

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

variable [ByteOrder]
variable [tp : TargetLayoutProfile]

/-!
# `Vec` Element Contracts (`Trusted.MirSemantics.VecContracts`)

Contracts of the family `VecOp`: the operations that clone, move, or drop the
elements of a `Vec`, on top of the buffer contracts of `AllocContracts`. As
there, every `library/` citation is `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`, allocation never fails, a capacity
overflow or a failed bounds check is a panic (`CoreCallOutcome.panicked`), and
undefined behavior is `.undefined`.
-/

/-! ## Creating a `Vec` of Clones -/

/-- `<[T]>::to_vec(&self) -> Vec<T>`, which is `self.to_vec_in(Global)`
(`cloneBufV2`), and `<Vec<T> as From<&[T]>>::from(s)`
(`library/alloc/src/vec/mod.rs:4354-4356`):

> "fn from(s: &[T]) -> Vec<T> {
>     s.to_vec()
> }"

`with_capacity_in(s.len())` cannot overflow, because a valid slice spans at
most `isize::MAX` bytes. -/
noncomputable def evalSliceToVec (m : MemoryState) (elem : MirTy)
    (copies : Bool) (p : PtrVal) (len : UInt64) :
    Except FaultKind (Val × MemoryState) :=
  if !isOwnedDataTyV2 elem then
    .error .unsupported
  else
    match refValidInMem m .shared (.slice elem) (.slicePtr p len),
        layoutOfTyV2 elem with
    | .error k, _ => .error k
    | _, none => .error .unsupported
    | .ok (), some lay =>
      match cloneBufV2 copies (fun m' v' => cloneValV2 copies m' elem v') m elem
          lay p len.toNat with
      | .error k => .error k
      | .ok (p1, m1) => .ok (exactVecV2 lay p1 len.toNat, m1)

/-- Whether every byte of `bytes` that has a value is zero. -/
noncomputable def isZeroBytesV2 : List AllocByte → Bool
  | [] => true
  | .uninit :: bytes => isZeroBytesV2 bytes
  | .init byte none :: bytes => Nat.beq byte.toNat 0 && isZeroBytesV2 bytes
  | .init _ (some _) :: _ => false

/-- `alloc::vec::from_elem::<T>(elem: T, n: usize) -> Vec<T>`, which
`vec![x; n]` expands to. The generic implementation is
(`library/alloc/src/vec/spec_from_elem.rs:14-16`):

> "let mut v = Vec::with_capacity_in(n, alloc);
> v.extend_with(n, elem);
> v"

with `extend_with` (`library/alloc/src/vec/mod.rs:3666-3677`):

> "for _ in 1..n {
>     ptr::write(ptr, value.clone());
> ...
> if n > 0 {
>     // We can write the last element directly without cloning needlessly
>     ptr::write(ptr, value);"

So the last element is `value` itself and the ones before it are clones of it.
For `n = 0`, `value` is dropped.

The specializations for `u8`, `i8`, and `()` allocate the same capacity and
store the same elements. So does the one for types with an `IsZero` impl, such
as numbers, and tuples and arrays of them, but it also gives the padding of a
zero `value` a value (`library/alloc/src/vec/spec_from_elem.rs:23-25`):

> "if elem.is_zero() {
>     return Vec { buf: RawVec::with_capacity_zeroed_in(n, alloc), len: n };
> }"

`zeroes` says whether `T` has an `is_zero` that holds for a value whose bytes
are zero wherever they have a value. Some impls never hold, such as the one for
arrays of more than 16 numbers, so capture finds this out.

A capacity overflow panics, as in `evalVecWithCapacityOutcome`. -/
noncomputable def evalVecFromElemOutcome (m : MemoryState) (elem : MirTy)
    (copies zeroes : Bool) (value : Val) (n : UInt64) : CoreCallOutcome :=
  if !isOwnedDataTyV2 elem || !checkValV2 value elem then
    .fault .unsupported
  else
    match layoutOfTyV2 elem with
    | none => .fault .unsupported
    | some lay =>
      let totalBytes := n.toNat * lay.size
      if !Nat.blt totalBytes isizeMaxBytes then
        panicOwningV2 elem value
      else if Nat.beq n.toNat 0 then
        match dropGlueV2 m elem value with
        | .error k => .fault k
        | .ok m1 => .ok (exactVecV2 lay (danglingAligned lay.alignLog2) 0) m1
      else if Nat.beq totalBytes 0 then
        .ok (exactVecV2 lay (danglingAligned lay.alignLog2) n.toNat) m
      else
        let (m1, p) := allocHeapBuffer m totalBytes lay.alignLog2
        match cloneValsV2 (fun m' v' => cloneValV2 copies m' elem v') m1
            (List.replicate (n.toNat - 1) value) with
        | .error k => .fault k
        | .ok (vs, m2) =>
          match encodeValListWith (encodeValV2 profileV2TargetEndian elem)
              (vs ++ [value]) with
          | .error k => .fault k
          | .ok bytes =>
            let bytes := if zeroes && isZeroBytesV2 bytes then
              List.replicate totalBytes (.init 0 none) else bytes
            match writeBufBytesV2 m2 lay p 0 bytes with
            | .error k => .fault k
            | .ok m3 => .ok (exactVecV2 lay p n.toNat) m3

/-! ## Removing Elements -/

/-- Read element `idx` of the buffer of `elem` values at `ptr`, as `ptr::read`
does. A zero-sized element has no bytes to read. -/
noncomputable def readBufElemV2 (m : MemoryState) (elem : MirTy)
    (lay : LayoutData) (ptr : PtrVal) (idx : Nat) : Except FaultKind Val :=
  let loaded : Except FaultKind (Option Val) :=
    if Nat.beq lay.size 0 then
      decodeValV2 profileV2TargetEndian elem []
    else
      match ptr.allocId with
      | none => .error .undefined
      | some aid =>
        loadIndirectV2 m elem ⟨aid, ptr.offsetBytes.toNat + idx * lay.size⟩
  match loaded with
  | .error k => .error k
  | .ok none => .error .undefined
  | .ok (some v) => .ok v

/-- The value of type `ty` that `Option<inner>` holding `v` is, in either of
the two representations capture uses for `Option` (`adtOptionShapeV2`). -/
noncomputable def optionOfV2 (inner ty : MirTy) (v : Option Val) :
    Except FaultKind Val :=
  match ty with
  | .option t =>
    if MirTy.beq t inner then .ok (.optionVal v) else .error .unsupported
  | .adtEnum _ vs =>
    if adtOptionShapeV2 inner vs then
      .ok (match v with
        | none => .adtVal 0 (.tuple [])
        | some x => .adtVal 1 (.tuple [x]))
    else
      .error .unsupported
  | _ => .error .unsupported

/-- `Vec::<T>::is_empty(&self) -> bool`
(`library/alloc/src/vec/mod.rs:3085-3087`):

> "pub const fn is_empty(&self) -> bool {
>     self.len() == 0
> }" -/
noncomputable def evalVecIsEmpty (m : MemoryState) (elem : MirTy)
    (selfPtr : PtrVal) : Except FaultKind Val :=
  match readVecFromRef m false elem selfPtr with
  | .error k => .error k
  | .ok v => .ok (.bool (Nat.beq v.len.toNat 0))

/-- `Vec::<T>::truncate(&mut self, len: usize)`
(`library/alloc/src/vec/mod.rs:1829-1835`):

> "if len > self.len {
>     return;
> }
> let remaining_len = self.len - len;
> let s = ptr::slice_from_raw_parts_mut(self.as_mut_ptr().add(len),
> remaining_len);
> self.len = len;
> ptr::drop_in_place(s);"

(One line is wrapped here.) The dropped elements run their drop glue first to
last, and the buffer keeps its capacity and its bytes. `Vec::clear`
(`:3033-3044`) does the same with `len = 0`:

> "let elems: *mut [T] = self.as_mut_slice();
> ...
> unsafe {
>     self.len = 0;
>     ptr::drop_in_place(elems);
> }" -/
noncomputable def evalVecTruncate (m : MemoryState) (elem : MirTy)
    (selfPtr : PtrVal) (newLen : UInt64) : Except FaultKind MemoryState :=
  match readVecFromRef m true elem selfPtr, layoutOfTyV2 elem with
  | .error k, _ => .error k
  | _, none => .error .unsupported
  | .ok v, some lay =>
    if Nat.ble v.len.toNat newLen.toNat then
      .ok m
    else
      match writeVecToRef m selfPtr { v with len := newLen },
          ptrAdvanceElem m lay.size v.ptr newLen.toNat with
      | .error k, _ => .error k
      | _, .error k => .error k
      | .ok m1, .ok tail =>
        dropOwnedElemsV2 (fun m' v' => dropGlueV2 m' elem v') m1 elem lay tail
          (v.len.toNat - newLen.toNat)

/-- `Vec::<T>::pop(&mut self) -> Option<T>`
(`library/alloc/src/vec/mod.rs:2850-2859`):

> "if self.len == 0 {
>     None
> } else {
>     unsafe {
>         self.len -= 1;
>         core::hint::assert_unchecked(self.len < self.capacity());
>         Some(ptr::read(self.as_ptr().add(self.len())))
>     }
> }"

The buffer keeps its capacity and its bytes. `readVecFromRef` checks
`len <= cap`. -/
noncomputable def evalVecPop (m : MemoryState) (elem dstTy : MirTy)
    (selfPtr : PtrVal) : Except FaultKind (Val × MemoryState) :=
  match readVecFromRef m true elem selfPtr, layoutOfTyV2 elem with
  | .error k, _ => .error k
  | _, none => .error .unsupported
  | .ok v, some lay =>
    if Nat.beq v.len.toNat 0 then
      match optionOfV2 elem dstTy none with
      | .error k => .error k
      | .ok res => .ok (res, m)
    else
      let newLen := v.len.toNat - 1
      match readBufElemV2 m elem lay v.ptr newLen,
          writeVecToRef m selfPtr { v with len := UInt64.ofNat newLen } with
      | .error k, _ => .error k
      | _, .error k => .error k
      | .ok x, .ok m1 =>
        match optionOfV2 elem dstTy (some x) with
        | .error k => .error k
        | .ok res => .ok (res, m1)

/-- `Vec::<T>::insert(&mut self, index: usize, element: T)`, which calls
`insert_mut` (`library/alloc/src/vec/mod.rs:2346-2373`):

> "let len = self.len();
> if index > len {
>     assert_failed(index, len);
> }
> ...
> if len == self.buf.capacity() {
>     self.buf.grow_one();
> }
> ...
>     let p = self.as_mut_ptr().add(index);
>     {
>         if index < len {
> ...
>             ptr::copy(p, p.add(1), len - index);
>         }
> ...
>         ptr::write(p, element);
>     }
>     self.set_len(len + 1);"

Copying the elements from `index` on up by one and then writing `element` at
`index` leaves the bytes of `element` followed by the old bytes, which the
model writes at once. -/
noncomputable def evalVecInsertOutcome (m : MemoryState) (elem : MirTy)
    (selfPtr : PtrVal) (idx : UInt64) (value : Val) : CoreCallOutcome :=
  if !checkValV2 value elem then
    .fault .unsupported
  else
    match readVecFromRef m true elem selfPtr, layoutOfTyV2 elem,
        encodeValV2 profileV2TargetEndian elem value with
    | .error k, _, _ => .fault k
    | _, none, _ => .fault .unsupported
    | _, _, .error k => .fault k
    | .ok v, some lay, .ok valBytes =>
      let newLen := v.len.toNat + 1
      if !Nat.ble idx.toNat v.len.toNat then
        panicOwningV2 elem value
      else
        match ensureVecCapacityOutcome m lay v newLen with
        | none => panicOwningV2 elem value
        | some (.error k) => .fault k
        | some (.ok (m1, v1)) =>
          match readBufBytesV2 m1 lay v1.ptr idx.toNat
              (v1.len.toNat - idx.toNat) with
          | .error k => .fault k
          | .ok tail =>
            match writeBufBytesV2 m1 lay v1.ptr idx.toNat (valBytes ++ tail)
            with
            | .error k => .fault k
            | .ok m2 =>
              unitOutcomeOfExcept (writeVecToRef m2 selfPtr
                { v1 with len := UInt64.ofNat newLen })

/-- `Vec::<T>::push(&mut self, value: T)` for a `T` whose drop glue the model
does not run. The call is the same as for any other type
(`evalVecPushOutcome`), unless it panics because the `Vec` cannot grow. Then it
drops `value`, which the model cannot follow, so it is `.unsupported`. -/
noncomputable def evalVecPushDropOutcome (m : MemoryState) (elem : MirTy)
    (selfPtr : PtrVal) (value : Val) : CoreCallOutcome :=
  match evalVecPushOutcome m elem selfPtr value with
  | .panicked => .fault .unsupported
  | other => other

/-- Take element `idx` out of a `Vec` and close the gap: with all elements after
it, or only with the last one if `swap`.

`Vec::<T>::remove(&mut self, index: usize) -> T`
(`library/alloc/src/vec/mod.rs:2410-2413,2439-2457`):

> "match self.try_remove(index) {
>     Some(elem) => elem,
>     None => assert_failed(index, self.len()),
> }"

> "if index >= len {
>     return None;
> }
> ...
>         let ptr = self.as_mut_ptr().add(index);
> ...
>         ret = ptr::read(ptr);
> ...
>         ptr::copy(ptr.add(1), ptr, len - index - 1);
>     }
>     self.set_len(len - 1);
>     Some(ret)"

`Vec::<T>::swap_remove(&mut self, index: usize) -> T` (`:2265-2277`):

> "let len = self.len();
> if index >= len {
>     assert_failed(index, len);
> }
> ...
>     let value = ptr::read(self.as_ptr().add(index));
>     let base_ptr = self.as_mut_ptr();
>     ptr::copy(base_ptr.add(len - 1), base_ptr.add(index), 1);
>     self.set_len(len - 1);
>     value"

The buffer keeps its capacity, and the slot after the new last element keeps
its bytes. -/
noncomputable def evalVecRemoveOutcome (m : MemoryState) (elem : MirTy)
    (selfPtr : PtrVal) (idx : UInt64) (swap : Bool) : CoreCallOutcome :=
  match readVecFromRef m true elem selfPtr, layoutOfTyV2 elem with
  | .error k, _ => .fault k
  | _, none => .fault .unsupported
  | .ok v, some lay =>
    if !Nat.blt idx.toNat v.len.toNat then
      .panicked
    else
      let last := v.len.toNat - 1
      let src := if swap then last else idx.toNat + 1
      match readBufElemV2 m elem lay v.ptr idx.toNat,
          readBufBytesV2 m lay v.ptr src (v.len.toNat - src) with
      | .error k, _ => .fault k
      | _, .error k => .fault k
      | .ok x, .ok moved =>
        match writeBufBytesV2 m lay v.ptr idx.toNat moved with
        | .error k => .fault k
        | .ok m1 =>
          match writeVecToRef m1 selfPtr
              { v with len := UInt64.ofNat last } with
          | .error k => .fault k
          | .ok m2 => .ok x m2

/-! ## Extending a `Vec` by Another -/

/-- `<Vec<T> as Extend<&T>>::extend::<&Vec<T>>(&mut self, iter: &Vec<T>)`
(`library/alloc/src/vec/mod.rs:4234-4236,3981-3983`):

> "fn extend<I: IntoIterator<Item = &'a T>>(&mut self, iter: I) {
>     self.spec_extend(iter.into_iter())
> }"

> "fn into_iter(self) -> Self::IntoIter {
>     self.iter()
> }"

`self.iter()` is an iterator over the slice of the elements, from which
`spec_extend` appends the same as `extend_from_slice` does
(`evalVecExtendFromSliceOutcome`, for the element types that it admits). The
call writes to the first `Vec` while it holds the reference to the second, so
the two must not overlap. If they do, the call is `.unsupported` and not
undefined, because this machine does not model the rules for references. -/
noncomputable def evalVecExtendVecOutcome (m : MemoryState) (elem : MirTy)
    (selfPtr srcPtr : PtrVal) : CoreCallOutcome :=
  let refTys : List MirTy := [.ref .mut (.vec elem), .ref .shared (.vec elem)]
  if !spansPairwiseDisjoint
      (valueAccessSpansList m refTys [.ptr selfPtr, .ptr srcPtr]) then
    .fault .unsupported
  else
    match readVecFromRef m false elem srcPtr with
    | .error k => .fault k
    | .ok src => evalVecExtendFromSliceOutcome m elem selfPtr src.ptr src.len

/-! ## Indexing a `Vec` by a Range -/

/-- The bounds that indexing a slice of `len` elements by the range `v : ty`
selects, or `none` when it panics (`library/core/src/slice/index.rs`, the
`SliceIndex::index` impls of `Range`, `RangeFrom`, `RangeTo`, `RangeFull`,
`RangeInclusive`, and `RangeToInclusive` of `usize`). `Range` checks
(`:435-458`):

> "if let Some(new_len) = usize::checked_sub(self.end, self.start)
>     && self.end <= slice.len()"

`RangeTo { end }` is `(0..self.end).index(slice)` (`:528-530`), `RangeFrom`
panics "if self.start > slice.len()" (`:567-576`), and `RangeFull` is the whole
slice. `RangeInclusive`, whose fields are `start`, `end`, and `exhausted`, is
(`:696-706`):

> "if end < len {
>     end = end + 1;
>     start = if exhausted { end } else { start };
>     if let Some(new_len) = usize::checked_sub(end, start) {"

and `RangeToInclusive { end }` is `(0..=self.end).index(slice)`. Capture uses
the struct types only for these ranges. Nothing here checks that
(FIXME(#222)). -/
noncomputable def sliceRangeBoundsV2 (len : Nat) (ty : MirTy) (v : Val) :
    Except FaultKind (Option (Nat × Nat)) :=
  let checked (lo hi : Nat) : Option (Nat × Nat) :=
    if Nat.ble lo hi && Nat.ble hi len then some (lo, hi) else none
  match ty, v with
  | .range (.int .isize false), .range lo hi =>
    .ok (checked lo.toNat hi.toNat)
  | .rangeFrom (.int .isize false), .rangeFrom lo => .ok (checked lo.toNat len)
  | .rangeTo (.int .isize false), .rangeTo hi => .ok (checked 0 hi.toNat)
  | .struct_ _ [.int .isize false, .int .isize false, .bool],
      .tuple [.scalar lo, .scalar hi, .bool exhausted] =>
    let stop := hi.bits.toNat + 1
    .ok (if Nat.blt hi.bits.toNat len then
      checked (if exhausted then stop else lo.bits.toNat) stop else none)
  | .struct_ _ [.int .isize false], .tuple [.scalar hi] =>
    .ok (if Nat.blt hi.bits.toNat len then
      checked 0 (hi.bits.toNat + 1) else none)
  | .struct_ _ [], .tuple [] => .ok (some (0, len))
  | _, _ => .error .unsupported

/-- `<Vec<T> as Index<R>>::index` and `IndexMut::index_mut` for a range `R`
(`library/alloc/src/vec/mod.rs:3866-3881`), which index the slice of the first
`len` elements:

> "fn index(&self, index: I) -> &Self::Output {
>     Index::index(&**self, index)
> }" -/
noncomputable def evalVecIndexRangeOutcome (m : MemoryState)
    (reqMut : Mutability) (elem : MirTy) (selfPtr : PtrVal) (rangeTy : MirTy)
    (range : Val) : CoreCallOutcome :=
  match readVecFromRef m (Mutability.beq reqMut .mut) elem selfPtr,
      layoutOfTyV2 elem with
  | .error k, _ => .fault k
  | _, none => .fault .unsupported
  | .ok v, some lay =>
    match sliceRangeBoundsV2 v.len.toNat rangeTy range with
    | .error k => .fault k
    | .ok none => .panicked
    | .ok (some (lo, hi)) =>
      match ptrAdvanceElem m lay.size v.ptr lo with
      | .error k => .fault k
      | .ok p =>
        let res := Val.slicePtr p (UInt64.ofNat (hi - lo))
        match refValidInMem m reqMut (.slice elem) res with
        | .error k => .fault k
        | .ok () => .ok res m

/-! ## `core::mem::take` -/

/-- `<ty as Default>::default()` for the types `core::mem::take` is modeled at:
`0`, `false`, `None`, and an empty `Vec`
(`library/alloc/src/vec/mod.rs:4304-4306`):

> "fn default() -> Vec<T> {
>     Vec::new()
> }"

Any enum with an empty variant before one with a single field counts as an
`Option` here. Capture admits only the real one (FIXME(#222)). -/
noncomputable def defaultOwnedValV2 : MirTy → Except FaultKind Val
  | .int w s => .ok (.scalar ⟨w, s, 0⟩)
  | .bool => .ok (.bool false)
  | .vec elem => evalVecNew elem
  | .option _ => .ok (.optionVal none)
  | .adtEnum _ [.struct_ _ [], .struct_ _ [_]] => .ok (.adtVal 0 (.tuple []))
  | _ => .error .unsupported

/-- `core::mem::take::<ty>(dest: &mut ty) -> ty`
(`library/core/src/mem/mod.rs:849-851`):

> "pub const fn take<T: [const] Default>(dest: &mut T) -> T {
>     replace(dest, T::default())
> }" -/
noncomputable def evalMemTake (m : MemoryState) (ty : MirTy) (p : PtrVal) :
    Except FaultKind (Val × MemoryState) :=
  match defaultOwnedValV2 ty with
  | .error k => .error k
  | .ok v => execMemReplace m ty p v

/-! ## Dispatch -/

/-- Execute the operation `op` in `m`. Arguments or a destination of unexpected
types fault with `.unsupported`. -/
noncomputable def execVecOpOutcome (m : MemoryState) (op : VecOp)
    (args : List (MirTy × Val)) (dstTy : MirTy) : CoreCallOutcome :=
  match op, args with
  | .isEmpty, [(.ref .shared (.vec elem), .ptr selfPtr)] =>
    if !MirTy.beq dstTy .bool then
      .fault .unsupported
    else
      match evalVecIsEmpty m elem selfPtr with
      | .error k => .fault k
      | .ok v => .ok v m
  | .clear, [(.ref .mut (.vec elem), .ptr selfPtr)] =>
    if !MirTy.beq dstTy .unit then
      .fault .unsupported
    else
      unitOutcomeOfExcept (evalVecTruncate m elem selfPtr 0)
  | .truncate,
      [(.ref .mut (.vec elem), .ptr selfPtr),
       (.int .isize false, .scalar lenSv)] =>
    if !MirTy.beq dstTy .unit then
      .fault .unsupported
    else
      unitOutcomeOfExcept (evalVecTruncate m elem selfPtr
        (UInt64.ofNat lenSv.bits.toNat))
  | .pop, [(.ref .mut (.vec elem), .ptr selfPtr)] =>
    CoreCallOutcome.ofExcept (evalVecPop m elem dstTy selfPtr)
  | .insert,
      [(.ref .mut (.vec elem), .ptr selfPtr),
       (.int .isize false, .scalar idxSv),
       (valTy, val)] =>
    if !MirTy.beq dstTy .unit || !MirTy.beq valTy elem then
      .fault .unsupported
    else
      evalVecInsertOutcome m elem selfPtr (UInt64.ofNat idxSv.bits.toNat) val
  | .pushDrop, [(.ref .mut (.vec elem), .ptr selfPtr), (valTy, val)] =>
    if !MirTy.beq dstTy .unit || !MirTy.beq valTy elem ||
        isPathElement elem then
      .fault .unsupported
    else
      evalVecPushDropOutcome m elem selfPtr val
  | .remove,
      [(.ref .mut (.vec elem), .ptr selfPtr),
       (.int .isize false, .scalar idxSv)] =>
    if !MirTy.beq dstTy elem then
      .fault .unsupported
    else
      evalVecRemoveOutcome m elem selfPtr (UInt64.ofNat idxSv.bits.toNat) false
  | .swapRemove,
      [(.ref .mut (.vec elem), .ptr selfPtr),
       (.int .isize false, .scalar idxSv)] =>
    if !MirTy.beq dstTy elem then
      .fault .unsupported
    else
      evalVecRemoveOutcome m elem selfPtr (UInt64.ofNat idxSv.bits.toNat) true
  | .extendVec,
      [(.ref .mut (.vec elem), .ptr selfPtr),
       (.ref .shared (.vec srcElem), .ptr srcPtr)] =>
    if !MirTy.beq dstTy .unit || !MirTy.beq srcElem elem then
      .fault .unsupported
    else
      evalVecExtendVecOutcome m elem selfPtr srcPtr
  | .indexRange reqMut,
      [(.ref inMut (.vec elem), .ptr selfPtr), (rangeTy, range)] =>
    if !Mutability.beq inMut reqMut ||
        !MirTy.beq dstTy (.ref reqMut (.slice elem)) then
      .fault .unsupported
    else
      evalVecIndexRangeOutcome m reqMut elem selfPtr rangeTy range
  | .fromElem elem copies zeroes,
      [(valTy, val), (.int .isize false, .scalar nSv)] =>
    if !MirTy.beq valTy elem || !MirTy.beq dstTy (.vec elem) then
      .fault .unsupported
    else
      evalVecFromElemOutcome m elem copies zeroes val
        (UInt64.ofNat nSv.bits.toNat)
  | .fromSlice elem copies, [(.ref .shared (.slice inElem), .slicePtr p len)] =>
    if !MirTy.beq inElem elem || !MirTy.beq dstTy (.vec elem) then
      .fault .unsupported
    else
      CoreCallOutcome.ofExcept (evalSliceToVec m elem copies p len)
  | .memTake ty, [(.ref .mut inTy, .ptr p)] =>
    if !MirTy.beq inTy ty || !MirTy.beq dstTy ty then
      .fault .unsupported
    else
      CoreCallOutcome.ofExcept (evalMemTake m ty p)
  | _, _ => .fault .unsupported

end Trusted.MirSemantics

end
