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
public import Init.Data.BitVec.BasicAux
public import Init.Data.Nat.Div.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Ops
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
# Slice Element Contracts (`Trusted.MirSemantics.SliceContracts`)

Contracts of `<[T]>::{swap, reverse, binary_search}`. Every `library/` citation
is `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`. A failed bounds
check is a panic (`CoreCallOutcome.panicked`), and undefined behavior is
`.undefined`.
-/

/-- `<[T]>::swap(&mut self, a: usize, b: usize)`
(`library/core/src/slice/mod.rs:906-918`):

> "let pa = &raw mut self[a];
> let pb = &raw mut self[b];
> ...
> unsafe {
>     ptr::swap(pa, pb);
> }"

An index out of bounds panics. `ptr::swap` exchanges the bytes of the two
elements, so neither element is dropped or cloned. -/
noncomputable def evalSliceSwapOutcome (m : MemoryState) (elem : MirTy)
    (p : PtrVal) (len a b : UInt64) : CoreCallOutcome :=
  match refValidInMem m .mut (.slice elem) (.slicePtr p len),
      layoutOfTyV2 elem with
  | .error k, _ => .fault k
  | _, none => .fault .unsupported
  | .ok (), some lay =>
    if !Nat.blt a.toNat len.toNat || !Nat.blt b.toNat len.toNat then
      .panicked
    else
      match readBufBytesV2 m lay p a.toNat 1,
          readBufBytesV2 m lay p b.toNat 1 with
      | .error k, _ => .fault k
      | _, .error k => .fault k
      | .ok aBytes, .ok bBytes =>
        match writeBufBytesV2 m lay p a.toNat bBytes with
        | .error k => .fault k
        | .ok m1 =>
          unitOutcomeOfExcept (writeBufBytesV2 m1 lay p b.toNat aBytes)

/-- `count` calls of `mem::swap::<elem>` on elements of the slice at `p`: `a`
and `b`, then `a + 1` and `b - 1`, and so on. -/
noncomputable def reverseLoopV2 (elem : MirTy) (size : Nat) (p : PtrVal) :
    Nat → Nat → Nat → MemoryState → Except FaultKind MemoryState
  | 0, _, _, m => .ok m
  | count + 1, a, b, m =>
    match ptrAdvanceElem m size p a, ptrAdvanceElem m size p b with
    | .error k, _ => .error k
    | _, .error k => .error k
    | .ok pa, .ok pb =>
      match execMemSwap m elem pa pb with
      | .error k => .error k
      | .ok (_, m1) => reverseLoopV2 elem size p count (a + 1) (b - 1) m1

/-- `<[T]>::reverse(&mut self)` (`library/core/src/slice/mod.rs:979-1020`):

> "let half_len = self.len() / 2;
> ...
>             slice::from_raw_parts_mut(start, half_len),
>             slice::from_raw_parts_mut(end.sub(half_len), half_len),
> ...
> revswap(front_half, back_half, half_len);"

> "while i < n {
>     mem::swap(&mut a[i], &mut b[n - 1 - i]);
>     i += 1;
> }"

So element `i` of the first half and element `len - 1 - i` trade places. Unlike
the `ptr::swap` of `evalSliceSwapOutcome`, `mem::swap` makes typed copies, which
lose the padding of an element. With an odd length, the middle element is not
touched. -/
noncomputable def evalSliceReverse (m : MemoryState) (elem : MirTy)
    (p : PtrVal) (len : UInt64) : Except FaultKind MemoryState :=
  match refValidInMem m .mut (.slice elem) (.slicePtr p len),
      layoutOfTyV2 elem with
  | .error k, _ => .error k
  | _, none => .error .unsupported
  | .ok (), some lay =>
    reverseLoopV2 elem lay.size p (Nat.div len.toNat 2) 0 (len.toNat - 1) m

/-- How `x` compares to element `idx` of `elems`, as the closure `|p| p.cmp(x)`
of `<[T]>::binary_search` computes it for an integer `T`. The search reads the
element with `get_unchecked`, so an index out of bounds is `.undefined`. -/
noncomputable def searchCmpV2 (elems : List Val) (x : Val) (idx : Nat) :
    Except FaultKind OrderingVal :=
  match getElem? elems idx with
  | none => .error .undefined
  | some v =>
    match evalBinOp .cmp v x with
    | .ok (.ordering o) => .ok o
    | .ok _ => .error .unsupported
    | .error k => .error k

/-- The loop of `<[T]>::binary_search_by`
(`library/core/src/slice/mod.rs:2985-3008`), which returns `base`:

> "while size > 1 {
>     let half = size / 2;
>     let mid = base + half;
> ...
>     let cmp = f(unsafe { self.get_unchecked(mid) });
> ...
>     base = hint::select_unpredictable(cmp == Greater, base, mid);
> ...
>     size -= half;
> }"

`size` shrinks in every iteration, so `size` iterations suffice. Running out of
`fuel` earlier faults with `.unsupported`. -/
noncomputable def searchLoopV2 (elems : List Val) (x : Val) :
    Nat → Nat → Nat → Except FaultKind Nat
  | 0, size, base => if Nat.ble size 1 then .ok base else .error .unsupported
  | fuel + 1, size, base =>
    if Nat.ble size 1 then
      .ok base
    else
      let half := Nat.div size 2
      match searchCmpV2 elems x (base + half) with
      | .error k => .error k
      | .ok .greater => searchLoopV2 elems x fuel (size - half) base
      | .ok _ => searchLoopV2 elems x fuel (size - half) (base + half)

/-- `<[T]>::binary_search(&self, x: &T) -> Result<usize, usize>` for an integer
`T` (`library/core/src/slice/mod.rs:2920-2925,2975-3022`), as the pair of
whether the result is `Ok` and its index:

> "self.binary_search_by(|p| p.cmp(x))"

> "let mut size = self.len();
> if size == 0 {
>     return Err(0);
> }
> ...
> let cmp = f(unsafe { self.get_unchecked(base) });
> if cmp == Equal {
> ...
>     Ok(base)
> } else {
>     let result = base + (cmp == Less) as usize;
> ...
>     Err(result)
> }"

The index is the one the pinned implementation finds, whether or not the slice
is sorted.

The contract first decodes all elements and `x`. The search compares only some
of the elements, and nothing at all if the slice is empty. So the contract also
faults on a value that is not valid where Rust does not read it. -/
noncomputable def evalSliceBinarySearch (m : MemoryState) (w : IntWidth)
    (s : Bool) (p : PtrVal) (len : UInt64) (xPtr : PtrVal) :
    Except FaultKind (Bool × Nat) :=
  match refValidInMem m .shared (.slice (.int w s)) (.slicePtr p len),
      heapElemsOfV2 m (.int w s) p len.toNat, loadIntRefV2 m w s xPtr with
  | .error k, _, _ => .error k
  | _, .error k, _ => .error k
  | _, _, .error k => .error k
  | .ok (), .ok elems, .ok x =>
    if Nat.beq len.toNat 0 then
      .ok (false, 0)
    else
      match searchLoopV2 elems x len.toNat len.toNat 0 with
      | .error k => .error k
      | .ok base =>
        match searchCmpV2 elems x base with
        | .error k => .error k
        | .ok .equal => .ok (true, base)
        | .ok .less => .ok (false, base + 1)
        | .ok .greater => .ok (false, base)

/-- Execute the operation `op` in `m`. Arguments or a destination of unexpected
types fault with `.unsupported`. -/
noncomputable def execSliceOpOutcome (m : MemoryState) (op : SliceOp)
    (args : List (MirTy × Val)) (dstTy : MirTy) : CoreCallOutcome :=
  match op, args, dstTy with
  | .swap elem,
      [(.ref .mut (.slice inElem), .slicePtr p len),
       (.int .isize false, .scalar aSv), (.int .isize false, .scalar bSv)],
      .unit =>
    if !MirTy.beq inElem elem then
      .fault .unsupported
    else
      evalSliceSwapOutcome m elem p len (UInt64.ofNat aSv.bits.toNat)
        (UInt64.ofNat bSv.bits.toNat)
  | .reverse elem, [(.ref .mut (.slice inElem), .slicePtr p len)], .unit =>
    if !MirTy.beq inElem elem then
      .fault .unsupported
    else
      unitOutcomeOfExcept (evalSliceReverse m elem p len)
  | .binarySearch w s,
      [(.ref .shared (.slice inElem), .slicePtr p len),
       (.ref .shared xTy, .ptr xPtr)],
      .adtEnum _ vs =>
    if !MirTy.beq inElem (.int w s) || !MirTy.beq xTy (.int w s) ||
        !adtResultShapeV2 (.int .isize false) (.int .isize false) vs then
      .fault .unsupported
    else
      match evalSliceBinarySearch m w s p len xPtr with
      | .error k => .fault k
      | .ok (found, idx) =>
        .ok (.adtVal (if found then 0 else 1) (.tuple [usizeScalarVal idx])) m
  | _, _, _ => .fault .unsupported

end Trusted.MirSemantics

end
