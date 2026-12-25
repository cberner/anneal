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

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

variable [ByteOrder]
variable [tp : TargetLayoutProfile]

/-!
# Structural Trait Contracts (`Trusted.MirSemantics.StructuralContracts`)

`alloc` clones the elements of a buffer by calling `T::clone` on each of them,
or by copying their bytes (`clonesBytesV2`). `cloneValV2` models a `T::clone`
that rebuilds a value from clones of its parts, in declaration order, and
copies plain data. That is what the library impls for primitives, tuples,
arrays, `Option`, `Result`, `Vec`, and `Box` do, and what `#[derive(Clone)]`
generates. Capture emits the operations that rely on this model only for such a
`T`, checked through every part, so the model never stands in for a hand-written
impl of the captured crate.

As in `AllocContracts`, every `library/` citation is `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`, allocation never fails, and
undefined behavior is `.undefined`.
-/

/-! ## Buffers -/

/-- The bytes of `count` elements from element `idx` on of the buffer at `ptr`,
or none when they are zero bytes. -/
noncomputable def readBufBytesV2 (m : MemoryState) (lay : LayoutData)
    (ptr : PtrVal) (idx count : Nat) : Except FaultKind (List AllocByte) :=
  if Nat.beq (count * lay.size) 0 then
    .ok []
  else
    match ptr.allocId with
    | none => .error .undefined
    | some aid =>
      readBytes m ⟨aid, ptr.offsetBytes.toNat + idx * lay.size⟩
        (count * lay.size) lay.alignLog2

/-- Write `bytes` from element `idx` on of the buffer at `ptr`. Nothing is
written when there are no bytes. -/
noncomputable def writeBufBytesV2 (m : MemoryState) (lay : LayoutData)
    (ptr : PtrVal) (idx : Nat) (bytes : List AllocByte) :
    Except FaultKind MemoryState :=
  match bytes with
  | [] => .ok m
  | _ :: _ =>
    match ptr.allocId with
    | none => .error .undefined
    | some aid =>
      writeBytes m ⟨aid, ptr.offsetBytes.toNat + idx * lay.size⟩ lay.alignLog2
        bytes

/-- A `Vec` handle for a buffer at `p` allocated with exactly `count` elements,
all of them initialized. `RawVecInner::try_allocate_in` records the capacity
`0` when it allocates no bytes (see `evalVecWithCapacityOutcome`). -/
noncomputable def exactVecV2 (lay : LayoutData) (p : PtrVal) (count : Nat) :
    Val :=
  .vec p (if Nat.beq (count * lay.size) 0 then 0 else UInt64.ofNat count)
    (UInt64.ofNat count)

/-! ## Clones -/

/-- Scalars, and arrays of them. They are `TrivialClone` in every program
(`library/core/src/clone.rs:706-716`, `library/core/src/array/mod.rs:461`):

> "unsafe impl const TrivialClone for $t {}
> ...
> impl_clone! {
>     usize u8 u16 u32 u64 u128
>     isize i8 i16 i32 i64 i128
>     f16 f32 f64 f128
>     bool char
> }"

> "unsafe impl<T: TrivialClone, const N: usize> TrivialClone for [T; N] {}" -/
noncomputable def isBytewiseTyV2 : MirTy → Bool
  | .int _ _ | .float _ | .bool | .char => true
  | .array elem _ => isBytewiseTyV2 elem
  | _ => false

/-- Whether the library clones the elements of type `elem` in a buffer by
copying their bytes, including padding and provenance. It does so for a
`TrivialClone` type (`library/alloc/src/slice.rs:444-455`):

> "impl<T: TrivialClone> ConvertVec for T {
> ...
>         let mut v = Vec::with_capacity_in(len, alloc);
> ...
>         if len > 0 {
>             unsafe {
>                 s.as_ptr().copy_to_nonoverlapping(v.as_mut_ptr(), len);
>                 v.set_len(len);"

(Dedented by eight spaces.) A `Box<T>` does the same with
`ptr::copy_nonoverlapping` (`library/core/src/clone/uninit.rs:55-63`).

A type that owns heap memory is never `TrivialClone`, and a scalar always is
(`isBytewiseTyV2`). For any other type, `MirTy` does not show it. For example, a
struct without type parameters is `TrivialClone` if it has
`#[derive(Clone, Copy)]`, but not if it has only `#[derive(Clone)]`. So capture
asks `rustc` and says it (`copies`). It refuses a call that clones some of these
elements in one way and some in the other. -/
noncomputable def clonesBytesV2 (copies : Bool) (elem : MirTy) : Bool :=
  isBytewiseTyV2 elem || (!tyHasHeapHandleV2 elem && copies)

/-- Clone each value of `vs` in order with `cloneVal`. -/
noncomputable def cloneValsV2
    (cloneVal : MemoryState → Val → Except FaultKind (Val × MemoryState))
    (m : MemoryState) : List Val → Except FaultKind (List Val × MemoryState)
  | [] => .ok ([], m)
  | v :: vs =>
    match cloneVal m v with
    | .error k => .error k
    | .ok (v1, m1) =>
      match cloneValsV2 cloneVal m1 vs with
      | .error k => .error k
      | .ok (vs1, m2) => .ok (v1 :: vs1, m2)

/-- Clone the `count` elements of type `elem` (with layout `lay`) at `ptr` into
a fresh buffer of exactly `count` elements, and return its pointer
(`library/alloc/src/slice.rs:425-433`):

> "let mut vec = Vec::with_capacity_in(s.len(), alloc);
> ...
> for (i, b) in s.iter().enumerate().take(slots.len()) {
>     guard.num_init = i;
>     slots[i].write(b.clone());
> }"

The caller has validated the buffer at `ptr`. The new buffer is allocated first
and stays unreachable until every element is cloned, so writing all clones at
once is the same as writing them one by one. No bytes are allocated for zero
elements or for zero-sized ones.

A clone that is written like this is a new encoding of its value
(`encodeValV2`), where the padding of a struct is uninitialized and integers
have no provenance. Elements whose bytes the library copies (`clonesBytesV2`)
keep both. -/
noncomputable def cloneBufV2 (copies : Bool)
    (cloneVal : MemoryState → Val → Except FaultKind (Val × MemoryState))
    (m : MemoryState) (elem : MirTy) (lay : LayoutData) (ptr : PtrVal)
    (count : Nat) : Except FaultKind (PtrVal × MemoryState) :=
  if Nat.beq (count * lay.size) 0 then
    .ok (danglingAligned lay.alignLog2, m)
  else
    let (m1, p) := allocHeapBuffer m (count * lay.size) lay.alignLog2
    let cloned : Except FaultKind (List AllocByte × MemoryState) :=
      if clonesBytesV2 copies elem then
        match readBufBytesV2 m1 lay ptr 0 count with
        | .error k => .error k
        | .ok bytes => .ok (bytes, m1)
      else
        match heapElemsOfV2 m1 elem ptr count with
        | .error k => .error k
        | .ok vs =>
          match cloneValsV2 cloneVal m1 vs with
          | .error k => .error k
          | .ok (vs1, m2) =>
            match encodeValListWith (encodeValV2 profileV2TargetEndian elem)
                vs1 with
            | .error k => .error k
            | .ok bytes => .ok (bytes, m2)
    match cloned with
    | .error k => .error k
    | .ok (bytes, m2) =>
      match writeBufBytesV2 m2 lay p 0 bytes with
      | .error k => .error k
      | .ok m3 => .ok (p, m3)

mutual
  /-- `T::clone` of the value `v : ty` for a structural `Clone` (see the module
  documentation), returning the clone and the memory with its buffers:
  - a `Vec` or `Box` clones its elements or pointee into a fresh buffer of
    exactly their size (`cloneBufV2`). For `Box`,
    `library/alloc/src/boxed.rs:2043-2049,2077-2081`:

    > "let mut boxed = Self::new_uninit_in(self.1.clone());"

    > "self.to_vec_in(alloc).into_boxed_slice()"

    where `into_boxed_slice` does not shrink, since `to_vec_in` allocates
    exactly `len` elements;
  - a struct, tuple, or array clones its fields or elements in order, and an
    enum the fields of its active variant, as `#[derive(Clone)]` does
    (`library/core/src/clone.rs:64-65`):

    > "This trait can be used with `#[derive]` if all fields are `Clone`. The
    > `derive`d implementation of [`Clone`] calls [`clone`] on each field."

  - plain data is copied.

  `copies` is as in `clonesBytesV2`. A recursive type (`.recAdt`), and every
  type that is neither owned nor plain data, faults with `.unsupported`. -/
  noncomputable def cloneValV2 (copies : Bool) (m : MemoryState) :
      MirTy → Val → Except FaultKind (Val × MemoryState)
    | .vec elem, .vec ptr _ len =>
      match layoutOfTyV2 elem with
      | none => .error .unsupported
      | some lay =>
        match cloneBufV2 copies (fun m' v' => cloneValV2 copies m' elem v') m
            elem lay ptr len.toNat with
        | .error k => .error k
        | .ok (p, m1) => .ok (exactVecV2 lay p len.toNat, m1)
    | .box (.slice elem), .boxPtr ptr (some len) =>
      match layoutOfTyV2 elem with
      | none => .error .unsupported
      | some lay =>
        match cloneBufV2 copies (fun m' v' => cloneValV2 copies m' elem v') m
            elem lay ptr len.toNat with
        | .error k => .error k
        | .ok (p, m1) => .ok (.boxPtr p (some len), m1)
    | .box pointee, .boxPtr ptr none =>
      match layoutOfTyV2 pointee with
      | none => .error .unsupported
      | some lay =>
        match cloneBufV2 copies (fun m' v' => cloneValV2 copies m' pointee v')
            m pointee lay ptr 1 with
        | .error k => .error k
        | .ok (p, m1) => .ok (.boxPtr p none, m1)
    | .tuple ts, .tuple vs =>
      match cloneFieldsV2 copies m ts vs with
      | .error k => .error k
      | .ok (vs1, m1) => .ok (.tuple vs1, m1)
    | .struct_ _ ts, .tuple vs =>
      match cloneFieldsV2 copies m ts vs with
      | .error k => .error k
      | .ok (vs1, m1) => .ok (.tuple vs1, m1)
    | .option _, .optionVal none => .ok (.optionVal none, m)
    | .option inner, .optionVal (some v) =>
      match cloneValV2 copies m inner v with
      | .error k => .error k
      | .ok (v1, m1) => .ok (.optionVal (some v1), m1)
    | .adtEnum _ vs, .adtVal i p =>
      match cloneNthV2 copies m vs i p with
      | .error k => .error k
      | .ok (p1, m1) => .ok (.adtVal i p1, m1)
    | .array elem n, .array vs =>
      if !Nat.beq vs.length n then
        .error .unsupported
      else
        match cloneValsV2 (fun m' v' => cloneValV2 copies m' elem v') m vs with
        | .error k => .error k
        | .ok (vs1, m1) => .ok (.array vs1, m1)
    | ty, v =>
      if isSupportedV2DataTy ty then .ok (v, m) else .error .unsupported

  /-- Clone the fields `vs : ts` in order (`cloneValV2`). A length mismatch
  faults with `.unsupported`. -/
  noncomputable def cloneFieldsV2 (copies : Bool) (m : MemoryState) :
      List MirTy → List Val → Except FaultKind (List Val × MemoryState)
    | [], [] => .ok ([], m)
    | t :: ts, v :: vs =>
      match cloneValV2 copies m t v with
      | .error k => .error k
      | .ok (v1, m1) =>
        match cloneFieldsV2 copies m1 ts vs with
        | .error k => .error k
        | .ok (vs1, m2) => .ok (v1 :: vs1, m2)
    | _, _ => .error .unsupported

  /-- Clone `v` as the payload of variant `i` among `vs` (`cloneValV2`). A
  variant index outside `vs` faults with `.unsupported`. -/
  noncomputable def cloneNthV2 (copies : Bool) (m : MemoryState) :
      List MirTy → Nat → Val → Except FaultKind (Val × MemoryState)
    | [], _, _ => .error .unsupported
    | t :: _, 0, v => cloneValV2 copies m t v
    | _ :: ts, i + 1, v => cloneNthV2 copies m ts i v
end

/-- Validate and read the owned value behind `p : &ty`. A zero-sized value has
no bytes, so `p` needs no provenance. -/
noncomputable def readOwnedRefV2 (m : MemoryState) (ty : MirTy) (p : PtrVal) :
    Except FaultKind Val :=
  if isUnsizedTy ty || !isOwnedDataTyV2 ty then
    .error .unsupported
  else
    match refValidInMem m .shared ty (.ptr p) with
    | .error k => .error k
    | .ok () =>
      let loaded : Except FaultKind (Option Val) :=
        match p.allocId with
        | none => decodeValV2 profileV2TargetEndian ty []
        | some aid => loadIndirectV2 m ty ⟨aid, p.offsetBytes.toNat⟩
      match loaded with
      | .error k => .error k
      | .ok none => .error .undefined
      | .ok (some v) => .ok v

/-- `<ty as Clone>::clone(&self)` for an owned data type `ty` with a structural
`Clone`, such as `Vec<T>` (`library/alloc/src/vec/mod.rs:3812-3816`):

> "fn clone(&self) -> Self {
>     let alloc = self.allocator().clone();
>     <[T]>::to_vec_in(&**self, alloc)
> }"

The clone never shares a buffer with the original. -/
noncomputable def evalStructuralClone (m : MemoryState) (ty : MirTy)
    (copies : Bool) (p : PtrVal) : Except FaultKind (Val × MemoryState) :=
  match readOwnedRefV2 m ty p with
  | .error k => .error k
  | .ok v => cloneValV2 copies m ty v

/-- Execute the structural operation `op` in `m`. Arguments or a destination of
unexpected types fault with `.unsupported`. -/
noncomputable def execStructuralOpOutcome (m : MemoryState) (op : StructuralOp)
    (args : List (MirTy × Val)) (dstTy : MirTy) : CoreCallOutcome :=
  match op, args with
  | .clone ty copies, [(.ref .shared inTy, .ptr p)] =>
    if !MirTy.beq inTy ty || !MirTy.beq dstTy ty then
      .fault .unsupported
    else
      CoreCallOutcome.ofExcept (evalStructuralClone m ty copies p)
  | .clone _ _, _ => .fault .unsupported

end Trusted.MirSemantics

end
