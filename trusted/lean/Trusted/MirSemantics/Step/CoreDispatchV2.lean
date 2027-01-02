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
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Ops
public import Trusted.MirSemantics.Enum
public import Trusted.MirSemantics.State
public import Trusted.MirSemantics.Layout
public import Trusted.MirSemantics.Memory
public import Trusted.MirSemantics.Bytes
public import Trusted.MirSemantics.CoreContracts
public import Trusted.MirSemantics.AllocContracts
public import Trusted.MirSemantics.StructuralContracts
public import Trusted.MirSemantics.VecContracts
public import Trusted.MirSemantics.SliceContracts
public import Trusted.MirSemantics.CollectionContracts
public import Trusted.MirSemantics.X86Ops
public import Trusted.MirSemantics.Step.PlacesV2
public import Trusted.MirSemantics.Step.RvaluesV2
public import Trusted.MirSemantics.SliceSort
public import Trusted.MirSemantics.Iterators

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

variable [ByteOrder]
variable [tp : TargetLayoutProfile]

/-!
# Small-Step Execution Cluster: `CoreDispatchV2` (`Trusted.MirSemantics.Step.CoreDispatchV2`)

Profile v2 core and alloc contract call dispatch helpers.
-/

/-- Checked signed Rust `pointer::offset` in `m`: decodes signed `isize` count
`countSv` via `decodeScalar`, delegating non-negative offsets to `ptrAddInMem`
and negative offsets `-(k + 1)` to `ptrSubInMem` with magnitude `k + 1`.

Models `<*const T>::offset`, `<*mut T>::offset`, `<*const T>::byte_offset`,
and `<*mut T>::byte_offset` (`elemSize = 1`;
`library/core/src/ptr/const_ptr.rs:349-405`, `mut_ptr.rs:352-410`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). Because every
live allocation has length strictly below `isizeMaxBytes`, a negative byte
delta of at least that magnitude can never remain in bounds of an allocation
(and is non-zero, so it is also UB without provenance); for ZSTs
(`elemSize = 0`), `delta = 0 < isizeMaxBytes` succeeds even for
`count = isize::MIN`. -/
noncomputable def ptrOffsetInMem (m : MemoryState) (elemSize : Nat)
    (p : PtrVal) (countSv : ScalarVal) : Except FaultKind PtrVal :=
  if !IntWidth.beq countSv.width .isize || !countSv.signed then
    .error .unsupported
  else
    match decodeScalar countSv with
    | .ofNat n => ptrAddInMem m elemSize p n
    | .negSucc k => ptrSubInMem m elemSize p (k + 1)

/-- Shared dispatcher for sized element-stride raw-pointer arithmetic
(`.ptrOffset`, `.ptrSub`, `.ptrWrappingOffset`, `.ptrWrappingAdd`,
`.ptrWrappingSub`). Checks mutability, pointee/destination type agreement,
sizedness, `isize`/`usize` signedness, and `layoutOfTyV2 pointee` with
`lay.size < isizeMaxBytes` before invoking `step lay.size p countSv`. -/
noncomputable def execPtrElemArith (reqMut : Mutability) (pointee : MirTy)
    (wantSigned : Bool) (args : List (MirTy × Val)) (dstTy : MirTy)
    (step : Nat → PtrVal → ScalarVal → Except FaultKind PtrVal) :
    Except FaultKind Val :=
  match args with
  | [(.rawPtr argMut argPt, .ptr p), (.int .isize argSigned, .scalar countSv)] =>
    if !Mutability.beq reqMut argMut || !MirTy.beq pointee argPt ||
        !MirTy.beq dstTy (.rawPtr reqMut pointee) || isUnsizedTy pointee ||
        argSigned != wantSigned || !IntWidth.beq p.width .isize ||
        !IntWidth.beq countSv.width .isize ||
        countSv.signed != wantSigned then
      .error .unsupported
    else
      match layoutOfTyV2 pointee with
      | none => .error .unsupported
      | some ptLay =>
        if !Nat.blt ptLay.size isizeMaxBytes then
          .error .unsupported
        else
          match step ptLay.size p countSv with
          | .error k => .error k
          | .ok p' => .ok (.ptr p')
  | _ => .error .unsupported

/-- Shared dispatcher for byte-stride raw-pointer arithmetic (`.ptrByteOffset`,
`.ptrByteAdd`, `.ptrByteSub`, `.ptrWrappingByteOffset`, `.ptrWrappingByteAdd`,
`.ptrWrappingByteSub`). Admits both sized pointees (`Val.ptr`) and unsized
`[T]` / `str` wide pointers (`Val.slicePtr`), preserving wide metadata as in
`self.cast::<u8>().<op>(count).with_metadata_of(self)`
(`library/core/src/ptr/const_ptr.rs:402-405,485-487,881-884,993-996,1073-1075,1152-1154`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). -/
noncomputable def execPtrByteArith (reqMut : Mutability) (pointee : MirTy)
    (wantSigned : Bool) (args : List (MirTy × Val)) (dstTy : MirTy)
    (step : PtrVal → ScalarVal → Except FaultKind PtrVal) :
    Except FaultKind Val :=
  match args with
  | [(.rawPtr argMut argPt, argV), (.int .isize argSigned, .scalar countSv)] =>
    if !Mutability.beq reqMut argMut || !MirTy.beq pointee argPt ||
        !MirTy.beq dstTy (.rawPtr reqMut pointee) ||
        !isSupportedV2LocalTy (.rawPtr reqMut pointee) ||
        argSigned != wantSigned || !IntWidth.beq countSv.width .isize ||
        countSv.signed != wantSigned then
      .error .unsupported
    else
      match isUnsizedTy pointee, pointee, argV with
      | false, _, .ptr p =>
        if !IntWidth.beq p.width .isize then
          .error .unsupported
        else
          match step p countSv with
          | .error k => .error k
          | .ok p' => .ok (.ptr p')
      | true, .slice _, .slicePtr p len
      | true, .str, .slicePtr p len =>
        if !IntWidth.beq p.width .isize then
          .error .unsupported
        else
          match step p countSv with
          | .error k => .error k
          | .ok p' => .ok (.slicePtr p' len)
      | _, _, _ => .error .unsupported
  | _ => .error .unsupported

/-- Element-wise equality helper over two value lists using a fixed element
comparator (factored out for structural recursion in `arrayValEqV2`). -/
noncomputable def valEqListWith
    (f : Val → Val → Except FaultKind Bool) :
    List Val → List Val → Except FaultKind Bool
  | [], [] => .ok true
  | x :: xs, y :: ys =>
    match f x y with
    | .ok true => valEqListWith f xs ys
    | .ok false => .ok false
    | .error k => .error k
  | _, _ => .error .unsupported

/-- Structural value equality for `CoreCallOp.arrayEq` on Profile v2 scalar,
unit, ordering, and nested fixed-size array elements. -/
noncomputable def arrayValEqV2 : MirTy → Val → Val → Except FaultKind Bool
  | .int _ _, x, y
  | .bool, x, y
  | .char, x, y =>
    match evalBinOp .eq x y with
    | .ok (.bool b) => .ok b
    | .ok _ => .error .unsupported
    | .error k => .error k
  | .unit, .unit, .unit => .ok true
  | .ordering, .ordering .less, .ordering .less
  | .ordering, .ordering .equal, .ordering .equal
  | .ordering, .ordering .greater, .ordering .greater => .ok true
  | .ordering, .ordering _, .ordering _ => .ok false
  | .array elem _, .array xs, .array ys =>
    valEqListWith (arrayValEqV2 elem) xs ys
  | _, _, _ => .error .unsupported

/-- Load the pointee value of type `ty` behind a valid reference pointer `p`
(a provenance-free pointer addresses a zero-sized value decoded from no
bytes). -/
noncomputable def loadRefPointeeV2 (m : MemoryState) (ty : MirTy)
    (p : PtrVal) : Except FaultKind Val :=
  match p.allocId with
  | none =>
    match decodeValV2 profileV2TargetEndian ty [] with
    | .ok (some v) => .ok v
    | .ok none => .error .undefined
    | .error k => .error k
  | some aid =>
    match loadIndirectV2 m ty ⟨aid, p.offsetBytes.toNat⟩ with
    | .ok (some v) => .ok v
    | .ok none => .error .undefined
    | .error k => .error k

/-- Extract `u8` scalar byte values from a captured `[u8; N]` value. -/
noncomputable def byteArrayVals? : List Val → Option (List UInt8)
  | [] => some []
  | .scalar sv :: rest =>
    if IntWidth.beq sv.width .i8 && !sv.signed && sv.wf then
      match byteArrayVals? rest with
      | some bs => some (UInt8.ofNat sv.bits.toNat :: bs)
      | none => none
    else
      none
  | _ => none

/-- Execute `to_{le,be,ne}_bytes` against byte order `endian`. -/
noncomputable def execIntToBytes (endian : TargetEndian) (w : IntWidth)
    (s : Bool) (args : List (MirTy × Val)) (dstTy : MirTy) :
    Except FaultKind Val :=
  match args with
  | [(.int argW argS, .scalar sv)] =>
    if !IntWidth.beq w argW || !IntWidth.beq sv.width w ||
        s != argS || sv.signed != s ||
        !MirTy.beq dstTy (.array (.int .i8 false) w.byteSize) || !sv.wf then
      .error .unsupported
    else
      let bytes := encodeUInt endian w.byteSize sv.bits.toNat
      .ok (.array (bytes.map (fun b => .scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)))
  | _ => .error .unsupported

/-- Execute `from_{le,be,ne}_bytes` against byte order `endian`. -/
noncomputable def execIntFromBytes (endian : TargetEndian) (w : IntWidth)
    (s : Bool) (args : List (MirTy × Val)) (dstTy : MirTy) :
    Except FaultKind Val :=
  match args with
  | [(.array (.int .i8 false) len, .array vs)] =>
    if !Nat.beq len w.byteSize || !Nat.beq vs.length w.byteSize ||
        !MirTy.beq dstTy (.int w s) then
      .error .unsupported
    else
      match byteArrayVals? vs with
      | none => .error .unsupported
      | some bs =>
        let raw := decodeUInt endian bs
        .ok (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 raw)⟩)
  | _ => .error .unsupported

/-- Whether `core` implements the lossless integer conversion
`impl From<$small> for $large` with `$small = .int srcWidth srcSigned` and
`$large = .int dstWidth dstSigned`. The arms list the integer `impl_from!`
invocations of `library/core/src/convert/num.rs:89-99,102-112,115-124,129-131`
(`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`) one for one, in
upstream order:

> "// unsigned integer -> unsigned integer
> impl_from!(u8 => u16, ...);
> impl_from!(u8 => u32, ...);
> impl_from!(u8 => u64, ...);
> impl_from!(u8 => u128, ...);
> impl_from!(u8 => usize, ...);
> impl_from!(u16 => u32, ...);
> impl_from!(u16 => u64, ...);
> impl_from!(u16 => u128, ...);
> impl_from!(u32 => u64, ...);
> impl_from!(u32 => u128, ...);
> impl_from!(u64 => u128, ...);
>
> // signed integer -> signed integer
> impl_from!(i8 => i16, ...);
> impl_from!(i8 => i32, ...);
> impl_from!(i8 => i64, ...);
> impl_from!(i8 => i128, ...);
> impl_from!(i8 => isize, ...);
> impl_from!(i16 => i32, ...);
> impl_from!(i16 => i64, ...);
> impl_from!(i16 => i128, ...);
> impl_from!(i32 => i64, ...);
> impl_from!(i32 => i128, ...);
> impl_from!(i64 => i128, ...);
>
> // unsigned integer -> signed integer
> impl_from!(u8 => i16, ...);
> impl_from!(u8 => i32, ...);
> impl_from!(u8 => i64, ...);
> impl_from!(u8 => i128, ...);
> impl_from!(u16 => i32, ...);
> impl_from!(u16 => i64, ...);
> impl_from!(u16 => i128, ...);
> impl_from!(u32 => i64, ...);
> impl_from!(u32 => i128, ...);
> impl_from!(u64 => i128, ...);
>
> // The C99 standard defines bounds on INTPTR_MIN, INTPTR_MAX, and UINTPTR_MAX
> // which imply that pointer-sized integers must be at least 16 bits:
> // https://port70.net/~nsz/c/c99/n1256.html#7.18.2.4
> impl_from!(u16 => usize, ...);
> impl_from!(u8 => isize, ...);
> impl_from!(i16 => isize, ...);"

(each elided `...` is that invocation's stability attribute). Every other
pair is `false`. `core` converts those only through `TryFrom` (from `usize` or
`isize`, to `usize` or `isize` beyond the 16 bits every target guarantees, to a
narrower or equal-width type, and from signed to unsigned). The reflexive
`impl<T> From<T> for T` and the `From<bool>`, `From<char>`, float, and
`NonZero` impls are different functions that this predicate does not
describe. -/
noncomputable def intFromPairAdmitted (srcWidth : IntWidth) (srcSigned : Bool)
    (dstWidth : IntWidth) (dstSigned : Bool) : Bool :=
  match srcWidth, srcSigned, dstWidth, dstSigned with
  -- unsigned integer -> unsigned integer
  | .i8, false, .i16, false
  | .i8, false, .i32, false
  | .i8, false, .i64, false
  | .i8, false, .i128, false
  | .i8, false, .isize, false
  | .i16, false, .i32, false
  | .i16, false, .i64, false
  | .i16, false, .i128, false
  | .i32, false, .i64, false
  | .i32, false, .i128, false
  | .i64, false, .i128, false
  -- signed integer -> signed integer
  | .i8, true, .i16, true
  | .i8, true, .i32, true
  | .i8, true, .i64, true
  | .i8, true, .i128, true
  | .i8, true, .isize, true
  | .i16, true, .i32, true
  | .i16, true, .i64, true
  | .i16, true, .i128, true
  | .i32, true, .i64, true
  | .i32, true, .i128, true
  | .i64, true, .i128, true
  -- unsigned integer -> signed integer
  | .i8, false, .i16, true
  | .i8, false, .i32, true
  | .i8, false, .i64, true
  | .i8, false, .i128, true
  | .i16, false, .i32, true
  | .i16, false, .i64, true
  | .i16, false, .i128, true
  | .i32, false, .i64, true
  | .i32, false, .i128, true
  | .i64, false, .i128, true
  -- pointer-sized targets (at least 16 bits)
  | .i16, false, .isize, false
  | .i8, false, .isize, true
  | .i16, true, .isize, true => true
  | _, _, _, _ => false

/-- Execute `<$large as From<$small>>::from` with
`$small = .int srcWidth srcSigned` and `$large = .int dstWidth dstSigned`,
the body that `impl_from!` generates (`library/core/src/convert/num.rs:72-86`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "fn from(small: $small) -> Self {
>     debug_assert!(<$large>::MIN as i128 <= <$small>::MIN as i128);
>     debug_assert!(<$small>::MAX as u128 <= <$large>::MAX as u128);
>     small as Self
> }"

`small as Self` is a `CastKind::IntToInt` cast, so the result is
`evalIntToIntCast`, which zero-extends an unsigned source and sign-extends a
signed one. Both `debug_assert!` conditions compare constants and hold for
every pair that `intFromPairAdmitted` admits, so the call has no panic path
with or without debug assertions. An unadmitted pair, an argument that is not
a scalar of exactly type `$small`, or a destination type other than `$large`
fails closed with `.unsupported`. -/
noncomputable def execIntFrom (srcWidth : IntWidth) (srcSigned : Bool)
    (dstWidth : IntWidth) (dstSigned : Bool) (args : List (MirTy × Val))
    (dstTy : MirTy) : Except FaultKind Val :=
  match args with
  | [(.int argW argS, .scalar sv)] =>
    if !intFromPairAdmitted srcWidth srcSigned dstWidth dstSigned ||
        !IntWidth.beq srcWidth argW || !IntWidth.beq sv.width srcWidth ||
        srcSigned != argS || sv.signed != srcSigned ||
        !MirTy.beq dstTy (.int dstWidth dstSigned) then
      .error .unsupported
    else
      evalIntToIntCast (.scalar sv) (.int dstWidth dstSigned)
  | _ => .error .unsupported

/-- Whether `core` implements the checked integer conversion
`impl TryFrom<$source> for $target` with `type Error = TryFromIntError`, for
`$source = .int srcWidth srcSigned` and `$target = .int dstWidth dstSigned`:
the two types are distinct and have no lossless `From` impl
(`intFromPairAdmitted`).

The `impl_try_from_*!` invocations of
`library/core/src/convert/num.rs:393-425,474-497` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`, the second range under
`#[cfg(target_pointer_width = "64")]`) cover exactly these 97 ordered pairs
of the 12 integer types. Lines 427-472 list the same pairs for 16-bit and
32-bit pointers, some with another of the four macros. For the other 35
distinct pairs and the 12 reflexive ones, `try_from` is instead the blanket
impl over `Into`, whose error type is `Infallible`
(`library/core/src/convert/mod.rs:823-837`, same commit), and which this op
does not model:

> "impl<T, U> const TryFrom<U> for T
> where
>     U: [const] Into<T>,
> {
>     type Error = Infallible;"

The capture resolves every call to its `core` impl and checks that impl's
body, so a pair admitted here that `core` did not implement would never be
emitted. -/
noncomputable def intTryFromPairAdmitted (srcWidth : IntWidth)
    (srcSigned : Bool) (dstWidth : IntWidth) (dstSigned : Bool) : Bool :=
  !(IntWidth.beq srcWidth dstWidth && srcSigned == dstSigned) &&
    !intFromPairAdmitted srcWidth srcSigned dstWidth dstSigned

/-- Execute `<$target as TryFrom<$source>>::try_from` with
`$source = .int srcWidth srcSigned` and `$target = .int dstWidth dstSigned`.
`core` generates the body from one of four macros
(`library/core/src/convert/num.rs:246-336`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), chosen by which bounds of
`$target` a `$source` value can violate. Each quote below is the whole
`try_from` of one macro.

`impl_try_from_unbounded!`, introduced as "no possible bounds violation"
(lines 258-260):

> "fn try_from(value: $source) -> Result<Self, Self::Error> {
>     Ok(value as Self)
> }"

`impl_try_from_lower_bounded!`, "only negative bounds" (lines 277-283):

> "fn try_from(u: $source) -> Result<Self, Self::Error> {
>     if u >= 0 {
>         Ok(u as Self)
>     } else {
>         Err(TryFromIntError(IntErrorKind::NegOverflow))
>     }
> }"

`impl_try_from_upper_bounded!`, "unsigned to signed (only positive bound)"
(lines 300-306):

> "fn try_from(u: $source) -> Result<Self, Self::Error> {
>     if u > (Self::MAX as $source) {
>         Err(TryFromIntError(IntErrorKind::PosOverflow))
>     } else {
>         Ok(u as Self)
>     }
> }"

`impl_try_from_both_bounded!`, "all other cases" (lines 323-333):

> "fn try_from(u: $source) -> Result<Self, Self::Error> {
>     let min = Self::MIN as $source;
>     let max = Self::MAX as $source;
>     if u < min {
>         Err(TryFromIntError(IntErrorKind::NegOverflow))
>     } else if u > max {
>         Err(TryFromIntError(IntErrorKind::PosOverflow))
>     } else {
>         Ok(u as Self)
>     }
> }"

Each macro omits only a comparison that no `$source` value can satisfy, so
all four compute one function of the source value `x = decodeScalar sv`:
`Err(NegOverflow)` when `x < $target::MIN`, `Err(PosOverflow)` when
`x > $target::MAX`, and otherwise `Ok(x as $target)`, an `IntToInt` cast
(`evalIntToIntCast`) that keeps the value. The capture checks, for each pair
it emits, that the `core` body has the comparisons this function implies.

The result type `dstTy` must be the capture of
`Result<$target, TryFromIntError>`: a payload enum with variants `Ok` (index
`0`, one field `$target`) and `Err` (index `1`, one field
`TryFromIntError`), where `TryFromIntError` is a struct whose one field is the
fieldless enum `IntErrorKind` (`library/core/src/num/error.rs:9-10,93-129`,
same commit; each `...` stands for the comments and the stability attribute
of the variant after it):

> "#[derive(Debug, Copy, Clone, PartialEq, Eq)]
> pub struct TryFromIntError(pub(crate) IntErrorKind);"

> "pub enum IntErrorKind {
>     ...
>     Empty,
>     ...
>     InvalidDigit,
>     ...
>     PosOverflow,
>     ...
>     NegOverflow,
>     ...
>     Zero,
>     ...
>     NotAPowerOfTwo,
> }"

`IntErrorKind` has six variants with the default discriminants `0` to `5`,
so `PosOverflow` is variant `2` and `NegOverflow` is variant `3`. An
unadmitted pair (`intTryFromPairAdmitted`), an argument that is not a
well-formed scalar of exactly type `$source`, or a destination type of any
other shape fails closed with `.unsupported`. -/
noncomputable def execIntTryFrom (srcWidth : IntWidth) (srcSigned : Bool)
    (dstWidth : IntWidth) (dstSigned : Bool) (args : List (MirTy × Val))
    (dstTy : MirTy) : Except FaultKind Val :=
  match args, dstTy with
  | [(.int argW argS, .scalar sv)],
      .adtEnum _ [.struct_ _ [.int okW okS],
        .struct_ _ [.struct_ _ [.enum ety]]] =>
    if !intTryFromPairAdmitted srcWidth srcSigned dstWidth dstSigned ||
        !IntWidth.beq argW srcWidth || argS != srcSigned ||
        !IntWidth.beq sv.width srcWidth || sv.signed != srcSigned || !sv.wf ||
        !IntWidth.beq okW dstWidth || okS != dstSigned ||
        !enumAdmitted ety ||
        !natListBeq ety.discriminants [0, 1, 2, 3, 4, 5] then
      .error .unsupported
    else if decide (decodeScalar sv <
        (if dstSigned then signedMinInt dstWidth else 0)) then
      .ok (.adtVal 1 (.tuple [.tuple [.enumVal ety 3]]))
    else if decide ((if dstSigned then signedMaxInt dstWidth
        else unsignedMaxInt dstWidth) < decodeScalar sv) then
      .ok (.adtVal 1 (.tuple [.tuple [.enumVal ety 2]]))
    else
      match evalIntToIntCast (.scalar sv) (.int dstWidth dstSigned) with
      | .ok v => .ok (.adtVal 0 (.tuple [v]))
      | .error k => .error k
  | _, _ => .error .unsupported

/-- Whether the thin (or slice data) pointer `p` is null, decided as
`.ptrIsNull` decides it in `execCoreCallOp`: a provenance-free pointer is null
iff its offset is `0`; a pointer in bounds or one past the end of a known
allocation is not null; and a pointer into an unknown allocation or out of
bounds of a known one (which may alias address `0` at runtime) fails closed
with `.unsupported`. `.nonNullNewUnchecked` faults `.undefined` on `true`. -/
noncomputable def nonNullPtrNullInMem (m : MemoryState) (p : PtrVal) :
    Except FaultKind Bool :=
  if !IntWidth.beq p.width .isize then
    .error .unsupported
  else
    match p.allocId with
    | none => .ok (Nat.beq p.offsetBytes.toNat 0)
    | some aid =>
      match findAllocation aid m.allocations with
      | none => .error .unsupported
      | some a =>
        if Nat.ble p.offsetBytes.toNat a.bytes.length then .ok false
        else .error .unsupported

/-- Whether `.struct_ lay fs` is a single-field transparent wrapper around
`inner` (`fieldOffsets = [0]`, `fs = [inner]`, and its size and alignment agree
with `layoutOfTyV2 inner`), matching `core::mem::ManuallyDrop<T>`
(`library/core/src/mem/manually_drop.rs:156-163`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). -/
noncomputable def isTransparentWrapperStructV2 (inner : MirTy)
    (lay : StructLayout) (fs : List MirTy) : Bool :=
  match lay.fieldOffsets, fs with
  | [0], [f] =>
    if !MirTy.beq inner f then
      false
    else
      match layoutOfTyV2 inner with
      | some innerLay =>
        Nat.beq lay.size innerLay.size &&
          Nat.beq lay.alignLog2 innerLay.alignLog2
      | none => false
  | _, _ => false

/-- Whether `muTy` is the lowering of `core::mem::MaybeUninit<inner>` for a
pointer-free payload `inner`: the `.union_` with fields
`[.unit, ManuallyDrop<T>]` (`isTransparentWrapperStructV2` wrapping `inner`)
and the size and alignment of `inner`, matching the pinned definition
(`library/core/src/mem/maybe_uninit.rs:351-358`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "#[lang = "maybe_uninit"]
> #[derive(Copy)]
> #[repr(transparent)]
> #[rustc_pub_transparent]
> pub union MaybeUninit<T> {
>     uninit: (),
>     value: ManuallyDrop<T>,
> }"

`inner` must be inhabited, sized, pointer-free data without function
pointers or interior mutability (`isSupportedV2DataTy` on the union), so
every byte of a `MaybeUninit<inner>` value is provenance-free and
`assume_init`'s `intrinsics::assert_inhabited::<T>()` abort is
unreachable. -/
noncomputable def isMaybeUninitTyV2 (inner : MirTy) : MirTy → Bool
  | .union_ lay [.unit, .struct_ mdLay [f]] =>
    isTransparentWrapperStructV2 inner mdLay [f] &&
      !isUnsizedTy inner && isInhabitedV2Ty inner &&
      !tyContainsUnsafeCellOrAtomic inner &&
      isSupportedV2DataTy (.union_ lay [.unit, .struct_ mdLay [f]]) &&
      (match layoutOfTyV2 inner,
          layoutOfTyV2 (.union_ lay [.unit, .struct_ mdLay [f]]) with
       | some innerLay, some muLay =>
         Nat.beq innerLay.size muLay.size &&
           Nat.beq innerLay.alignLog2 muLay.alignLog2 &&
           Nat.blt muLay.size isizeMaxBytes
       | _, _ => false)
  | _ => false

/-- Byte size of `muTy` when it is `MaybeUninit<inner>` (`isMaybeUninitTyV2`),
or `none` otherwise. -/
noncomputable def maybeUninitSizeV2 (inner muTy : MirTy) : Option Nat :=
  if !isMaybeUninitTyV2 inner muTy then
    none
  else
    (layoutOfTyV2 muTy).map LayoutData.size

/-- Execute `MaybeUninit::<T>::write(&mut self, val: T) -> &mut T` against
`m` for `T = inner` and `self : &mut muTy` holding `p`, returning the updated
memory (`library/core/src/mem/maybe_uninit.rs:573-577`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub const fn write(&mut self, val: T) -> &mut T {
>     *self = MaybeUninit::new(val);
>     // SAFETY: We just initialized this value.
>     unsafe { self.assume_init_mut() }
> }"

Validates `self` as a `&mut MaybeUninit<T>` (`refValidInMem`, which admits
uninitialized bytes) and stores `encodeValV2 inner v`, which is
`MaybeUninit::new(val)`'s byte image (padding bytes uninitialized). A
provenance-free `self` addresses only a zero-sized `T`. -/
noncomputable def execMaybeUninitWrite (m : MemoryState) (inner muTy : MirTy)
    (p : PtrVal) (v : Val) : Except FaultKind MemoryState :=
  if !isMaybeUninitTyV2 inner muTy || !checkValV2 v inner then
    .error .unsupported
  else
    match refValidInMem m .mut muTy (.ptr p) with
    | .error k => .error k
    | .ok () =>
      match layoutOfTyV2 inner, p.allocId with
      | none, _ => .error .unsupported
      | some lay, none =>
        if Nat.blt 0 lay.size then .error .undefined else .ok m
      | some _, some aid => storeIndirectV2 m inner ⟨aid, p.offsetBytes.toNat⟩ v

/-- Apply the lane operation `f` to corresponding lanes of `ls` and `rs` in
lane order, returning the first lane fault. Lists of different lengths are
`.unsupported`. -/
noncomputable def simdZipLanesV2 (f : Val → Val → Except FaultKind Val) :
    List Val → List Val → Except FaultKind (List Val)
  | [], [] => .ok []
  | l :: ls, r :: rs =>
    match f l r with
    | .error k => .error k
    | .ok v =>
      match simdZipLanesV2 f ls rs with
      | .error k => .error k
      | .ok vs => .ok (v :: vs)
  | _, _ => .error .unsupported

/-- Whether `op` is one of the six comparison operators, whose lane result
`simd_{eq, ne, lt, le, gt, ge}` widens to an integer mask lane. -/
noncomputable def simdBinOpIsComparison : BinOp → Bool
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

/-- One lane of a `core::intrinsics::simd` binary intrinsic on `w`-bit
integer lanes, matching `Miri.Interpreter.IntrinsicSimd.eval`
(`vendor/lean-miri/Miri/Interpreter/IntrinsicSimd.lean`): `evalBinOp` on the
two lanes, where `.shlUnchecked` / `.shrUnchecked` fault with `.undefined`
when the shift amount is negative or at least the lane width, and `.div` /
`.rem` fault with `.undefined` on a zero divisor or signed `MIN / -1`. A
comparison's `bool` result becomes the mask lane `!0` (all ones) or `0` of
width `w` and signedness `maskSigned`:

> "let value ← liftResult ((← scalar value).toBool ...)
> writeScalar h choice (← boolElement value (h.placeLayout dest).layout.size)
> dest"
> "private def boolElement (value : Bool) (size : Size) ... :=
> liftResult (Memory.Scalar.fromInt (if value then -1 else 0) size ...)" -/
noncomputable def simdLaneBinOpV2 (op : BinOp) (w : IntWidth)
    (maskSigned : Bool) (l r : Val) : Except FaultKind Val :=
  match evalBinOp op l r with
  | .error k => .error k
  | .ok v =>
    if simdBinOpIsComparison op then
      match v with
      | .bool b =>
        match truncateScalar w maskSigned (if b then Neg.neg 1 else 0) with
        | .error k => .error k
        | .ok (sv, _) => .ok (.scalar sv)
      | _ => .error .unsupported
    else
      match v with
      | .scalar sv => .ok (.scalar sv)
      | _ => .error .unsupported

/-- Execute a lane-wise `core::intrinsics::simd` binary intrinsic `op` on two
operands of the admitted integer SIMD vector
`ty = .simd (.int w s) lanes alignLog2`, matching
`Miri.Interpreter.IntrinsicSimd.eval`'s `binaryName`
branch (`vendor/lean-miri/Miri/Interpreter/IntrinsicSimd.lean`):

> "| \"simd_add\" => some .Add | \"simd_sub\" => some .Sub
> | \"simd_mul\" => some .Mul | \"simd_div\" => some .Div
> | \"simd_rem\" => some .Rem | \"simd_shl\" => some .ShlUnchecked
> | \"simd_shr\" => some .ShrUnchecked | \"simd_and\" => some .BitAnd
> | \"simd_or\" => some .BitOr | \"simd_xor\" => some .BitXor
> | \"simd_eq\" => some .Eq | \"simd_ne\" => some .Ne | \"simd_lt\" => some .Lt
> | \"simd_le\" => some .Le | \"simd_gt\" => some .Gt | \"simd_ge\" => some .Ge"

Both operands must have type `ty` and pass `checkValV2`. A non-comparison
returns a vector of type `ty`. A comparison returns an admitted integer mask
vector `.simd (.int w maskSigned) lanes maskAlign` with the operand's lane
width and count, as `core::intrinsics::simd::simd_eq` requires. Float lanes
are not modeled and fail closed with `.unsupported`. -/
noncomputable def execSimdLanewiseV2 (op : BinOp) (ty : MirTy)
    (args : List (MirTy × Val)) (dstTy : MirTy) : Except FaultKind Val :=
  match ty, args with
  | .simd (.int w s) lanes alignLog2, [(lTy, .array ls), (rTy, .array rs)] =>
    let maskSigned? : Option Bool :=
      if simdBinOpIsComparison op then
        match dstTy with
        | .simd (.int dw ds) dLanes dAlign =>
          if IntWidth.beq dw w && Nat.beq dLanes lanes &&
              simdAdmitted (.int dw ds) dLanes dAlign then
            some ds
          else
            none
        | _ => none
      else if MirTy.beq dstTy ty then
        some s
      else
        none
    match maskSigned? with
    | none => .error .unsupported
    | some maskSigned =>
      if !MirTy.beq lTy ty || !MirTy.beq rTy ty ||
          !simdAdmitted (.int w s) lanes alignLog2 ||
          !checkValV2 (.array ls) ty || !checkValV2 (.array rs) ty then
        .error .unsupported
      else
        match simdZipLanesV2 (simdLaneBinOpV2 op w maskSigned) ls rs with
        | .error k => .error k
        | .ok vs => .ok (.array vs)
  | _, _ => .error .unsupported

/-- Shuffle four dwords in each 128-bit block independently. The two
adjacent i64 lanes form one little-endian block. For output dword `i`,
the corresponding two bits of `imm` select its input within this block.
rust-lang/rust `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`, under
`library/stdarch/crates/core_arch/src/x86/`, `avx2.rs:2635-2655` and
`avx512f.rs:24647-24676`:
> "MASK as u32 & 0b11,"
> "(MASK as u32 >> 2) & 0b11,"
> "(MASK as u32 >> 4) & 0b11,"
> "(MASK as u32 >> 6) & 0b11," -/
noncomputable def x86Shuffle (imm : Nat) :
    List Val → Except FaultKind (List Val)
  | [] => .ok []
  | .scalar lo :: .scalar hi :: rest =>
    let block := Nat.lor lo.bits.toNat (Nat.shiftLeft hi.bits.toNat 64)
    let pick := fun i =>
      let index := Nat.land (Nat.shiftRight imm (2 * i)) 3
      Nat.land (Nat.shiftRight block (32 * index)) 4294967295
    let pair := fun i => x86Lane (Nat.lor (pick i) (Nat.shiftLeft (pick (i + 1)) 32))
    match x86Shuffle imm rest with
    | .ok tail => .ok (pair 0 :: pair 2 :: tail)
    | .error k => .error k
  | _ => .error .unsupported

/-- Logical shifts operate on bits and zero counts of 64 or more.
rust-lang/rust `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`, under
`library/stdarch/crates/core_arch/src/x86/`, `sse2.rs:830-838`,
`avx2.rs:2865-2874,3284-3293`, and `avx512f.rs:20341-20350,20499-20508`:
> "if IMM8 >= 64 {"
> "_mm_setzero_si128()"
> "_mm256_setzero_si256()"
> "_mm512_setzero_si512()"
> "transmute(simd_shr(a.as_u64x2(), u64x2::splat(IMM8 as u64)))"
> "transmute(simd_shr(a.as_u64x4(), u64x4::splat(IMM8 as u64)))"
> "transmute(simd_shl(a.as_u64x8(), u64x8::splat(IMM8 as u64)))" -/
noncomputable def x86Shift (left : Bool) (imm : Nat) :
    List Val → Except FaultKind (List Val)
  | [] => .ok []
  | .scalar v :: rest =>
    let n := if Nat.ble 64 imm then 0
      else if left then Nat.shiftLeft v.bits.toNat imm
      else Nat.shiftRight v.bits.toNat imm
    match x86Shift left imm rest with
    | .ok tail => .ok (x86Lane n :: tail)
    | .error k => .error k
  | _ => .error .unsupported

/-- `_mm_srli_epi64`, the one operation of `execX86V2` that has a version for
`__m128i`. This makes the same checks as `execX86V2` for the wider vectors. -/
noncomputable def execX86M128V2 (op : CoreCallOp)
    (args : List (MirTy × Val)) (dstTy : MirTy) : Except FaultKind Val :=
  match op, args with
  | .x86SrliEpi64 ty imm, [(t, .array vs)] =>
    if !MirTy.beq ty (.simd (.int .i64 true) 2 4) ||
        !MirTy.beq dstTy ty || !MirTy.beq t ty ||
        !checkValV2 (.array vs) ty || !Nat.blt imm 256 then
      .error .unsupported
    else
      match x86Shift false imm vs with
      | .ok xs => .ok (.array xs)
      | .error k => .error k
  | _, _ => .error .unsupported

/-- Integer x86 stdarch operations. Reject any mismatch in input and
result types, layout, lane validity, arity or 8-bit immediate. The caller
feature check runs in capture for each authenticated sysroot path.
rust-lang/rust `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`, under
`library/stdarch/crates/core_arch/src/x86/`:

* `avx2.rs:2216-2223`, `avx512f.rs:1740-1747` multiply the low halves:
  > "let mask = u64x4::splat(u32::MAX as u64);"
  > "let mask = u64x8::splat(u32::MAX as u64);"
  > "transmute(simd_mul(simd_and(a, mask), simd_and(b, mask)))"
* `avx.rs:2807-2809`, `avx512f.rs:31229-31231` replicate the dword:
  > "i32x8::splat(a).as_m256i()"
  > "unsafe { transmute(i32x16::splat(a)) }"
* `avx.rs:2578-2580`, `avx512f.rs:16943-16954` reverse the arguments:
  > "_mm256_setr_epi64x(d, c, b, a)"
  > "_mm512_setr_epi64(e7, e6, e5, e4, e3, e2, e1, e0)" -/
noncomputable def execX86V2 (op : CoreCallOp)
    (args : List (MirTy × Val)) (dstTy : MirTy) : Except FaultKind Val :=
  match dstTy with
  | .simd (.int .i64 true) lanes align =>
    if !(Nat.beq lanes 4 && Nat.beq align 5 || Nat.beq lanes 8 && Nat.beq align 6)
        || !args.all (fun a => checkValV2 a.2 a.1) then
      execX86M128V2 op args dstTy
    else
      match op, args with
      | .x86Set1Epi32 ty, [(.int .i32 true, .scalar v)] =>
        if !MirTy.beq dstTy ty then .error .unsupported
        else
          let n := v.bits.toNat
          .ok (.array (List.replicate lanes (x86Lane (Nat.lor n (Nat.shiftLeft n 32)))))
      | .x86SetEpi64 ty, _ =>
        if !MirTy.beq dstTy ty || !Nat.beq args.length lanes ||
            !args.all (fun a => MirTy.beq a.1 (.int .i64 true)) then
          .error .unsupported
        else .ok (.array (args.map Prod.snd).reverse)
      | .x86MulEpu32 ty, [(lt, .array ls), (rt, .array rs)] =>
        if !MirTy.beq dstTy ty || !MirTy.beq lt ty || !MirTy.beq rt ty then
          .error .unsupported
        else
          let mul := fun a b =>
            match a, b with
            | Val.scalar x, Val.scalar y =>
              Except.ok (x86Lane (Nat.land x.bits.toNat 4294967295 *
                Nat.land y.bits.toNat 4294967295))
            | _, _ => .error FaultKind.unsupported
          match simdZipLanesV2 mul ls rs with
          | .ok vs => .ok (.array vs)
          | .error k => .error k
      | .x86ShuffleEpi32 ty imm, [(t, .array vs)]
      | .x86SrliEpi64 ty imm, [(t, .array vs)]
      | .x86SlliEpi64 ty imm, [(t, .array vs)] =>
        if !MirTy.beq dstTy ty || !MirTy.beq t ty || !Nat.blt imm 256 then
          .error .unsupported
        else
          let result := match op with
            | .x86ShuffleEpi32 _ _ => x86Shuffle imm vs
            | .x86SrliEpi64 _ _ => x86Shift false imm vs
            | .x86SlliEpi64 _ _ => x86Shift true imm vs
            | _ => .error .unsupported
          match result with
          | .ok xs => .ok (.array xs)
          | .error k => .error k
      | _, _ => .error .unsupported
  | _ => .error .unsupported

/-- An unsigned vector lane that keeps the low `w` bits of `n`. The NEON
storage types have unsigned lanes, see `neonTransferV2`. -/
noncomputable def neonLaneV2 (w : IntWidth) (n : Nat) : Val :=
  .scalar ⟨w, false, truncateBits w (BitVec.ofNat 128 n)⟩

/-- Apply `f` to both lanes and keep the low `w` bits of each result. -/
noncomputable def neonMapV2 (w : IntWidth) (f : Nat → Nat) :
    List Val → Except FaultKind Val
  | [.scalar x, .scalar y] =>
    .ok (.array [neonLaneV2 w (f x.bits.toNat), neonLaneV2 w (f y.bits.toNat)])
  | _ => .error .unsupported

/-- NEON operations on registers. Reject any mismatch in input and result
types, lane validity, arity or immediate range. rust-lang/rust
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`, under
`library/stdarch/crates/core_arch/src/`,
`arm_shared/neon/mod.rs:70,83,95,101`:
> "pub struct uint32x2_t(2 x pub(crate) u32);"
> "pub struct uint8x16_t(16 x pub(crate) u8);"
> "pub struct uint32x4_t(4 x pub(crate) u32);"
> "pub struct uint64x2_t(2 x pub(crate) u64);"

In `arm_shared/neon/generated.rs`:

* 46341-46343 and 46362-46364, `vreinterpretq_u32_u8` and
  `vreinterpretq_u64_u8`, keep the 16 bytes. The target's byte order makes
  the first byte of each lane its least significant byte on little-endian
  machines and its most significant byte on big-endian machines.
  > "unsafe { transmute(a) }"
* 32103-32105, `vmovn_u64`, keeps the low half of each lane:
  > "unsafe { simd_cast(a) }"
* 56712-56715, `vshrn_n_u64`, keeps the low half of each shifted lane:
  > "static_assert!(N >= 1 && N <= 32);"
  > "unsafe { simd_cast(simd_shr(a, vdupq_n_u64(N as _))) }"
* 14554-14557, `vextq_u64`, the `target_endian = "little"` definition:
  > "static_assert_uimm_bits!(N, 1);"
  > "unsafe { simd_shuffle!(a, b, [N as u32, N as u32 + 1]) }"
* 14578-14586, the `target_endian = "big"` definition, which reverses the lanes
  of both arguments and of the result. A count of 1 therefore selects `b[1]`
  and `a[0]`:
  > "let a: uint64x2_t = simd_shuffle!(a, a, [1, 0]);
  > let b: uint64x2_t = simd_shuffle!(b, b, [1, 0]);
  > let ret_val: uint64x2_t = simd_shuffle!(a, b, [N as u32, N as u32 + 1]);
  > simd_shuffle!(ret_val, ret_val, [1, 0])"
* 56569-56577, `vshrq_n_u64`. A count of 64 clears both lanes, which is also
  what shifting a 64-bit number by 64 gives:
  > "static_assert!(N >= 1 && N <= 64);"
  > "let n: i32 = if N == 64 {
  >     return vdupq_n_u64(0);
  > } else {
  >     N
  > };
  > unsafe { simd_shr(a, vdupq_n_u64(n as _)) }"
* 55556-55559, `vshlq_n_u64`:
  > "static_assert_uimm_bits!(N, 6);"
  > "unsafe { simd_shl(a, vdupq_n_u64(N as _)) }"
* 33670-33672, `vmull_u32`, widens before it multiplies:
  > "unsafe { simd_mul(simd_cast(a), simd_cast(b)) }"
* 29925-29927, `vmlal_u32`. `simd_add` wraps (`core::intrinsics::simd`):
  > "unsafe { simd_add(a, vmull_u32(b, c)) }"
* 17172-17174 and 15611-15613, `vget_low_u32` and `vget_high_u32`, select
  opposite halves.
  > "unsafe { simd_shuffle!(a, a, [0, 1]) }"
  > "unsafe { simd_shuffle!(a, a, [2, 3]) }"
  On big-endian targets both functions reverse the input and the result
  (17190-17196 and 15633-15639). This exchanges the halves and preserves
  the order within each half.
  > "let a: uint32x4_t = simd_shuffle!(a, a, [3, 2, 1, 0]);"
  > "simd_shuffle!(ret_val, ret_val, [1, 0])"

In `aarch64/neon/generated.rs`:

* 28960-28962 and 29756-29758, `vuzp1q_u32` and `vuzp2q_u32`, take alternate
  lanes of the concatenated inputs.
  > "unsafe { simd_shuffle!(a, b, [0, 2, 4, 6]) }"
  > "unsafe { simd_shuffle!(a, b, [1, 3, 5, 7]) }"
  On big-endian targets both reverse each input and the result (28973-28980
  and 29769-29776). The selected parity flips and the lanes from `b` come
  first.
  > "let a: uint32x4_t = simd_shuffle!(a, a, [3, 2, 1, 0]);"
  > "let b: uint32x4_t = simd_shuffle!(b, b, [3, 2, 1, 0]);"
  > "simd_shuffle!(ret_val, ret_val, [3, 2, 1, 0])"
* 13013-13017, `vmlal_high_u32`, takes the high half of each multiplicand
  before the same widening multiply and wrapping addition as `vmlal_u32`.
  > "let b = vget_high_u32(b);
  > let c = vget_high_u32(c);
  > vmlal_u32(a, b, c)"

`static_assert_uimm_bits!` (`macros.rs:40`) checks:
> "0 <= $imm && $imm < (1 << $bits),"

In `library/core/src/intrinsics/simd/mod.rs`, `simd_add` (64-70) specifies
> "For integers, wrapping arithmetic is used."

An integer `simd_cast` (209)
> "truncates or extends the value, maintaining the sign for signed integers." -/
noncomputable def execNeonV2 (op : CoreCallOp)
    (args : List (MirTy × Val)) (dstTy : MirTy) : Except FaultKind Val :=
  let u8x16 := MirTy.simd (.int .i8 false) 16 4
  let u64x2 := MirTy.simd (.int .i64 false) 2 4
  let u32x2 := MirTy.simd (.int .i32 false) 2 3
  let u32x4 := MirTy.simd (.int .i32 false) 4 4
  let typed := fun dst =>
    MirTy.beq dstTy dst && args.all (fun a => checkValV2 a.2 a.1)
  let reinterpret : MirTy → Val → Except FaultKind Val := fun dst v =>
    if !typed dst then .error .unsupported
    else
      match encodeValV2 profileV2TargetEndian u8x16 v with
      | .error k => .error k
      | .ok bytes =>
        match decodeValV2 profileV2TargetEndian dst bytes with
        | .ok (some r) => .ok r
        | .ok none => .error .undefined
        | .error k => .error k
  match op, args with
  | .neonReinterpretU64U8, [(.simd (.int .i8 false) 16 4, v)] =>
    reinterpret u64x2 v
  | .neonReinterpretU32U8, [(.simd (.int .i8 false) 16 4, v)] =>
    reinterpret u32x4 v
  | .neonUzp1U32, [(.simd (.int .i32 false) 4 4, .array [a0, a1, a2, a3]),
      (.simd (.int .i32 false) 4 4, .array [b0, b1, b2, b3])] =>
    if !typed u32x4 then .error .unsupported
    else
      match profileV2TargetEndian with
      | .little => .ok (.array [a0, a2, b0, b2])
      | .big => .ok (.array [b1, b3, a1, a3])
  | .neonUzp2U32, [(.simd (.int .i32 false) 4 4, .array [a0, a1, a2, a3]),
      (.simd (.int .i32 false) 4 4, .array [b0, b1, b2, b3])] =>
    if !typed u32x4 then .error .unsupported
    else
      match profileV2TargetEndian with
      | .little => .ok (.array [a1, a3, b1, b3])
      | .big => .ok (.array [b0, b2, a0, a2])
  | .neonGetLowU32, [(.simd (.int .i32 false) 4 4, .array [a0, a1, a2, a3])] =>
    if !typed u32x2 then .error .unsupported
    else
      match profileV2TargetEndian with
      | .little => .ok (.array [a0, a1])
      | .big => .ok (.array [a2, a3])
  | .neonMovnU64, [(.simd (.int .i64 false) 2 4, .array vs)] =>
    if !typed u32x2 then .error .unsupported
    else neonMapV2 .i32 (fun n => n) vs
  | .neonShrnU64 imm, [(.simd (.int .i64 false) 2 4, .array vs)] =>
    if !typed u32x2 || !(Nat.ble 1 imm && Nat.ble imm 32) then
      .error .unsupported
    else neonMapV2 .i32 (fun n => Nat.shiftRight n imm) vs
  | .neonShrU64 imm, [(.simd (.int .i64 false) 2 4, .array vs)] =>
    if !typed u64x2 || !(Nat.ble 1 imm && Nat.ble imm 64) then
      .error .unsupported
    else neonMapV2 .i64 (fun n => Nat.shiftRight n imm) vs
  | .neonShlU64 imm, [(.simd (.int .i64 false) 2 4, .array vs)] =>
    if !typed u64x2 || !Nat.ble imm 63 then .error .unsupported
    else neonMapV2 .i64 (fun n => Nat.shiftLeft n imm) vs
  | .neonExtU64 imm, [(.simd (.int .i64 false) 2 4, .array [a0, a1]),
      (.simd (.int .i64 false) 2 4, .array [b0, b1])] =>
    if !typed u64x2 then .error .unsupported
    else
      match imm with
      | 0 => .ok (.array [a0, a1])
      | 1 =>
        match profileV2TargetEndian with
        | .little => .ok (.array [a1, b0])
        | .big => .ok (.array [b1, a0])
      | _ => .error .unsupported
  | .neonMullU32, [(.simd (.int .i32 false) 2 3, .array [.scalar a, .scalar b]),
      (.simd (.int .i32 false) 2 3, .array [.scalar c, .scalar d])] =>
    if !typed u64x2 then .error .unsupported
    else
      .ok (.array [neonLaneV2 .i64 (a.bits.toNat * c.bits.toNat),
        neonLaneV2 .i64 (b.bits.toNat * d.bits.toNat)])
  | .neonMlalHighU32,
      [(.simd (.int .i64 false) 2 4, .array [.scalar x, .scalar y]),
       (.simd (.int .i32 false) 4 4,
         .array [.scalar a0, .scalar a1, .scalar a2, .scalar a3]),
       (.simd (.int .i32 false) 4 4,
         .array [.scalar b0, .scalar b1, .scalar b2, .scalar b3])] =>
    if !typed u64x2 then .error .unsupported
    else
      let mlal := fun (acc a b : ScalarVal) =>
        neonLaneV2 .i64 (acc.bits.toNat + a.bits.toNat * b.bits.toNat)
      match profileV2TargetEndian with
      | .little => .ok (.array [mlal x a2 b2, mlal y a3 b3])
      | .big => .ok (.array [mlal x a0 b0, mlal y a1 b1])
  | .neonMlalU32, [(.simd (.int .i64 false) 2 4, .array [.scalar x, .scalar y]),
      (.simd (.int .i32 false) 2 3, .array [.scalar a, .scalar b]),
      (.simd (.int .i32 false) 2 3, .array [.scalar c, .scalar d])] =>
    if !typed u64x2 then .error .unsupported
    else
      .ok (.array
        [neonLaneV2 .i64 (x.bits.toNat + a.bits.toNat * c.bits.toNat),
          neonLaneV2 .i64 (y.bits.toNat + b.bits.toNat * d.bits.toNat)])
  | _, _ => .error .unsupported

/-- The `ptr.cast()` of the NEON memory intrinsics. It changes the pointee
from the element type to the vector type and keeps the pointer value. Their
bodies then are the modeled unaligned accesses. rust-lang/rust
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`,
`library/stdarch/crates/core_arch/src/aarch64/neon/generated.rs:10098,10164`
and `:24879`:
> "crate::ptr::read_unaligned(ptr.cast())"
> "crate::ptr::write_unaligned(ptr.cast(), a)" -/
noncomputable def neonPtrCastV2 (m : Mutability) (ty : MirTy) :
    List (MirTy × Val) → Option (List (MirTy × Val))
  | (.rawPtr k e, .ptr p) :: rest =>
    match neonTransferV2 m ty with
    | some (elem, _) =>
      if Mutability.beq k m && MirTy.beq e elem then
        some ((.rawPtr m ty, .ptr p) :: rest)
      else none
    | none => none
  | _ => none

/-- Execute a closed-world `CoreCallOp` primitive in Profile v2 against memory
`m`. Every argument and result is checked against the callee's `core`
signature, and any mismatch is `.unsupported`.

- `.sliceLen`: `<[T]>::len(&self)` is `ptr::metadata(self)`
  (`library/core/src/slice/mod.rs:116-118`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), so it reads no element and is
  admitted for every slice element type `refValidInMem` admits. Lean also
  re-validates the `&[T]` argument, which is conservative: a reference passed
  to a function is considered live. On raw slice pointers (`*const [T]` /
  `*mut [T]`), `.sliceLen` models `<*const [T]>::len` and `<*mut [T]>::len`
  (`library/core/src/ptr/const_ptr.rs:1459-1461`,
  `library/core/src/ptr/mut_ptr.rs:1736-1738`, same pin), which return
  `ptr::metadata(self)` directly without dereferencing, alignment, or
  `refValidInMem` checks (even on null or dangling raw slice pointers).
- `.sliceAsPtr elem` / `.sliceAsMutPtr elem`: `<[T]>::as_ptr(&self) -> *const T`
  and `<[T]>::as_mut_ptr(&mut self) -> *mut T`
  (`library/core/src/slice/mod.rs:722-760`, same pin):

  > "pub const fn as_ptr(&self) -> *const T {
  >     self as *const [T] as *const T
  > }"
  > "#[rustc_no_writable]
  > pub const fn as_mut_ptr(&mut self) -> *mut T {
  >     self as *mut [T] as *mut T
  > }"

  Validates the `&[T]` / `&mut [T]` reference via `refValidInMem` and returns
  its data pointer `.ptr p` preserving provenance. Under Tree Borrows
  (`execCoreCallTb`), `as_mut_ptr` runs its transient `FnEntry` retag with
  `implicitWrites := false` matching `#[rustc_no_writable]`, so the returned
  raw pointer begins in `Reserved` rather than `Unique`.
- `.sliceFromRawParts elem` / `.sliceFromRawPartsMut elem`:
  `core::slice::from_raw_parts` and `core::slice::from_raw_parts_mut`
  (`library/core/src/slice/raw.rs:124-196`, same pin):

  > "&*ptr::slice_from_raw_parts(data, len)"
  > "&mut *ptr::slice_from_raw_parts_mut(data, len)"

  Validates non-null, alignment, `len * size_of::<T>() <= isize::MAX`,
  single live allocation containment, mutability (for `.mut` with
  `len * size > 0`), and initialized valid `elem` values via `refValidInMem`,
  and returns `.slicePtr p len`. Under Tree Borrows (`execCoreCallTb`),
  reborrows the raw pointer's tag into a shared `&[T]` / mutable `&mut [T]`
  reference via `tbReborrowVal`.
- `.sliceGetUncheckedRangeTo`/`RangeFrom`/`Range`: see
  `sliceGetUncheckedCheck`. The input integer-slice reference is
  validated at its own mutability `inMut`. Capture produces these only for
  `get_unchecked(&self)` on `[Int]`, as `&[Int] -> &[Int]`, so the
  `&[Int] -> &mut [Int]` arm (`.undefined`) is unreachable.
- `.sliceGetUncheckedIndex`: `<[T]>::get_unchecked(idx: usize) -> &T` and
  `<[T]>::get_unchecked_mut(idx: usize) -> &mut T` for sized ref-free elements
  and owned data (`library/core/src/slice/index.rs:237-267`,
  `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), UB when
  `idx >= len`.
- `.ptrAdd`: see `ptrAddInMem`.
- `.ptrOffset`, `.ptrSub`: checked signed/unsigned element-stride pointer
  arithmetic via `ptrOffsetInMem` / `ptrSubInMem` (`execPtrElemArith`).
- `.ptrWrappingOffset`, `.ptrWrappingAdd`, `.ptrWrappingSub`: modular 64-bit
  element-stride wrapping pointer arithmetic preserving provenance without UB
  via `ptrWrappingAdd` / `ptrWrappingSub` (`execPtrElemArith`).
- `.ptrByteOffset`, `.ptrByteAdd`, `.ptrByteSub`, `.ptrWrappingByteOffset`,
  `.ptrWrappingByteAdd`, `.ptrWrappingByteSub`: byte-stride (`elemSize = 1`)
  variants for sized and unsized (`[T]` / `str`) raw pointers via
  `execPtrByteArith`, preserving wide-pointer metadata.
- `.ptrIsNull`: returns `true` iff a provenance-free pointer has offset `0`
  (considering only the data pointer for slice raw pointers), returns `false`
  for a pointer in bounds or one-past-the-end of a known allocation, and fails
  closed with `.unsupported` on unknown allocations or out-of-bounds
  provenance offsets (`library/core/src/ptr/{const_ptr,mut_ptr}.rs:22-35`,
  `library/core/src/ptr/docs/is_null.md:1-18`,
  `library/core/src/ptr/mod.rs:126-141`, same pin):

  > "Note that unsized types have many possible null pointers, as only the
  > raw data pointer is considered, not their length, vtable, etc."
  > "In-bounds pointers are never null, so the method will never panic for
  > such pointers."
  > "To remain maximally conservative, we stop execution when we don't
  > know whether the pointer is null or not."
- `.ptrNull`: returns the provenance-free zero-address thin raw pointer
  `.ptr ⟨none, 0, .isize⟩` for any sized admitted pointee `pointee`
  (`!isUnsizedTy pointee && isSupportedV2PointeeTy pointee`), performing no
  memory access and never raising UB at construction time
  (`library/core/src/ptr/mod.rs:1488-1519`, same pin):

  > "pub const fn null<T: ?Sized + Thin>() -> *const T"
  > "pub const fn null_mut<T: ?Sized + Thin>() -> *mut T"
- `.ptrSliceFromRawParts`: takes `(data: *const/*mut elem, len: usize)` and
  returns the wide raw slice pointer
  `.slicePtr p (UInt64.ofNat lenSv.bits.toNat)` at `*const [elem]` /
  `*mut [elem]` (`isSizedNoRefV2Ty elem`), preserving `data`'s exact address
  and provenance and `len` metadata with no dereference, bounds, null, or
  alignment check at construction time
  (`library/core/src/ptr/mod.rs:1596-1636`, same pin):

  > "pub const fn slice_from_raw_parts<T>(data: *const T, len: usize)"
  > "pub const fn slice_from_raw_parts_mut<T>(data: *mut T, len: usize)"
- `.ptrIsAligned`: checks `offset % 2^lay.alignLog2 == 0` for `alignLog2 = 0`
  or provenance-free pointers, and for provenance-bearing pointers checks
  `offset % 2^lay.alignLog2 == 0` only when `lay.alignLog2 ≤ a.alignLog2`,
  failing closed with `.unsupported` when the allocation's modeled alignment
  bound is smaller than the pointee's (since a lower bound does not fix
  whether the runtime base address happens to satisfy the stricter alignment;
  `library/core/src/ptr/const_ptr.rs:1332-1337`,
  `library/core/src/ptr/mut_ptr.rs:1598-1603`, same pin):

  > "pub fn is_aligned(self) -> bool where T: Sized {
  >     self.is_aligned_to(align_of::<T>())
  > }"
- `.ptrReadUnaligned`: reads `lay.size` bytes with alignment requirement
  `0` (`align = 1`) and decodes a valid `ty` value. It refuses bytes
  carrying provenance except for the checked integer-array read described
  at `execCoreCallOpInBodyOutcome`. A ZST read still requires
  a non-null pointer (failing closed with `.unsupported` on unknown or
  out-of-bounds provenance pointers, matching `.ptrIsNull`;
  `library/core/src/ptr/mod.rs:18-20`, `1744-1748`, `1812-1824`,
  `const_ptr.rs:1207-1213`, `mut_ptr.rs:1299-1305`, same pin):

  > "A [null] pointer is *never* valid for reads/writes."
  > "For memory accesses of [size zero][zst], *every* non-null pointer is
  > valid for reads/writes."
  > "`src` must be [valid] for reads."
  > "`src` must point to a properly initialized value of type `T`."
- `.ptrRead`: aligned bitwise load (`core::ptr::read`, `<*const T>::read`,
  `<*mut T>::read`, `library/core/src/ptr/mod.rs:41-44,1587-1598,1694-1735`,
  `const_ptr.rs:1166-1171`, `mut_ptr.rs:1258-1263`, same pin). Reads
  `lay.size` bytes at alignment `lay.alignLog2`, fails closed with
  `.unsupported` if any read byte carries pointer provenance (`anyByteHasProv`),
  and decodes a valid `ty` value (faulting `.undefined` on null, unaligned,
  dead, out-of-bounds, uninitialized, or invalid bit patterns); for ZSTs,
  requires proper alignment via `checkZeroByteCopyPtr` (allowing aligned null
  pointers per `mod.rs:41,1591,1598,1731`) before decoding `[]`:

  > "`src` must be [valid] for reads or `T` must be a ZST."
  > "`src` must be properly aligned."
  > "Note that even if `T` has size `0`, the pointer must be properly aligned."
- `.usizeUncheckedSub`: UB exactly when `rhs > lhs`, which is the
  precondition of `usize::unchecked_sub`
  (`library/core/src/num/uint_macros.rs:1139-1146`, same pin):

  > "assert_unsafe_precondition!(
  >     check_language_ub,
  >     concat!(stringify!($SelfT), "::unchecked_sub cannot overflow"),
  >     (
  >         lhs: $SelfT = self,
  >         rhs: $SelfT = rhs,
  >     ) => !lhs.overflowing_sub(rhs).1,
  > );"
- `.intFromLeBytes`, `.intFromBeBytes`, `.intFromNeBytes`: reconstruct an
  integer from `[u8; size_of::<Self>()]` via `decodeUInt`, matching
  `library/core/src/num/uint_macros.rs:{4054-4056,4083-4085,4126-4129}` and
  `library/core/src/num/int_macros.rs:{3856-3858,3885-3887,3928-3931}`
  (same pin):

  > "pub const fn from_le_bytes(bytes: [u8; size_of::<Self>()]) -> Self {
  >     Self::from_le(Self::from_ne_bytes(bytes))
  > }"
  > "pub const fn from_be_bytes(bytes: [u8; size_of::<Self>()]) -> Self {
  >     Self::from_be(Self::from_ne_bytes(bytes))
  > }"
  > "pub const fn from_ne_bytes(bytes: [u8; size_of::<Self>()]) -> Self {
  >     unsafe { mem::transmute(bytes) }
  > }"
- `.intToLeBytes`, `.intToBeBytes`, `.intToNeBytes`: convert an integer to
  `[u8; size_of::<Self>()]` in little-endian, big-endian, or
  `profileV2TargetEndian` native byte order (`encodeUInt`).
- `.intFrom`: the lossless integer conversion
  `<$large as From<$small>>::from` (`execIntFrom`), an `IntToInt` cast of the
  argument for the pairs that `intFromPairAdmitted` admits.
- `.intTryFrom`: the checked integer conversion
  `<$target as TryFrom<$source>>::try_from` (`execIntTryFrom`), `Ok` of the
  `IntToInt` cast of an argument in the range of `$target` and otherwise
  `Err(TryFromIntError(_))`, for the pairs that `intTryFromPairAdmitted`
  admits.
- `.memSizeOf`: returns `lay.size` from `layoutOfTyV2 ty` for sized Profile v2
  types, matching `library/core/src/mem/mod.rs:373-375` (same pin). A size of
  `isize::MAX + 1` bytes or more, which `rustc`'s layout computation rejects,
  fails closed with `.unsupported` instead of truncating:

  > "pub const fn size_of<T>() -> usize {
  >     <T as SizedTypeProperties>::SIZE
  > }"
- `.memZeroed`: decodes `zeroLay.size` zero bytes
  (`List.replicate zeroLay.size 0`) via `decodeValV2 profileV2TargetEndian ty`
  for sized, non-heap-handle Profile v2 types. When all-zero bytes are valid
  for `ty`, this produces the zeroed value matching
  `library/core/src/mem/mod.rs:710-716` (same pin):

  > "pub const unsafe fn zeroed<T>() -> T {
  >     unsafe {
  >         intrinsics::assert_zero_valid::<T>();
  >         MaybeUninit::zeroed().assume_init()
  >     }
  > }"

  For types where all-zero bytes are invalid (such as `&T`, `!`, or enums
  without a zero discriminant), `rustc` either aborts via `panic_nounwind`
  (`assert_zero_valid`) or, where the default lax init check does not inspect
  composite elements (such as arrays of such enums), exhibits UB. Anneal
  intentionally fails closed with `.unsupported` whenever decoding/validating
  all-zero bytes fails (or when layout/handle checks fail), so it neither
  treats a defined abort as `.undefined` nor claims to model that UB.
- `.memSizeOfVal`: validates the input `&pointee` reference (`refValidInMem`)
  and returns `lay.size` for sized Profile v2 pointees, byte length `len` for
  unsized `str`, or `len * elemLay.size` for unsized `[T]` (over sized-no-ref
  or owned-data elements whose layout matches `rustc`), failing closed with
  `.unsupported` when the byte size reaches `isizeMaxBytes`, matching
  `library/core/src/mem/mod.rs:401-404` (same pin):

  > "pub const fn size_of_val<T: ?Sized>(val: &T) -> usize {
  >     unsafe { intrinsics::size_of_val(val) }
  > }"
- `.strAsBytes`: validates `&str` (`refValidInMem m .shared .str ...`) and
  returns the identical `.slicePtr p len` at `&[u8]`, matching
  `library/core/src/str/mod.rs:498-501` (same pin):

  > "pub const fn as_bytes(&self) -> &[u8] {
  >     unsafe { mem::transmute(self) }
  > }"
- `.ptrCast`: preserves raw pointer address and provenance across thin-to-thin,
  wide-to-thin (dropping slice/`str` metadata), and same-pointee slice/`str`
  wide-to-wide `*const T -> *const U` (`.shared`) or `*mut T -> *mut U` (`.mut`)
  casts without dereferencing, matching
  `library/core/src/ptr/const_ptr.rs:48-50` and
  `library/core/src/ptr/mut_ptr.rs:31-33` (same pin):

  > "pub const fn cast<U>(self) -> *const U { self as _ }"
  > "pub const fn cast<U>(self) -> *mut U { self as _ }"

  On the `*mut T` model of `NonNull<T>`, `.ptrCast .mut` is also
  `NonNull::<T>::cast::<U>` and `NonNull::<T>::as_ptr`
  (`library/core/src/ptr/non_null.rs:398-404,499-502`, same pin):

  > "unsafe { mem::transmute::<Self, *mut T>(self) }"
  > "unsafe { transmute(self.as_ptr() as *mut U) }"
- `.nonNullNewUnchecked`: `NonNull::<T>::new_unchecked(ptr: *mut T)` returns
  `ptr` unchanged as the `*mut T` model of `NonNull<T>` when `ptr` is
  non-null, and faults with `.undefined` when it is null, deciding nullness of
  the (data) pointer as `.ptrIsNull` does (`nonNullPtrNullInMem`, failing
  closed with `.unsupported` when that is unknown;
  `library/core/src/ptr/non_null.rs:213-218,230-239`, same pin):

  > "// NEVER DO THAT!!! This is undefined behavior. ...
  > let ptr = unsafe { NonNull::<u32>::new_unchecked(std::ptr::null_mut()) };"
  > "assert_unsafe_precondition!(
  >     check_language_ub,
  >     "NonNull::new_unchecked requires that the pointer is non-null",
  >     (ptr: *mut () = ptr as *mut ()) => !ptr.is_null()
  > );
  > transmute(ptr)"

  A failed check either aborts (`panic_nounwind`, when UB checks are enabled)
  or produces an invalid `NonNull`; both fault here.
A failed `core` precondition faults with `.undefined` instead of panicking, so
none of these calls unwinds. -/
noncomputable def execCoreCallOp (m : MemoryState) (op : CoreCallOp)
    (args : List (MirTy × Val)) (dstTy : MirTy)
    (arrayBody : Option Body := none) : Except FaultKind Val :=
  match op, args with
  | .x86Detect _ detected, [] =>
    if MirTy.beq dstTy .bool then .ok (.bool detected) else .error .unsupported
  | .sliceLen, [(.ref reqMut (.slice elem), .slicePtr p len)] =>
    if !MirTy.beq dstTy (.int .isize false) then
      .error .unsupported
    else
      match refValidInMem m reqMut (.slice elem) (.slicePtr p len) with
      | .error k => .error k
      | .ok () =>
        .ok (.scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩)
  | .sliceLen, [(.rawPtr _ (.slice elem), .slicePtr _ len)] =>
    if !MirTy.beq dstTy (.int .isize false) || !isSupportedV2PointeeTy elem then
      .error .unsupported
    else
      .ok (.scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩)
  | .sliceAsPtr elem, [(.ref .shared (.slice argElem), .slicePtr p len)] =>
    if !MirTy.beq elem argElem || !MirTy.beq dstTy (.rawPtr .shared elem) ||
        isUnsizedTy elem || !isSupportedV2PointeeTy elem ||
        !IntWidth.beq p.width .isize then
      .error .unsupported
    else
      match refValidInMem m .shared (.slice elem) (.slicePtr p len) with
      | .error k => .error k
      | .ok () => .ok (.ptr p)
  | .sliceAsMutPtr elem, [(.ref .mut (.slice argElem), .slicePtr p len)] =>
    if !MirTy.beq elem argElem || !MirTy.beq dstTy (.rawPtr .mut elem) ||
        isUnsizedTy elem || !isSupportedV2PointeeTy elem ||
        !IntWidth.beq p.width .isize then
      .error .unsupported
    else
      match refValidInMem m .mut (.slice elem) (.slicePtr p len) with
      | .error k => .error k
      | .ok () => .ok (.ptr p)
  | .sliceFromRawParts elem,
      [(.rawPtr .shared argElem, .ptr p), (.int .isize false, .scalar lenSv)] =>
    if !MirTy.beq elem argElem || !MirTy.beq dstTy (.ref .shared (.slice elem)) ||
        isUnsizedTy elem || !isSupportedV2PointeeTy elem ||
        !IntWidth.beq p.width .isize || !lenSv.wf then
      .error .unsupported
    else
      let len := UInt64.ofNat (truncateBits .isize lenSv.bits).toNat
      match refValidInMem m .shared (.slice elem) (.slicePtr p len) with
      | .error k => .error k
      | .ok () => .ok (.slicePtr p len)
  | .sliceFromRawPartsMut elem,
      [(.rawPtr .mut argElem, .ptr p), (.int .isize false, .scalar lenSv)] =>
    if !MirTy.beq elem argElem || !MirTy.beq dstTy (.ref .mut (.slice elem)) ||
        isUnsizedTy elem || !isSupportedV2PointeeTy elem ||
        !IntWidth.beq p.width .isize || !lenSv.wf then
      .error .unsupported
    else
      let len := UInt64.ofNat (truncateBits .isize lenSv.bits).toNat
      match refValidInMem m .mut (.slice elem) (.slicePtr p len) with
      | .error k => .error k
      | .ok () => .ok (.slicePtr p len)
  | .sliceGetUncheckedRangeTo,
      [(.ref inMut (.slice (.int w s)), .slicePtr p len),
       (.rangeTo (.int .isize false), .rangeTo endOff)] =>
    match dstTy with
    | .ref outMut (.slice (.int outW outS)) =>
      if !IntWidth.beq w outW || !(s == outS) then
        .error .unsupported
      else if Mutability.beq inMut .shared && Mutability.beq outMut .mut then
        .error .undefined
      else
        match refValidInMem m inMut (.slice (.int w s)) (.slicePtr p len) with
        | .error k => .error k
        | .ok () =>
          sliceGetUncheckedCheck m p len.toNat 0 endOff.toNat w.byteSize
    | _ => .error .unsupported
  | .sliceGetUncheckedRangeFrom,
      [(.ref inMut (.slice (.int w s)), .slicePtr p len),
       (.rangeFrom (.int .isize false), .rangeFrom startOff)] =>
    match dstTy with
    | .ref outMut (.slice (.int outW outS)) =>
      if !IntWidth.beq w outW || !(s == outS) then
        .error .unsupported
      else if Mutability.beq inMut .shared && Mutability.beq outMut .mut then
        .error .undefined
      else
        match refValidInMem m inMut (.slice (.int w s)) (.slicePtr p len) with
        | .error k => .error k
        | .ok () =>
          sliceGetUncheckedCheck m p len.toNat startOff.toNat len.toNat
            w.byteSize
    | _ => .error .unsupported
  | .sliceGetUncheckedRange,
      [(.ref inMut (.slice (.int w s)), .slicePtr p len),
       (.range (.int .isize false), .range startOff endOff)] =>
    match dstTy with
    | .ref outMut (.slice (.int outW outS)) =>
      if !IntWidth.beq w outW || !(s == outS) then
        .error .unsupported
      else if Mutability.beq inMut .shared && Mutability.beq outMut .mut then
        .error .undefined
      else
        match refValidInMem m inMut (.slice (.int w s)) (.slicePtr p len) with
        | .error k => .error k
        | .ok () =>
          sliceGetUncheckedCheck m p len.toNat startOff.toNat endOff.toNat
            w.byteSize
    | _ => .error .unsupported
  | .sliceGetUncheckedIndex,
      [(.ref inMut (.slice elem), .slicePtr p len),
       (.int .isize false, .scalar idxSv)] =>
    match dstTy with
    | .ref outMut outElem =>
      if !(isSizedNoRefV2Ty elem || isOwnedDataTyV2 elem) ||
          !MirTy.beq elem outElem then
        .error .unsupported
      else if Mutability.beq inMut .shared && Mutability.beq outMut .mut then
        .error .undefined
      else
        match refValidInMem m inMut (.slice elem) (.slicePtr p len) with
        | .error k => .error k
        | .ok () =>
          let idx := (truncateBits .isize idxSv.bits).toNat
          if !Nat.blt idx len.toNat then
            .error .undefined
          else
            match layoutOfTyV2 elem with
            | none => .error .unsupported
            | some lay =>
              match ptrAddInMem m lay.size p idx with
              | .error k => .error k
              | .ok p' => .ok (.ptr p')
    | _ => .error .unsupported
  | .ptrAdd reqMut pointee,
      [(.rawPtr argMut argPt, .ptr p), (.int .isize false, .scalar countSv)] =>
    if !Mutability.beq reqMut argMut || !MirTy.beq pointee argPt ||
        !MirTy.beq dstTy (.rawPtr reqMut pointee) || isUnsizedTy pointee then
      .error .unsupported
    else
      match layoutOfTyV2 pointee with
      | none => .error .unsupported
      | some lay =>
        match ptrAddInMem m lay.size p countSv.bits.toNat with
        | .error k => .error k
        | .ok p' => .ok (.ptr p')
  | .ptrOffset reqMut pointee, args =>
    execPtrElemArith reqMut pointee true args dstTy (ptrOffsetInMem m)
  | .ptrSub reqMut pointee, args =>
    execPtrElemArith reqMut pointee false args dstTy
      (fun sz p sv => ptrSubInMem m sz p (truncateBits .isize sv.bits).toNat)
  | .ptrWrappingOffset reqMut pointee, args =>
    execPtrElemArith reqMut pointee true args dstTy
      (fun sz p sv => .ok (ptrWrappingAdd sz p (truncateBits .isize sv.bits).toNat))
  | .ptrWrappingAdd reqMut pointee, args =>
    execPtrElemArith reqMut pointee false args dstTy
      (fun sz p sv => .ok (ptrWrappingAdd sz p (truncateBits .isize sv.bits).toNat))
  | .ptrWrappingSub reqMut pointee, args =>
    execPtrElemArith reqMut pointee false args dstTy
      (fun sz p sv => .ok (ptrWrappingSub sz p (truncateBits .isize sv.bits).toNat))
  | .ptrByteOffset reqMut pointee, args =>
    execPtrByteArith reqMut pointee true args dstTy (ptrOffsetInMem m 1)
  | .ptrByteAdd reqMut pointee, args =>
    execPtrByteArith reqMut pointee false args dstTy
      (fun p sv => ptrAddInMem m 1 p (truncateBits .isize sv.bits).toNat)
  | .ptrByteSub reqMut pointee, args =>
    execPtrByteArith reqMut pointee false args dstTy
      (fun p sv => ptrSubInMem m 1 p (truncateBits .isize sv.bits).toNat)
  | .ptrWrappingByteOffset reqMut pointee, args =>
    execPtrByteArith reqMut pointee true args dstTy
      (fun p sv => .ok (ptrWrappingAdd 1 p (truncateBits .isize sv.bits).toNat))
  | .ptrWrappingByteAdd reqMut pointee, args =>
    execPtrByteArith reqMut pointee false args dstTy
      (fun p sv => .ok (ptrWrappingAdd 1 p (truncateBits .isize sv.bits).toNat))
  | .ptrWrappingByteSub reqMut pointee, args =>
    execPtrByteArith reqMut pointee false args dstTy
      (fun p sv => .ok (ptrWrappingSub 1 p (truncateBits .isize sv.bits).toNat))
  -- A provenance-free pointer is null iff its address offset is 0. A pointer
  -- carrying allocation provenance is guaranteed non-null while in bounds or
  -- one-past-the-end of a known allocation; unknown allocations or
  -- out-of-bounds offsets (e.g., from caller-side wrapping arithmetic) can
  -- alias address 0 at runtime, so fail closed with `.unsupported`.
  | .ptrIsNull reqMut pointee, [(.rawPtr argMut argPt, argV)] =>
    if !Mutability.beq reqMut argMut || !MirTy.beq pointee argPt ||
        !MirTy.beq dstTy .bool ||
        !isSupportedV2LocalTy (.rawPtr reqMut pointee) then
      .error .unsupported
    else
      let checkPtr : PtrVal → Except FaultKind Val := fun p =>
        if !IntWidth.beq p.width .isize then
          .error .unsupported
        else
          match p.allocId with
          | none => .ok (.bool (Nat.beq p.offsetBytes.toNat 0))
          | some aid =>
            match findAllocation aid m.allocations with
            | none => .error .unsupported
            | some a =>
              if Nat.ble p.offsetBytes.toNat a.bytes.length then
                .ok (.bool false)
              else
                .error .unsupported
      match isUnsizedTy pointee, argV with
      | false, .ptr p => checkPtr p
      | true, .slicePtr p _ =>
        match pointee with
        | .slice _ => checkPtr p
        | _ => .error .unsupported
      | _, _ => .error .unsupported
  | .ptrNull reqMut pointee, [] =>
    if !MirTy.beq dstTy (.rawPtr reqMut pointee) || isUnsizedTy pointee ||
        !isSupportedV2PointeeTy pointee then
      .error .unsupported
    else
      .ok (.ptr ⟨none, 0, .isize⟩)
  | .ptrSliceFromRawParts reqMut elem,
      [(.rawPtr argMut argPt, .ptr p), (.int .isize false, .scalar lenSv)] =>
    if !Mutability.beq reqMut argMut || !MirTy.beq elem argPt ||
        !MirTy.beq dstTy (.rawPtr reqMut (.slice elem)) ||
        isUnsizedTy elem || !isSizedNoRefV2Ty elem ||
        !IntWidth.beq p.width .isize ||
        !IntWidth.beq lenSv.width .isize || lenSv.signed || !lenSv.wf then
      .error .unsupported
    else
      .ok (.slicePtr p (UInt64.ofNat lenSv.bits.toNat))
  -- Deterministic alignment check: fails closed with `.unsupported` when the
  -- pointer carries an allocation whose modeled `alignLog2` bound is smaller
  -- than `2^lay.alignLog2`, since a lower allocation alignment bound does not
  -- determine whether the runtime base address happens to satisfy the higher
  -- alignment.
  | .ptrIsAligned reqMut pointee, [(.rawPtr argMut argPt, .ptr p)] =>
    if !Mutability.beq reqMut argMut || !MirTy.beq pointee argPt ||
        !MirTy.beq dstTy .bool || isUnsizedTy pointee ||
        !isSupportedV2PointeeTy pointee || !IntWidth.beq p.width .isize then
      .error .unsupported
    else
      match layoutOfTyV2 pointee with
      | none => .error .unsupported
      | some lay =>
        if Nat.beq lay.alignLog2 0 then
          .ok (.bool true)
        else
          match p.allocId with
          | none =>
            .ok (.bool
              (Nat.beq (Nat.mod p.offsetBytes.toNat (Nat.pow 2 lay.alignLog2)) 0))
          | some aid =>
            match findAllocation aid m.allocations with
            | none => .error .unsupported
            | some a =>
              if !Nat.ble lay.alignLog2 a.alignLog2 then
                .error .unsupported
              else
                .ok (.bool
                  (Nat.beq
                    (Nat.mod p.offsetBytes.toNat (Nat.pow 2 lay.alignLog2)) 0))
  | .ptrReadUnaligned reqMut ty, [(.rawPtr argMut argPt, .ptr p)] =>
    if !Mutability.beq reqMut argMut || !MirTy.beq ty argPt ||
        !MirTy.beq dstTy ty || isUnsizedTy ty ||
        !isSupportedV2PointeeTy ty || !IntWidth.beq p.width .isize then
      .error .unsupported
    else
      match layoutOfTyV2 ty with
      | none => .error .unsupported
      | some lay =>
        match p.allocId with
        | none =>
          if !Nat.beq lay.size 0 || Nat.beq p.offsetBytes.toNat 0 then
            .error .undefined
          else
            match decodeValV2 profileV2TargetEndian ty [] with
            | .ok (some v) => .ok v
            | .ok none => .error .undefined
            | .error k => .error k
        | some aid =>
          if Nat.beq lay.size 0 then
            match findAllocation aid m.allocations with
            | none => .error .unsupported
            | some a =>
              if !Nat.ble p.offsetBytes.toNat a.bytes.length then
                .error .unsupported
              else
                match readBytes m ⟨aid, p.offsetBytes.toNat⟩ 0 0 with
                | .error k => .error k
                | .ok bytes =>
                  match decodeValV2 profileV2TargetEndian ty bytes with
                  | .ok (some v) => .ok v
                  | .ok none => .error .undefined
                  | .error k => .error k
          else
            match readBytes m ⟨aid, p.offsetBytes.toNat⟩ lay.size 0 with
            | .error k => .error k
            | .ok bytes =>
              let integerArrayRead :=
                match arrayBody, reqMut, ty with
                | some b, .shared, .int _ _
                | some b, .shared, .simd (.int _ _) _ _ => singleArrayAccessV2 b
                | _, _, _ => false
              if anyByteHasProv bytes && !integerArrayRead then
                .error .unsupported
              else
                match decodeValV2 profileV2TargetEndian ty bytes with
                | .ok (some v) => .ok v
                | .ok none => .error .undefined
                | .error k => .error k
  | .ptrRead reqMut ty, [(.rawPtr argMut argPt, .ptr p)] =>
    if !Mutability.beq reqMut argMut || !MirTy.beq ty argPt ||
        !MirTy.beq dstTy ty || isUnsizedTy ty ||
        !isSupportedV2PointeeTy ty || !IntWidth.beq p.width .isize then
      .error .unsupported
    else
      match layoutOfTyV2 ty with
      | none => .error .unsupported
      | some lay =>
        if Nat.beq lay.size 0 then
          match checkZeroByteCopyPtr m false lay.alignLog2 p with
          | .error k => .error k
          | .ok () =>
            match decodeValV2 profileV2TargetEndian ty [] with
            | .ok (some v) => .ok v
            | .ok none => .error .undefined
            | .error k => .error k
        else
          match p.allocId with
          | none => .error .undefined
          | some aid =>
            match readBytes m ⟨aid, p.offsetBytes.toNat⟩ lay.size lay.alignLog2 with
            | .error k => .error k
            | .ok readBs =>
              if anyByteHasProv readBs then
                .error .unsupported
              else
                match decodeValV2 profileV2TargetEndian ty readBs with
                | .ok (some v) => .ok v
                | .ok none => .error .undefined
                | .error k => .error k
  | .usizeUncheckedSub,
      [(.int .isize false, .scalar lSv), (.int .isize false, .scalar rSv)] =>
    if !MirTy.beq dstTy (.int .isize false) then
      .error .unsupported
    else if !Nat.ble rSv.bits.toNat lSv.bits.toNat then
      .error .undefined
    else
      let diff := lSv.bits.toNat - rSv.bits.toNat
      .ok (.scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 diff)⟩)
  | .intToLeBytes w s, args => execIntToBytes .little w s args dstTy
  | .intFromLeBytes w s, args => execIntFromBytes .little w s args dstTy
  | .intToBeBytes w s, args => execIntToBytes .big w s args dstTy
  | .intFromBeBytes w s, args => execIntFromBytes .big w s args dstTy
  | .intToNeBytes w s, args =>
    execIntToBytes profileV2TargetEndian w s args dstTy
  | .intFromNeBytes w s, args =>
    execIntFromBytes profileV2TargetEndian w s args dstTy
  | .intFrom sw ss dw ds, args => execIntFrom sw ss dw ds args dstTy
  | .intTryFrom sw ss dw ds, args => execIntTryFrom sw ss dw ds args dstTy
  | .memSizeOf ty, [] =>
    if !MirTy.beq dstTy (.int .isize false) || isUnsizedTy ty ||
        !isSupportedV2LocalTy ty then
      .error .unsupported
    else
      match layoutOfTyV2 ty with
      | none => .error .unsupported
      | some lay =>
        if !Nat.blt lay.size isizeMaxBytes then
          .error .unsupported
        else
          .ok (.scalar ⟨.isize, false,
            truncateBits .isize (BitVec.ofNat 128 lay.size)⟩)
  | .arrayEq elem len,
      [(.ref m1 (.array e1 n1), .ptr p1), (.ref m2 (.array e2 n2), .ptr p2)] =>
    if !MirTy.beq dstTy .bool || !MirTy.beq elem e1 || !MirTy.beq elem e2 ||
        !Nat.beq len n1 || !Nat.beq len n2 || !isArrayEqElemSupported elem then
      .error .unsupported
    else
      match refValidInMem m m1 (.array elem len) (.ptr p1),
          refValidInMem m m2 (.array elem len) (.ptr p2) with
      | .error k, _ => .error k
      | _, .error k => .error k
      | .ok (), .ok () =>
        let loadArr (p : PtrVal) : Except FaultKind (List Val) :=
          match p.allocId with
          | none =>
            match decodeValV2 profileV2TargetEndian (.array elem len) [] with
            | .ok (some (.array vs)) => .ok vs
            | .ok _ => .error .unsupported
            | .error k => .error k
          | some aid =>
            match loadIndirectV2 m (.array elem len) ⟨aid, p.offsetBytes.toNat⟩ with
            | .ok (some (.array vs)) => .ok vs
            | .ok none => .error .undefined
            | .ok (some _) => .error .unsupported
            | .error k => .error k
        match loadArr p1, loadArr p2 with
        | .error k, _ => .error k
        | _, .error k => .error k
        | .ok vs1, .ok vs2 =>
          match valEqListWith (arrayValEqV2 elem) vs1 vs2 with
          | .ok b => .ok (.bool b)
          | .error k => .error k
  -- `<T as PartialEq>::ne` on a primitive or fixed array `T` is the negation
  -- of the structural `eq`, as in `core`'s provided method
  -- (`library/core/src/cmp.rs`, `rust-lang/rust`
  -- `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
  -- "fn ne(&self, other: &Rhs) -> bool {" ... "!self.eq(other)".
  | .partialEqNe ty, [(.ref m1 t1, .ptr p1), (.ref m2 t2, .ptr p2)] =>
    if !MirTy.beq dstTy .bool || !MirTy.beq ty t1 || !MirTy.beq ty t2 ||
        !isArrayEqElemSupported ty then
      .error .unsupported
    else
      match refValidInMem m m1 ty (.ptr p1), refValidInMem m m2 ty (.ptr p2) with
      | .error k, _ => .error k
      | _, .error k => .error k
      | .ok (), .ok () =>
        match loadRefPointeeV2 m ty p1, loadRefPointeeV2 m ty p2 with
        | .error k, _ => .error k
        | _, .error k => .error k
        | .ok v1, .ok v2 =>
          match arrayValEqV2 ty v1 v2 with
          | .ok b => .ok (.bool !b)
          | .error k => .error k
  | .memZeroed ty, [] =>
    -- `isOverflowPairTy ty` is load-bearing: `layoutOfTyV2` inherits
    -- `layoutOfTy`'s `some (overflowPairLayout w)` for overflow-pair tuples
    -- `.tuple [.int w _, .bool]`, and `decodeValV2` delegates to `decodeVal`,
    -- which decodes all-zero bytes to a valid overflow pair. That unverified
    -- fixed layout must not be exposed to byte-level memory ops (see
    -- `isSupportedV2LocalTy` in `Enum.lean`).
    if !MirTy.beq dstTy ty || isUnsizedTy ty ||
        !isSupportedV2LocalTy ty || isOverflowPairTy ty ||
        tyHasHeapHandleV2 ty then
      .error .unsupported
    else
      match layoutOfTyV2 ty with
      | none => .error .unsupported
      | some zeroLay =>
        -- Defense-in-depth against layouts `>= isize::MAX + 1` (rejected by
        -- `rustc`), preventing an unbounded `List.replicate` in the kernel.
        if !Nat.blt zeroLay.size isizeMaxBytes then
          .error .unsupported
        else
          match decodeValV2 profileV2TargetEndian ty
              (List.replicate zeroLay.size (AllocByte.init 0 none)) with
          | .error _ => .error .unsupported
          | .ok none => .error .unsupported
          | .ok (some v) =>
            if !checkValV2 v ty || !refsValidInMem m ty v then
              .error .unsupported
            else
              .ok v
  | .memSizeOfVal pointee, [(.ref .shared argPt, argVal)] =>
    if !MirTy.beq dstTy (.int .isize false) || !MirTy.beq pointee argPt then
      .error .unsupported
    else
      match refValidInMem m .shared pointee argVal with
      | .error k => .error k
      | .ok () =>
        let sizeBytes? : Option Nat :=
          match pointee, argVal with
          | .str, .slicePtr _ len => some len.toNat
          | .slice elem, .slicePtr _ len =>
            match layoutOfTyV2 elem with
            | some elemLay => some (len.toNat * elemLay.size)
            | none => none
          | _, .ptr _ =>
            if isUnsizedTy pointee then none
            else (layoutOfTyV2 pointee).map LayoutData.size
          | _, _ => none
        match sizeBytes? with
        | none => .error .unsupported
        | some sz =>
          -- Defense-in-depth: `refValidInMem` already bounds `sz` by the
          -- finite allocation's byte length.
          if !Nat.blt sz isizeMaxBytes then
            .error .unsupported
          else
            .ok (.scalar ⟨.isize, false,
              truncateBits .isize (BitVec.ofNat 128 sz)⟩)
  | .memAlignOfVal pointee, [(.ref .shared argPt, argVal)] =>
    if !MirTy.beq dstTy (.int .isize false) || !MirTy.beq pointee argPt then
      .error .unsupported
    else
      match refValidInMem m .shared pointee argVal with
      | .error k => .error k
      | .ok () =>
        let alignBytes? : Option Nat :=
          match pointee, argVal with
          | .str, .slicePtr _ _ => some 1
          | .slice elem, .slicePtr _ _ =>
            match layoutOfTyV2 elem with
            | some elemLay => some (Nat.pow 2 elemLay.alignLog2)
            | none => none
          | _, .ptr _ =>
            if isUnsizedTy pointee then none
            else (layoutOfTyV2 pointee).map (fun lay => Nat.pow 2 lay.alignLog2)
          | _, _ => none
        match alignBytes? with
        | none => .error .unsupported
        | some al =>
          if !Nat.blt al isizeMaxBytes then
            .error .unsupported
          else
            .ok (.scalar ⟨.isize, false,
              truncateBits .isize (BitVec.ofNat 128 al)⟩)
  | .strAsBytes, [(.ref .shared .str, .slicePtr p len)] =>
    if !MirTy.beq dstTy (.ref .shared (.slice (.int .i8 false))) then
      .error .unsupported
    else
      match refValidInMem m .shared .str (.slicePtr p len) with
      | .error k => .error k
      | .ok () => .ok (.slicePtr p len)
  | .ptrCast reqMut, [(.rawPtr argMut argPt, argVal)] =>
    match dstTy with
    | .rawPtr dstMut dstPt =>
      if !Mutability.beq reqMut argMut || !Mutability.beq reqMut dstMut then
        .error .unsupported
      else
        match argPt, argVal, dstPt with
        | .slice elem, .slicePtr p len, .slice dstElem =>
          if isUnsizedTy elem || !MirTy.beq elem dstElem then
            .error .unsupported
          else
            .ok (.slicePtr p len)
        | .str, .slicePtr p len, .str =>
          .ok (.slicePtr p len)
        | .slice elem, .slicePtr p _, _ =>
          if isUnsizedTy elem || isUnsizedTy dstPt then .error .unsupported else .ok (.ptr p)
        | .str, .slicePtr p _, _ =>
          if isUnsizedTy dstPt then .error .unsupported else .ok (.ptr p)
        | _, .ptr p, _ =>
          if isUnsizedTy argPt || isUnsizedTy dstPt then .error .unsupported else .ok (.ptr p)
        | _, _, _ => .error .unsupported
    | _ => .error .unsupported
  | .nonNullNewUnchecked pointee, [(.rawPtr .mut argPt, argV)] =>
    if !MirTy.beq pointee argPt || !MirTy.beq dstTy (.rawPtr .mut pointee) ||
        !isSupportedV2LocalTy (.rawPtr .mut pointee) then
      .error .unsupported
    else
      let dataPtr? : Option PtrVal :=
        match isUnsizedTy pointee, pointee, argV with
        | false, _, .ptr p => some p
        | true, .slice _, .slicePtr p _ => some p
        | true, .str, .slicePtr p _ => some p
        | _, _, _ => none
      match dataPtr? with
      | none => .error .unsupported
      | some p =>
        match nonNullPtrNullInMem m p with
        | .error k => .error k
        | .ok true => .error .undefined
        | .ok false => .ok argV
  -- `core::mem::ManuallyDrop::<T>::new(value: T) -> ManuallyDrop<T>`
  -- (`library/core/src/mem/manually_drop.rs:182-184`, `rust-lang/rust`
  -- `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
  -- "pub const fn new(value: T) -> ManuallyDrop<T> {
  --     ManuallyDrop { value: MaybeDangling::new(value) }
  -- }"
  | .manuallyDropNew ty, [(argTy, v)] =>
    match dstTy with
    | .struct_ lay fs =>
      if !MirTy.beq ty argTy ||
          !isTransparentWrapperStructV2 ty lay fs ||
          !isSupportedV2LocalTy dstTy ||
          !checkValV2 v ty then
        .error .unsupported
      else if !refsValidInMem m ty v then
        .error (refFaultV2 m ty v)
      else
        .ok (.tuple [v])
    | _ => .error .unsupported
  -- `core::mem::ManuallyDrop::<T>::into_inner(slot: ManuallyDrop<T>) -> T`
  -- (`library/core/src/mem/manually_drop.rs:197-201`, same pin):
  -- "pub const fn into_inner(slot: ManuallyDrop<T>) -> T {
  --     unsafe { (&raw const slot).cast::<T>().read() }
  -- }"
  | .manuallyDropIntoInner ty, [(.struct_ lay fs, .tuple [v])] =>
    if !MirTy.beq ty dstTy ||
        !isTransparentWrapperStructV2 ty lay fs ||
        !isSupportedV2LocalTy (.struct_ lay fs) ||
        !checkValV2 v ty then
      .error .unsupported
    else if !refsValidInMem m ty v then
      .error (refFaultV2 m ty v)
    else
      .ok v
  -- `<core::mem::ManuallyDrop<T> as Deref>::deref` and
  -- `<core::mem::ManuallyDrop<T> as DerefMut>::deref_mut`
  -- (`library/core/src/mem/manually_drop.rs:256-272`, same pin):
  -- "fn deref(&self) -> &T { self.value.as_ref() }"
  -- "fn deref_mut(&mut self) -> &mut T { self.value.as_mut() }"
  | .manuallyDropDeref reqMut ty, [(.ref argMut (.struct_ lay fs), .ptr p)] =>
    match dstTy with
    | .ref dstMut outTy =>
      if !Mutability.beq reqMut argMut || !Mutability.beq reqMut dstMut ||
          !MirTy.beq ty outTy ||
          !isTransparentWrapperStructV2 ty lay fs ||
          !isSupportedV2LocalTy (.ref reqMut (.struct_ lay fs)) ||
          !isSupportedV2LocalTy (.ref reqMut ty) then
        .error .unsupported
      else
        match refValidInMem m reqMut (.struct_ lay fs) (.ptr p) with
        | .error k => .error k
        | .ok () => .ok (.ptr p)
    | _ => .error .unsupported
  -- `MaybeUninit::<T>::uninit() -> MaybeUninit<T>`
  -- (`library/core/src/mem/maybe_uninit.rs:429-431`, same pin):
  -- "pub const fn uninit() -> MaybeUninit<T> {
  --     MaybeUninit { uninit: () }
  -- }"
  -- The active `()` field covers no byte, so every byte is uninitialized.
  | .maybeUninitUninit ty, [] =>
    match maybeUninitSizeV2 ty dstTy with
    | none => .error .unsupported
    | some sz => .ok (.bytes (List.replicate sz .uninit))
  -- `MaybeUninit::<T>::new(val: T) -> MaybeUninit<T>`
  -- (`library/core/src/mem/maybe_uninit.rs:406-408`, same pin):
  -- "pub const fn new(val: T) -> MaybeUninit<T> {
  --     MaybeUninit { value: ManuallyDrop::new(val) }
  -- }"
  | .maybeUninitNew ty, [(argTy, v)] =>
    if !MirTy.beq ty argTy || !checkValV2 v ty then
      .error .unsupported
    else
      match maybeUninitSizeV2 ty dstTy with
      | none => .error .unsupported
      | some sz =>
        match encodeValV2 profileV2TargetEndian ty v with
        | .error k => .error k
        | .ok bs =>
          if !Nat.beq bs.length sz || !unionBytesNoProv bs then
            .error .unsupported
          else
            .ok (.bytes bs)
  -- `MaybeUninit::<T>::zeroed() -> MaybeUninit<T>`
  -- (`library/core/src/mem/maybe_uninit.rs:479-484`, same pin):
  -- "let mut u = MaybeUninit::<T>::uninit();
  --  unsafe { u.as_mut_ptr().write_bytes(0u8, 1) };
  --  u"
  -- Returning `u` is a typed copy (`:439-440`): "Note that if `T` has padding
  -- bytes, those bytes are *not* preserved when the `MaybeUninit<T>` value is
  -- returned from this function, so those bytes will *not* be zeroed."
  | .maybeUninitZeroed ty, [] =>
    match maybeUninitSizeV2 ty dstTy with
    | none => .error .unsupported
    | some sz =>
      match decodeValV2 profileV2TargetEndian dstTy
          (List.replicate sz (AllocByte.init 0 none)) with
      | .ok (some v) => .ok v
      | .ok none => .error .undefined
      | .error k => .error k
  -- `MaybeUninit::<T>::as_ptr(&self) -> *const T` and
  -- `MaybeUninit::<T>::as_mut_ptr(&mut self) -> *mut T`
  -- (`library/core/src/mem/maybe_uninit.rs:616-619,658-661`, same pin):
  -- "self as *const _ as *const T" and "self as *mut _ as *mut T".
  -- Neither carries `#[rustc_no_writable]`.
  | .maybeUninitAsPtr ty, [(.ref .shared muTy, .ptr p)] =>
    if !MirTy.beq dstTy (.rawPtr .shared ty) || !isMaybeUninitTyV2 ty muTy ||
        !isSupportedV2LocalTy dstTy then
      .error .unsupported
    else
      match refValidInMem m .shared muTy (.ptr p) with
      | .error k => .error k
      | .ok () => .ok (.ptr p)
  | .maybeUninitAsMutPtr ty, [(.ref .mut muTy, .ptr p)] =>
    if !MirTy.beq dstTy (.rawPtr .mut ty) || !isMaybeUninitTyV2 ty muTy ||
        !isSupportedV2LocalTy dstTy then
      .error .unsupported
    else
      match refValidInMem m .mut muTy (.ptr p) with
      | .error k => .error k
      | .ok () => .ok (.ptr p)
  -- `MaybeUninit::<T>::assume_init(self) -> T`
  -- (`library/core/src/mem/maybe_uninit.rs:721-729`, same pin):
  -- "intrinsics::assert_inhabited::<T>();
  --  (&raw const self.value).cast::<T>().read()"
  -- The typed read of uninitialized or invalid bytes (`decodeValV2` returns
  -- `.ok none`) is undefined behavior.
  | .maybeUninitAssumeInit ty, [(muTy, .bytes bs)] =>
    if !MirTy.beq ty dstTy then
      .error .unsupported
    else
      match maybeUninitSizeV2 ty muTy with
      | none => .error .unsupported
      | some sz =>
        if !Nat.beq bs.length sz || !unionBytesNoProv bs then
          .error .unsupported
        else
          match decodeValV2 profileV2TargetEndian ty bs with
          | .ok (some v) => if checkValV2 v ty then .ok v else .error .undefined
          | .ok none => .error .undefined
          | .error k => .error k
  -- `MaybeUninit::<T>::assume_init_read(&self) -> T`
  -- (`library/core/src/mem/maybe_uninit.rs:793-800`, same pin):
  -- "intrinsics::assert_inhabited::<T>();
  --  self.as_ptr().read()"
  | .maybeUninitAssumeInitRead ty, [(.ref .shared muTy, .ptr p)] =>
    if !MirTy.beq ty dstTy || !isMaybeUninitTyV2 ty muTy then
      .error .unsupported
    else
      match refValidInMem m .shared muTy (.ptr p) with
      | .error k => .error k
      | .ok () => loadRefPointeeV2 m ty p
  -- `MaybeUninit::<T>::assume_init_ref(&self) -> &T` and
  -- `MaybeUninit::<T>::assume_init_mut(&mut self) -> &mut T`
  -- (`library/core/src/mem/maybe_uninit.rs:893-900,1010-1017`, same pin):
  -- "&*self.as_ptr()" and "&mut *self.as_mut_ptr()".
  -- The returned reference must point to a valid `T` (`refValidInMem` at
  -- `T` faults `.undefined` on uninitialized or invalid bytes).
  | .maybeUninitAssumeInitRef ty, [(.ref .shared muTy, .ptr p)] =>
    if !MirTy.beq dstTy (.ref .shared ty) || !isMaybeUninitTyV2 ty muTy ||
        !isSupportedV2LocalTy dstTy then
      .error .unsupported
    else
      match refValidInMem m .shared muTy (.ptr p) with
      | .error k => .error k
      | .ok () =>
        match refValidInMem m .shared ty (.ptr p) with
        | .error k => .error k
        | .ok () => .ok (.ptr p)
  | .maybeUninitAssumeInitMut ty, [(.ref .mut muTy, .ptr p)] =>
    if !MirTy.beq dstTy (.ref .mut ty) || !isMaybeUninitTyV2 ty muTy ||
        !isSupportedV2LocalTy dstTy then
      .error .unsupported
    else
      match refValidInMem m .mut muTy (.ptr p) with
      | .error k => .error k
      | .ok () =>
        match refValidInMem m .mut ty (.ptr p) with
        | .error k => .error k
        | .ok () => .ok (.ptr p)
  -- `core::intrinsics::simd::simd_splat` / `core::simd::Simd::<T, N>::splat`
  -- (`library/core/src/intrinsics/simd/mod.rs` and
  -- `library/portable-simd/crates/core_simd/src/vector.rs`, `rust-lang/rust`
  -- `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`): replicates a validated scalar
  -- lane value across every lane of an admitted packed SIMD vector.
  | .simdSplat ty, [(argTy, argVal)] =>
    match ty with
    | .simd elem lanes alignLog2 =>
      if !MirTy.beq dstTy ty || !MirTy.beq argTy elem.toMirTy ||
          !simdAdmitted elem lanes alignLog2 ||
          !checkSimdLaneVal elem argVal then
        .error .unsupported
      else
        .ok (.array (List.replicate lanes argVal))
    | _ => .error .unsupported
  -- `core::simd::Simd::<T, N>::from_array`: converts a fixed array `[T; N]`
  -- into the lane-identical packed SIMD vector `Simd<T, N>` (same pin).
  | .simdFromArray ty, [(.array argElem argLen, .array vs)] =>
    match ty with
    | .simd elem lanes alignLog2 =>
      if !MirTy.beq dstTy ty || !MirTy.beq argElem elem.toMirTy ||
          !Nat.beq argLen lanes || !simdAdmitted elem lanes alignLog2 ||
          !checkValV2 (.array vs) ty then
        .error .unsupported
      else
        .ok (.array vs)
    | _ => .error .unsupported
  -- `core::simd::Simd::<T, N>::to_array`: extracts the lane values of an
  -- admitted packed SIMD vector `Simd<T, N>` into `[T; N]` (same pin).
  | .simdToArray ty, [(.simd argElem argLanes argAlign, .array vs)] =>
    match ty with
    | .simd elem lanes alignLog2 =>
      if !MirTy.beq (.simd argElem argLanes argAlign) ty ||
          !MirTy.beq dstTy (.array elem.toMirTy lanes) ||
          !simdAdmitted elem lanes alignLog2 ||
          !checkValV2 (.array vs) ty then
        .error .unsupported
      else
        .ok (.array vs)
    | _ => .error .unsupported
  | .x86MulEpu32 _, _ | .x86Set1Epi32 _, _ | .x86SetEpi64 _, _
  | .x86SrliEpi64 _ _, _ | .x86SlliEpi64 _ _, _ | .x86ShuffleEpi32 _ _, _ =>
    execX86V2 op args dstTy
  | .neonReinterpretU64U8, _ | .neonMovnU64, _ | .neonShrnU64 _, _
  | .neonExtU64 _, _ | .neonShrU64 _, _ | .neonShlU64 _, _
  | .neonMullU32, _ | .neonMlalU32, _
  | .neonReinterpretU32U8, _ | .neonUzp1U32, _ | .neonUzp2U32, _
  | .neonGetLowU32, _ | .neonMlalHighU32, _ =>
    execNeonV2 op args dstTy
  -- The lane-wise `core::intrinsics::simd` integer intrinsics `simd_add`
  -- through `simd_ge` (`library/core/src/intrinsics/simd/mod.rs`, same pin):
  -- arithmetic, bitwise, shift, and comparison (`execSimdLanewiseV2`).
  | .simdAdd ty, _ => execSimdLanewiseV2 .add ty args dstTy
  | .simdSub ty, _ => execSimdLanewiseV2 .sub ty args dstTy
  | .simdMul ty, _ => execSimdLanewiseV2 .mul ty args dstTy
  | .simdDiv ty, _ => execSimdLanewiseV2 .div ty args dstTy
  | .simdRem ty, _ => execSimdLanewiseV2 .rem ty args dstTy
  | .simdShl ty, _ => execSimdLanewiseV2 .shlUnchecked ty args dstTy
  | .simdShr ty, _ => execSimdLanewiseV2 .shrUnchecked ty args dstTy
  | .simdAnd ty, _ => execSimdLanewiseV2 .bitAnd ty args dstTy
  | .simdOr ty, _ => execSimdLanewiseV2 .bitOr ty args dstTy
  | .simdXor ty, _ => execSimdLanewiseV2 .bitXor ty args dstTy
  | .simdEq ty, _ => execSimdLanewiseV2 .eq ty args dstTy
  | .simdNe ty, _ => execSimdLanewiseV2 .ne ty args dstTy
  | .simdLt ty, _ => execSimdLanewiseV2 .lt ty args dstTy
  | .simdLe ty, _ => execSimdLanewiseV2 .le ty args dstTy
  | .simdGt ty, _ => execSimdLanewiseV2 .gt ty args dstTy
  | .simdGe ty, _ => execSimdLanewiseV2 .ge ty args dstTy
  | _, _ => .error .unsupported

/-- Execute `CoreCallOp.neonLd1`. `arrayBody` has the meaning it has for
`.ptrReadUnaligned`. -/
noncomputable def execNeonLd1V2 (m : MemoryState) (ty : MirTy)
    (args : List (MirTy × Val)) (dstTy : MirTy)
    (arrayBody : Option Body := none) : Except FaultKind Val :=
  match neonPtrCastV2 .shared ty args with
  | none => .error .unsupported
  | some xs => execCoreCallOp m (.ptrReadUnaligned .shared ty) xs dstTy arrayBody

/-- The private unadvanced Vec iterator and Map preserve the entire
allocation, including spare capacity. Check the zero-sized function item
against the type of the Map field. Rust capture resolves Cow::into_owned
and checks the concrete global allocator (see isOwnedKeyCursor). -/
noncomputable def makeKeyCursor (m : MemoryState) (op : CoreCallOp)
    (args : List (MirTy × Val)) (dst : MirTy) : CoreCallOutcome :=
  match op, args, dst with
  | .vecIntoIter, [(src, v)], .struct_ _ [buf, _] =>
    if !(isPairCursorV2 dst || isRecordIntoIter dst || isPathCursor dst) || !MirTy.beq src buf then
      .fault .unsupported
    else if !checkValV2 v src then .fault .undefined
    else .ok (.tuple [v, usizeScalarVal 0]) m
  | .vecIntoIter, [(src, v)], .struct_ _ [buf] =>
    if !(isOwnedKeyCursor dst || isBoundCursorV2 dst || isFrameCursor dst) || !MirTy.beq src buf then .fault .unsupported
    else if !checkValV2 v src then .fault .undefined
    else .ok (.tuple [v]) m
  | .sliceMap, [(.struct_ l [src], .tuple [v]), (f, .unit)],
      .struct_ _ [buf, g] =>
    if !((isOwnedKeyCursor (.struct_ l [src]) && isOwnedKeyCursor dst) ||
        (isFrameCursor (.struct_ l [src]) && isFrameCursor dst)) ||
        !MirTy.beq src buf || !MirTy.beq f g then .fault .unsupported
    else if !checkValV2 v src then .fault .undefined
    else .ok (.tuple [v, .unit]) m
  | _, _, _ => .fault .unsupported

/-- Execute any `CoreCallOp` in Profile v2, threading updated `MemoryState`
for memory-mutating core contracts (`CoreContracts`) while delegating
slice, raw-pointer, integer byte-conversion, lossless integer `From`,
checked integer `TryFrom`, equality, and `size_of` primitives to
`execCoreCallOp`. The diverging
`.panicAbort` never returns, so a returning call fails closed with
`.unsupported` (`evalTerminatorV2` handles its `target = none` form).
Exhaustive matching over `CoreCallOp` ensures new constructors cannot silently
fall through to the wrong executor. Safe unconditional `CoreContracts` panics
return `.panicked`. -/
noncomputable def execCoreCallWithMemOutcome (m : MemoryState)
    (op : CoreCallOp) (args : List (MirTy × Val)) (dstTy : MirTy) :
    CoreCallOutcome :=
  match op with
  | .sliceLen | .sliceAsPtr _ | .sliceAsMutPtr _
  | .sliceFromRawParts _ | .sliceFromRawPartsMut _
  | .sliceGetUncheckedRangeTo | .sliceGetUncheckedRangeFrom
  | .sliceGetUncheckedRange | .sliceGetUncheckedIndex | .ptrAdd _ _
  | .ptrOffset _ _ | .ptrSub _ _ | .ptrWrappingOffset _ _ | .ptrWrappingAdd _ _
  | .ptrWrappingSub _ _ | .ptrByteOffset _ _ | .ptrByteAdd _ _
  | .ptrByteSub _ _ | .ptrWrappingByteOffset _ _ | .ptrWrappingByteAdd _ _
  | .ptrWrappingByteSub _ _
  | .intToBeBytes _ _ | .intFromBeBytes _ _ | .intToNeBytes _ _
  | .intFromNeBytes _ _ | .intFrom _ _ _ _ | .intTryFrom _ _ _ _
  | .memZeroed _ | .memSizeOfVal _ | .memAlignOfVal _
  | .strAsBytes
  | .ptrCast _
  | .nonNullNewUnchecked _
  | .ptrIsNull _ _
  | .ptrIsAligned _ _
  | .ptrReadUnaligned _ _
  | .ptrNull _ _
  | .ptrSliceFromRawParts _ _
  | .ptrRead _ _
  | .manuallyDropNew _
  | .manuallyDropIntoInner _
  | .manuallyDropDeref _ _
  | .maybeUninitUninit _ | .maybeUninitNew _ | .maybeUninitZeroed _
  | .maybeUninitAsPtr _ | .maybeUninitAsMutPtr _
  | .maybeUninitAssumeInit _ | .maybeUninitAssumeInitRead _
  | .maybeUninitAssumeInitRef _ | .maybeUninitAssumeInitMut _
  | .x86MulEpu32 _ | .x86Set1Epi32 _ | .x86SetEpi64 _
  | .x86SrliEpi64 _ _ | .x86SlliEpi64 _ _ | .x86ShuffleEpi32 _ _
  | .neonReinterpretU64U8 | .neonMovnU64 | .neonShrnU64 _ | .neonExtU64 _
  | .neonShrU64 _ | .neonShlU64 _ | .neonMullU32 | .neonMlalU32
  | .neonReinterpretU32U8 | .neonUzp1U32 | .neonUzp2U32
  | .neonGetLowU32 | .neonMlalHighU32
  | .simdAdd _ | .simdSub _ | .simdMul _ | .simdDiv _ | .simdRem _
  | .simdShl _ | .simdShr _ | .simdAnd _ | .simdOr _ | .simdXor _
  | .simdEq _ | .simdNe _ | .simdLt _ | .simdLe _ | .simdGt _ | .simdGe _
  | .usizeUncheckedSub | .intToLeBytes _ _ | .intFromLeBytes _ _ | .memSizeOf _
  | .x86Detect _ _
  | .arrayEq _ _
  | .partialEqNe _
  | .simdSplat _ | .simdFromArray _ | .simdToArray _ =>
    match execCoreCallOp m op args dstTy with
    | .ok v => .ok v m
    | .error k => .fault k
  | .sliceIndexRange _ _ | .sliceIndexRangeFrom _ _ | .sliceIsEmpty _
  | .sliceIndexRangeTo _ _ | .sliceGet _ | .sliceLast _
  | .sliceGetRange _ | .sliceCopyWithin _
  | .sliceCopyFromSlice _ | .sliceAsChunksMut _ _
  | .sliceSplitAt _ _ | .numIsMultipleOf _ _ | .numNextMultipleOf _ _
  | .numMidpoint _ _
  | .numDivCeil _ _ | .numCheckedAdd _ _ | .numCheckedMul _ _
  | .numCheckedSub _ _ | .numCheckedShl _ _ | .numSaturatingAdd _ _
  | .numSaturatingSub _ _ | .numSaturatingMul _ _
  | .numWrappingShl _ _ | .numWrappingShr _ _
  | .numRotateLeft _ _ | .numRotateRight _ _ | .numLeadingZeros _ _
  | .numCountOnes _ _ | .numTrailingZeros _ _ | .numCountZeros _ _
  | .numSwapBytes _ _ | .numReverseBits _ _ | .numToLe _ _ | .numFromLe _ _
  | .numToBe _ _ | .numFromBe _ _ | .numNextPowerOfTwo _ _
  | .numIsPowerOfTwo _ | .nonZeroGet _ _ | .nonZeroNew _ _
  | .nonZeroNewUnchecked _ _
  | .numOverflowingAdd _ _ | .numOverflowingSub _ _ | .numOverflowingMul _ _
  | .cmpMin _ _ | .cmpMax _ _ | .cmpClamp _ _ | .memReplace _ | .memSwap _
  | .rangeInclusiveNew
  | .rangeRev
  | .resultMapSome | .boolThenSome
  | .rangeIntoIter
  | .rangeNext
  | .cowAsBytes
  | .cowClone
  | .cowFromSlice
  | .cowFromVec
  | .cowIdentity
  | .cowIntoOwned
  | .borrowKey | .rangeFullBound | .rangeKeyBound _
  | .boundAsRef
  | .vecIndexFull
  | .vecIndexRange
  | .arcServiceRef
  | .arcAsBytes
  | .arcCloneBytes
  | .boundMapBytes
  | .sliceToVecBytes
  | .rangeIsEmpty
  | .optionOrRange
  | .optionEqWordRef
  | .vecIsEmpty | .vecClearWord | .vecTakeWord
  | .sliceFirstWord | .sliceReverseWord | .optionGtWordRef
  | .dequeExtend
  | .dequePushFront
  | .dequeReserve
  | .dequeLen
  | .vecExtendMove
  | .optionMapToVec
  | .optionVecAsDeref
  | .optionCloneVec
  | .sliceLastMut
  | .vecPop
  | .sliceToVecUsize
  | .strToString
  | .stringAsStr
  | .vecCollectOwned
  | .vecIntoIterNext | .vecIntoIterNextBack
  | .vecIntoIterRev | .iterChain
  | .sliceTake
  | .rangeLen
  | .rangeClone
  | .sliceWindows
  | .sliceIter
  | .sliceIntoIter
  | .sliceEnumerate
  | .sliceZip
  | .sliceChunksExact
  | .sliceNext
  | .ptrWriteUnaligned _
  | .ptrCopyNonoverlapping _ _ | .ptrCopyFromNonoverlapping _ | .ptrWrite _
  | .ptrCopy _ _ | .ptrCopyFrom _ | .ptrSwap _ | .optionIsSome _
  | .optionBorrow _ _
  | .optionFallback _ | .optionIsNone _ | .optionTake _ | .optionUnwrap _
  | .tryBranchResult _ _
  | .tryBranchOption _ | .fromResidualResult _ _ | .fromResidualOption _
  | .defaultVal _ | .refIntPartialEq _ _ _ | .refIntOrdCmp _ _
  | .byteSliceCmp _ _ | .orderingTest _ | .orderingEq _ | .arrayAsSlice | .sliceAsRefBytes
  | .unitPartialEq _
  | .scalarClone _ | .vecNew _
  | .vecWithCapacity _ | .vecLen | .vecAsPtr _ _
  | .vecPush | .vecPushPath | .vecResize | .vecExtendFromSlice
  | .vecIndex | .vecIndexMut | .vecDeref | .vecDerefMut | .vecReserve
  | .boxFromVec | .boxDeref | .boxDerefMut | .boxClone | .boxNew _
  | .unsafeCellNew _ | .unsafeCellGet _ | .unsafeCellRawGet _
  | .unsafeCellGetMut _ | .unsafeCellIntoInner _
  | .atomicNew _ | .atomicAsPtr _ | .atomicGetMut _ | .atomicIntoInner _
  | .spinLoop | .resultIsOk _ _ | .resultIsErr _ _ | .resultUnwrap _ _
  | .sliceFirstChunk _ _ | .sliceLastChunk _ _ | .sliceAsChunks _ _
  | .arrayRefTryFromSlice _ _ | .arrayTryFromSlice _ _ =>
    execCoreContractOpOutcome m op args dstTy
  | .sliceSortByKey path => execSliceSortByKey m path args dstTy
  | .iterator it => execIteratorOp m it args dstTy
  | .slice op => execSliceOpOutcome m op args dstTy
  | .vec op => execVecOpOutcome m op args dstTy
  | .btreeSet op => execBTreeSetOpOutcome m op args dstTy
  | .structural op => execStructuralOpOutcome m op args dstTy
  -- "Some(val) => val," and "None => expect_failed(msg)," in
  -- library/core/src/option.rs at rust-lang/rust
  -- f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1. Both paths evaluate
  -- msg. Check its &str even when an existing payload is returned.
  | .optionExpect inner =>
    match args with
    | [arg, (.ref .shared .str, .slicePtr p n)] =>
      let frame := match inner with
        | .ref _ t => isLeafCursor t || isReadCursor t || isPathPosition t || isPathElement t
        | .struct_ _ [.range (.int .isize false), .range (.int .isize false)] => true
        | _ => false
      if !IntWidth.beq p.width .isize ||
          !(frame || isSupportedV2DataTy inner || isLeaseGuardV2 inner ||
            isPathPosition inner || isPathElement inner || isEntryViewV2 inner ||
            MirTy.beq inner (.ref .shared (.slice (.int .i8 false))))
        then .fault .unsupported
      else
        match refValidInMem m .shared .str (.slicePtr p n) with
        | .error k => .fault k
        | .ok () =>
          if !strSliceUtf8InMem m p n then .fault .unsupported
          -- Distinct operand locals can still borrow the same bytes.
          -- Both arguments must coexist until expect consumes the option.
          else if !spansPairwiseDisjoint (valueAccessSpansList m
              [arg.1, .ref .shared .str] [arg.2, .slicePtr p n]) then .fault .undefined
          else execCoreContractOpOutcome m (.optionUnwrap inner) [arg] dstTy
    | _ => .fault .unsupported
  | .vecIntoIter => makeKeyCursor m op args dstTy
  -- A private Map keeps the whole shared index slice and its single
  -- closure environment until sum consumes it. See isIndexMapTb.
  | .sliceMap =>
    match args, dstTy with
    | [(.range (.int .isize false), range), (f, env)], .struct_ _ [_, closure] =>
      if !(isRangeMapV2 dstTy || isChildMapV2 dstTy) || !MirTy.beq f closure then .fault .unsupported
      else
        let v := Val.tuple [range, env]
        if !checkValV2 v dstTy || !tryPayloadValidV2 m dstTy v then
          .fault (valuesFaultV2 [] m [dstTy] [v])
        else .ok v m
    | [(_, _), (.fnDef _, _)], _ => makeKeyCursor m op args dstTy
    | [(.struct_ l [a, b], .tuple [s, t]), (f, .tuple [owner])],
        .struct_ out [x, y, closure] =>
      if !isRingCursorV2 (.struct_ l [a, b]) || !isEntryMapV2 dstTy ||
          !MirTy.beq (.struct_ out [a, b, f]) (.struct_ out [x, y, closure]) then
        .fault .unsupported
      else
        let v := Val.tuple [s, t, .tuple [owner]]
        if !checkValV2 v dstTy || !tryPayloadValidV2 m dstTy v then
          .fault (valuesFaultV2 [] m [dstTy] [v])
        else .ok v m
    | [(it, .tuple [s, n]), (f, .tuple [])], .struct_ _ [dst, _, closure] =>
      match it with
      | .struct_ _ [src, .int .isize false] =>
        if !isBufferCursorV2 it || !isBufferCursorV2 dstTy ||
            !MirTy.beq src dst || !MirTy.beq f closure then .fault .unsupported
        else makeSliceIterator m dstTy [src, .int .isize false, f] [s, n, .tuple []]
      | _ => .fault .unsupported
    | [(.struct_ l [src], .tuple [s]), (f, env)], .struct_ _ [dst, closure] =>
      if !((isSliceIteratorState (.struct_ l [src]) && isIndexCursorV2 dstTy) ||
          (isBufferCursorV2 (.struct_ l [src]) && isBufferCursorV2 dstTy) ||
          (isBoundCursorV2 (.struct_ l [src]) && isBoundCursorV2 dstTy) ||
          (isSharedRecordCursor (.struct_ l [src]) && isChildMapV2 dstTy)) ||
          !MirTy.beq src dst || !MirTy.beq f closure then .fault .unsupported
      else
        let v := Val.tuple [s, env]
        if !checkValV2 v dstTy || !tryPayloadValidV2 m dstTy v then
          .fault (valuesFaultV2 [] m [dstTy] [v])
        else .ok v m
    | _, _ => .fault .unsupported
  -- "TakeWhile::new(self, predicate)" at rust-lang/rust
  -- f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/core/src/iter/traits/iterator.rs:1263.
  -- Preserve both unconsumed slices. The predicate runs only at count.
  | .sliceTakeWhile =>
    match args, dstTy with
    | [(it, .tuple [a, b]), (f, .tuple [])], .struct_ _ [_, _, env] =>
      if !isByteZipTb it || !isPrefixCursorTb dstTy || !MirTy.beq env f then
        .fault .unsupported
      else
        let v := Val.tuple [a, b, .tuple []]
        if !checkValV2 v dstTy || !tryPayloadValidV2 m dstTy v then
          .fault (valuesFaultV2 [] m [dstTy] [v])
        else .ok v m
    | _, _ => .fault .unsupported
  | .x86 op =>
    match execX86OpV2 m op args dstTy with
    | .ok (v, m') => .ok v m'
    | .error k => .fault k
  | .neonLd1 ty =>
    match execNeonLd1V2 m ty args dstTy with
    | .ok v => .ok v m
    | .error k => .fault k
  | .neonSt1 ty =>
    match neonPtrCastV2 .mut ty args with
    | none => .fault .unsupported
    | some xs => execCoreContractOpOutcome m (.ptrWriteUnaligned ty) xs dstTy
  -- Capture admits only a dead call to the detector. No answer is modeled.
  | .neonDetect => .fault .unsupported
  | .maybeUninitWrite ty =>
    match args with
    | [(.ref .mut muTy, .ptr p), (valTy, v)] =>
      if !MirTy.beq ty valTy || !MirTy.beq dstTy (.ref .mut ty) ||
          !isSupportedV2LocalTy dstTy then
        .fault .unsupported
      else
        match execMaybeUninitWrite m ty muTy p v with
        | .error k => .fault k
        | .ok m' => .ok (.ptr p) m'
    | _ => .fault .unsupported
  | .panicAbort
  | .atomicLoad _
  | .atomicStore _
  | .atomicSwap _
  | .atomicCompareExchange _
  | .atomicCompareExchangeWeak _
  | .atomicFetchAdd _
  | .atomicFetchSub _
  | .atomicFetchAnd _
  | .atomicFetchOr _
  | .atomicFetchXor _
  | .atomicFetchMax _
  | .atomicFetchMin _
  | .atomicFence
  | .atomicCompilerFence
  | .cellNew _
  | .cellAsPtr _
  | .cellGet _
  | .cellSet _
  | .cellReplace _
  | .cellGetMut _
  | .cellIntoInner _
  | .fmtWriteStr
  | .ptrAlignOffset _ _ => .fault .unsupported

/-- Validate the evaluated `&str` argument of `CoreCallOp.panicAbort`
(`core::panicking::{panic, panic_nounwind}`) against `m`, requiring a single
shared `&str` wide pointer (`Val.slicePtr` with `isize` pointer width) that
satisfies `refValidInMem m .shared .str` (live, aligned, non-null, initialized
bytes per `src/behavior-considered-undefined.md:44-45,69-73,180-181`,
`rust-lang/reference` `ad35aca481751a06afeb23820a672b0f3b11a476`) and contains
valid UTF-8 bytes (`strSliceUtf8InMem`).

At `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`,
`core::panicking::{panic, panic_nounwind}` wraps `expr: &'static str` via
`fmt::Arguments::from_str(expr)` (`library/core/src/panicking.rs:150,225`), and
`Arguments::as_str()` (`library/core/src/fmt/mod.rs:871-889`) reconstructs
`&'static str` with `str::from_utf8_unchecked`
(`library/core/src/str/converts.rs:178-182`):

> "pub const fn as_str(&self) -> Option<&'static str> {
>     ...
>     if bits & 1 == 1 {
>         // SAFETY: This fmt::Arguments stores a &'static str. See encoding
>         // documentation above.
>         Some(unsafe {
>             str::from_utf8_unchecked(crate::slice::from_raw_parts(
>                 self.template.as_ptr(),
>                 bits >> 1,
>             ))
>         })
>     } else {
>         None
>     }
> }"

> "pub const unsafe fn from_utf8_unchecked(v: &[u8]) -> &str {
>     // SAFETY: the caller must guarantee that the bytes `v` are valid UTF-8.
>     // Also relies on `&str` and `&[u8]` having the same layout.
>     unsafe { mem::transmute(v) }
> }"

If `refValidInMem` succeeds (`[undefined.validity.str]`) but `strSliceUtf8InMem`
is `false`, `validatePanicAbortArgs` fails closed with `.error .unsupported`
(conservative when a custom panic hook or absent stderr output avoids calling
`Arguments::as_str()`, while rejecting `WellFormedV2` on non-UTF-8
`&'static str` inputs without an explicit UTF-8 `safetyPre`). -/
noncomputable def validatePanicAbortArgs (m : MemoryState) :
    List (MirTy × Val) → Except FaultKind Unit
  | [(.ref .shared .str, .slicePtr p len)] =>
    if !IntWidth.beq p.width .isize then
      .error .unsupported
    else
      match refValidInMem m .shared .str (.slicePtr p len) with
      | .error k => .error k
      | .ok () =>
        if !strSliceUtf8InMem m p len then
          .error .unsupported
        else
          .ok ()
  | _ => .error .unsupported

/-- Execute a Profile v2 `CoreCallOp` in `m`, returning `CoreCallOutcome`.
Heap-allocating contracts go through `execAllocCoreCallOutcome` and every other
op through `execCoreCallWithMemOutcome`, which hands each family of operations
to its own executor. Safe unconditional panics (`Vec` indexing, insertion, and
removal out of bounds, `Vec` capacity overflow, out-of-bounds slice and array
ranges, slice swaps out of bounds, `split_at` past length, `Option::unwrap` on
`None`, and `Result::unwrap` on `Err`) return `.panicked` for
`evalTerminatorV2` to dispatch via `evalSingleFrameUnwindPanicV2`. -/
noncomputable def execCoreCallOpWithMemOutcome (m : MemoryState)
    (op : CoreCallOp) (args : List (MirTy × Val)) (dstTy : MirTy) :
    CoreCallOutcome :=
  match execAllocCoreCallOutcome m op args dstTy with
  | some res =>
    -- The allocation helper takes values. Only the path operation
    -- checks the move of the owning operand at the call boundary.
    match op, args with
    | .vecPush, [(.ref .mut (.vec e), .ptr _), _] =>
      if isPathElement e then .fault .unsupported else res
    | _, _ => res
  | none => execCoreCallWithMemOutcome m op args dstTy

/-- Execute a Profile v2 `CoreCallOp` with access to `vtables` for
`.memSizeOfVal`, `.memAlignOfVal`, `.optionUnwrap`, and `.tryBranchOption`
(when `tyHasDynV2`), reducing definitionally to `execCoreCallOpWithMemOutcome`
on every other `CoreCallOp`. -/
noncomputable def execCoreCallOpWithVTablesOutcome (vtables : List VTableDesc)
    (m : MemoryState) (op : CoreCallOp) (args : List (MirTy × Val))
    (dstTy : MirTy) : CoreCallOutcome :=
  match op with
  | .memSizeOfVal pointee =>
    if tyHasDynV2 pointee then
      execCoreContractOpWithVTablesOutcome vtables m op args dstTy
    else
      execCoreCallOpWithMemOutcome m op args dstTy
  | .memAlignOfVal pointee =>
    if tyHasDynV2 pointee then
      execCoreContractOpWithVTablesOutcome vtables m op args dstTy
    else
      execCoreCallOpWithMemOutcome m op args dstTy
  | .optionUnwrap inner =>
    if !tyHasDynV2 inner then
      execCoreCallOpWithMemOutcome m (.optionUnwrap inner) args dstTy
    else
      execCoreContractOpWithVTablesOutcome vtables m (.optionUnwrap inner) args dstTy
  | .tryBranchOption inner =>
    if !tyHasDynV2 inner then
      execCoreCallOpWithMemOutcome m (.tryBranchOption inner) args dstTy
    else
      execCoreContractOpWithVTablesOutcome vtables m (.tryBranchOption inner) args dstTy
  | _ => execCoreCallOpWithMemOutcome m op args dstTy

/-- Dispatch a core call in its executing Profile v2 body. Only a shared
unaligned load in `singleArrayAccessV2`, by `ptrReadUnaligned` or `neonLd1`,
may read marked bytes, and only as one integer or as a vector of integer
lanes. The sole pointer comes from the validated integer-array reference. It
covers exactly that array, with no intervening write or pointer escape. An
ordinary read of those integers already observes the initialized byte payloads
(`decodeValV2`, `initBytes?`). Regrouping them into one wider integer or into
integer lanes observes the same bits. It neither exposes a pointer nor changes
memory.

This is the runtime rule. At rust-lang/rust
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`, Miri's provenance uses
`src/tools/miri/src/machine.rs:337`:

> "const OFFSET_IS_ADDR: bool = true;"

For a non-pointer scalar, such as the loaded integer or a lane of the loaded
vector, after checking initialization,
`compiler/rustc_middle/src/mir/interpret/allocation.rs:728-733` says:

> "if Prov::OFFSET_IS_ADDR || self.provenance.range_empty(range, cx) {
>     // We just strip provenance.
>     return Ok(Scalar::from_uint(bits, range.size));
> }"

Any other such load lacks that typed source. The model encodes pointers as
relative offsets (`encodeValV2`), so it refuses marked bytes.
Place reads, even through a raw pointer, are not core calls. They decode the
payloads of marked integers with `decodeValV2`. -/
noncomputable def execCoreCallOpInBodyOutcome (body : Body) (m : MemoryState)
    (op : CoreCallOp) (args : List (MirTy × Val)) (dstTy : MirTy) :
    CoreCallOutcome :=
  match op with
  | .ptrReadUnaligned _ _ =>
    match execCoreCallOp m op args dstTy (some body) with
    | .ok v => .ok v m
    | .error k => .fault k
  | .neonLd1 ty =>
    match execNeonLd1V2 m ty args dstTy (some body) with
    | .ok v => .ok v m
    | .error k => .fault k
  | _ => execCoreCallOpWithVTablesOutcome body.vtables m op args dstTy

/-! ### Cluster: CoreDispatchV2 — Tree Borrows Core-Call Hooks -/

/-- Retag the left/right slices produced by `CoreCallOp.sliceSplitAt` under TB.
Fails closed on unexpected return value shapes. -/
noncomputable def tbSplitSliceTags (st : StateTb) (inMut : Mutability)
    (elem : MirTy) (origP : PtrVal) (origTagOpt : Option Nat)
    (facts : MiriTypeFacts) (outVal : Val) :
    Except FaultKind (StateTb × TbTagVal) :=
  if !facts.freezeSpans.isEmpty then .error .unsupported
  else
  match outVal, origP.allocId, layoutOfTyV2 elem with
  | .tuple [.slicePtr pL lenL, .slicePtr pR lenR], Option.some _, Option.some lay =>
    let rk := if Mutability.beq inMut .mut then .mutable else .shared
    match tbReborrowOnePtr st Option.none .default_ false rk false pL
        (.ptrTag origTagOpt) facts (lenL.toNat * lay.size) with
    | .error k => .error k
    | .ok (st1, tvL) =>
      match tbReborrowOnePtr st1 Option.none .default_ false rk false pR
          (.ptrTag origTagOpt) facts (lenR.toNat * lay.size) with
      | .error k => .error k
      | .ok (st2, tvR) => .ok (st2, .seq [tvL, tvR])
  | .tuple [.slicePtr _ _, .slicePtr _ _], Option.none, _ =>
    .ok (st, .seq [.ptrTag Option.none, .ptrTag Option.none])
  | _, _, _ => .error .unsupported

/-- Begin a transient `FnEntry` protector frame and retag the input
under `tmeta.implicitWrites`. For a slice-taking operation this checks
the full slice before bounds checks or empty-subslice returns. For a
moved Option payload use the payload's own size and field facts. -/
noncomputable def tbBeginTransientSliceCall (tmeta : TbTypeMeta)
    (recvFacts : MiriTypeFacts) (st : StateTb)
    (inTy : MirTy) (inVal : Val) (inTag : TbTagVal)
    (vtables : List VTableDesc := []) (ptSizeOpt : Option Nat := none)
    (sff : List ((Nat × Nat) × MiriTypeFacts) := []) :
    Except FaultKind (Nat × StateTb × TbTagVal) :=
  let fid := st.nextFrameId
  match miriBeginFrame st.tbState fid with
  | .err _ _ => .error .undefined
  | .ok tbBegin =>
    let stFrame : StateTb :=
      { st with nextFrameId := fid + 1, tbState := tbBegin }
    match tbReborrowVal stFrame (Option.some fid) .fnEntry tmeta.implicitWrites
        inTy inVal inTag recvFacts ptSizeOpt vtables sff with
    | .error fk => .error fk
    | .ok (stRetagged, selfTag) => .ok (fid, stRetagged, selfTag)

/-- Release the transient `FnEntry` protector frame `fid` opened by
`tbBeginTransientSliceCall` before returning from a slice `CoreCallOp`. -/
noncomputable def tbEndTransientSliceCall (fid : Nat)
    (res : CoreCallOutcome × TbTagVal × StateTb) :
    CoreCallOutcome × TbTagVal × StateTb :=
  match res with
  | (.fault k, _, stPost) => (.fault k, .none, stPost)
  | (.panicked, _, stPost) =>
    match miriExitCallFrame stPost.mem stPost.tbState fid with
    | .err _ _ => (.fault .undefined, .none, stPost)
    | .ok tbEnd => (.panicked, .none, { stPost with tbState := tbEnd })
  | (.ok resV mem2, resTag, stPost) =>
    match miriExitCallFrame mem2 stPost.tbState fid with
    | .err _ _ => (.fault .undefined, .none, stPost)
    | .ok tbEnd => (.ok resV mem2, resTag, { stPost with tbState := tbEnd })

/-- Whether `op` is a pure scalar/value `CoreCallOp` that neither reads nor
writes memory through pointer arguments and introduces no unmodeled heap
allocations under `MirProfileV3Tb`. -/
noncomputable def isPureValueCoreCallOpTb : CoreCallOp → Bool
  | .numIsMultipleOf _ _ | .numNextMultipleOf _ _ | .numDivCeil _ _
  | .numMidpoint _ _
  | .numCheckedAdd _ _ | .numCheckedMul _ _ | .numCheckedSub _ _
  | .numCheckedShl _ _ | .numSaturatingAdd _ _ | .numSaturatingSub _ _
  | .numSaturatingMul _ _ | .numWrappingShl _ _
  | .numWrappingShr _ _ | .numLeadingZeros _ _ | .numCountOnes _ _
  | .numTrailingZeros _ _ | .numCountZeros _ _ | .numSwapBytes _ _
  | .numReverseBits _ _ | .numToLe _ _ | .numFromLe _ _ | .numToBe _ _
  | .numFromBe _ _ | .intFrom _ _ _ _ | .intTryFrom _ _ _ _
  | .resultUnwrap _ _ | .numNextPowerOfTwo _ _
  | .numOverflowingAdd _ _ | .numOverflowingSub _ _ | .numOverflowingMul _ _
  | .cmpMin _ _ | .cmpMax _ _ | .cmpClamp _ _ | .memSizeOf _ | .usizeUncheckedSub
  | .intToLeBytes _ _ | .intFromLeBytes _ _ | .optionUnwrap _
  | .simdSplat _ | .simdFromArray _ | .simdToArray _ | .memZeroed _
  | .maybeUninitUninit _ | .maybeUninitNew _ | .maybeUninitZeroed _
  | .maybeUninitAssumeInit _ | .x86Detect _ _
  | .x86MulEpu32 _ | .x86Set1Epi32 _ | .x86SetEpi64 _
  | .x86SrliEpi64 _ _ | .x86SlliEpi64 _ _ | .x86ShuffleEpi32 _ _
  | .neonReinterpretU64U8 | .neonMovnU64 | .neonShrnU64 _ | .neonExtU64 _
  | .neonShrU64 _ | .neonShlU64 _ | .neonMullU32 | .neonMlalU32
  | .neonReinterpretU32U8 | .neonUzp1U32 | .neonUzp2U32
  | .neonGetLowU32 | .neonMlalHighU32
  | .simdAdd _ | .simdSub _ | .simdMul _ | .simdDiv _ | .simdRem _
  | .simdShl _ | .simdShr _ | .simdAnd _ | .simdOr _ | .simdXor _
  | .simdEq _ | .simdNe _ | .simdLt _ | .simdLe _ | .simdGt _ | .simdGe _
  | .tryBranchResult _ _ | .tryBranchOption _
  | .fromResidualResult _ _ | .fromResidualOption _ | .panicAbort => true
  | .x86 op => !x86OpAccessesMemory op
  | _ => false

/-- Commit a validated byte copy only after the source read and destination
write pass Tree Borrows. Both copy intrinsics use this order, including
overlapping copies through one loan. Clear tags only on overwritten bytes. -/
noncomputable def tbFinishCopy (st : StateTb)
    (elem : MirTy) (srcPtr dstPtr : PtrVal) (tSrc tDst : TbTagVal)
    (count : Nat) (outcome : CoreCallOutcome) :
    CoreCallOutcome × TbTagVal × StateTb :=
  match layoutOfTyV2 elem with
  | Option.none => (.fault .unsupported, .none, st)
  | Option.some lay =>
    match outcome with
    | .fault k => (.fault k, .none, st)
    | .panicked => (.panicked, .none, st)
    | .ok resVal mem2 =>
      let totalBytes := count * lay.size
      if Nat.beq totalBytes 0 then
        (.ok resVal mem2, .none, { st with mem := mem2 })
      else
        match tbAccessMem st srcPtr.allocId (tbExtractPtrTag? tSrc)
            srcPtr.offsetBytes.toNat totalBytes .read with
        | .error k => (.fault k, .none, st)
        | .ok st1 =>
          match tbAccessMem st1 dstPtr.allocId (tbExtractPtrTag? tDst)
              dstPtr.offsetBytes.toNat totalBytes .write with
          | .error k => (.fault k, .none, st1)
          | .ok st2 =>
            let tags2 :=
              match dstPtr.allocId with
              | Option.some dAid =>
                tbClearMemTagsRange dAid dstPtr.offsetBytes.toNat totalBytes st2.memTags
              | Option.none => st2.memTags
            (.ok resVal mem2, .none, { st2 with mem := mem2, memTags := tags2 })

/-- Validate the nonoverlapping copy before committing its borrow effects. -/
noncomputable def execPtrCopyTb (st : StateTb) (op : CoreCallOp)
    (elem : MirTy) (srcPtr dstPtr : PtrVal) (tSrc tDst : TbTagVal)
    (count : Nat) (args : List (MirTy × Val)) (dstTy : MirTy) :
    CoreCallOutcome × TbTagVal × StateTb :=
  tbFinishCopy st elem srcPtr dstPtr tSrc tDst count
    (execCoreCallOpWithMemOutcome st.mem op args dstTy)

/-- The Tree Borrows accesses of a call that reads or writes through a raw
pointer without a reference: their kind, the tag of the pointer, the size of
each access, and where they start, in order. `none` for every other call.

`ptr::{read, write}`, the unaligned forms, and the vector loads and stores that
capture lowers to them access `size_of::<T>()` bytes at once.
`library/core/src/ptr/mod.rs:1821,2019` and `x86/avx.rs:1725-1729` in
`library/stdarch/crates/core_arch/src/`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1` (the first two rewrapped here):
> "copy_nonoverlapping(src as *const u8, tmp.as_mut_ptr() as *mut u8,
>  size_of::<T>());"
> "copy_nonoverlapping((&raw const src) as *const u8, dst as *mut u8,
>  size_of::<T>());"
> "ptr::copy_nonoverlapping(
>     mem_addr as *const u8,
>     ptr::addr_of_mut!(dst) as *mut u8,
>     mem::size_of::<__m256i>(),
> );"

`compiler/rustc_const_eval/src/interpret/memory.rs:775-787`, same pin, calls
the aliasing model for the whole range and skips an access of 0 bytes, for which
`ptr_and_alloc` is `None`:
> "if let Some((alloc_id, offset, prov, alloc)) = ptr_and_alloc {
>     let range = alloc_range(offset, size);
>     if !self.memory.validation_in_progress.get() {
>         M::before_memory_read("

The masked intrinsics access one byte for each bit of the mask that is set, see
`x86MaskedLoad` and `x86MaskedStore`.

`memTags` holds the tags of pointers in memory, which none of this reads or
records, so a value that contains a pointer is not covered. A function pointer
has no tag, and nothing would show that an unaligned write has left half of
one. -/
noncomputable def tbRawAccesses? (op : CoreCallOp)
    (args : List (MirTy × Val)) (argTags : List TbTagVal) :
    Option (MiriAccessKind × Option Nat × Nat × List MemPlace) :=
  let whole (kind : MiriAccessKind) (ty : MirTy) (p : PtrVal) (tag : TbTagVal) :=
    match layoutOfTyV2 ty with
    | Option.none => Option.none
    | Option.some lay =>
      if tyHasRefV2 ty || tyHasRawPtrTb ty || tyHasFnPtrV2 ty then Option.none
      else
        Option.some (kind, tbExtractPtrTag? tag, lay.size,
          match p.allocId with
          | Option.some aid =>
            if Nat.beq lay.size 0 then [] else [⟨aid, p.offsetBytes.toNat⟩]
          | Option.none => [])
  let masked (kind : MiriAccessKind) (k : ScalarVal) (p : PtrVal)
      (tag : TbTagVal) :=
    Option.some (kind, tbExtractPtrTag? tag, 1,
      (List.range 64).filterMap (fun i =>
        if Nat.beq (x86Bit k.bits.toNat i) 0 then Option.none
        else x86ElementPlace p i))
  match op, args, argTags with
  | .ptrRead _ ty, [(_, .ptr p)], [t]
  | .ptrReadUnaligned _ ty, [(_, .ptr p)], [t] => whole .read ty p t
  | .ptrWrite ty, [(_, .ptr p), _], [t, _]
  | .ptrWriteUnaligned ty, [(_, .ptr p), _], [t, _] => whole .write ty p t
  | .x86 .mm512MaskzLoaduEpi8, [(_, .scalar k), (_, .ptr p)], [_, t] =>
    masked .read k p t
  | .x86 .mm512MaskStoreuEpi8, [(_, .ptr p), (_, .scalar k), _], [t, _, _] =>
    masked .write k p t
  | _, _, _ => Option.none

/-- Make Tree Borrows accesses of `size` bytes at `places`. A write overwrites
the pointers that were there, and so their tags. -/
noncomputable def tbAccessPlaces (kind : MiriAccessKind) (tag : Option Nat)
    (size : Nat) : List MemPlace → StateTb → Except FaultKind StateTb
  | [], st => .ok st
  | place :: rest, st =>
    match tbAccessMem st (Option.some place.allocId) tag place.offset size
        kind with
    | .error k => .error k
    | .ok st1 =>
      tbAccessPlaces kind tag size rest
        (match kind with
        | .read => st1
        | .write =>
          { st1 with memTags :=
              tbClearMemTagsRange place.allocId place.offset size st1.memTags })

/-- Execute a call of `tbRawAccesses?` under Tree Borrows. The call checks the
pointer, the bytes and the types, and gives the result as in Profile v2. Its
accesses must then be permitted for the tag of the pointer. -/
noncomputable def execRawAccessTb (st : StateTb) (op : CoreCallOp)
    (args : List (MirTy × Val)) (argTags : List TbTagVal) (dstTy : MirTy) :
    CoreCallOutcome × TbTagVal × StateTb :=
  match tbRawAccesses? op args argTags with
  | Option.none => (.fault .unsupported, .none, st)
  | Option.some (kind, tag, size, places) =>
    match execCoreCallOpWithMemOutcome st.mem op args dstTy with
    | .fault k => (.fault k, .none, st)
    | .panicked => (.panicked, .none, st)
    | .ok resVal mem2 =>
      match tbAccessPlaces kind tag size places st with
      | .error k => (.fault k, .none, st)
      | .ok st1 => (.ok resVal mem2, .none, { st1 with mem := mem2 })

/-- Whether `wrapperTy` is a single-field `#[repr(transparent)]` struct
wrapping `inner` at offset `0` with identical size and alignment (matching
`core::cell::UnsafeCell<T>`). -/
noncomputable def tbTransparent1WrapperOk (wrapperTy inner : MirTy) : Bool :=
  match wrapperTy, layoutOfTyV2 inner with
  | .struct_ lay [fieldTy], Option.some innerLay =>
    MirTy.beq fieldTy inner &&
      (match lay.fieldOffsets with | [0] => true | _ => false) &&
      Nat.beq lay.size innerLay.size &&
      Nat.beq lay.alignLog2 innerLay.alignLog2
  | _, _ => false

/-- Whether `wrapperTy` is a two-layer `#[repr(transparent)]` struct wrapping
`UnsafeCell<inner>` at offset `0` with identical size and alignment (matching
`core::cell::Cell<T>`). -/
noncomputable def tbTransparent2WrapperOk (wrapperTy inner : MirTy) : Bool :=
  match wrapperTy, layoutOfTyV2 inner with
  | .struct_ lay [ucTy], Option.some innerLay =>
    tbTransparent1WrapperOk ucTy inner &&
      (match lay.fieldOffsets with | [0] => true | _ => false) &&
      Nat.beq lay.size innerLay.size &&
      Nat.beq lay.alignLog2 innerLay.alignLog2
  | _, _ => false

/-- Verify that `facts` marks the entire `[0, sz)` byte range of an
`UnsafeCell<T>` / `Cell<T>` receiver as interior-mutable (`frozen = false`).
Fails closed when `TbProgramMeta` is missing or marks any byte frozen. -/
noncomputable def tbRecvIsUnfrozenCell (facts : MiriTypeFacts) (sz : Nat) : Bool :=
  !facts.isFreeze &&
    match miriNormalizeFreezeSpans sz facts with
    | Option.none => false
    | Option.some spans => spans.all (fun sp => !sp.frozen)

/-- Begin a transient `FnEntry` protector frame for an `UnsafeCell<T>` or
`Cell<T>` reference-taking `CoreCallOp`, checking reference validity and
requiring `tbRecvIsUnfrozenCell` before retagging `self`. -/
noncomputable def tbBeginTransientCellCall (tmeta : TbTypeMeta)
    (recvFacts : MiriTypeFacts) (st : StateTb) (reqMut : Mutability)
    (wrapperTy inner : MirTy) (p : PtrVal) (t0 : TbTagVal) :
    Except FaultKind (Nat × StateTb × TbTagVal × StructLayout) :=
  match layoutOfTyV2 inner with
  | Option.none => .error .unsupported
  | Option.some innerLay =>
    if !tbRecvIsUnfrozenCell recvFacts innerLay.size then .error .unsupported
    else
      match refValidInMemTb st.mem reqMut wrapperTy (.ptr p) recvFacts Option.none with
      | .error k => .error k
      | .ok () =>
        let fid := st.nextFrameId
        match miriBeginFrame st.tbState fid with
        | .err _ _ => .error .undefined
        | .ok tbBegin =>
          let stFrame : StateTb :=
            { st with nextFrameId := fid + 1, tbState := tbBegin }
          match tbReborrowVal stFrame (Option.some fid) .fnEntry tmeta.implicitWrites
              (.ref reqMut wrapperTy) (.ptr p) t0 recvFacts Option.none with
          | .error fk => .error fk
          | .ok (stRetagged, selfTag) =>
            .ok (fid, stRetagged, selfTag,
              { id := 0, size := innerLay.size, alignLog2 := innerLay.alignLog2, fieldOffsets := [] })

/-- Read `inner` from `p` under Tree Borrows tag `selfTag` (used by
`Cell::{get, set, replace}`). -/
noncomputable def tbCellReadVal (st : StateTb) (inner : MirTy) (p : PtrVal)
    (selfTag : TbTagVal) (lay : StructLayout) :
    Except FaultKind (Val × TbTagVal × StateTb) :=
  match p.allocId with
  | Option.none =>
    if !Nat.beq lay.size 0 then .error .undefined
    else match decodeValV2 profileV2TargetEndian inner [] with
      | .error k => .error k
      | .ok Option.none => .error .undefined
      | .ok (Option.some v) => .ok (v, .none, st)
  | Option.some aid =>
    let off := p.offsetBytes.toNat
    match tbAccessMem st (Option.some aid) (tbExtractPtrTag? selfTag) off lay.size .read with
    | .error k => .error k
    | .ok st1 =>
      match readBytes st1.mem ⟨aid, off⟩ lay.size lay.alignLog2 with
      | .error k => .error k
      | .ok bs =>
        match decodeValV2 profileV2TargetEndian inner bs with
        | .error k => .error k
        | .ok Option.none => .error .undefined
        | .ok (Option.some v) =>
          if !tbValBytesProvOk bs v inner then .error .unsupported
          else
            let tv := tbReadValTags aid off inner v st1.memTags
            .ok (v, tv, st1)

/-- Write `newVal` of type `inner` at `p` under Tree Borrows tag `selfTag`
(used by `Cell::{set, replace}`). -/
noncomputable def tbCellWriteVal (st : StateTb) (inner : MirTy) (p : PtrVal)
    (selfTag : TbTagVal) (lay : StructLayout) (newVal : Val) (newTag : TbTagVal) :
    Except FaultKind StateTb :=
  match encodeValV2 profileV2TargetEndian inner newVal with
  | .error k => .error k
  | .ok bs =>
    match p.allocId with
    | Option.none =>
      if !Nat.beq lay.size 0 then .error .undefined else .ok st
    | Option.some aid =>
      let off := p.offsetBytes.toNat
      match tbAccessMem st (Option.some aid) (tbExtractPtrTag? selfTag) off lay.size .write with
      | .error k => .error k
      | .ok st1 =>
        match writeBytes st1.mem ⟨aid, off⟩ lay.alignLog2 bs with
        | .error k => .error k
        | .ok mem2 =>
          let cleared := tbClearMemTagsRange aid off lay.size st1.memTags
          let tags2 := tbRecordValTags aid off inner newVal newTag cleared
          .ok { st1 with mem := mem2, memTags := tags2 }

/-- The tag of a pointer through which `Vec::as_ptr` gives read access to the
buffer that `tval` may also write
(`library/alloc/src/vec/mod.rs:1922-1924,1930-1932`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "The caller must also ensure that the memory the pointer (non-transitively)
> points to is never written to (except inside an `UnsafeCell`) using this
> pointer or any pointer derived from it."

> "Note that calling other methods that materialize mutable references to the
> slice, or mutable references to specific elements you are planning on
> accessing through this pointer, as well as writing to those elements, may
> still invalidate this pointer."

(Rewrapped here.) Those are the permissions of a shared reference to no bytes at
the start of the buffer. It makes no access, and may read any byte that nobody
else has written since. Miri returns `tval` itself, which permits more. -/
noncomputable def tbReadOnlyPtr (st : StateTb) (ptr : Val) (tval : TbTagVal) :
    Except FaultKind (StateTb × TbTagVal) :=
  match ptr with
  | .ptr p =>
    tbReborrowOnePtr st Option.none .default_ false .shared false p tval
      { isFreeze := true } 0
  | _ => .error .unsupported

/-- Extract inner provenance tag from a 1-layer transparent wrapper tag
(`.seq [tv]`), failing closed if `inner` carries references or raw pointers
and the wrapper tag is malformed. -/
noncomputable def tbUnwrap1Tag (inner : MirTy) (t0 : TbTagVal) :
    Except FaultKind TbTagVal :=
  match t0 with
  | .seq [tv] => .ok tv
  | _ => if tyHasRefV2 inner || tyHasRawPtrTb inner then .error .unsupported else .ok .none

/-- Extract inner provenance tag from a 2-layer transparent wrapper tag
(`.seq [.seq [tv]]`), failing closed if `inner` carries references or raw
pointers and the wrapper tag is malformed. -/
noncomputable def tbUnwrap2Tag (inner : MirTy) (t0 : TbTagVal) :
    Except FaultKind TbTagVal :=
  match t0 with
  | .seq [.seq [tv]] => .ok tv
  | _ => if tyHasRefV2 inner || tyHasRawPtrTb inner then .error .unsupported else .ok .none

/-- Try::branch protects a borrowed Ok even when neither arm owns a
buffer. Inspect the whole payload, including references in page views.
A panic location plus fieldless error variants has no heap handle. -/
noncomputable def tbTaggedResultBranch (ok err : MirTy) : Bool :=
  isBufferOwnerTb ok || isBufferOwnerTb err || tyHasRefV2 ok

/-- Extract inner provenance tag from a payload-enum `Option::Some(v)` tag
(`.some (.seq [tv])`), failing closed if `inner` carries references or raw
pointers and the wrapper tag is malformed. -/
noncomputable def tbUnwrapAdtOptionTag (inner : MirTy) (t0 : TbTagVal) :
    Except FaultKind TbTagVal :=
  match t0 with
  | .some (.seq [tv]) => .ok tv
  | _ => if tyHasRefV2 inner || tyHasRawPtrTb inner then .error .unsupported else .ok .none

/-- Move the active payload through the call and return retags.
"pub const fn unwrap(self) -> T" and "Some(val) => val,"
(library/core/src/option.rs:1010-1015, rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1). An immediate Option and
an enum layout have different tag wrappers but the same active value.
Use the Tree Borrows checks of `tbRefsValidList` for the payload. In
particular, a valid borrowed struct can itself contain references.
Use the same `.fnEntry` mode as `tbRetagParamsLoop`, then derive the
result under the transient protector, even for a mutable reference
whose entry retag can perform an implicit write. -/
noncomputable def tbUnwrapSome (tmeta : TbTypeMeta) (dstId : Nat)
    (vtables : List VTableDesc) (st : StateTb) (inner : MirTy) (v : Val)
    (tag : TbTagVal) : CoreCallOutcome × TbTagVal × StateTb :=
  let facts := lookupLocalFacts dstId tmeta.localFacts
  let sz := lookupPointeeSize dstId tmeta.pointeeSizes
  if !checkValV2 v inner then (.fault .undefined, .none, st)
  else if !entryRefsValidTb tmeta st.mem dstId [inner] [v] vtables then
    match refsValidInMemTb st.mem inner v facts sz vtables tmeta.structFieldFacts with
    | .error k => (.fault k, .none, st)
    | .ok () => (.fault .undefined, .none, st)
  else if !spansPairwiseDisjoint (tbEntryValueSpans tmeta st.mem dstId
      [inner] [v] vtables) then (.fault .undefined, .none, st)
  else if !tyHasRefV2 inner then (.ok v st.mem, tag, st)
  else match tbBeginTransientSliceCall tmeta facts st inner v tag vtables sz
      tmeta.structFieldFacts with
    | .error k => (.fault k, .none, st)
    | .ok (fid, st1, entryTag) =>
      match tbReborrowVal st1 Option.none .default_ false inner v entryTag facts sz
          vtables tmeta.structFieldFacts with
      | .error k => (.fault k, .none, st1)
      | .ok (st2, resultTag) =>
        tbEndTransientSliceCall fid (.ok v st2.mem, resultTag, st2)

/-- Enforce the non-pointer case of `tbCheckMemProvOk` before a v2
integer decoder sees the bytes. An allocation-relative offset is not an
integer address (see `tbValBytesProvOk`). The caller checks the type and
extent. No bytes are consumed on a length mismatch. -/
noncomputable def tbReadIntegerBytes (st : StateTb) (p : PtrVal)
    (tag : TbTagVal) (size : Nat) : Except FaultKind StateTb :=
  let off := p.offsetBytes.toNat
  match tbAccessMem st p.allocId (tbExtractPtrTag? tag) off size .read with
  | .error k => .error k
  | .ok st1 =>
    match p.allocId with
    | Option.none => .error .undefined
    | Option.some aid =>
      match findAllocation aid st1.mem.allocations with
      | Option.none => .error .undefined
      | Option.some a =>
        if tbBytesHaveNoProv ((a.bytes.drop off).take size) then .ok st1
        else .error .unsupported

/-- Cursor bytes read and bytes updated on a successful shared next.
The private Iter encodes its pointer pair as a remaining slice, but only
writes the pointer word ("self.ptr = ptr.add(1);"). Windows writes its
slice ("self.v = &self.v[1..];"), leaving the width untouched.
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/core/src/slice/iter/macros.rs:157-187, slice/iter.rs:1354-1362. -/
noncomputable def sharedCursorBytesTb (ty : MirTy) : Option (Nat × Nat) :=
  if !isSliceIteratorState ty then Option.none
  else match ty with
    | .struct_ ⟨_, 16, 3, [0]⟩ [.ref .shared (.slice (.int .isize false))]
    | .struct_ ⟨_, 16, 3, [0]⟩ [.ref .shared (.slice (.range (.int .isize false)))] =>
      Option.some (16, 8)
    | .struct_ ⟨_, 24, 3, [0, 16]⟩
        [.ref .shared (.slice (.int .isize false)), .nonZero .isize false] =>
      Option.some (24, 16)
    | _ => Option.none

/-- A successful step creates a loan for the yielded item. Windows also
stores a fresh loan of the suffix, even if a subsequent predicate will
stop. Both descend from the old slice, whose tag is stored in the cursor.
See `sliceNextValue` for the order and the pinned implementation. -/
noncomputable def tbSharedCursorLoans (st : StateTb) (mem2 : MemoryState)
    (place : MemPlace) (written : Nat) (item : MirTy) (x : Val)
    (parent : TbTagVal) : Except FaultKind (StateTb × TbTagVal) :=
  match tbReborrowVal st Option.none .default_ false item x parent
      { isFreeze := true } Option.none with
  | .error k => .error k
  | .ok (st1, itemTag) =>
    match written with
    | 8 => .ok (st1, itemTag)
    | 16 =>
      match loadIndirectV2 mem2 item place with
      | .error k => .error k
      | .ok Option.none => .error .undefined
      | .ok (Option.some tail) =>
        match tbReborrowVal st1 Option.none .default_ false item tail parent
            { isFreeze := true } Option.none with
        | .error k => .error k
        | .ok (st2, tailTag) =>
          let tags := tbClearMemTagsRange place.allocId place.offset written st2.memTags
          let tags' := tbRecordValTags place.allocId place.offset item tail tailTag tags
          .ok ({ st2 with memTags := tags' }, itemTag)
    | _ => .error .unsupported

/-- Windows writes only the slice field at offset zero. The width is
constant for the entire iteration. Other private states are encoded as a
logical cursor, including Iter's original provenance and remaining length. -/
noncomputable def storeSliceProgress (m : MemoryState) (ty : MirTy)
    (place : MemPlace) (v : Val) : Except FaultKind MemoryState :=
  match ty, v with
  | .struct_ _ [.ref .shared (.slice e), .nonZero .isize false], .tuple [tail, _] =>
    storeIndirectV2 m (.ref .shared (.slice e)) place tail
  | _, _ => storeIndirectV2 m ty place v

/-- Preserve the Profile v2 cursor contract. Inside Tree Borrows the
updated slice and unchanged window width have distinct write spans.
Use the same store for the execution and its concurrency trace. -/
noncomputable def tbSliceNextOutcome (m : MemoryState) (ty : MirTy)
    (p : PtrVal) : CoreCallOutcome :=
  if !isSliceIteratorState ty then .fault .unsupported
  else CoreCallOutcome.ofExcept
    (execIteratorNext m ty p (sliceNextValue m ty p) (storeSliceProgress m ty))

/-- Advance the Iter field of a pair cursor. As in sharedCursorBytesTb
the model stores the logical remaining length but only the pointer word
changes in the concrete cursor. The field's original tag stays in
memory. Each shared item descends from that tag. -/
noncomputable def tbNextPairRef (st : StateTb) (place : MemPlace)
    (loan : Option Nat) (e : MirTy) : CoreCallOutcome × TbTagVal × StateTb :=
  let slice := MirTy.ref .shared (.slice e)
  match loadIndirectTb st slice place loan with
  | .error k => (.fault k, .none, st)
  | .ok (_, Option.none, _) => (.fault .undefined, .none, st)
  | .ok (st1, Option.some s, parent) =>
    match sliceIteratorTake st1.mem e s 1 false with
    | .error k => (.fault k, .none, st1)
    | .ok Option.none => (.ok (.optionVal Option.none) st1.mem, .none, st1)
    | .ok (Option.some (x, tail)) =>
      match tbAccessMem st1 (Option.some place.allocId) loan place.offset 8 .write with
      | .error k => (.fault k, .none, st1)
      | .ok st2 =>
        match storeIndirectV2 st2.mem slice place tail with
        | .error k => (.fault k, .none, st2)
        | .ok mem =>
          let st3 := { st2 with mem := mem }
          match tbReborrowVal st3 Option.none .default_ false (.ref .shared e) x parent
              { isFreeze := true } Option.none with
          | .error k => (.fault k, .none, st3)
          | .ok (st4, tag) =>
            (.ok (.optionVal (Option.some x)) st4.mem, tag, st4)

/-- "let a = self.iter.next()?;" precedes "let i = self.count;"
and "self.count += 1;" in library/core/src/iter/adapters/enumerate.rs:79-84,
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1.
On exhaustion the count is neither read nor written. A private cursor
over nonempty ranges cannot reach overflow from an initial zero. -/
noncomputable def tbNextEnumerated (st : StateTb) (place : MemPlace)
    (loan : Option Nat) (e : MirTy) : CoreCallOutcome × TbTagVal × StateTb :=
  match tbNextPairRef st place loan e with
  | (.ok (.optionVal (Option.some x)) _, tag, s) =>
    let count := MemPlace.mk place.allocId (place.offset + 16)
    match loadIndirectTb s (.int .isize false) count loan with
    | .error k => (.fault k, .none, s)
    | .ok (s1, Option.some (.scalar n), _) =>
      let next := n.bits.toNat + 1
      if !Nat.blt next (Nat.pow 2 tp.ptrBits) then (.panicked, .none, s1)
      else
        match storeIndirectTb s1 (.int .isize false) count loan (iteratorUsize next) .none with
        | .error k => (.fault k, .none, s1)
        | .ok s2 =>
          (.ok (.optionVal (Option.some (.tuple [.scalar n, x]))) s2.mem, .seq [.none, tag], s2)
    | .ok _ => (.fault .undefined, .none, s)
  | other => other

/-- Take observes the limit before touching the source. A zero
limit returns None with no access to the slice. See nextBufferItem
for the corresponding pinned Rust code. -/
noncomputable def tbNextPairCursor (st : StateTb) (ty : MirTy) (p : PtrVal)
    (tag : TbTagVal) : CoreCallOutcome × TbTagVal × StateTb :=
  let off := p.offsetBytes.toNat
  let loan := tbExtractPtrTag? tag
  match ty, p.allocId with
  | .struct_ _ [.ref .shared (.slice e)], Option.some aid =>
    tbNextPairRef st ⟨aid, off⟩ loan e
  | .struct_ _ [.ref .shared (.slice (.range (.int .isize false))),
      .int .isize false], Option.some aid =>
    tbNextEnumerated st ⟨aid, off⟩ loan (.range (.int .isize false))
  | .struct_ _ [.ref .shared (.slice e), .int .isize false], Option.some aid =>
    let count := MemPlace.mk aid (off + 16)
    match loadIndirectTb st (.int .isize false) count loan with
    | .error k => (.fault k, .none, st)
    | .ok (st1, Option.some (.scalar n), _) =>
      if Nat.beq n.bits.toNat 0 then
        (.ok (.optionVal Option.none) st1.mem, .none, st1)
      else
        let next := iteratorUsize (n.bits.toNat - 1)
        match storeIndirectTb st1 (.int .isize false) count loan next .none with
        | .error k => (.fault k, .none, st1)
        | .ok st2 => tbNextPairRef st2 ⟨aid, off⟩ loan e
    | .ok _ => (.fault .undefined, .none, st)
  | _, _ => (.fault .unsupported, .none, st)

/-- Acquire the next item through the tag of its own Iter. The two
loans can share an allocation or even coincide, and neither one
permits access through the other. See pathZipAt for the bounds. -/
noncomputable def tbZipItem (st : StateTb) (place : MemPlace)
    (loan : Option Nat) (e : MirTy) (i : Nat) :
    Except FaultKind (StateTb × Val × TbTagVal) :=
  match loadIndirectTb st (.ref .shared (.slice e)) place loan with
  | .error k => .error k
  | .ok (_, Option.none, _) => .error .undefined
  | .ok (s, Option.some view, parent) =>
    match pathZipAt s.mem e i view with
    | .error k => .error k
    | .ok v =>
      match tbReborrowVal s Option.none .default_ false (.ref .shared e) v
          parent { isFreeze := true } Option.none with
      | .error k => .error k
      | .ok (s', t) => .ok (s', v, t)

/-- The Zip specialization increments the common index before
"Some((self.a.__iterator_get_unchecked(i), self.b.__iterator_get_unchecked(i)))"
without replacing either slice. Exhaustion only reads the two integers.
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/core/src/iter/adapters/zip.rs:303-315. -/
noncomputable def tbNextPathZip (st : StateTb) (ty : MirTy)
    (p : PtrVal) (tag : TbTagVal) :
    CoreCallOutcome × TbTagVal × StateTb :=
  let atOff := fun aid n => MemPlace.mk aid (p.offsetBytes.toNat + n)
  let loan := tbExtractPtrTag? tag
  let word := MirTy.int .isize false
  match ty, p.allocId with
  | .struct_ _ (.ref .shared (.slice e) :: _), Option.some aid =>
    let idx := atOff aid 32
    match loadIndirectTb st word idx loan with
    | .error k => (.fault k, .none, st)
    | .ok (s, Option.some (.scalar i), _) =>
      match loadIndirectTb s word (atOff aid 40) loan with
      | .error k => (.fault k, .none, s)
      | .ok (s1, Option.some (.scalar n), _) =>
        if !Nat.blt i.bits.toNat n.bits.toNat then
          (.ok (.optionVal Option.none) s1.mem, .none, s1)
        else
          match storeIndirectTb s1 word idx loan (iteratorUsize (i.bits.toNat + 1)) .none with
          | .error k => (.fault k, .none, s1)
          | .ok s2 =>
            match tbZipItem s2 (atOff aid 0) loan e i.bits.toNat with
            | .error k => (.fault k, .none, s2)
            | .ok (s3, a, ta) =>
              match tbZipItem s3 (atOff aid 16) loan e i.bits.toNat with
              | .error k => (.fault k, .none, s3)
              | .ok (s4, b, tb) =>
                (.ok (.optionVal (Option.some (.tuple [a, b]))) s4.mem, .seq [ta, tb], s4)
      | .ok _ => (.fault .undefined, .none, s)
    | .ok _ => (.fault .undefined, .none, st)
  | _, _ => (.fault .undefined, .none, st)

/-- Execute one borrowed cursor step inside its receiver frame. Return
a logical Option so a direct call can encode it in the declared enum
and a suspended iterator fold can invoke the callback on its payload.
`tbSliceNextOutcome` computes the updated bytes. Commit them only after
the item and suffix loans and the cursor write have all succeeded. -/
noncomputable def tbNextSharedCursor (st : StateTb) (ty : MirTy)
    (p : PtrVal) (tag : TbTagVal) :
    CoreCallOutcome × TbTagVal × StateTb :=
  match sharedCursorBytesTb ty, p.allocId, sliceIteratorItem ty with
  | _, Option.none, _ => (.fault .undefined, .none, st)
  | Option.some (_, written), Option.some aid, Option.some item =>
    let place := MemPlace.mk aid p.offsetBytes.toNat
    let cursor := tbExtractPtrTag? tag
    match loadIndirectTb st ty place cursor with
    | .error k => (.fault k, .none, st)
    | .ok (_, Option.none, _) => (.fault .undefined, .none, st)
    | .ok (st1, Option.some _, tags) =>
      match tbSliceNextOutcome st1.mem ty p with
      | .fault k => (.fault k, .none, st1)
      | .ok (.optionVal Option.none) mem2 => (.ok (.optionVal Option.none) mem2, .none, st1)
      | .ok (.optionVal (Option.some x)) mem2 =>
        match tags with
        | .seq (.ptrTag (Option.some parent) :: _) =>
          match tbSharedCursorLoans st1 mem2 place written item x (.ptrTag (some parent)) with
          | .error k => (.fault k, .none, st1)
          | .ok (st2, itemTag) =>
            match tbAccessMem st2 p.allocId cursor place.offset written .write with
            | .error k => (.fault k, .none, st2)
            | .ok st3 =>
              (.ok (.optionVal (Option.some x)) mem2, itemTag, { st3 with mem := mem2 })
        | _ => (.fault .undefined, .none, st1)
      | _ => (.fault .unsupported, .none, st1)
  | _, _, _ => (.fault .unsupported, .none, st)

/-- Read the fat vector handle but access only the words the operation
observes. Distinguish the receiver loan from the buffer pointer stored in
the handle. "let len = self.len;" "self.as_slice()" "self.as_mut_slice()"
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/vec/mod.rs:1854-1870,1890-1910,3060-3067,3793-3804. -/
noncomputable def tbReadVector (st : StateTb) (elem : MirTy) (p : PtrVal)
    (tag : TbTagVal) (first : Nat) :
    Except FaultKind (StateTb × VecModel × TbTagVal) :=
  let off := p.offsetBytes.toNat
  match p.allocId with
  | Option.none => .error .undefined
  | Option.some aid =>
    match tbAccessMem st p.allocId (tbExtractPtrTag? tag) (off + first)
        (24 - first) .read with
    | .error k => .error k
    | .ok st1 =>
      match loadIndirectV2 st1.mem (.vec elem) ⟨aid, off⟩ with
      | .error k => .error k
      | .ok (Option.some (.vec buf cap len)) =>
        let v : VecModel := ⟨elem, buf, cap, len⟩
        if !tbCheckMemProvOk st1.mem aid off 24 (.vec elem) v.toVal then
          .error .unsupported
        else match ownedValidInMem st1.mem (Nat.beq first 0) (.vec elem) v.toVal with
          | .error k => .error k
          | .ok () =>
            let t := tbLookupMemTag aid (off + vecPtrOffsetV2) st1.memTags
            .ok (st1, v, .ptrTag t)
      | .ok _ => .error .undefined

/-- Borrowing a slice of a vector first lends its whole initialized
prefix. Follow the nested shared references before the bounds check
even when the eventual result would be empty. See tbOwnerBorrowSpans.
For a mutable plan or child, require exclusive ownership through the
element, including the optional separator allocation. -/
noncomputable def tbVectorLoans (s : StateTb) (e : MirTy) (v : VecModel)
    (mu : Mutability) : Except FaultKind Unit :=
  if isBytePairTb e || isByteCow e then
    match tbBufferBorrowSpans s.mem e v.ptr v.len with
    | .error k => .error k
    | .ok _ => .ok ()
  else if Mutability.beq mu .mut && isPlanOrChild e then
    ownedValidInMem s.mem true (.vec e) v.toVal
  else .ok ()

/-- The length test alone runs on empty. On success charge the write
of len before the read of the last element. Reconstruct its tags at
the original address. The stale bytes beyond len are inaccessible to
subsequent safe vector operations. See popStoredV2 for the pinned code. -/
noncomputable def tbPopStored (st : StateTb) (elem : MirTy) (p : PtrVal)
    (tag : TbTagVal) (dst : MirTy) : CoreCallOutcome × TbTagVal × StateTb :=
  match tbReadVector st elem p tag vecLenOffsetV2, p.allocId, layoutOfTyV2 elem with
  | .error k, _, _ => (.fault k, .none, st)
  | .ok (st1, v, bufTag), Option.some aid, Option.some lay =>
    if Nat.beq v.len.toNat 0 then (popStoredV2 st1.mem p v dst, .none, st1)
    else
      let off := p.offsetBytes.toNat
      let lenOff := off + vecLenOffsetV2
      let start := v.ptr.offsetBytes.toNat + lay.size * (v.len.toNat - 1)
      match tbAccessMem st1 p.allocId (tbExtractPtrTag? tag) lenOff 8 .write with
      | .error k => (.fault k, .none, st1)
      | .ok st2 =>
        match tbAccessMem st2 p.allocId (tbExtractPtrTag? tag) off 16 .read with
        | .error k => (.fault k, .none, st2)
        | .ok st3 =>
          match tbAccessMem st3 v.ptr.allocId (tbExtractPtrTag? bufTag) start lay.size .read,
              v.ptr.allocId with
          | .error k, _ => (.fault k, .none, st3)
          | _, Option.none => (.fault .undefined, .none, st3)
          | .ok st4, Option.some bid =>
            match popStoredV2 st4.mem p v dst with
            | .ok (.adtVal 1 (.tuple [x])) m =>
              if !tbCheckMemProvOk st4.mem bid start lay.size elem x then
                (.fault .unsupported, .none, st4)
              else
                let item := tbReadValTags bid start elem x st4.memTags
                let tags := tbClearMemTagsRange aid lenOff 8 st4.memTags
                (.ok (.adtVal 1 (.tuple [x])) m, .some (.seq [item]),
                  { st4 with mem := m, memTags := tags })
            | .fault k => (.fault k, .none, st4)
            | _ => (.fault .unsupported, .none, st4)
  | _, _, _ => (.fault .unsupported, .none, st)

/-- Preserve the handle's pointer and capacity. This fragment only pushes
into a preallocated range, record or byte-pair buffer. The handle, its
length word, and the element slot have distinct accesses and the
buffer has its own tag.
"let len = self.len;" "ptr::write(end, value);" "self.len = len + 1;"
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/vec/mod.rs:1003-1005,1035-1049. -/
noncomputable def tbPushInCapacity (elem : MirTy) (st : StateTb)
    (p : PtrVal) (tag : TbTagVal)
    (value : Val) (valueTag : TbTagVal) : CoreCallOutcome × TbTagVal × StateTb :=
  match tbReadVector st elem p tag 0, p.allocId, layoutOfTyV2 elem with
  | .error k, _, _ => (.fault k, .none, st)
  | _, Option.none, _ => (.fault .undefined, .none, st)
  | _, _, Option.none => (.fault .unsupported, .none, st)
  | .ok (st1, v, bufTag), Option.some aid, Option.some layout =>
    if !Nat.blt v.len.toNat v.cap.toNat || !Nat.blt v.cap.toNat isizeMaxBytes ||
        !checkValV2 value elem then (.fault .unsupported, .none, st1)
    else
      let start := v.ptr.offsetBytes.toNat + layout.size * v.len.toNat
      match tbAccessMem st1 v.ptr.allocId (tbExtractPtrTag? bufTag) start layout.size .write,
          v.ptr.allocId with
      | .error k, _ => (.fault k, .none, st1)
      | _, Option.none => (.fault .undefined, .none, st1)
      | .ok st2, Option.some bid =>
        let lenOff := p.offsetBytes.toNat + vecLenOffsetV2
        match storeIndirectV2 st2.mem elem ⟨bid, start⟩ value with
        | .error k => (.fault k, .none, st2)
        | .ok mem =>
          let clean := tbClearMemTagsRange bid start layout.size st2.memTags
          let tags := tbRecordValTags bid start elem value valueTag clean
          let mid := { st2 with mem := mem, memTags := tags }
          match tbAccessMem mid p.allocId (tbExtractPtrTag? tag) lenOff 8 .write with
          | .error k => (.fault k, .none, mid)
          | .ok st3 =>
            let len := usizeScalarVal (v.len.toNat + 1)
            match storeIndirectV2 st3.mem (.int .isize false) ⟨aid, lenOff⟩ len with
            | .error k => (.fault k, .none, st3)
            | .ok m =>
              let stored := tbClearMemTagsRange aid lenOff 8 st3.memTags
              (.ok .unit m, .none, { st3 with mem := m, memTags := stored })

/-- Read the checked 16-byte Arc handle under its receiver protector.
Use the stored pointer's own tag to reborrow ArcInner. Its two atomic
counters are unfrozen. The frozen tail begins immediately after them.
"unsafe { self.ptr.as_ref() }", "&self.inner().data", "&**self"
(rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/sync.rs:387-397,2123-2129,2445-2451,4220-4224).
Keep both the private pointer tag and the shared ArcInner loan. -/
noncomputable def tbBorrowByteArcInner (st : StateTb) (ty : MirTy) (p : PtrVal)
    (tag : TbTagVal) :
    Except FaultKind (StateTb × PtrVal × UInt64 × TbTagVal × TbTagVal) :=
  let off := p.offsetBytes.toNat
  if !isByteArcTb ty then .error .unsupported
  else match p.allocId with
  | Option.none => .error .undefined
  | Option.some aid =>
    match tbAccessMem st p.allocId (tbExtractPtrTag? tag) off 16 .read with
    | .error k => .error k
    | .ok st1 =>
      match loadIndirectV2 st1.mem ty ⟨aid, off⟩ with
      | .error k => .error k
      | .ok (Option.some (.tuple [.slicePtr inner n])) =>
        if !tbCheckMemProvOk st1.mem aid off 16 ty (.tuple [.slicePtr inner n]) then
          .error .unsupported
        else if !tbByteArcValid st1.mem inner n then .error .undefined
        else
          let t := tbLookupMemTag aid off st1.memTags
          let sz := tbByteArcSize n
          let spans := [{ offset := 0, size := 16, frozen := false : MiriFreezeSpan }] ++
            (if Nat.beq sz 16 then [] else [{ offset := 16, size := sz - 16, frozen := true }])
          let facts : MiriTypeFacts := { isFreeze := false, freezeSpans := spans }
          match tbReborrowOnePtr st1 Option.none .default_ false .shared false
              inner (.ptrTag t) facts sz with
          | .error k => .error k
          | .ok (st2, loan) =>
            .ok (st2, inner, n, .ptrTag t, loan)
      | .ok _ => .error .undefined

/-- The private pointer is loaded under the receiver's tag. Deref
first borrows ArcInner and then returns a reborrow of its data.
Prepend the two atomic counts to the compiler's exact freeze map
for T. A shared service may have both kinds of span.
"self.ptr.as_ref()" and "&self.inner().data" (rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/sync.rs:2121-2130,2445-2452). -/
noncomputable def tbBorrowServiceArc (st : StateTb) (ty : MirTy)
    (p : PtrVal) (tag : TbTagVal) (l : StructLayout) (facts : MiriTypeFacts) :
    Except FaultKind (StateTb × Val × TbTagVal) :=
  let off := p.offsetBytes.toNat
  if facts.isFreeze || facts.isDynTrait || !facts.isUnpin ||
      facts.freezeSpans.isEmpty then .error .unsupported
  else match p.allocId, miriNormalizeFreezeSpans l.size facts with
  | Option.some aid, Option.some spans =>
    match tbAccessMem st p.allocId (tbExtractPtrTag? tag) off 8 .read with
    | .error k => .error k
    | .ok st1 =>
      match readServiceArc st1.mem ty p l with
      | .error k => .error k
      | .ok inner =>
        if !tbCheckMemProvOk st1.mem aid off 8 ty (.tuple [.ptr inner]) then
          .error .unsupported
        else
          let innerTag := tbLookupMemTag aid off st1.memTags
          let shifted := spans.map (fun s => { s with offset := 16 + s.offset })
          let header : MiriFreezeSpan := { offset := 0, size := 16, frozen := false }
          let whole : MiriTypeFacts := { isFreeze := false, freezeSpans := header :: shifted }
          match tbReborrowOnePtr st1 Option.none .default_ false .shared false
              inner (.ptrTag innerTag) whole (16 + l.size) with
          | .error k => .error k
          | .ok (st2, loan) =>
            .ok (st2, .ptr { inner with offsetBytes := 16 }, loan)
  | _, _ => .error .undefined

/-- Read-only slice projection uses a separate data loan. -/
noncomputable def tbReadByteArc (st : StateTb) (ty : MirTy) (p : PtrVal)
    (tag : TbTagVal) : Except FaultKind (StateTb × Val × TbTagVal) :=
  match tbBorrowByteArcInner st ty p tag with
  | .error k => .error k
  | .ok (st2, inner, n, _, loan) =>
    let data := { inner with offsetBytes := UInt64.ofNat (inner.offsetBytes.toNat + 16) }
    .ok (st2, .slicePtr data n, loan)

/-- One indivisible relaxed fetch_add on ArcInner.strong in the
sequential interpreter. Check both accesses under the AtomicUsize
receiver tag. The counter is an initialized pointer-width integer in
writable storage, and wrapping addition uses usizeScalarVal. The
returned handle carries the original NonNull tag. Even on overflow
the increment precedes the abort. "let old_size =
self.inner().strong.fetch_add(1, Relaxed);" "if old_size > MAX_REFCOUNT"
"unsafe { Self::from_inner_in(self.ptr, self.alloc.clone()) }"
(rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/sync.rs:56,2401-2436 and "This operation wraps around
on overflow." in library/core/src/sync/atomic.rs:3136-3162). -/
noncomputable def tbArcStrongAdd (st : StateTb) (inner : PtrVal) (n : UInt64)
    (original strong : TbTagVal) : CoreCallOutcome × TbTagVal × StateTb :=
  let off := inner.offsetBytes.toNat
  let t := tbExtractPtrTag? strong
  match inner.allocId with
  | Option.none => (.fault .undefined, .none, st)
  | Option.some aid =>
    match tbAccessMem st inner.allocId t off 8 .read with
    | .error k => (.fault k, .none, st)
    | .ok st1 =>
      match readBytes st1.mem ⟨aid, off⟩ 8 3 with
      | .error k => (.fault k, .none, st1)
      | .ok bs =>
        match initBytes? bs with
        | Option.none => (.fault .undefined, .none, st1)
        | Option.some raw =>
          let old := decodeUInt profileV2TargetEndian raw
          if anyByteHasProv bs || Nat.beq old 0 then (.fault .undefined, .none, st1)
          else match tbAccessMem st1 inner.allocId t off 8 .write with
          | .error k => (.fault k, .none, st1)
          | .ok st2 =>
            let inc := usizeScalarVal (old + 1)
            match encodeValV2 profileV2TargetEndian (.int .isize false) inc with
            | .error k => (.fault k, .none, st2)
            | .ok bytes =>
              match writeBytes st2.mem ⟨aid, off⟩ 3 bytes with
              | .error k => (.fault k, .none, st2)
              | .ok mem =>
                let tags := tbClearMemTagsRange aid off 8 st2.memTags
                let st3 := { st2 with mem := mem, memTags := tags }
                if Nat.ble isizeMaxBytes old then (.panicked, .none, st3)
                else (.ok (.tuple [.slicePtr inner n]) mem, .seq [original], st3)

/-- The clone and the inner fetch_add have distinct FnEntry frames.
The latter covers exactly the unfrozen strong counter. Interleavings
are outside this contract and fail closed in the concurrent model. -/
noncomputable def tbCloneByteArc (tmeta : TbTypeMeta) (st : StateTb)
    (ty : MirTy) (p : PtrVal) (tag : TbTagVal) :
    CoreCallOutcome × TbTagVal × StateTb :=
  match tbBorrowByteArcInner st ty p tag with
  | .error k => (.fault k, .none, st)
  | .ok (st1, inner, n, original, loan) =>
    let fid := st1.nextFrameId
    match miriBeginFrame st1.tbState fid with
    | .err _ _ => (.fault .undefined, .none, st1)
    | .ok tb =>
      let st2 := { st1 with nextFrameId := fid + 1, tbState := tb }
      let facts : MiriTypeFacts :=
        { isFreeze := false, freezeSpans := [{ offset := 0, size := 8, frozen := false }] }
      match tbReborrowOnePtr st2 (Option.some fid) .fnEntry tmeta.implicitWrites
          .shared false inner loan facts 8 with
      | .error k => (.fault k, .none, st2)
      | .ok (st3, strong) =>
        tbEndTransientSliceCall fid (tbArcStrongAdd st3 inner n original strong)

/-- Fill a preallocated byte buffer without reallocating. Truncation
and filling both update the length. Only the new suffix is written.
See evalVecResizeOutcome for the pinned resize and extend_with paths. -/
noncomputable def tbResizeBytes (st : StateTb) (p : PtrVal) (tag : TbTagVal)
    (n : UInt64) (fill : Val) : CoreCallOutcome × TbTagVal × StateTb :=
  let elem := MirTy.int .i8 false
  match tbReadVector st elem p tag 0, p.allocId with
  | .error k, _ => (.fault k, .none, st)
  | _, Option.none => (.fault .undefined, .none, st)
  | .ok (st1, v, bufTag), Option.some aid =>
    if Nat.blt v.cap.toNat n.toNat then (.fault .unsupported, .none, st1)
    else
      let start := v.ptr.offsetBytes.toNat + v.len.toNat
      let count := n.toNat - v.len.toNat
      let writes := if Nat.beq count 0 then Except.ok st1
        else tbAccessMem st1 v.ptr.allocId (tbExtractPtrTag? bufTag) start count .write
      match writes with
      | .error k => (.fault k, .none, st1)
      | .ok st2 =>
        let lenOff := p.offsetBytes.toNat + vecLenOffsetV2
        match tbAccessMem st2 p.allocId (tbExtractPtrTag? tag) lenOff 8 .write with
        | .error k => (.fault k, .none, st2)
        | .ok st3 =>
          let tags := tbClearMemTagsRange aid lenOff 8 st3.memTags
          let tags := match v.ptr.allocId with
            | Option.none => tags
            | Option.some bid => tbClearMemTagsRange bid start count tags
          match evalVecResizeOutcome st3.mem elem p n fill with
          | .fault k => (.fault k, .none, st3)
          | .panicked => (.panicked, .none, st3)
          | .ok value m =>
            (.ok value m, .none, { st3 with mem := m, memTags := tags })

/-- Cow::as_ref returns "self" via deref. Both variants expose a
shared slice with the originating tag, never the tag of the Cow slot.
"Borrowed(borrowed) => borrowed," "Owned(ref owned) => owned.borrow(),"
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/borrow.rs:343-354,459-466. -/
noncomputable def tbReadByteCow (st : StateTb) (ty : MirTy) (p : PtrVal)
    (tag : TbTagVal) :
    Except FaultKind (StateTb × Bool × PtrVal × UInt64 × TbTagVal) :=
  match p.allocId with
  | Option.none => .error .undefined
  | Option.some aid =>
    match loadIndirectTb st ty ⟨aid, p.offsetBytes.toNat⟩ (tbExtractPtrTag? tag) with
    | .error k => .error k
    | .ok (st1, Option.some (.adtVal 0 (.tuple [.slicePtr q len])), .some (.seq [t])) =>
      .ok (st1, false, q, len, t)
    | .ok (st1, Option.some (.adtVal 1 (.tuple [.vec q _ len])), .some (.seq [t])) =>
      .ok (st1, true, q, len, t)
    | .ok _ => .error .unsupported

/-- "Owned(b.to_owned())" on [u8] takes the Copy specialization:
"let mut v = Vec::with_capacity_in(len, alloc);" and, when len > 0,
"s.as_ptr().copy_to_nonoverlapping(v.as_mut_ptr(), len);" "v.set_len(len);".
Allocate a fresh buffer and check the source read and destination write
before publishing the new length.
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/borrow.rs:196-205, slice.rs:446-458,838-843. -/
noncomputable def tbCopyScalarVec (words : Bool) (st : StateTb) (src : PtrVal)
    (len : UInt64) (tag : TbTagVal) : CoreCallOutcome × TbTagVal × StateTb :=
  let e := if words then MirTy.int .isize false else MirTy.int .i8 false
  match tbReborrowVal st Option.none .default_ false (.ref .shared (.slice e))
      (.slicePtr src len) tag { isFreeze := true } Option.none with
  | .error k => (.fault k, .none, st)
  | .ok (st1, srcTag) =>
    match evalVecWithCapacityOutcome st1.mem e len with
    | .fault k => (.fault k, .none, st1)
    | .panicked => (.panicked, .none, st1)
    | .ok (.vec dst cap _) m =>
      let st2 := tbRegisterMissingAllocs { st1 with mem := m } m.allocations
      let v := Val.vec dst cap len
      let dstTag := tbStampValFromRoots st2.allocRootTags v
      if Nat.beq len.toNat 0 then (.ok v m, dstTag, st2)
      else match execPtrCopyNonoverlapping m e src dst len.toNat with
        | .error k => (.fault k, .none, st2)
        | .ok (u, m1) =>
          match tbFinishCopy st2 e src dst srcTag dstTag len.toNat (.ok u m1) with
          | (.ok _ m2, _, st3) => (.ok v m2, dstTag, st3)
          | other => other
    | .ok _ _ => (.fault .unsupported, .none, st1)

noncomputable def tbCopyByteVec := tbCopyScalarVec false

/-- Clone preserves the Owned discriminant and wraps the fresh buffer's
tag as the only active field. See `evalByteCowRef` for the pinned impl. -/
noncomputable def tbCloneOwnedBytes (st : StateTb) (src : PtrVal)
    (len : UInt64) (tag : TbTagVal) : CoreCallOutcome × TbTagVal × StateTb :=
  match tbCopyByteVec st src len tag with
  | (.ok v m, t, st1) => (.ok (.adtVal 1 (.tuple [v])) m, .some (.seq [t]), st1)
  | other => other

/-- Moving an owned Cow into or out of a Vec changes the tag tree's
shape without changing any buffer permissions. A provenance-carrying
buffer must have an originating tag. -/
noncomputable def tbMoveByteCow (st : StateTb) (op : CoreCallOp)
    (arg : MirTy × Val) (dstTy : MirTy) (p : PtrVal) (tag : TbTagVal) :
    CoreCallOutcome × TbTagVal × StateTb :=
  if p.allocId.isSome && (tbExtractPtrTag? tag).isNone then
    (.fault .undefined, .none, st)
  else match evalByteCowMove st.mem op arg dstTy with
    | .ok v m =>
      let out := match op with | .cowFromVec => TbTagVal.some (.seq [tag]) | _ => tag
      (.ok v m, out, st)
    | other => (other, .none, st)

/-- Free the full allocation including spare capacity through the stored
buffer tag. "self.alloc.deallocate(ptr, layout)" follows destruction of
the initialized prefix. Never free a dangling zero-capacity handle.
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/raw_vec/mod.rs:872-879. -/
noncomputable def tbFreeBuffer (st : StateTb) (p : PtrVal) (tv : TbTagVal)
    (size : Nat) : Except FaultKind StateTb :=
  if Nat.beq size 0 then .ok st
  else match p.allocId with
    | Option.none => .error .undefined
    | Option.some aid =>
      match tbDeallocationAccess st aid (tbExtractPtrTag? tv) size with
      | .error k => .error k
      | .ok st1 =>
        match retireHeapBuffer st1.mem p with
        | .error k => .error k
        | .ok m => .ok { st1 with mem := m }

/-- Each write covers at most two physical portions of the same
allocation. The element is four pointer-free words. See writeRingV2. -/
noncomputable def tbRingPart (st : StateTb) (q : PtrVal) (tag : Option Nat)
    (start count : Nat) : Except FaultKind StateTb :=
  if Nat.beq count 0 then .ok st
  else match q.allocId with
    | Option.none => .error .undefined
    | Option.some aid =>
      match tbAccessMem st q.allocId tag (32 * start) (32 * count) .write with
      | .error k => .error k
      | .ok s => .ok { s with
          memTags := tbClearMemTagsRange aid (32 * start) (32 * count) s.memTags }

/-- A growth reads the old buffer before freeing it. Use the allocator's
new root tag for the pointer in the header. For elements with pointers,
the caller must also move the initialized elements' tags from the old
snapshot. See ensureVecCapacityOutcome and growDequeV2. -/
noncomputable def tbGrowScalarBuffer (st : StateTb) (m : MemoryState)
    (aid off size : Nat) (v w : VecModel) : Except FaultKind StateTb :=
  let t := tbLookupMemTag aid (off + vecPtrOffsetV2) st.memTags
  let copied := if Nat.beq size 0 then Except.ok st
    else tbAccessMem st v.ptr.allocId t 0 size .read
  match copied, w.ptr.allocId with
  | .error k, _ => .error k
  | _, Option.none => .error .undefined
  | .ok s, Option.some bid =>
    match tbFreeBuffer s v.ptr (.ptrTag t) size with
    | .error k => .error k
    | .ok s1 =>
      let s2 := tbRegisterMissingAllocs { s1 with mem := m } m.allocations
      match tbLookupRootTag bid s2.allocRootTags with
      | Option.none => .error .undefined
      | Option.some root =>
        let tags := tbClearMemTagsRange aid off 24 s2.memTags
        .ok { s2 with memTags := ⟨aid, off + vecPtrOffsetV2, root⟩ :: tags }

/-- Paths store a pointer-free lease token (opaqueTokenV2) and an index.
Grow only at capacity. Register the fresh root and retire the old buffer
before appending through the new pointer. See evalVecPushOutcome and
ensureVecCapacityOutcome for the pinned growth policy, and panicOwningV2
for a path that cannot grow.
"if len == self.buf.capacity() {", "self.buf.grow_one();"
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/vec/mod.rs:1035-1047. -/
noncomputable def tbPushPath (st : StateTb) (e : MirTy) (p : PtrVal)
    (tag : TbTagVal) (v : Val) : CoreCallOutcome × TbTagVal × StateTb :=
  match tbReadVector st e p tag 0, p.allocId, layoutOfTyV2 e with
  | .error k, _, _ => (.fault k, .none, st)
  | .ok (s, old, _), Option.some aid, Option.some lay =>
    if Nat.blt old.len.toNat old.cap.toNat then tbPushInCapacity e s p tag v .none
    else
      match ensureVecCapacityOutcome s.mem lay old (old.len.toNat + 1) with
      | Option.none => (panicOwningV2 e v, .none, s)
      | Option.some (.error k) => (.fault k, .none, s)
      | Option.some (.ok (m, fresh)) =>
        let off := p.offsetBytes.toNat
        match tbAccessMem s p.allocId (tbExtractPtrTag? tag) off vecLenOffsetV2 .write with
        | .error k => (.fault k, .none, s)
        | .ok s1 =>
          match writeVecToRef m p fresh with
          | .error k => (.fault k, .none, s1)
          | .ok m1 =>
            match tbGrowScalarBuffer s1 m1 aid off (lay.size * old.cap.toNat) old fresh with
            | .error k => (.fault k, .none, s1)
            | .ok s2 => tbPushInCapacity e s2 p tag v .none
  | _, _, _ => (.fault .unsupported, .none, st)

/-- Share the checked byte copy and allocation semantics with v2.
Reserve only changes the two RawVec words when it grows. For a slice
extension charge both accesses and set_len even on an empty copy.
See evalVecReserveOutcome and appendVecElementsV2. -/
noncomputable def tbUpdateBytes (st : StateTb) (op : CoreCallOp)
    (args : List (MirTy × Val)) (dst : MirTy)
    (p : PtrVal) (recv src : TbTagVal) :
    CoreCallOutcome × TbTagVal × StateTb :=
  let byte := MirTy.int .i8 false
  let off := p.offsetBytes.toNat
  let t := tbExtractPtrTag? recv
  match tbReadVector st byte p recv 0, p.allocId with
  | .error k, _ => (.fault k, .none, st)
  | _, Option.none => (.fault .undefined, .none, st)
  | .ok (s, v, _), Option.some aid =>
    match execCoreCallOpWithMemOutcome s.mem op args dst with
    | .ok result m =>
      match readVecFromRef m true byte p with
      | .error k => (.fault k, .none, s)
      | .ok w =>
        let grown := if Nat.beq v.cap.toNat w.cap.toNat then Except.ok s
          else match tbAccessMem s p.allocId t off vecLenOffsetV2 .write with
            | .error k => .error k
            | .ok s1 => tbGrowScalarBuffer s1 m aid off v.cap.toNat v w
        match grown with
        | .error k => (.fault k, .none, s)
        | .ok s2 =>
          match op, args with
          | .vecReserve, _ => (.ok result m, .none, { s2 with mem := m })
          | .vecExtendFromSlice, [_, (_, .slicePtr q len)] =>
            let tag := tbLookupMemTag aid (off + vecPtrOffsetV2) s2.memTags
            let pos := w.ptr.offsetBytes.toNat + v.len.toNat
            let start := { w.ptr with offsetBytes := UInt64.ofNat pos }
            match tbFinishCopy s2 byte q start src (.ptrTag tag) len.toNat
                (.ok result m) with
            | (.ok _ _, _, s3) =>
              match tbAccessMem s3 p.allocId t (off + vecLenOffsetV2) 8 .write with
              | .error k => (.fault k, .none, s3)
              | .ok s4 => (.ok result m, .none, s4)
            | other => other
          | _, _ => (.fault .unsupported, .none, s2)
    | other => (other, .none, s)

/-- Growth copies the old allocation, deallocates it and uses a fresh
root tag for the new pointer. Only the new allocation can observe the
internal rearrangement in growDequeV2. A write without growth keeps
the original buffer loan. -/
noncomputable def tbRingBuffer (st : StateTb) (m : MemoryState)
    (aid off : Nat) (v w : VecModel) (n count : Nat) (front : Bool) :
    Except FaultKind StateTb :=
  let t := tbLookupMemTag aid (off + vecPtrOffsetV2) st.memTags
  if Nat.beq v.cap.toNat w.cap.toNat then
    let start := if front then w.len.toNat else Nat.mod (v.len.toNat + n) v.cap.toNat
    let first := Nat.min count (v.cap.toNat - start)
    match tbRingPart st v.ptr t start first with
    | .error k => .error k
    | .ok s => tbRingPart { s with mem := m } v.ptr t 0 (count - first)
  else
    tbGrowScalarBuffer st m aid off (32 * v.cap.toNat) v w

/-- The RawVec words change together. When only the count changes,
the write must skip the head. See tbDeque and growDequeV2. -/
noncomputable def tbWriteDequeHeader (s2 : StateTb) (p : PtrVal)
    (loan : Option Nat) (v w : VecModel) (front extend : Bool) :
    Except FaultKind StateTb :=
  let off := p.offsetBytes.toNat
  let grow := !Nat.beq w.cap.toNat v.cap.toNat
  let countWrite := extend || front
  let headWrite := front || !Nat.beq v.len.toNat w.len.toNat
  let raw := if grow then tbAccessMem s2 p.allocId loan off 16 .write
    else Except.ok s2
  match raw with
  | .error f => .error f
  | .ok s =>
    let start := if headWrite then 16 else 24
    let stop := if countWrite then 32 else 24
    if headWrite || countWrite then
      tbAccessMem s p.allocId loan (off + start) (stop - start) .write
    else .ok s

/-- Protect the receiver separately from the owner consumed by
Extend. Charge the count on len, capacity and count on reserve,
the initialized source on Extend and each written header field.
Even an empty extension reads the head and pointer and writes the
count. "self.len += slice.len();" follows the copy unconditionally.
Reserve writes the head only on "self.head = new_head;".
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/collections/vec_deque/spec_extend.rs:82-89 and
mod.rs:248-250,551-565,694-719. See updateDequeV2 and extendDequeV2. -/
noncomputable def tbDeque (st : StateTb) (op : CoreCallOp) (args : List (MirTy × Val))
    (dst ty : MirTy) (p : PtrVal) (recv source : TbTagVal) :
    CoreCallOutcome × TbTagVal × StateTb :=
  let query := match op with | .dequeLen => true | _ => false
  let front := match op with | .dequePushFront => true | _ => false
  let loan := tbExtractPtrTag? recv
  let off := p.offsetBytes.toNat
  let req := if query then Mutability.shared else Mutability.mut
  match readDequeV2 st.mem req ty p, p.allocId with
  | .error k, _ => (.fault k, .none, st)
  | _, Option.none => (.fault .undefined, .none, st)
  | .ok (v, n), Option.some aid =>
    match tbAccessMem st p.allocId loan (off + 24) 8 .read with
    | .error k => (.fault k, .none, st)
    | .ok s =>
      let capRead := if query then Except.ok s
        else tbAccessMem s p.allocId loan off 8 .read
      match capRead with
      | .error k => (.fault k, .none, s)
      | .ok s1 =>
        match execCoreCallOpWithMemOutcome s1.mem op args dst with
        | .ok result m =>
          if query then (.ok result m, .none, s1)
          else match readDequeV2 m .mut ty p with
            | .error k => (.fault k, .none, s1)
            | .ok (w, k) =>
              let grow := !Nat.beq w.cap.toNat v.cap.toNat
              let extend := match op with | .dequeExtend => true | _ => false
              let access := if grow || extend || front then
                  tbAccessMem s1 p.allocId loan (off + 8) 16 .read
                else Except.ok s1
              match access with
              | .error f => (.fault f, .none, s1)
              | .ok s2 =>
                match tbWriteDequeHeader s2 p loan v w front extend with
                | .error f => (.fault f, .none, s2)
                | .ok s3 =>
                  let src : Except FaultKind StateTb := match args with
                    | [_, (_, .vec q cap len)] =>
                      let read := if Nat.beq len.toNat 0 then Except.ok s3
                        else tbAccessMem s3 q.allocId (tbExtractPtrTag? source)
                          0 (32 * len.toNat) .read
                      match read with
                      | .error f => .error f
                      | .ok s4 => tbFreeBuffer s4 q source (32 * cap.toNat)
                    | _ => Except.ok s3
                  match src with
                  | .error f => (.fault f, .none, s3)
                  | .ok s4 =>
                    match tbRingBuffer s4 m aid off v w n (k - n) front with
                    | .error f => (.fault f, .none, s4)
                    | .ok s5 => (.ok result m, .none, s5)
        | other => (other, .none, s1)

/-- Move pointer provenance with the bytes copied by append_elements.
The source allocation is about to be freed. Preserve tags of the
owned bounds at the corresponding destination offsets. -/
noncomputable def movedVecTags (tags : List MemPtrTag) (src dst : PtrVal)
    (bytes : Nat) : List MemPtrTag :=
  match src.allocId, dst.allocId with
  | Option.some a, Option.some b =>
    let lo := src.offsetBytes.toNat
    let toOff := dst.offsetBytes.toNat
    let cleared := tbClearMemTagsRange b toOff bytes tags
    tags.foldr (fun t tail =>
      if Nat.beq t.allocId a && Nat.ble lo t.byteOffset &&
          Nat.ble (t.byteOffset + 8) (lo + bytes) then
        ⟨b, toOff + (t.byteOffset - lo), t.tag⟩ :: tail
      else tail) cleared
  | _, _ => tags

/-- Grow a range plan, page list or vector of owned bounds before pushing.
Use the same allocation and overflow rules as ensureVecCapacityOutcome.
Charge the old storage read and retirement, then move the initialized
elements' pointer tags to the new allocation before writing the slot.
The length is unchanged until that write succeeds. In particular a
zero-capacity plan has no old allocation or buffer tag to access.
If the buffer cannot grow, the panic drops the value (panicOwningV2).
"if len == self.buf.capacity() {", "self.buf.grow_one();"
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/vec/mod.rs:1035-1049. -/
noncomputable def tbPushGrowing (elem : MirTy) (st : StateTb)
    (p : PtrVal) (tag : TbTagVal)
    (value : Val) (valueTag : TbTagVal) : CoreCallOutcome × TbTagVal × StateTb :=
  match tbReadVector st elem p tag 0, p.allocId, layoutOfTyV2 elem with
  | .error k, _, _ => (.fault k, .none, st)
  | .ok (s, v, _), Option.some aid, Option.some lay =>
    if Nat.blt v.len.toNat v.cap.toNat then tbPushInCapacity elem s p tag value valueTag
    else match ensureVecCapacityOutcome s.mem lay v (v.len.toNat + 1) with
      | Option.none => (panicOwningV2 elem value, .none, s)
      | Option.some (.error k) => (.fault k, .none, s)
      | Option.some (.ok (m, w)) =>
        let off := p.offsetBytes.toNat
        match tbAccessMem s p.allocId (tbExtractPtrTag? tag) off vecLenOffsetV2 .write,
            writeVecToRef m p w, w.ptr.allocId with
        | .error k, _, _ | _, .error k, _ => (.fault k, .none, s)
        | .ok s1, .ok mem, Option.some bid =>
          match tbGrowScalarBuffer s1 mem aid off (v.cap.toNat * lay.size) v w with
          | .error k => (.fault k, .none, s1)
          | .ok s2 =>
            let tags := movedVecTags s.memTags v.ptr w.ptr (v.len.toNat * lay.size)
            let moved := tags.filter (fun t => Nat.beq t.allocId bid)
            let ready := { s2 with memTags := moved ++ s2.memTags }
            tbPushInCapacity elem ready p tag value valueTag
        | _, _, _ => (.fault .undefined, .none, s)
  | _, _, _ => (.fault .unsupported, .none, st)

/-- Move a byte pair, byte Cow or record owning a bound through a push
frame. As in enterCalleeTb, validate the arguments together before
retagging. Store the active payload's tags with the element. The
protectors end on return. The vector and buffer have separate loans.
See tbPushInCapacity for the pinned push and store operations. -/
noncomputable def tbPushBorrowing (tmeta : TbTypeMeta) (facts : MiriTypeFacts)
    (st : StateTb) (e : MirTy) (p : PtrVal) (v : Val) (recv val : TbTagVal) :
    CoreCallOutcome × TbTagVal × StateTb :=
  let calleeMeta := { tmeta with localFacts := [(1, facts)], pointeeSizes := [] }
  let tys := [MirTy.ref .mut (.vec e), e]
  let vs := [Val.ptr p, v]
  if !checkArgsMatchV2 vs tys || !entryRefsValidTb calleeMeta st.mem 1 tys vs ||
      !ownedTreeOkWithVTablesV2 [] st.mem tys vs ||
      !spansPairwiseDisjoint (tbEntryValueSpans calleeMeta st.mem 1 tys vs) then
    (.fault .undefined, .none, st)
  else
    let fid := st.nextFrameId
    match miriBeginFrame st.tbState fid with
    | .err _ _ => (.fault .undefined, .none, st)
    | .ok tb =>
      let framed := { st with nextFrameId := fid + 1, tbState := tb }
      match tbRetagParamsLoop calleeMeta framed (Option.some fid) 1 tys vs [recv, val] with
      | .error k => (.fault k, .none, st)
      | .ok (s, [tag, valueTag]) =>
        if isSplicedChild e || isPageBoundV2 e then
          tbEndTransientSliceCall fid (tbPushGrowing e s p tag v valueTag)
        else tbEndTransientSliceCall fid (tbPushInCapacity e s p tag v valueTag)
      | .ok _ => (.fault .unsupported, .none, st)

/-- Check both buffers, copy the initialized bytes, publish the new
length and release the source. See appendOwnedV2. Require room, as
for tbPushInCapacity. A growing destination needs a new buffer tag. -/
noncomputable def tbAppendOwned (st : StateTb) (e : MirTy)
    (p q : PtrVal) (cap len : UInt64) (tag source : TbTagVal) :
    CoreCallOutcome × TbTagVal × StateTb :=
  match tbReadVector st e p tag 0, p.allocId, layoutOfTyV2 e with
  | .error k, _, _ => (.fault k, .none, st)
  | .ok (s, dest, bufTag), Option.some aid, Option.some lay =>
    if !Nat.ble (dest.len.toNat + len.toNat) dest.cap.toNat then
      (.fault .unsupported, .none, s)
    else
      let off := dest.ptr.offsetBytes.toNat + dest.len.toNat * lay.size
      let start := { dest.ptr with offsetBytes := UInt64.ofNat off }
      let outcome := appendOwnedV2 s.mem e p q cap len
      match tbFinishCopy s e q start source bufTag len.toNat outcome with
      | (.ok _ _, _, s1) =>
        let pos := p.offsetBytes.toNat + vecLenOffsetV2
        let tags := movedVecTags s.memTags q start (lay.size * len.toNat)
        match tbAccessMem s1 p.allocId (tbExtractPtrTag? tag) pos 8 .write with
        | .error k => (.fault k, .none, s1)
        | .ok s2 =>
          let updated := { s2 with memTags := tbClearMemTagsRange aid pos 8 tags }
          match tbFreeBuffer updated q source (lay.size * cap.toNat) with
          | .error k => (.fault k, .none, s2)
          | .ok s3 => (.ok .unit s3.mem, .none, s3)
      | other => other
  | _, _, _ => (.fault .unsupported, .none, st)

/-- Move a record through the vector's buffer tag. Update only the
endpoint that advances. As in nextRecordV2, a yielded record falls
outside the interval and is never dropped by the iterator. -/
noncomputable def tbNextBytePair (back : Bool) (st : StateTb) (ty : MirTy) (p : PtrVal)
    (tag : TbTagVal) (dstTy : MirTy) : CoreCallOutcome × TbTagVal × StateTb :=
  match ty, p.allocId, dstTy with
  | .struct_ _ [.vec elem, _], Option.some aid, .adtEnum _ variants =>
    if !(isReversibleCursorV2 ty || (!back && (isPairCursorTb ty || isRecordIntoIter ty))) ||
        !adtOptionShapeV2 elem variants then
      (.fault .unsupported, .none, st)
    else
      let off := p.offsetBytes.toNat
      let loan := tbExtractPtrTag? tag
      match loadIndirectTb st ty ⟨aid, off⟩ loan with
      | .error k => (.fault k, .none, st)
      | .ok (st1, Option.some (.tuple [.vec q _ len, .scalar i]), .seq [t, _]) =>
        if Nat.beq i.bits.toNat len.toNat then
          (.ok (.adtVal 0 (.tuple [])) st1.mem, .none, st1)
        else if Nat.blt len.toNat i.bits.toNat then (.fault .undefined, .none, st1)
        else match q.allocId, layoutOfTyV2 elem with
          | Option.some bid, Option.some lay =>
            let index := if back then len.toNat - 1 else i.bits.toNat
            let next := usizeScalarVal (if back then index else index + 1)
            let field := if back then vecLenOffsetV2 else 24
            match storeIndirectTb st1 (.int .isize false) ⟨aid, off + field⟩ loan next .none with
            | .error k => (.fault k, .none, st1)
            | .ok st2 =>
              let start := q.offsetBytes.toNat + lay.size * index
              match loadIndirectTb st2 elem ⟨bid, start⟩ (tbExtractPtrTag? t) with
              | .error k => (.fault k, .none, st2)
              | .ok (_, Option.none, _) => (.fault .undefined, .none, st2)
              | .ok (st3, Option.some v, tv) =>
                (.ok (.adtVal 1 (.tuple [v])) st3.mem, .some (.seq [tv]), st3)
          | _, _ => (.fault .undefined, .none, st1)
      | .ok _ => (.fault .unsupported, .none, st)
  | _, _, _ => (.fault .unsupported, .none, st)

/-- Take::spec_fold on a TrustedRandomAccess slice Iter uses indexed
access. "let end = self.n.min(self.iter.size());" "for i in 0..end {"
"let val = unsafe { self.iter.__iterator_get_unchecked(i) };".
The Map value was moved into sum. The loop index is private to the
suspended call. Derive each item from the slice's stored loan:
"unsafe { & $( $mut_ )? * self.ptr.as_ptr().add(idx) }".
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/core/src/iter/adapters/take.rs:293-308,
library/core/src/slice/iter.rs:2987, slice/iter/macros.rs:418-430. -/
noncomputable def tbBufferMapInput (mem : MemoryState) (ty : MirTy)
    (v : Val) (tags : TbTagVal) (i : Nat) :
    Except FaultKind (Option (Val × TbTagVal)) :=
  match ty, v, tags with
  | .struct_ _ [.ref .shared (.slice e), _, _],
      .tuple [.slicePtr q len, .scalar n, .tuple []], .seq [t, _, _] =>
    if !isBufferCursorTb ty || !checkValV2 (.scalar n) (.int .isize false) then
      .error .unsupported
    else if !Nat.blt i (Nat.min n.bits.toNat len.toNat) then .ok Option.none
    else match layoutOfTyV2 e with
      | Option.none => .error .unsupported
      | Option.some lay =>
        match ptrAdvanceElem mem lay.size q i with
        | .error k => .error k
        | .ok elt => .ok (Option.some (.ptr elt, t))
  | .struct_ _ [.ref .shared (.slice e), _],
      .tuple [.slicePtr q len, .tuple []], .seq [t, _] =>
    if !isBufferCursorTb ty || !isBytePairTb e then .error .unsupported
    else if !Nat.blt i len.toNat then .ok Option.none
    else match layoutOfTyV2 e with
      | Option.none => .error .unsupported
      | Option.some lay =>
        match ptrAdvanceElem mem lay.size q i with
        | .error k => .error k
        | .ok elt => .ok (Option.some (.ptr elt, t))
  | _, _, _ => .error .unsupported

/-- Retag two arguments with the default Freeze and Unpin facts,
left to right under the same protector frame. Comparison forwarding
impls use these loans for the reference slots. Option calls use them
for the active payload and any message or default. -/
noncomputable def tbWithProtectedArgs (tmeta : TbTypeMeta) (st : StateTb)
    (lhs rhs : MirTy × Val) (lTag rTag : TbTagVal)
    (f : Nat → StateTb → TbTagVal → TbTagVal →
      CoreCallOutcome × TbTagVal × StateTb) :
    CoreCallOutcome × TbTagVal × StateTb :=
  match tbBeginTransientSliceCall tmeta { isFreeze := true } st
      lhs.1 lhs.2 lTag with
  | .error k => (.fault k, .none, st)
  | .ok (fid, st1, lt) =>
    match tbReborrowVal st1 (Option.some fid) .fnEntry tmeta.implicitWrites
        rhs.1 rhs.2 rTag { isFreeze := true } Option.none with
    | .error k => (.fault k, .none, st1)
    | .ok (st2, rt) => tbEndTransientSliceCall fid (f fid st2 lt rt)

/-- "PartialOrd::le(*self, *other)" (library/core/src/cmp.rs:2146,
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1) reads the wide
pointer from the protected slot. Pass the tag stored there to the inner
call. Direct slice arguments already carry their entry tags. -/
noncomputable def tbByteCmpTag (tmeta : TbTypeMeta) (fid : Nat) (st : StateTb)
    (byRef : Bool) (arg : MirTy × Val) (tag : TbTagVal) :
    Except FaultKind (StateTb × TbTagVal) :=
  if !byRef then .ok (st, tag)
  else match arg with
    | (.ref .shared ty, .ptr slot) =>
      match slot.allocId with
      | Option.none => .error .undefined
      | Option.some aid =>
        match loadIndirectTb st ty ⟨aid, slot.offsetBytes.toNat⟩
            (tbExtractPtrTag? tag) with
        | .error k => .error k
        | .ok (_, Option.none, _) => .error .undefined
        | .ok (st1, Option.some v, inner) =>
          tbReborrowVal st1 (Option.some fid) .fnEntry tmeta.implicitWrites
            ty v inner { isFreeze := true } Option.none
    | _ => .error .unsupported

/-- Check both non-pointer reads at their protected tags. A length-only
decision makes no access to the data, including for dangling empty slices. -/
noncomputable def tbCmpReads (st : StateTb) (p q : PtrVal) (lt rt : TbTagVal)
    (size : Nat) : Except FaultKind StateTb :=
  if Nat.beq size 0 then .ok st
  else match tbReadIntegerBytes st p lt size with
    | .error k => .error k
    | .ok st1 => tbReadIntegerBytes st1 q rt size

/-- A forwarded equality reads the slots containing the two references.
Keep the stored tags for the next call. In the final integer impl the
same operation demands an initialized byte without pointer provenance. -/
noncomputable def tbReadCmpArg (st : StateTb) (arg : MirTy × Val) (tag : TbTagVal) :
    Except FaultKind (StateTb × (MirTy × Val) × TbTagVal) :=
  match arg with
  | (.ref .shared ty, .ptr p) =>
    match p.allocId with
    | Option.none => .error .undefined
    | Option.some aid =>
      match loadIndirectTb st ty ⟨aid, p.offsetBytes.toNat⟩ (tbExtractPtrTag? tag) with
      | .error k => .error k
      | .ok (_, Option.none, _) => .error .undefined
      | .ok (st1, Option.some v, stored) => .ok (st1, (ty, v), stored)
  | _ => .error .unsupported

/-- One level of the pinned forwarding impl. Each invocation protects
both slots until the nested invocation returns. Capture checks both
copies of the forwarding MIR and the final integer comparison.
"PartialEq::eq(*self, *other)" and "PartialEq::ne(*self, *other)",
library/core/src/cmp.rs:2118-2129, rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1. -/
noncomputable def tbWithCmpValues (tmeta : TbTypeMeta) (st : StateTb)
    (lhs rhs : MirTy × Val) (lTag rTag : TbTagVal)
    (f : StateTb → (MirTy × Val) → (MirTy × Val) → TbTagVal → TbTagVal →
      CoreCallOutcome × TbTagVal × StateTb) :
    CoreCallOutcome × TbTagVal × StateTb :=
  tbWithProtectedArgs tmeta st lhs rhs lTag rTag fun _ st1 lt rt =>
    match tbReadCmpArg st1 lhs lt with
    | .error k => (.fault k, .none, st1)
    | .ok (st2, x, xt) =>
      match tbReadCmpArg st2 rhs rt with
      | .error k => (.fault k, .none, st2)
      | .ok (st3, y, yt) => f st3 x y xt yt


mutual
  /-- Nonempty data with a checked layout. No cell, owner, raw pointer,
  nested reference or opaque payload is admitted, even in a struct. -/
  noncomputable def tbOptionData : MirTy → Bool
    | .int _ _ | .bool | .nonZero _ _ | .range (.int .isize false) => true
    | .struct_ l fs =>
      !fs.isEmpty && tbOptionFields fs && Nat.blt 0 l.size &&
        (layoutOfTyV2 (.struct_ l fs)).isSome
    | _ => false

  noncomputable def tbOptionFields : List MirTy → Bool
    | [] => true
    | t :: ts => tbOptionData t && tbOptionFields ts
end

/-- An absent optional slice has a null data pointer and no active
length. Require the two-word representation established by capture,
including the exact data pointer niche. See byte_slice_option. -/
noncomputable def tbByteViewOption (inner : MirTy) : MirTy → Bool
  | .adtEnum l [.struct_ a [], .struct_ payload [t]] =>
    MirTy.beq inner (.ref .shared (.slice (.int .i8 false))) && MirTy.beq t inner &&
    (layoutOfTyV2 (.adtEnum l [.struct_ a [], .struct_ payload [t]])).isSome &&
    natListBeq l.discriminants [0, 1] && Nat.beq l.size 16 && Nat.beq l.alignLog2 3 &&
    Nat.beq l.tagOffset 0 && Nat.beq l.tagWidth.byteSize 8 &&
    natListBeq payload.fieldOffsets [0] &&
    match l.encoding with
    | .niche 1 0 0 0 => true
    | _ => false
  | _ => false

/-- Compact Options use the same layout checks as encodeValV2. For the
layout-carrying case check logical discriminants separately from tag bytes.
A borrowed payload in this fragment is a thin nullable pointer. -/
noncomputable def tbOptionMatches (inner : MirTy) (ty : MirTy) : Bool :=
  match ty with
  | .option t => MirTy.beq t inner && isOptionPayloadSupportedV2 t
  | .adtEnum l [.struct_ _ [], .struct_ payload [t]] =>
    MirTy.beq t inner && !optionTyIsNativeV2 inner &&
    (layoutOfTyV2 ty).isSome && natListBeq l.discriminants [0, 1] &&
    Nat.blt 0 (adtTagSpanV2 l).2 &&
    match inner with
    | .ref _ _ =>
      match l.encoding with
      | .niche 1 0 0 0 =>
        Nat.beq l.tagOffset 0 && Nat.beq l.tagWidth.byteSize l.size &&
        Nat.beq l.size thinPtrLayout.size && Nat.beq l.alignLog2 thinPtrLayout.alignLog2 &&
        natListBeq payload.fieldOffsets [0]
      | _ => false
    | _ => true
  | _ => false

mutual
  /-- Offset of the unique NonNull word in an inline record with
  one checked Arc and otherwise only plain, frozen data. Follow the
  captured field offsets, independent of source declaration order. -/
  noncomputable def tbByteArcRecordOffset : MirTy → Option Nat
    | .struct_ l fs =>
      if isByteArcTb (.struct_ l fs) || (layoutOfTyV2 (.struct_ l fs)).isNone then Option.none
      else tbByteArcOffsets fs l.fieldOffsets
    | _ => Option.none

  noncomputable def tbByteArcOffsets : List MirTy → List Nat → Option Nat
    | t :: ts, off :: offs =>
      if tbOptionData t then tbByteArcOffsets ts offs
      else if !tbOptionFields ts then Option.none
      else if isByteArcTb t then Option.some off
      else
        match tbByteArcRecordOffset t with
        | Option.none => Option.none
        | Option.some inner => Option.some (off + inner)
    | _, _ => Option.none
end

/-- A shared borrow can read the Arc pointer niche only at its checked
offset. The borrowed result uses the null niche of its thin reference.
The general Option checks still apply to both payloads. See
`adtDecodeVariantV2` and rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
compiler/rustc_const_eval/src/interpret/discriminant.rs:105-207:
"The niche must be just 0, and the ptr not null, then we know this
is okay." No integer read of pointer bytes is performed. -/
noncomputable def tbByteArcOption (inner ty : MirTy) : Bool :=
  let pos :=
    match inner with
    | .ref .shared t =>
      if (tbByteArcRecordOffset t).isSome then Option.some 0 else Option.none
    | t => tbByteArcRecordOffset t
  match ty, pos, layoutOfTyV2 inner with
  | .adtEnum l [_, .struct_ payload [_]], Option.some off, Option.some lay =>
    tbOptionMatches inner ty && natListBeq payload.fieldOffsets [0] &&
      Nat.beq l.size lay.size && Nat.beq l.alignLog2 lay.alignLog2 &&
      Nat.beq l.tagOffset off && IntWidth.beq l.tagWidth .isize && !l.tagSigned &&
      Nat.beq l.tagValidStart 0 && Nat.beq l.tagValidEnd 18446744073709551615 &&
      match l.encoding with
      | .niche 1 0 0 0 => true
      | _ => false
  | _, _, _ => false

/-- The tag's offset and size followed by the Some field offset.
The compact layouts are checked by verify_addressable_option_layout.
For a niche the tag may overlap the active field. -/
noncomputable def tbOptionOffsets : MirTy → Option (Nat × Nat × Nat)
  | .option .bool => Option.some (0, 1, 0)
  | .option (.int w s) =>
    match optionSomeOffsetV2 (.int w s) with
    | Option.some off => Option.some (0, off, off)
    | Option.none => Option.none
  | .adtEnum l [_, .struct_ payload [_]] =>
    match payload.fieldOffsets with
    | [off] => Option.some (l.tagOffset, l.tagWidth.byteSize, off)
    | _ => Option.none
  | _ => Option.none

noncomputable def tbOptionPayload : MirTy → Val → Except FaultKind (Option Val)
  | .option _, .optionVal v => .ok v
  | .adtEnum _ _, .adtVal 0 (.tuple []) => .ok Option.none
  | .adtEnum _ _, .adtVal 1 (.tuple [v]) => .ok (Option.some v)
  | _, _ => .error .undefined

/-- "Some(ref x) => Some(x)," and "Some(ref mut x) => Some(x),"
with "None => None," in both cases. library/core/src/option.rs:741-746,
763-768, rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1.
After validating and protecting the receiver, read only the discriminant
through its entry tag. The typed decoder identifies the active variant
without demanding initialized payload bytes for None. Only Some derives
a pointer, using the original allocation, base and field offset. The
caller reborrows that field from the receiver tag before releasing the
entry protector. -/
noncomputable def tbBorrowOption (st : StateTb) (m : Mutability)
    (ty inner dstTy : MirTy) (p : PtrVal) (tag : TbTagVal) :
    Except FaultKind (StateTb × Val × TbTagVal) :=
  match p.allocId, tbOptionOffsets ty, layoutOfTyV2 ty, layoutOfTyV2 inner with
  | Option.some aid, Option.some (rel, width, off), Option.some outer, Option.some field =>
    if !Nat.ble (rel + width) outer.size || !Nat.ble (off + field.size) outer.size then
      .error .unsupported
    else match ptrAddInMem st.mem 1 p rel with
    | .error k => .error k
    | .ok discr =>
      -- The pointer niche is read as a pointer by adtDecodeVariantV2.
      -- refValidInMemTb already required the active Arc to be valid.
      let access :=
        if Mutability.beq m .shared && tbByteArcOption inner ty then
          tbAccessMem st discr.allocId (tbExtractPtrTag? tag) discr.offsetBytes.toNat width .read
        else tbReadIntegerBytes st discr tag width
      match access with
      | .error k => .error k
      | .ok st1 =>
        match loadIndirectV2 st1.mem ty ⟨aid, p.offsetBytes.toNat⟩ with
        | .error k => .error k
        | .ok Option.none => .error .undefined
        | .ok (Option.some v) =>
          match tbOptionPayload ty v with
          | .error k => .error k
          | .ok Option.none =>
            match dstTy with
            | .option _ => .ok (st1, .optionVal Option.none, .none)
            | .adtEnum _ _ => .ok (st1, .adtVal 0 (.tuple []), .some (.seq []))
            | _ => .error .unsupported
          | .ok (Option.some _) =>
            match ptrAddInMem st1.mem 1 p off with
            | .error k => .error k
            | .ok q =>
              match refValidInMemTb st1.mem m inner (.ptr q) { isFreeze := true } Option.none with
              | .error k => .error k
              | .ok () =>
                match dstTy with
                | .option _ => .ok (st1, .optionVal (Option.some (.ptr q)), .some tag)
                | .adtEnum _ _ => .ok (st1, .adtVal 1 (.tuple [.ptr q]), .some (.seq [tag]))
                | _ => .error .unsupported
  | _, _, _, _ => .error .unsupported

/-- "Some(val) => val," and "None => expect_failed(msg)," for expect.
"Some(x) => x," and "None => default," for unwrap_or. See
library/core/src/option.rs:965-970,1035-1043 at rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1.
Both arguments are evaluated, validated and retagged on entry to the
same transient frame, including an unused message or default. Only
shared-reference defaults are admitted here, so an unused default has
no drop glue. The active result receives its own return tag. On panic,
expect_failed calls "panic_display(&msg)" (option.rs:2260-2262, same
pin). Apply the same UTF-8 guard as validatePanicAbortArgs and read the
message bytes through the protected tag. -/
noncomputable def tbChooseOption (tmeta : TbTypeMeta) (st : StateTb)
    (expect : Bool) (inner : MirTy) (arg other : MirTy × Val)
    (tag otherTag : TbTagVal) : CoreCallOutcome × TbTagVal × StateTb :=
  let allowed :=
    if expect then MirTy.beq other.1 (.ref .shared .str) &&
      match inner with
      | .ref .shared t =>
        tbOptionData t || isLeafCursor t || isReadCursor t || isPathPosition t || isPathElement t || tbByteArcOption inner arg.1 ||
          tbByteViewOption inner arg.1
      | .ref .mut t => tbOptionData t || isLeafCursor t || isReadCursor t || isPathPosition t || isPathElement t
      | t => tbOptionData t || isLeaseGuardV2 t || isPathPosition t ||
        isPathElement t || isEntryViewV2 t
    else MirTy.beq other.1 inner &&
      match inner with
      | .ref .shared t =>
        tbOptionData t || isServiceFieldV2 inner || tbByteArcOption inner arg.1
      | _ => false
  let tys := [arg.1, other.1]
  let vs := [arg.2, other.2]
  -- These are callee parameters, independent of the caller's local ids.
  let params : TbTypeMeta := { implicitWrites := tmeta.implicitWrites }
  if !allowed || !(tbOptionMatches inner arg.1 || (expect && tbByteViewOption inner arg.1))
    then (.fault .unsupported, .none, st)
  else if !checkArgsMatchV2 vs tys || !entryRefsValidTb params st.mem 1 tys vs ||
      !spansPairwiseDisjoint (tbEntryValueSpans params st.mem 1 tys vs) then
    (.fault .undefined, .none, st)
  else tbWithProtectedArgs params st arg other tag otherTag fun _ st1 t u =>
    let ret (v : Val) (vt : TbTagVal) : CoreCallOutcome × TbTagVal × StateTb :=
      match tbReborrowVal st1 Option.none .default_ false inner v vt
          { isFreeze := true } Option.none with
      | .error k => (.fault k, .none, st1)
      | .ok (st2, rt) => (.ok v st2.mem, rt, st2)
    match tbOptionPayload arg.1 arg.2 with
    | .error k => (.fault k, .none, st1)
    | .ok Option.none =>
      if expect then
        match validatePanicAbortArgs st1.mem [other] with
        | .error k => (.fault k, .none, st1)
        | .ok () =>
          match other.2 with
          | .slicePtr p n =>
            if Nat.beq n.toNat 0 then (.panicked, .none, st1)
            else match tbReadIntegerBytes st1 p u n.toNat with
              | .error k => (.fault k, .none, st1)
              | .ok st2 => (.panicked, .none, st2)
          | _ => (.fault .unsupported, .none, st1)
      else ret other.2 u
    | .ok (Option.some v) =>
      if !tyHasRefV2 inner && !tyHasHeapHandleV2 inner then ret v .none
      else match arg.1, t with
      | .option _, .some vt => ret v vt
      | .adtEnum _ _, .some (.seq [vt]) => ret v vt
      | _, _ => (.fault .unsupported, .none, st1)

/-- The map frame protects the active field. Calling the zero-sized
function item protects its pointer again for Vec::as_slice. Read the
pointer and length through that loan and borrow the buffer using the
tag stored in the vector. No field is read on Unbounded.
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/core/src/ops/range.rs:751-757 "Included(x) => Included(f(x))"
and "Excluded(x) => Excluded(f(x))", library/alloc/src/vec/mod.rs:
1854-1873 "pub const fn as_slice(&self) -> &[T]". -/
noncomputable def tbBoundBytes (tmeta : TbTypeMeta) (st : StateTb)
    (src : MirTy) (v : Val) (t : TbTagVal) (dst : MirTy) :
    CoreCallOutcome × TbTagVal × StateTb :=
  let vec := MirTy.ref .shared (.vec (.int .i8 false))
  let bytes := MirTy.ref .shared (.slice (.int .i8 false))
  let frozen : MiriTypeFacts := { isFreeze := true }
  let params : TbTypeMeta := { implicitWrites := tmeta.implicitWrites }
  let run (s : StateTb) (p : PtrVal) (tag : TbTagVal) :
      CoreCallOutcome × TbTagVal × StateTb :=
    match tbReadVector s (.int .i8 false) p tag vecPtrOffsetV2 with
    | .error k => (.fault k, .none, s)
    | .ok (s1, data, loan) =>
      let view := Val.slicePtr data.ptr data.len
      match tbReborrowVal s1 Option.none .default_ false bytes view loan frozen Option.none with
      | .error k => (.fault k, .none, s1)
      | .ok (s2, r) => (.ok view s2.mem, r, s2)
  let project (s : StateTb) (tag : TbTagVal) :
      CoreCallOutcome × TbTagVal × StateTb :=
    match v, tag with
    | .adtVal 2 (.tuple []), .some (.seq []) =>
      (.ok v s.mem, .some (.seq []), s)
    | .adtVal i (.tuple [.ptr p]), .some (.seq [active]) =>
      if !Nat.blt i 2 then (.fault .unsupported, .none, s)
      else
        match tbBeginTransientSliceCall params frozen s vec (.ptr p) active with
        | .error k => (.fault k, .none, s)
        | .ok (fid, a, atag) =>
          match tbEndTransientSliceCall fid (run a p atag) with
          | (.ok result _, rtag, b) =>
            let output := Val.adtVal i (.tuple [result])
            match tbReborrowVal b Option.none .default_ false dst output
                (.some (.seq [rtag])) frozen Option.none with
            | .error k => (.fault k, .none, b)
            | .ok (c, outTag) => (.ok output c.mem, outTag, c)
          | failure => failure
    | _, _ => (.fault .unsupported, .none, s)
  match endpointPayloadV2 src, endpointPayloadV2 dst with
  | Option.some x, Option.some y =>
    if !MirTy.beq x vec || !MirTy.beq y bytes then
      (.fault .unsupported, .none, st)
    else if !checkArgsMatchV2 [v] [src] || !entryRefsValidTb params st.mem 1 [src] [v] then
      (.fault .undefined, .none, st)
    else
      match tbBeginTransientSliceCall params frozen st src v t with
      | .error k => (.fault k, .none, st)
      | .ok (fid, s, loan) => tbEndTransientSliceCall fid (project s loan)
  | _, _ => (.fault .unsupported, .none, st)

/-- `<Result<ok, err> as Try>::branch` of `v` in Tree Borrows, for a payload
with references that Tree Borrows does not follow (`hasUnfollowedRefsTb`). The
step is that of the sequential model, which sees other types for them
(`hideUnfollowedRefsTb`). `vs` are the variants of the `Result`. -/
noncomputable def tryBranchUnfollowedTb (m : MemoryState) (ok err : MirTy)
    (l : AdtEnumLayout) (vs : List MirTy) (v : Val) (dstTy : MirTy) :
    CoreCallOutcome :=
  match dstTy with
  | .adtEnum dl ds =>
    if !adtResultShapeV2 ok err vs ||
        !adtControlFlowV2 ok (adtResultResidualV2 err) dstTy then
      .fault .unsupported
    else
      execCoreCallOpWithMemOutcome m (.tryBranchResult (hideUnfollowedRefsTb ok) err)
        [(.adtEnum l (hideUnfollowedRefsListTb vs), v)]
        (.adtEnum dl (hideUnfollowedRefsListTb ds))
  | _ => .fault .unsupported
/-- Preserve the owning tag on the moved vector. For the borrowed
arm, reborrow the byte slice at the callback entry before copying it.
The transient protector ends before the caller writes into the slot.
See tbMoveByteCow and tbCopyByteVec for the two pinned paths. -/
noncomputable def tbIntoOwned (tmeta : TbTypeMeta) (facts : MiriTypeFacts)
    (st : StateTb) (ty : MirTy) (key : Val) (t : TbTagVal) (dstTy : MirTy)
    (vtables : List VTableDesc) : CoreCallOutcome × TbTagVal × StateTb :=
  match key, t with
  | .adtVal 1 (.tuple [.vec p _ _]), .some (.seq [tag]) =>
    tbMoveByteCow st .cowIntoOwned (ty, key) dstTy p tag
  | .adtVal 0 (.tuple [.slicePtr p n]), _ =>
    if !isByteCow ty || !MirTy.beq dstTy (.vec (.int .i8 false)) then
      (.fault .unsupported, .none, st)
    else
      match tbBeginTransientSliceCall tmeta facts st ty key t vtables with
      | .error k => (.fault k, .none, st)
      | .ok (fid, st1, .some (.seq [tag])) =>
        tbEndTransientSliceCall fid (tbCopyByteVec st1 p n tag)
      | .ok _ => (.fault .unsupported, .none, st)
  | _, _ => (.fault .unsupported, .none, st)

/-- Read and write through the original IntoIter buffer tag. The
only possible borrowed field is a shared slice of frozen bytes.
The destination gets the moved or fresh vector's own buffer tag. -/
noncomputable def tbCollectKey (tmeta : TbTypeMeta) (buf : TbTagVal)
    (e : MirTy) (st : StateTb) (place : MemPlace) : CoreCallOutcome × StateTb :=
  let out := MirTy.vec (.int .i8 false)
  let loan := tbExtractPtrTag? buf
  match loadIndirectTb st e place loan with
  | .error k => (.fault k, st)
  | .ok (s, Option.none, _) => (.fault .undefined, s)
  | .ok (s, Option.some key, t) =>
    match tbIntoOwned tmeta { isFreeze := true } s e key t out [] with
    | (.ok v _, tag, s1) =>
      match storeIndirectTb s1 out place loan v tag with
      | .error k => (.fault k, s1)
      | .ok s2 => (.ok .unit s2.mem, s2)
    | (other, _, s1) => (other, s1)

/-- Charge each read and write through the protected slice. Check
both words for pointer provenance before the integer codec runs. -/
noncomputable def tbReversePair (tag : TbTagVal) (st : StateTb) (a b : PtrVal) :
    Except FaultKind StateTb :=
  match tbReadIntegerBytes st a tag 8 with
  | .error k => .error k
  | .ok s =>
    match tbReadIntegerBytes s b tag 8 with
    | .error k => .error k
    | .ok s1 =>
      let t := tbExtractPtrTag? tag
      match tbAccessMem s1 a.allocId t a.offsetBytes.toNat 8 .write with
      | .error k => .error k
      | .ok s2 =>
        match tbAccessMem s2 b.allocId t b.offsetBytes.toNat 8 .write with
        | .error k => .error k
        | .ok s3 =>
          match reverseWordPairV2 s3.mem a b, a.allocId, b.allocId with
          | .error k, _, _ => .error k
          | .ok next, Option.some x, Option.some y =>
            let tags := tbClearMemTagsRange x a.offsetBytes.toNat 8 s3.memTags
            let clean := tbClearMemTagsRange y b.offsetBytes.toNat 8 tags
            .ok { s3 with mem := next, memTags := clean }
          | _, _, _ => .error .undefined

/-- Take reads and replaces the whole header and moves the buffer
tag. Clear reads the buffer pointer and length to form the slice and
overwrites just len. Neither one writes to the backing allocation.
See execIndexVectorV2 for the source. -/
noncomputable def tbEditWords (st : StateTb) (op : CoreCallOp)
    (p : PtrVal) (tag : TbTagVal) (dst : MirTy) : CoreCallOutcome × TbTagVal × StateTb :=
  let take := match op with | .vecTakeWord => true | _ => false
  let word := MirTy.int .isize false
  match tbReadVector st word p tag (if take then 0 else vecPtrOffsetV2), p.allocId with
  | .error k, _ => (.fault k, .none, st)
  | _, Option.none => (.fault .undefined, .none, st)
  | .ok (s, _, buf), Option.some aid =>
    let off := p.offsetBytes.toNat + (if take then 0 else vecLenOffsetV2)
    let size := if take then 24 else 8
    match tbAccessMem s p.allocId (tbExtractPtrTag? tag) off size .write with
    | .error k => (.fault k, .none, s)
    | .ok s1 =>
      match execIndexVectorV2 s1.mem op word p dst with
      | .error k => (.fault k, .none, s1)
      | .ok (v, m) =>
        let clean := tbClearMemTagsRange aid off size s1.memTags
        (.ok v m, if take then buf else .none, { s1 with mem := m, memTags := clean })

/-- Whether the raw pointer that is the first of `args` is the address of a
function (or of a vtable).

Function number `k` has offset `k + 1` in the reserved allocation `0`
(`Rvalue.reifyFnPtr`). A pointer that moves by some bytes from there looks like
the address of another function, and a call through it would run that. Really it
points to no function at all
(`compiler/rustc_const_eval/src/interpret/memory.rs:1020-1023`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "let (alloc_id, offset, _prov) = self.ptr_get_alloc_id(ptr, 0)?;
> if offset.bytes() != 0 {
>     throw_ub!(InvalidFunctionPointer(Pointer::new(alloc_id, offset)))
> }"

Only the `wrapping_*` methods can move it. The others need an allocation that
has the bytes in between, and there is none for the address of a function. -/
noncomputable def movesFnAddressTb (args : List (MirTy × Val)) : Bool :=
  match args with
  | (_, .ptr p) :: _ | (_, .slicePtr p _) :: _ =>
    match p.allocId with
    | Option.some aid => Nat.beq aid 0
    | Option.none => false
  | _ => false

/-- Execute `CoreCallOp` with Tree Borrows tag propagation and reborrowing,
running a transient `FnEntry` retag over the full input slice for slice core
calls, delegating core value/memory semantics to `execCoreCallOpWithMemOutcome`,
and failing closed on unmodeled memory-accessing or heap-allocating core calls.
`split_at(_mut)`, and `get_unchecked(_mut)` with an index, also fail closed on
elements that own heap memory, for which no test compares these rules with Miri.
-/
noncomputable def execCoreCallTb (tmeta : TbTypeMeta) (dstId : LocalId)
    (recvFacts : MiriTypeFacts) (st : StateTb) (op : CoreCallOp)
    (args : List (MirTy × Val)) (argTags : List TbTagVal) (dstTy : MirTy)
    (vtables : List VTableDesc := []) :
    CoreCallOutcome × TbTagVal × StateTb :=
  let dstFacts := lookupLocalFacts dstId tmeta.localFacts
  let execPure (resTag : TbTagVal) : CoreCallOutcome × TbTagVal × StateTb :=
    match execCoreCallOpWithVTablesOutcome vtables st.mem op args dstTy with
    | .fault k => (.fault k, .none, st)
    | .panicked => (.panicked, .none, st)
    | .ok resVal mem2 => (.ok resVal mem2, resTag, { st with mem := mem2 })
  let runSlice (reqMut inMut : Mutability) (pt : MirTy) (inVal : Val) (t0 : TbTagVal)
      (f : StateTb → TbTagVal → CoreCallOutcome × TbTagVal × StateTb) :=
    if Mutability.beq inMut .shared && Mutability.beq reqMut .mut then (.fault .undefined, .none, st)
    else match tbBeginTransientSliceCall tmeta recvFacts st (.ref reqMut pt) inVal t0 vtables with
      | .error k => (.fault k, .none, st)
      | .ok (fid, st1, selfTag) => tbEndTransientSliceCall fid (f st1 selfTag)
  let runCell (reqMut : Mutability) (wrapperTy inner : MirTy) (p : PtrVal) (t0 : TbTagVal)
      (f : StateTb → TbTagVal → StructLayout → CoreCallOutcome × TbTagVal × StateTb) :
      CoreCallOutcome × TbTagVal × StateTb :=
    match tbBeginTransientCellCall tmeta recvFacts st reqMut wrapperTy inner p t0 with
    | .error k => (.fault k, .none, st)
    | .ok (fid, st1, selfTag, lay) => tbEndTransientSliceCall fid (f st1 selfTag lay)
  let reborrowRes (st1 : StateTb) (resV : Val) (mem2 : MemoryState) (selfTag : TbTagVal) :=
    match tbReborrowVal { st1 with mem := mem2 } Option.none .default_ false
        dstTy resV selfTag dstFacts Option.none vtables with
    | .error k => (.fault k, .none, st1)
    | .ok (st2, tv') => (.ok resV st2.mem, tv', st2)
  -- The compact option carries the reference directly. The ADT carries
  -- a one-field tuple. In either case derive the returned loan from the
  -- transient receiver before its call protector is released.
  let sliceItem (st1 : StateTb) (selfTag : TbTagVal) :=
    match execCoreCallOpWithMemOutcome st1.mem op args dstTy with
    | .ok (.optionVal Option.none) mem2 =>
      (.ok (.optionVal Option.none) mem2, .none, st1)
    | .ok (.optionVal (Option.some v)) mem2 =>
      reborrowRes st1 (.optionVal (Option.some v)) mem2 (.some selfTag)
    | .ok (.adtVal 0 (.tuple [])) mem2 =>
      (.ok (.adtVal 0 (.tuple [])) mem2, .none, st1)
    | .ok (.adtVal 1 fields) mem2 =>
      reborrowRes st1 (.adtVal 1 fields) mem2 (.some (.seq [selfTag]))
    | .fault k => (.fault k, .none, st1)
    | _ => (.fault .unsupported, .none, st1)
  match op, args, argTags with
  | .orderingTest _, [(.ordering, .ordering _)], [_] => execPure .none
  | .boundMapBytes, [(src, v)], [t0] =>
    if !tbFactsIsDefault recvFacts || !tbFactsIsDefault dstFacts ||
        (lookupPointeeSize dstId tmeta.pointeeSizes).isSome then (.fault .unsupported, .none, st)
    else tbBoundBytes tmeta st src v t0 dstTy
  -- All three take one shared loan. For the borrowed range endpoint,
  -- wrap the receiver tag in the active variant before reborrowing.
  -- The full range has no payload. See rangeKeyBoundV2.
  | .rangeKeyBound _, [(.ref .shared pt, .ptr p)], [t0]
  | .rangeFullBound, [(.ref .shared pt, .ptr p)], [t0]
  | .borrowKey, [(.ref .shared pt, .ptr p)], [t0] =>
    runSlice .shared .shared pt (.ptr p) t0 fun s tag =>
      match execCoreContractOpInfallible s.mem op args dstTy with
      | .error e => (.fault e, .none, s)
      | .ok (.adtVal 2 (.tuple []), _) =>
        (.ok (.adtVal 2 (.tuple [])) s.mem, .some (.seq []), s)
      | .ok (.adtVal i v, _) =>
        reborrowRes s (.adtVal i v) s.mem (.some (.seq [tag]))
      | .ok (v, _) => reborrowRes s v s.mem tag
  -- See borrowBoundV2. Read the discriminant through the shared
  -- receiver and derive the field loan from that same receiver.
  | .boundAsRef, [(.ref .shared ty, .ptr p)], [t0] =>
    runSlice .shared .shared ty (.ptr p) t0 fun st1 tag =>
      match p.allocId with
      | Option.none => (.fault .undefined, .none, st1)
      | Option.some aid =>
        match loadIndirectTb st1 ty ⟨aid, p.offsetBytes.toNat⟩
            (tbExtractPtrTag? tag) with
        | .error k => (.fault k, .none, st1)
        | .ok (st2, _, _) =>
          match borrowBoundV2 st2.mem ty p dstTy with
          | .error k => (.fault k, .none, st2)
          | .ok (.adtVal 2 (.tuple [])) =>
            (.ok (.adtVal 2 (.tuple [])) st2.mem, .some (.seq []), st2)
          | .ok v => reborrowRes st2 v st2.mem (.some (.seq [tag]))
  -- Protect the outer slot and the inner slice through the forwarding
  -- call. As in tbByteCmpTag, retag the loaded reference, preserving
  -- its stored provenance. The result borrows from that inner tag.
  | .sliceAsRefBytes, [(.ref .shared pt, .ptr p)], [t0] =>
    runSlice .shared .shared pt (.ptr p) t0 fun st1 tag =>
      match execCoreContractOpInfallible st1.mem op args dstTy with
      | .error k => (.fault k, .none, st1)
      | .ok (v, _) =>
        match tbByteCmpTag tmeta st.nextFrameId st1 true (.ref .shared pt, .ptr p) tag with
        | .error k => (.fault k, .none, st1)
        | .ok (st2, inner) => reborrowRes st2 v st2.mem inner
  | .arrayAsSlice, [(.ref .shared (.array elem n), .ptr p)], [t0] =>
    runSlice .shared .shared (.array elem n) (.ptr p) t0 fun st1 tag =>
      match execCoreContractOpInfallible st1.mem op args dstTy with
      | .error k => (.fault k, .none, st1)
      | .ok (v, mem2) => reborrowRes st1 v mem2 tag
  | .orderingEq _, [(.ref .shared ty, .ptr p), (.ref .shared ty', .ptr q)],
      [t1, t2]
  | .refIntOrdCmp _ _, [(.ref .shared ty, .ptr p), (.ref .shared ty', .ptr q)],
      [t1, t2] =>
    let size := match op with
      | .refIntOrdCmp w _ => w.byteSize
      | _ => 1
    match execCoreContractOpInfallible st.mem op args dstTy with
    | .error k => (.fault k, .none, st)
    | .ok (v, mem2) =>
      tbWithProtectedArgs tmeta st (.ref .shared ty, .ptr p) (.ref .shared ty', .ptr q)
        t1 t2 fun _ st1 lt rt =>
          match tbCmpReads st1 p q lt rt size with
          | .error k => (.fault k, .none, st1)
          | .ok st2 => (.ok v mem2, .none, st2)
  | .optionGtWordRef, [(.ref .shared x, a), (.ref .shared y, b)], [lt, rt]
  | .optionEqWordRef, [(.ref .shared x, a), (.ref .shared y, b)], [lt, rt] =>
    let gt := match op with | .optionGtWordRef => true | _ => false
    let item := MirTy.ref .shared (.int .isize false)
    if !MirTy.beq dstTy .bool || !MirTy.beq x y || !tbOptionMatches item x then
      (.fault .unsupported, .none, st)
    else
      tbWithCmpValues tmeta st (.ref .shared x, a) (.ref .shared y, b) lt rt fun s l r tl tr =>
        match l.2, r.2, tl, tr with
        | .adtVal 1 (.tuple [p]), .adtVal 1 (.tuple [q]),
            .some (.seq [tp]), .some (.seq [tq]) =>
          tbWithCmpValues tmeta s (item, p) (item, q) tp tq fun s1 m n _ _ =>
            match evalBinOp (if gt then .gt else .eq) m.2 n.2 with
            | .error k => (.fault k, .none, s1)
            | .ok v => (.ok v s1.mem, .none, s1)
        | .adtVal 0 (.tuple []), .adtVal 0 (.tuple []), _, _ =>
          (.ok (.bool (!gt)) s.mem, .none, s)
        | .adtVal 1 _, .adtVal 0 _, _, _ => (.ok (.bool gt) s.mem, .none, s)
        | .adtVal 0 _, .adtVal 1 _, _, _ =>
          (.ok (.bool false) s.mem, .none, s)
        | _, _, _, _ => (.fault .unsupported, .none, s)
  | .refIntPartialEq .i8 false isNe, [lhs, rhs], [lt, rt] =>
    let ty := MirTy.ref .shared (.ref .shared (.ref .shared (.int .i8 false)))
    if !MirTy.beq dstTy .bool || !MirTy.beq lhs.1 ty || !MirTy.beq rhs.1 ty then
      (.fault .unsupported, .none, st)
    else
      tbWithCmpValues tmeta st lhs rhs lt rt fun st1 l1 r1 lt1 rt1 =>
      tbWithCmpValues tmeta st1 l1 r1 lt1 rt1 fun st2 l2 r2 lt2 rt2 =>
      tbWithCmpValues tmeta st2 l2 r2 lt2 rt2 fun st3 x y _ _ =>
        match evalBinOp (if isNe then .ne else .eq) x.2 y.2 with
        | .error k => (.fault k, .none, st3)
        | .ok b => (.ok b st3.mem, .none, st3)
  | .byteSliceCmp relation byRef, [lhs, rhs], [t1, t2] =>
    match byteCmpSlice st.mem byRef lhs, byteCmpSlice st.mem byRef rhs with
    | .error k, _ | _, .error k => (.fault k, .none, st)
    | .ok l, .ok r =>
      tbWithProtectedArgs tmeta st lhs rhs t1 t2 fun fid st1 lt rt =>
        match tbByteCmpTag tmeta fid st1 byRef lhs lt with
        | .error k => (.fault k, .none, st1)
        | .ok (st2, tl) =>
          match tbByteCmpTag tmeta fid st2 byRef rhs rt with
          | .error k => (.fault k, .none, st2)
          | .ok (st3, tr) =>
            let size := byteCmpReadSize relation l.2.toNat r.2.toNat
            match tbCmpReads st3 l.1 r.1 tl tr size with
            | .error k => (.fault k, .none, st3)
            | .ok st4 =>
              (CoreCallOutcome.ofExcept (execByteCmp st4.mem relation l r dstTy),
               .none, st4)
  | .memSizeOfVal ty, [(.ref .shared argPt, argVal)], t0 :: _
  | .memAlignOfVal ty, [(.ref .shared argPt, argVal)], t0 :: _ =>
    if !MirTy.beq argPt ty then (.fault .unsupported, .none, st)
    else runSlice .shared .shared ty argVal t0 fun st1 _ =>
      -- Only the sequential model has a contract for such a pointee.
      if refOnlySequentialV2 (.ref .shared ty) then (.fault .unsupported, .none, st1)
      else match execCoreCallOpWithVTablesOutcome vtables st1.mem op args dstTy with
      | .fault k => (.fault k, .none, st1)
      | .panicked => (.panicked, .none, st1)
      | .ok v mem2 => (.ok v mem2, .none, { st1 with mem := mem2 })
  | .sliceSplitAt reqMut elem,
      [(.ref inMut (.slice inElem), .slicePtr p len), _], t0 :: _ =>
    if !MirTy.beq elem inElem || tyHasHeapHandleV2 elem then
      (.fault .unsupported, .none, st)
    else runSlice reqMut inMut (.slice elem) (.slicePtr p len) t0 fun st1 selfTag =>
      -- The same pair of shared byte slices also occurs inside Vec.
      -- Capture then supplies its layout. Check both result fields as
      -- usual, retaining the struct's source order and separate tags.
      let pairTy := match dstTy with
        | .struct_ _ fields => if isBytePairTb dstTy then MirTy.tuple fields else dstTy
        | _ => dstTy
      match execSliceSplitAtCall st1.mem reqMut elem args pairTy with
      | .fault k => (.fault k, .none, st1)
      | .panicked => (.panicked, .none, st1)
      | .ok resVal mem2 =>
        match tbSplitSliceTags { st1 with mem := mem2 } reqMut elem p
            (tbExtractPtrTag? selfTag) recvFacts resVal with
        | .error k => (.fault k, .none, st1)
        | .ok (st2, pairTag) => (.ok resVal mem2, pairTag, st2)
  -- str::as_bytes returns "unsafe { mem::transmute(self) }".
  -- Reborrow the same shared region from the protected str.
  -- library/core/src/str/mod.rs:498-501, rust-lang/rust
  -- f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1.
  | .strAsBytes, [(.ref .shared .str, .slicePtr p n)], [t0] =>
    runSlice .shared .shared .str (.slicePtr p n) t0 fun st1 tag =>
      match execCoreCallOp st1.mem op args dstTy with
      | .error k => (.fault k, .none, st1)
      | .ok bytes => reborrowRes st1 bytes st1.mem tag
  | .sliceLen, [(.ref _ pt, .slicePtr p len)], t0 :: _ =>
    runSlice .shared .shared pt (.slicePtr p len) t0 fun st1 _ =>
      match execCoreCallOp st1.mem op args dstTy with
      | .error k => (.fault k, .none, st1)
      | .ok v => (.ok v st1.mem, .none, st1)
  | .sliceLen, [(.rawPtr _ (.slice _), .slicePtr _ _)], _ :: _ =>
    execPure .none
  | .sliceAsPtr elem, [(.ref .shared (.slice argElem), .slicePtr p len)], t0 :: _ =>
    if !MirTy.beq elem argElem then (.fault .unsupported, .none, st)
    else runSlice .shared .shared (.slice elem) (.slicePtr p len) t0 fun st1 selfTag =>
      match execCoreCallOp st1.mem op args dstTy with
      | .error k => (.fault k, .none, st1)
      | .ok resV => (.ok resV st1.mem, selfTag, st1)
  -- `<[T]>::as_mut_ptr` carries `#[rustc_no_writable]`
  -- (`library/core/src/slice/mod.rs:757`), so its transient `FnEntry` retag
  -- passes `implicitWrites := false`, starting the returned `*mut T` tag in
  -- `Reserved` rather than `Unique`.
  | .sliceAsMutPtr elem, [(.ref .mut (.slice argElem), .slicePtr p len)], t0 :: _ =>
    if !MirTy.beq elem argElem then (.fault .unsupported, .none, st)
    else
      match tbBeginTransientSliceCall { tmeta with implicitWrites := false }
          recvFacts st (.ref .mut (.slice elem)) (.slicePtr p len) t0 with
      | .error k => (.fault k, .none, st)
      | .ok (fid, st1, selfTag) =>
        tbEndTransientSliceCall fid (
          match execCoreCallOp st1.mem op args dstTy with
          | .error k => (.fault k, .none, st1)
          | .ok resV => (.ok resV st1.mem, selfTag, st1))
  | .sliceFromRawParts elem,
      [(.rawPtr .shared argElem, .ptr _), (.int .isize false, .scalar _)], t0 :: _ =>
    if !MirTy.beq elem argElem then (.fault .unsupported, .none, st)
    else
      match execCoreCallOp st.mem op args dstTy with
      | .error k => (.fault k, .none, st)
      | .ok resV => reborrowRes st resV st.mem t0
  | .sliceFromRawPartsMut elem,
      [(.rawPtr .mut argElem, .ptr _), (.int .isize false, .scalar _)], t0 :: _ =>
    if !MirTy.beq elem argElem then (.fault .unsupported, .none, st)
    else
      match execCoreCallOp st.mem op args dstTy with
      | .error k => (.fault k, .none, st)
      | .ok resV => reborrowRes st resV st.mem t0
  -- "// We shadow the slice method of the same name to avoid going through
  -- // `deref_mut`, which creates an intermediate reference."
  -- "self.buf.ptr()", which is dangling without a buffer, as in the handle.
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/alloc/src/vec/mod.rs:1972-1976,2056-2060.
  | .vecAsPtr mutability elem, [(.ref inMut (.vec inElem), .ptr p)], [t0] =>
    if !Mutability.beq mutability inMut || !MirTy.beq elem inElem ||
        !MirTy.beq dstTy (.rawPtr mutability elem) then
      (.fault .unsupported, .none, st)
    else runSlice mutability mutability (.vec elem) (.ptr p) t0 fun st1 tag =>
      match tbReadVector st1 elem p tag vecPtrOffsetV2, mutability with
      | .error k, _ => (.fault k, .none, st1)
      | .ok (st2, v, bufTag), .mut => (.ok (.ptr v.ptr) st2.mem, bufTag, st2)
      | .ok (st2, v, bufTag), .shared =>
        match tbReadOnlyPtr st2 (.ptr v.ptr) bufTag with
        | .error k => (.fault k, .none, st2)
        | .ok (st3, ptrTag) => (.ok (.ptr v.ptr) st3.mem, ptrTag, st3)
  | .sliceIsEmpty elem, [(.ref _ (.slice inElem), .slicePtr p len)], t0 :: _ =>
    if !MirTy.beq elem inElem then (.fault .unsupported, .none, st)
    else runSlice .shared .shared (.slice elem) (.slicePtr p len) t0 fun st1 _ =>
      match execCoreCallOpWithMemOutcome st1.mem op args dstTy with
      | .fault k => (.fault k, .none, st1)
      | .panicked => (.panicked, .none, st1)
      | .ok v mem2 => (.ok v mem2, .none, { st1 with mem := mem2 })
  | .sliceGetUncheckedRangeTo, [(.ref inMut pt, .slicePtr p len), _], t0 :: _
  | .sliceGetUncheckedRangeFrom, [(.ref inMut pt, .slicePtr p len), _], t0 :: _
  | .sliceGetUncheckedRange, [(.ref inMut pt, .slicePtr p len), _], t0 :: _
  | .sliceGetUncheckedIndex, [(.ref inMut pt, .slicePtr p len), _], t0 :: _ =>
    match dstTy with
    | .ref outMut outPt =>
      if tyHasHeapHandleV2 outPt then (.fault .unsupported, .none, st)
      else runSlice outMut inMut pt (.slicePtr p len) t0 fun st1 selfTag =>
        match execCoreCallOp st1.mem op args dstTy with
        | .error k => (.fault k, .none, st1)
        | .ok resV => reborrowRes st1 resV st1.mem selfTag
    | _ => (.fault .unsupported, .none, st)
  -- Array indexing forwards to the same checked subslice operation.
  -- Protect the actual receiver (array or slice), then borrow the result.
  -- See execArraySubsliceOutcome and execSliceSubsliceOutcome.
  | .sliceIndexRangeTo reqMut elem, [(.ref inMut pt, v), _], t0 :: _
  | .sliceIndexRange reqMut elem, [(.ref inMut pt, v), _], t0 :: _
  | .sliceIndexRangeFrom reqMut elem, [(.ref inMut pt, v), _], t0 :: _ =>
    let matchesElem := match pt, v with
      | .slice e, .slicePtr _ _ | .array e _, .ptr _ => MirTy.beq elem e
      | _, _ => false
    if !matchesElem then (.fault .unsupported, .none, st)
    else runSlice reqMut inMut pt v t0 fun st1 selfTag =>
      match execCoreCallOpWithMemOutcome st1.mem op args dstTy with
      | .fault k => (.fault k, .none, st1)
      | .panicked => (.panicked, .none, st1)
      | .ok resV mem2 => reborrowRes st1 resV mem2 selfTag
  | .dequeLen, [(.ref .shared ty, .ptr p)], [t] =>
    runSlice .shared .shared ty (.ptr p) t fun s recv =>
      tbDeque s op args dstTy ty p recv .none
  | .dequeReserve, [(.ref .mut ty, .ptr p), _], [t, _]
  | .dequePushFront, [(.ref .mut ty, .ptr p), _], [t, _] =>
    runSlice .mut .mut ty (.ptr p) t fun s recv =>
      tbDeque s op args dstTy ty p recv .none
  | .dequeExtend, [(.ref .mut ty, .ptr p), src], [t, u] =>
    let params : TbTypeMeta := { implicitWrites := tmeta.implicitWrites }
    tbWithProtectedArgs params st (.ref .mut ty, .ptr p) src t u fun _ s recv owner =>
      tbDeque s op args dstTy ty p recv owner
  | .vecExtendMove, [(.ref .mut (.vec e), .ptr p), (.vec f, .vec q cap len)], [t, u] =>
    if !isSplicedChild e || !MirTy.beq e f || !MirTy.beq dstTy .unit then
      (.fault .unsupported, .none, st)
    else
      let params : TbTypeMeta := { implicitWrites := tmeta.implicitWrites }
      tbWithProtectedArgs params st (.ref .mut (.vec e), .ptr p)
        (.vec e, .vec q cap len) t u fun _ s recv src =>
          tbAppendOwned s e p q cap len recv src
  | .optionMapToVec, [(ty, v)], [t] =>
    let inner := MirTy.ref .shared (.slice (.int .i8 false))
    if !(MirTy.beq ty (.option inner) || tbByteViewOption inner ty) ||
        !MirTy.beq dstTy (.option (.vec (.int .i8 false))) then
      (.fault .unsupported, .none, st)
    else match tbOptionPayload ty v, t with
      | .error k, _ => (.fault k, .none, st)
      | .ok Option.none, _ => (.ok (.optionVal Option.none) st.mem, .none, st)
      | .ok (Option.some (.slicePtr p n)), .some (.seq [parent])
      | .ok (Option.some (.slicePtr p n)), .some parent =>
        runSlice .shared .shared (.slice (.int .i8 false)) (.slicePtr p n) parent fun s loan =>
          match tbCopyByteVec s p n loan with
          | (.ok value mem, out, s1) => (.ok (.optionVal (Option.some value)) mem, .some out, s1)
          | other => other
      | _, _ => (.fault .unsupported, .none, st)
  -- The cap niche decides presence. Read the pointer and length only
  -- for Some, preserving the buffer's own tag. The borrowed arm returns
  -- a reborrow and the cloned arm allocates. See readOptionalVecV2.
  | .optionCloneVec, [(.ref .shared (.option (.vec (.int .i8 false))), .ptr p)], [t0]
  | .optionVecAsDeref, [(.ref .shared (.option (.vec (.int .i8 false))), .ptr p)], [t0] =>
    let byte := MirTy.int .i8 false
    let opt := MirTy.option (.vec byte)
    let clone := match op with | .optionCloneVec => true | _ => false
    if !(if clone then MirTy.beq dstTy opt else tbByteViewOption (.ref .shared (.slice byte)) dstTy)
      then (.fault .unsupported, .none, st)
    else runSlice .shared .shared opt (.ptr p) t0 fun st1 tag =>
      match tbReadIntegerBytes st1 p tag 8 with
      | .error k => (.fault k, .none, st1)
      | .ok st2 =>
        match readOptionalVecV2 st2.mem p with
        | .error k => (.fault k, .none, st2)
        | .ok Option.none =>
          let val := if clone then Val.optionVal Option.none else Val.adtVal 0 (.tuple [])
          (.ok val st2.mem, .none, st2)
        | .ok (Option.some _) =>
          match tbReadVector st2 byte p tag vecPtrOffsetV2 with
          | .error k => (.fault k, .none, st2)
          | .ok (st3, v, bufTag) =>
            if !clone then
              reborrowRes st3 (.adtVal 1 (.tuple [.slicePtr v.ptr v.len])) st3.mem
                (.some (.seq [bufTag]))
            else match tbCopyByteVec st3 v.ptr v.len bufTag with
              | (.ok value mem, out, st4) => (.ok (.optionVal (Option.some value)) mem, .some out, st4)
              | other => other
  -- From<&[u8]> reborrows the original slice. From<Vec<u8>> moves its
  -- buffer. The blanket Into has the same result. See evalByteCowMove.
  | .cowFromSlice, [(.ref .shared (.vec (.int .i8 false)), .ptr p)], [t0] =>
    let byte := MirTy.int .i8 false
    if !isByteCow dstTy then (.fault .unsupported, .none, st)
    else runSlice .shared .shared (.vec byte) (.ptr p) t0 fun st1 tag =>
      match tbReadVector st1 byte p tag vecPtrOffsetV2 with
      | .error k => (.fault k, .none, st1)
      | .ok (st2, v, bufTag) =>
        reborrowRes st2 (.adtVal 0 (.tuple [.slicePtr v.ptr v.len])) st2.mem
          (.some (.seq [bufTag]))
  | .cowFromSlice, [(ty, .slicePtr p n)], [t0] =>
    let bytes := MirTy.slice (.int .i8 false)
    if !MirTy.beq ty (.ref .shared bytes) then (.fault .unsupported, .none, st)
    else runSlice .shared .shared bytes (.slicePtr p n) t0 fun st1 tag =>
      match evalByteCowMove st1.mem op (ty, .slicePtr p n) dstTy with
      | .ok v m => reborrowRes st1 v m (.some (.seq [tag]))
      | other => (other, .none, st1)
  -- See execAllocCoreCallOutcome. Copy through the protected input
  -- loan. Tag the String field with the new vector's buffer tag.
  | .strToString, [(.ref .shared .str, .slicePtr p n)], [t0] =>
    if !isOwnedStringV2 dstTy then (.fault .unsupported, .none, st)
    else runSlice .shared .shared .str (.slicePtr p n) t0 fun st1 tag =>
      match validateStringView st1.mem (.slicePtr p n) with
      | .error k => (.fault k, .none, st1)
      | .ok () =>
        match tbCopyByteVec st1 p n tag with
        | (.ok v m, bufTag, st2) => (.ok (.tuple [v]) m, .seq [bufTag], st2)
        | other => other
  -- The u8 TrivialClone specialization invokes
  -- "s.as_ptr().copy_to_nonoverlapping(v.as_mut_ptr(), len);".
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/alloc/src/slice.rs:372-376,396-400,444-460.
  | .sliceToVecUsize, [(.ref .shared (.slice (.int .isize false)), .slicePtr p n)], [t0] =>
    let e := MirTy.int .isize false
    if !MirTy.beq dstTy (.vec e) || !tbFactsIsDefault recvFacts || !tbFactsIsDefault dstFacts then
      (.fault .unsupported, .none, st)
    else runSlice .shared .shared (.slice e) (.slicePtr p n) t0 fun st1 tag =>
      tbCopyScalarVec true st1 p n tag
  | .sliceToVecBytes, [(.ref .shared (.slice (.int .i8 false)), .slicePtr p n)], [t0] =>
    if !MirTy.beq dstTy (.vec (.int .i8 false)) ||
        !tbFactsIsDefault recvFacts || !tbFactsIsDefault dstFacts then
      (.fault .unsupported, .none, st)
    else runSlice .shared .shared (.slice (.int .i8 false)) (.slicePtr p n) t0 fun st1 tag =>
      tbCopyByteVec st1 p n tag
  | .arcCloneBytes, [(.ref .shared ty, .ptr p)], [t0] =>
    if !isByteArcTb ty || !MirTy.beq dstTy ty ||
        !tbFactsIsDefault recvFacts || !tbFactsIsDefault dstFacts then
      (.fault .unsupported, .none, st)
    else runSlice .shared .shared ty (.ptr p) t0 fun st1 tag =>
      tbCloneByteArc tmeta st1 ty p tag
  | .arcServiceRef, [(.ref .shared ty, .ptr p)], [t0] =>
    match dstTy with
    | .ref .shared (.opaqueHandle l) =>
      if !tbFactsIsDefault recvFacts || (lookupPointeeSize dstId tmeta.pointeeSizes).isSome then
        (.fault .unsupported, .none, st)
      else runSlice .shared .shared ty (.ptr p) t0 fun st1 tag =>
        match tbBorrowServiceArc st1 ty p tag l dstFacts with
        | .error k => (.fault k, .none, st1)
        | .ok (st2, v, dataTag) => reborrowRes st2 v st2.mem dataTag
    | _ => (.fault .unsupported, .none, st)
  | .arcAsBytes, [(.ref .shared ty, .ptr p)], [t0] =>
    if !isByteArcTb ty || !MirTy.beq dstTy (.ref .shared (.slice (.int .i8 false))) ||
        !tbFactsIsDefault recvFacts || !tbFactsIsDefault dstFacts then
      (.fault .unsupported, .none, st)
    else runSlice .shared .shared ty (.ptr p) t0 fun st1 tag =>
      match tbReadByteArc st1 ty p tag with
      | .error k => (.fault k, .none, st1)
      | .ok (st2, v, loan) => reborrowRes st2 v st2.mem loan
  | .stringAsStr, [(.ref .shared ty, .ptr p)], [t0] =>
    if !isOwnedStringV2 ty || !MirTy.beq dstTy (.ref .shared .str) then
      (.fault .unsupported, .none, st)
    else runSlice .shared .shared ty (.ptr p) t0 fun st1 tag =>
      match tbReadVector st1 (.int .i8 false) p tag vecPtrOffsetV2 with
      | .error k => (.fault k, .none, st1)
      | .ok (st2, v, bufTag) =>
        let view := Val.slicePtr v.ptr v.len
        match validateStringView st2.mem view with
        | .error k => (.fault k, .none, st2)
        | .ok () => reborrowRes st2 view st2.mem bufTag
  -- From<T> for T returns its input (see evalByteCowMove). An
  -- owned buffer keeps its tag. Retag an active shared borrow on
  -- entry and on return before releasing the temporary protector.
  | .cowIdentity, [(ty, key)], [tag] =>
    match evalByteCowMove st.mem op (ty, key) dstTy with
    | .ok _ _ =>
      match key, tag with
      | .adtVal 1 (.tuple [.vec p _ _]), .some (.seq [t]) =>
        if p.allocId.isSome && (tbExtractPtrTag? t).isNone then
          (.fault .undefined, .none, st)
        else (.ok key st.mem, tag, st)
      | .adtVal 0 _, _ =>
        match tbBeginTransientSliceCall tmeta recvFacts st ty key tag vtables with
        | .error k => (.fault k, .none, st)
        | .ok (fid, st1, t) =>
          tbEndTransientSliceCall fid (reborrowRes st1 key st1.mem t)
      | _, _ => (.fault .unsupported, .none, st)
    | other => (other, .none, st)
  | .cowFromVec, [(ty, .vec p cap n)], [t0] =>
    tbMoveByteCow st op (ty, .vec p cap n) dstTy p t0
  | .cowIntoOwned, [(ty, key)], [t] =>
    tbIntoOwned tmeta recvFacts st ty key t dstTy vtables
  | .cowAsBytes, [(.ref .shared ty, .ptr p)], [t0]
  | .cowClone, [(.ref .shared ty, .ptr p)], [t0] =>
    let bytes := MirTy.ref .shared (.slice (.int .i8 false))
    let clone := match op with | .cowClone => true | _ => false
    if !isByteCow ty || !MirTy.beq dstTy (if clone then ty else bytes) then
      (.fault .unsupported, .none, st)
    else runSlice .shared .shared ty (.ptr p) t0 fun st1 tag =>
      match tbReadByteCow st1 ty p tag with
      | .error k => (.fault k, .none, st1)
      | .ok (st2, owned, q, len, t) =>
        if !clone then reborrowRes st2 (.slicePtr q len) st2.mem t
        else if owned then tbCloneOwnedBytes st2 q len t
        -- "Borrowed(b) => Borrowed(b)," (borrow.rs:199, same pin).
        else reborrowRes st2 (.adtVal 0 (.tuple [.slicePtr q len])) st2.mem
          (.some (.seq [t]))
  -- "IntoIter { buf, phantom: PhantomData, cap, alloc, ptr: buf, end }"
  -- retains the original buffer. The private counter starts at zero.
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/alloc/src/vec/mod.rs:3959-3973.
  | .vecIntoIter, [(.vec e, v)], [t] =>
    match dstTy with
    | .struct_ _ [_] => execPure (.seq [t])
    | .struct_ _ [buf, _] =>
      if !(isPairCursorTb dstTy || isRecordIntoIter dstTy || isPathCursor dstTy) || !MirTy.beq buf (.vec e) then
        (.fault .unsupported, .none, st)
      else (.ok (.tuple [v, usizeScalarVal 0]) st.mem, .seq [t, .none], st)
    | _ => (.fault .unsupported, .none, st)
  -- Check the boundary before flattening. A missing tag on the
  -- left must never shift the right-hand references into its slots.
  | .iterChain, [(.struct_ _ xs, _), (.struct_ _ ys, _)], [.seq left, .seq right] =>
    if !Nat.beq xs.length left.length || !Nat.beq ys.length right.length then
      (.fault .unsupported, .none, st)
    else execPure (.seq (left ++ right))
  | .sliceMap, [(_, .tuple [_, _]), (_, .tuple [_])], [.seq [a, b], env] =>
    execPure (.seq [a, b, env])
  | .sliceMap, [(.range (.int .isize false), _), (_, _)], [_, env] =>
    execPure (.seq [.none, env])
  | .sliceMap, [(.struct_ _ [.vec _], _), (.fnDef _, .unit)], [.seq [t], _] =>
    execPure (.seq [t, .none])
  | .vecCollectOwned, [(_, .tuple [.vec p _ _, .unit])], [.seq [t, _]] =>
    if p.allocId.isSome && (tbExtractPtrTag? t).isNone then
      (.fault .undefined, .none, st)
    else
      match collectOwnedKeys (fun s => s.mem) (tbCollectKey tmeta t) st args dstTy with
      | (.ok v m, s) => (.ok v m, t, s)
      | (other, s) => (other, .none, s)
  -- Rev keeps the buffer and the two bounds. The buffer retains
  -- its tag and the scalar lower bound cannot carry provenance.
  | .vecIntoIterRev, [(_, .tuple [.vec p _ _, _])], [.seq [t, .none]] =>
    if p.allocId.isSome && (tbExtractPtrTag? t).isNone then
      (.fault .undefined, .none, st)
    else execPure (.seq [t, .none])
  | .vecIntoIterNext, [(.ref .mut ty, .ptr p)], [t0]
  | .vecIntoIterNextBack, [(.ref .mut ty, .ptr p)], [t0] =>
    let back := match op with | .vecIntoIterNextBack => true | _ => false
    runSlice .mut .mut ty (.ptr p) t0 fun st1 tag =>
      match tbNextBytePair back st1 ty p tag dstTy with
      | (.ok v m, t, st2) => reborrowRes st2 v m t
      | other => other
  -- Iter retains its shared loan. The second input goes through
  -- "fn into_iter(self) -> Self::IntoIter { self.iter() }" in
  -- library/core/src/slice/iter.rs:20-39. Zip and TakeWhile only
  -- package those cursors, a count and the supplied callback.
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/core/src/iter/adapters/zip.rs:297-300 and
  -- library/core/src/iter/adapters/take_while.rs:17-30.
  -- The right input is a vector. Its "self.iter()" borrows only the
  -- initialized prefix. Preserve the two buffer tags separately.
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/alloc/src/vec/mod.rs:3977-3984.
  | .sliceZip, [(it, .tuple [left]), (.ref .shared (.vec e), .ptr p)],
      [.seq [lt], rt] =>
    runSlice .shared .shared (.vec e) (.ptr p) rt fun s tag =>
      match tbReadVector s e p tag vecPtrOffsetV2 with
      | .error k => (.fault k, .none, s)
      | .ok (s1, v, parent) =>
        let right := Val.slicePtr v.ptr v.len
        match tbReborrowVal s1 Option.none .default_ false (.ref .shared (.slice e))
            right parent { isFreeze := true } Option.none with
        | .error k => (.fault k, .none, s1)
        | .ok (s2, t) =>
          (makePathZip s2.mem it dstTy e left right, .seq [lt, t, .none, .none], s2)
  | .sliceZip, [(it, .tuple [left]), (.ref .shared (.slice (.int .i8 false)), right)],
      [.seq [lt], rt] =>
    if !isByteIterTb it || !isByteZipTb dstTy then (.fault .unsupported, .none, st)
    else
      let bytes := MirTy.ref .shared (.slice (.int .i8 false))
      let frozen : MiriTypeFacts := { isFreeze := true }
      match tbBeginTransientSliceCall tmeta frozen st bytes right rt vtables with
      | .error k => (.fault k, .none, st)
      | .ok (fid, st1, tag) =>
        match tbBeginTransientSliceCall tmeta frozen st1 bytes right tag vtables with
        | .error k => (.fault k, .none, st1)
        | .ok (inner, st2, innerTag) =>
          tbEndTransientSliceCall fid (tbEndTransientSliceCall inner
            (.ok (.tuple [left, right]) st2.mem, .seq [lt, innerTag], st2))
  | .sliceTakeWhile, [(it, .tuple [left, right]), (f, .tuple [])], [.seq [lt, rt], _] =>
    match dstTy with
    | .struct_ _ [_, _, closure] =>
      if isByteZipTb it && isPrefixCursorTb dstTy && MirTy.beq f closure then
        (.ok (.tuple [left, right, .tuple []]) st.mem, .seq [lt, rt, .none], st)
      else (.fault .unsupported, .none, st)
    | _ => (.fault .unsupported, .none, st)
  -- The blanket IntoIterator passes the private cursor through with
  -- its original slice tag. See the pinned impl in iterator_call.
  | .sliceIntoIter, [(it, v)], [tags] =>
    if (isBufferCursorTb it || isSharedRecordCursor it || isPathZip it || isChildChainV2 true it) &&
        MirTy.beq it dstTy && checkValV2 v it then
      (.ok v st.mem, tags, st)
    else (.fault .unsupported, .none, st)
  | .sliceEnumerate, [(it, .tuple [_])], [.seq [t]] =>
    if isSharedRecordCursor it && isSharedRecordCursor dstTy then
      (execSliceIterator st.mem op args dstTy, .seq [t, .none], st)
    else (.fault .unsupported, .none, st)
  | .sliceTake, [(it, .tuple [s]), (.int .isize false, n)], [.seq [t], _] =>
    match it, dstTy with
    | .struct_ _ [src], .struct_ _ [dst, _] =>
      if isBufferCursorTb it && isBufferCursorTb dstTy && MirTy.beq src dst then
        (.ok (.tuple [s, n]) st.mem, .seq [t, .none], st)
      else (.fault .unsupported, .none, st)
    | _, _ => (.fault .unsupported, .none, st)
  | .sliceMap, [(it, .tuple [s, n]), (f, .tuple [])], [.seq [t, _], _] =>
    match it, dstTy with
    | .struct_ _ [src, _], .struct_ _ [dst, _, closure] =>
      if isBufferCursorTb it && isBufferCursorTb dstTy && MirTy.beq src dst &&
          MirTy.beq f closure then
        (.ok (.tuple [s, n, .tuple []]) st.mem, .seq [t, .none, .none], st)
      else (.fault .unsupported, .none, st)
    | _, _ => (.fault .unsupported, .none, st)
  -- Keep both loans when the mapper carries a shared environment.
  -- See isIndexMapTb for the private Map representation.
  | .sliceMap, [(it, .tuple [s]), (f, env)], [.seq [t], envTags] =>
    match it, dstTy with
    | .struct_ _ [src], .struct_ _ [dst, closure] =>
      if ((isSliceIteratorState it && isIndexMapTb dstTy) ||
          (isBufferCursorTb it && isBufferCursorTb dstTy) ||
          (isBoundCursorV2 it && isBoundCursorV2 dstTy) ||
          (isSharedRecordCursor it && isChildMapV2 dstTy)) && MirTy.beq src dst &&
          MirTy.beq f closure && checkValV2 env f then
        (.ok (.tuple [s, env]) st.mem, .seq [t, envTags], st)
      else (.fault .unsupported, .none, st)
    | _, _ => (.fault .unsupported, .none, st)
  -- "Vec { buf: RawVec::new(), len: 0 }"
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/alloc/src/vec/mod.rs:463-465.
  -- Vec::new has no allocation or element loans. evalVecNew checks
  -- the element and makes an aligned, provenance-free pointer, so
  -- its header has a pointer slot but no allocation root tag.
  | .vecNew elem, [], [] =>
    if !MirTy.beq dstTy (.vec elem) then (.fault .unsupported, .none, st)
    else match evalVecNew elem with
    | .error k => (.fault k, .none, st)
    | .ok v => (.ok v st.mem, .ptrTag Option.none, st)
  -- Use evalVecWithCapacityOutcome's exact capacity and overflow
  -- behavior. Only a nonempty allocation needs a new borrow tree.
  | .vecWithCapacity elem, [_], [_] =>
    let supported := match elem with
      | .range (.int .isize false) | .int .i8 false => true
      | .struct_ _ _ | .adtEnum _ _ => isPathElement elem || isBufferOwnerTb (.vec elem)
      | _ => false
    if !supported then (.fault .unsupported, .none, st)
    else match execCoreCallOpWithMemOutcome st.mem op args dstTy with
    | .fault k => (.fault k, .none, st)
    | .panicked => (.panicked, .none, st)
    | .ok v m =>
      let st1 := tbRegisterMissingAllocs { st with mem := m } m.allocations
      (.ok v m, tbStampValFromRoots st1.allocRootTags v, st1)
  | .vecPop, [(.ref .mut (.vec e), .ptr p)], [t] =>
    runSlice .mut .mut (.vec e) (.ptr p) t fun st1 tag => tbPopStored st1 e p tag dstTy
  | .vecReserve, [(.ref .mut (.vec (.int .i8 false)), .ptr p),
      (.int .isize false, .scalar n)], [t, _] =>
    if !n.wf then (.fault .unsupported, .none, st)
    else runSlice .mut .mut (.vec (.int .i8 false)) (.ptr p) t fun s recv =>
      tbUpdateBytes s op args dstTy p recv .none
  | .vecExtendFromSlice, [(.ref .mut (.vec (.int .i8 false)), .ptr p),
      (.ref .shared (.slice (.int .i8 false)), .slicePtr q len)], [t, u] =>
    let byte := MirTy.int .i8 false
    let params : TbTypeMeta := { implicitWrites := tmeta.implicitWrites }
    tbWithProtectedArgs params st (.ref .mut (.vec byte), .ptr p)
      (.ref .shared (.slice byte), .slicePtr q len) t u fun _ s recv src =>
        tbUpdateBytes s op args dstTy p recv src
  | .vecPush, [(.ref .mut (.vec (.range (.int .isize false))), .ptr p),
      (.range (.int .isize false), value)], [t0, _] =>
    if !MirTy.beq dstTy .unit then (.fault .unsupported, .none, st)
    else
      runSlice .mut .mut (.vec (.range (.int .isize false))) (.ptr p) t0
        fun st1 tag => tbPushGrowing (.range (.int .isize false)) st1 p tag value .none
  | .vecPushPath, [(.ref .mut (.vec e), .ptr p), (t, value)], [t0, _] =>
    if !isPathElement e || !MirTy.beq dstTy .unit || !MirTy.beq t e then
      (.fault .unsupported, .none, st)
    else runSlice .mut .mut (.vec e) (.ptr p) t0 fun s tag => tbPushPath s e p tag value
  | .vecPushPath, _, _ => (.fault .unsupported, .none, st)
  | .vecPush, [(.ref .mut (.vec e), .ptr p), (t, value)], [t0, t1] =>
    if isPathElement e || !MirTy.beq dstTy .unit || !MirTy.beq t e then
      (.fault .unsupported, .none, st)
    else if isBytePairTb e || isByteCow e || isSplicedChild e || isPageBoundV2 e then
      tbPushBorrowing tmeta recvFacts st e p value t0 t1
    else if !(isIntegerRecordTb e || isRangePairV2 e) then (.fault .unsupported, .none, st)
    else runSlice .mut .mut (.vec e) (.ptr p) t0
      fun st1 tag => tbPushGrowing e st1 p tag value .none
  | .vecResize, [(.ref .mut (.vec (.int .i8 false)), .ptr p),
      (.int .isize false, .scalar n), (.int .i8 false, fill)], [t0, _, _] =>
    if !MirTy.beq dstTy .unit || !n.wf then (.fault .unsupported, .none, st)
    else runSlice .mut .mut (.vec (.int .i8 false)) (.ptr p) t0 fun st1 tag =>
      tbResizeBytes st1 p tag (UInt64.ofNat n.bits.toNat) fill
  | .vecTakeWord, [(.ref .mut (.vec (.int .isize false)), .ptr p)], [t0]
  | .vecClearWord, [(.ref .mut (.vec (.int .isize false)), .ptr p)], [t0] =>
    runSlice .mut .mut (.vec (.int .isize false)) (.ptr p) t0 fun s tag =>
      tbEditWords s op p tag dstTy
  | .vecIsEmpty, [(.ref .shared (.vec e), .ptr p)], [t0] =>
    if !(isPathElement e || MirTy.beq e (.int .isize false)) || !MirTy.beq dstTy .bool then
      (.fault .unsupported, .none, st)
    else runSlice .shared .shared (.vec e) (.ptr p) t0 fun s tag =>
      match tbReadVector s e p tag vecLenOffsetV2 with
      | .error k => (.fault k, .none, s)
      | .ok (s1, v, _) => (.ok (.bool (Nat.beq v.len.toNat 0)) s1.mem, .none, s1)
  | .vecLen, [(.ref .shared (.vec e), .ptr p)], [t0] =>
    if !(isPathElement e || isBufferOwnerTb (.vec e)) ||
        !MirTy.beq dstTy (.int .isize false) then
      (.fault .unsupported, .none, st)
    else runSlice .shared .shared (.vec e) (.ptr p) t0 fun st1 tag =>
      match tbReadVector st1 e p tag vecLenOffsetV2 with
      | .error k => (.fault k, .none, st1)
      | .ok (st2, v, _) => (.ok (usizeScalarVal v.len.toNat) st2.mem, .none, st2)
  -- "Index::index(&**self, index)" first forms a shared reference to
  -- the initialized prefix. Reborrow the element through that slice.
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/alloc/src/vec/mod.rs:3870-3872.
  | .vecIndex, [(.ref .shared (.vec e), .ptr p), (.int .isize false, .scalar n)],
      [t0, _] =>
    if !(isPathElement e || isBufferOwnerTb (.vec e)) ||
        !MirTy.beq dstTy (.ref .shared e) || !n.wf then
      (.fault .unsupported, .none, st)
    else runSlice .shared .shared (.vec e) (.ptr p) t0 fun st1 tag =>
      match tbReadVector st1 e p tag vecPtrOffsetV2, layoutOfTyV2 e with
      | .error k, _ => (.fault k, .none, st1)
      | _, Option.none => (.fault .unsupported, .none, st1)
      | .ok (st2, v, bufTag), Option.some lay =>
        match tbVectorLoans st2 e v .shared with
        | .error k => (.fault k, .none, st2)
        | .ok () =>
          match tbReborrowVal st2 Option.none .default_ false (.ref .shared (.slice e))
              (.slicePtr v.ptr v.len) bufTag { isFreeze := true } Option.none with
          | .error k => (.fault k, .none, st2)
          | .ok (st3, sliceTag) =>
            if !Nat.blt n.bits.toNat v.len.toNat then (.panicked, .none, st3)
            else match ptrAdvanceElem st3.mem lay.size v.ptr n.bits.toNat with
              | .error k => (.fault k, .none, st3)
              | .ok q => reborrowRes st3 (.ptr q) st3.mem sliceTag
  -- Preserve both reborrows of Index for a prefix or suffix of the
  -- stored pairs. See vecSharedRange for the pinned implementations.
  | .vecIndexRange, [(.ref .shared (.vec e), .ptr p), index], [t0, _] =>
    if !(isBytePairTb e || MirTy.beq e (.int .i8 false)) ||
        !MirTy.beq dstTy (.ref .shared (.slice e)) then
      (.fault .unsupported, .none, st)
    else runSlice .shared .shared (.vec e) (.ptr p) t0 fun st1 tag =>
      match tbReadVector st1 e p tag vecPtrOffsetV2 with
      | .error k => (.fault k, .none, st1)
      | .ok (st2, v, bufTag) =>
        match tbVectorLoans st2 e v .shared with
        | .error k => (.fault k, .none, st2)
        | .ok _ =>
          match tbReborrowVal st2 Option.none .default_ false dstTy
              (.slicePtr v.ptr v.len) bufTag { isFreeze := true } Option.none with
          | .error k => (.fault k, .none, st2)
          | .ok (st3, sliceTag) =>
            match vecSharedRange st3.mem e v.ptr v.len index with
            | .ok out mem => reborrowRes st3 out mem sliceTag
            | other => (other, .none, st3)
  -- "IndexMut::index_mut(&mut **self, index)" creates a mutable
  -- slice before the indexed element reborrow. Check the whole live
  -- prefix, not the spare capacity, under the stored buffer tag.
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/alloc/src/vec/mod.rs:3877-3881.
  | .vecIndexMut, [(.ref .mut (.vec e), .ptr p), (.int .isize false, .scalar n)],
      [t0, _] =>
    if !(isPathElement e || isIntegerRecordTb e) ||
        !MirTy.beq dstTy (.ref .mut e) || !n.wf then
      (.fault .unsupported, .none, st)
    else runSlice .mut .mut (.vec e) (.ptr p) t0 fun st1 tag =>
      match tbReadVector st1 e p tag vecPtrOffsetV2, layoutOfTyV2 e with
      | .error k, _ => (.fault k, .none, st1)
      | _, Option.none => (.fault .unsupported, .none, st1)
      | .ok (st2, v, bufTag), Option.some lay =>
        match ownedValidInMem st2.mem true (.vec e) v.toVal with
        | .error k => (.fault k, .none, st2)
        | .ok () =>
          match tbReborrowVal st2 Option.none .default_ false (.ref .mut (.slice e))
              (.slicePtr v.ptr v.len) bufTag { isFreeze := true } Option.none with
          | .error k => (.fault k, .none, st2)
          | .ok (st3, sliceTag) =>
            if !Nat.blt n.bits.toNat v.len.toNat then (.panicked, .none, st3)
            else match ptrAdvanceElem st3.mem lay.size v.ptr n.bits.toNat with
              | .error k => (.fault k, .none, st3)
              | .ok q => reborrowRes st3 (.ptr q) st3.mem sliceTag
  | .vecDeref, [(.ref .shared (.vec e), .ptr p)], [t0]
  | .vecIndexFull, [(.ref .shared (.vec e), .ptr p), _], [t0, _]
  | .vecDerefMut, [(.ref .mut (.vec e), .ptr p)], [t0] =>
    let req := match op with | .vecDerefMut => Mutability.mut | _ => .shared
    let full := match op with | .vecIndexFull => true | _ => false
    if (full && !isFullByteIndex args) ||
        !(isPathElement e || isBufferOwnerTb (.vec e)) ||
        (Mutability.beq req .mut && !MirTy.beq e (.int .i8 false) && !isPlanOrChild e &&
          !MirTy.beq e (.int .isize false)) ||
        !MirTy.beq dstTy (.ref req (.slice e)) then
      (.fault .unsupported, .none, st)
    else runSlice req req (.vec e) (.ptr p) t0 fun st1 tag =>
      match tbReadVector st1 e p tag vecPtrOffsetV2 with
      | .error k => (.fault k, .none, st1)
      | .ok (st2, v, bufTag) =>
        match tbVectorLoans st2 e v req with
        | .error k => (.fault k, .none, st2)
        | .ok () => reborrowRes st2 (.slicePtr v.ptr v.len) st2.mem bufTag
  -- Both shared range operations observe both usize fields. No
  -- permutation of a reversed range is permitted, including on clone.
  -- The blanket ExactSizeIterator implementation reads the receiver
  -- slot and then borrows the range directly for the forwarded call.
  -- See execCoreContractOpInfallible for its pinned body.
  | .rangeLen, [(.ref .shared (.ref .mut (.range (.int .isize false))), .ptr p)], [t0] =>
    let r := MirTy.range (.int .isize false)
    runSlice .shared .shared (.ref .mut r) (.ptr p) t0 fun st1 tag =>
      let off := p.offsetBytes.toNat
      match tbAccessMem st1 p.allocId (tbExtractPtrTag? tag) off 8 .read, p.allocId with
      | .error k, _ => (.fault k, .none, st1)
      | _, Option.none => (.fault .undefined, .none, st1)
      | .ok st2, Option.some aid =>
        match loadIndirectV2 st2.mem (.ref .mut r) ⟨aid, off⟩ with
        | .error k => (.fault k, .none, st2)
        | .ok (Option.some (.ptr q)) =>
          let inner := TbTagVal.ptrTag (tbLookupMemTag aid off st2.memTags)
          match tbBeginTransientSliceCall tmeta { isFreeze := true } st2 (.ref .shared r)
              (.ptr q) inner with
          | .error k => (.fault k, .none, st2)
          | .ok (fid, st3, borrow) =>
            match tbReadIntegerBytes st3 q borrow 16 with
            | .error k => (.fault k, .none, st3)
            | .ok st4 =>
              tbEndTransientSliceCall fid
                (execCoreCallOpWithMemOutcome st4.mem op args dstTy, .none, st4)
        | _ => (.fault .undefined, .none, st2)
  | .rangeIsEmpty, [(.ref .shared (.range (.int .isize false)), .ptr p)], [t0]
  | .rangeLen, [(.ref .shared (.range (.int .isize false)), .ptr p)], [t0]
  | .rangeClone, [(.ref .shared (.range (.int .isize false)), .ptr p)], [t0] =>
    runSlice .shared .shared (.range (.int .isize false)) (.ptr p) t0 fun st1 tag =>
      match tbReadIntegerBytes st1 p tag 16 with
      | .error k => (.fault k, .none, st1)
      | .ok st2 => (execCoreCallOpWithMemOutcome st2.mem op args dstTy, .none, st2)
  -- "Iter::new(self)" and "Windows::new(self, size)" retain the loan
  -- of the shared input. The cursor remains a private local.
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/core/src/slice/mod.rs:1041-1043,1116-1119.
  | .sliceIter, [(.ref .shared (.struct_ l fields), .ptr p)], [t0] =>
    let ty := MirTy.struct_ l fields
    runSlice .shared .shared ty (.ptr p) t0 fun st1 recv =>
      let off := p.offsetBytes.toNat
      match p.allocId, tbAccessMem st1 p.allocId (tbExtractPtrTag? recv) off 32 .read with
      | _, .error k => (.fault k, .none, st1)
      | Option.none, _ => (.fault .undefined, .none, st1)
      | Option.some aid, .ok s =>
        match ringIterV2 s.mem ty p dstTy with
        | .ok parts mem =>
          let tag := TbTagVal.ptrTag (tbLookupMemTag aid (off + vecPtrOffsetV2) s.memTags)
          reborrowRes s parts mem (.seq [tag, tag])
        | other => (other, .none, s)
  | .sliceIter, [(.ref .shared (.vec elem), .ptr p)], [t0] =>
    match dstTy with
    | .struct_ _ [.ref .shared (.slice e)] =>
      if !isSharedRecordCursor dstTy || !MirTy.beq elem e then
        (.fault .unsupported, .none, st)
      else runSlice .shared .shared (.vec elem) (.ptr p) t0 fun st1 tag =>
        match tbReadVector st1 elem p tag vecPtrOffsetV2 with
        | .error k => (.fault k, .none, st1)
        | .ok (st2, v, bufTag) =>
          match tbReborrowVal st2 Option.none .default_ false (.ref .shared (.slice e))
              (.slicePtr v.ptr v.len) bufTag { isFreeze := true } Option.none with
          | .error k => (.fault k, .none, st2)
          | .ok (st3, t) => (.ok (.tuple [.slicePtr v.ptr v.len]) st3.mem, .seq [t], st3)
    | _ => (.fault .unsupported, .none, st)
  | .sliceIter, [(.ref .shared (.slice elem), s)], [t0] =>
    if isBufferCursorTb dstTy || isByteIterTb dstTy || isSharedRecordCursor dstTy then
      match dstTy with
      | .struct_ _ [view] =>
        if !MirTy.beq view (.ref .shared (.slice elem)) then (.fault .unsupported, .none, st)
        else runSlice .shared .shared (.slice elem) s t0 fun st1 tag =>
          (.ok (.tuple [s]) st1.mem, .seq [tag], st1)
      | _ => (.fault .unsupported, .none, st)
    else match sharedCursorBytesTb dstTy with
      | Option.none => (.fault .unsupported, .none, st)
      | Option.some _ =>
        runSlice .shared .shared (.slice elem) s t0 fun st1 tag =>
          (execSliceIterator st1.mem op args dstTy, .seq [tag], st1)
  | .sliceWindows, [(.ref .shared (.slice elem), s), _], [t0, _] =>
    match sharedCursorBytesTb dstTy with
    | Option.none => (.fault .unsupported, .none, st)
    | Option.some _ =>
      runSlice .shared .shared (.slice elem) s t0 fun st1 selfTag =>
        match execSliceIterator st1.mem op args dstTy with
        | .fault k => (.fault k, .none, st1)
        | .panicked => (.panicked, .none, st1)
        | .ok v mem2 => reborrowRes st1 v mem2 (.seq [selfTag, .none])
  | .sliceNext, [(.ref .mut ty, .ptr p)], [t0] =>
    match cursorItemWith isBufferCursorTb ty with
    | Option.none => (.fault .unsupported, .none, st)
    | Option.some item =>
      runSlice .mut .mut ty (.ptr p) t0 fun st1 tag =>
        let (result, itemTag, st2) :=
          if isBufferCursorTb ty || isSharedRecordCursor ty then tbNextPairCursor st1 ty p tag
          else if isPathZip ty then tbNextPathZip st1 ty p tag
          else tbNextSharedCursor st1 ty p tag
        if isPathZip ty && MirTy.beq dstTy (.option item) then
          match result with
          | .ok (.optionVal (Option.some _)) _ => (result, .some itemTag, st2)
          | _ => (result, .none, st2)
        else match sharedItemOption item dstTy result with
          | .ok (.adtVal 1 fields) mem2 =>
            (.ok (.adtVal 1 fields) mem2, .some (.seq [itemTag]), st2)
          | other => (other, .none, st2)
  -- Validate the entire mutable slice before splitting it in half.
  -- This includes the unpaired middle element and singleton inputs.
  -- See reverseWordPairs and the corresponding Profile v2 check.
  | .sliceReverseWord, [(.ref .mut (.slice (.int .isize false)), .slicePtr p len)], [t0] =>
    if !MirTy.beq dstTy .unit || !Nat.beq tp.ptrBytes 8 then (.fault .unsupported, .none, st)
    else match refValidInMemTb st.mem .mut (.slice (.int .isize false))
        (.slicePtr p len) recvFacts Option.none vtables with
      | .error k => (.fault k, .none, st)
      | .ok () =>
        runSlice .mut .mut (.slice (.int .isize false)) (.slicePtr p len) t0 fun s tag =>
          match reverseWordPairs (tbReversePair tag) s.mem p len.toNat (Nat.div len.toNat 2) 0 s with
          | .error k => (.fault k, .none, s)
          | .ok s1 => (.ok .unit s1.mem, .none, s1)
  | .sliceFirstWord, [(.ref .shared (.slice (.int .isize false)), s)], [t0] =>
    runSlice .shared .shared (.slice (.int .isize false)) s t0 sliceItem
  | .sliceLastMut, [(.ref .mut (.slice elem), s)], [t0] =>
    runSlice .mut .mut (.slice elem) s t0 sliceItem
  | .sliceGet e, [(.ref .shared (.slice elem), s), _], [t0, _]
  | .sliceLast e, [(.ref .shared (.slice elem), s)], [t0] =>
    if !MirTy.beq e elem || !(MirTy.beq e (.int .isize false) || isSharedRecord e || isPathElement e) then
      (.fault .unsupported, .none, st)
    else runSlice .shared .shared (.slice elem) s t0 sliceItem
  -- Mirror aggregateOption. On the false arm there is no payload
  -- and the eager argument's tag does not survive.
  | .boolThenSome, [(.bool, .bool b), (.int .isize false, .scalar _)], [_, t] =>
    if b then execPure (.some t) else execPure .none
  -- The blanket IntoIterator implementation returns "self". For usize,
  -- next compares both fields but writes only the start field, only on
  -- Some: "if self.start < self.end" and
  -- "self.start = unsafe { Step::forward_unchecked(old, 1) };".
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/core/src/iter/traits/collect.rs:316-325, iter/range.rs:899-908.
  -- Rev forwards "self.iter.next_back()". On a nonempty range
  -- "self.end = unsafe { Step::backward_unchecked(self.end, 1) };".
  -- library/core/src/iter/adapters/rev.rs:34-44, iter/range.rs:941-948,
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1.
  | .rangeRev, [(.range (.int .isize false), .range _ _)], [_] =>
    match dstTy with
    | .struct_ ⟨_, 16, 3, [0]⟩ [.range (.int .isize false)] => execPure .none
    | _ => (.fault .unsupported, .none, st)
  | .rangeIntoIter, [(.struct_ ⟨_, 16, 3, [0]⟩ [.range (.int .isize false)],
      .tuple [.range _ _])], [_] => execPure .none
  | .rangeIntoIter, [(.range (.int .isize false), .range _ _)], [_] => execPure .none
  | .optionOrRange, [a, b], [t, u] =>
    let inner := MirTy.ref .shared (.range (.int .isize false))
    let params : TbTypeMeta := { implicitWrites := tmeta.implicitWrites }
    let tys := [a.1, b.1]
    let vals := [a.2, b.2]
    if !MirTy.beq a.1 dstTy || !MirTy.beq b.1 dstTy || !tbOptionMatches inner dstTy then
      (.fault .unsupported, .none, st)
    else if !checkArgsMatchV2 vals tys || !entryRefsValidTb params st.mem 1 tys vals ||
        !spansPairwiseDisjoint (tbEntryValueSpans params st.mem 1 tys vals) then
      (.fault .undefined, .none, st)
    else tbWithProtectedArgs params st a b t u fun _ s l r =>
      match tbOptionPayload dstTy a.2 with
      | .error k => (.fault k, .none, s)
      | .ok Option.none => reborrowRes s b.2 s.mem r
      | .ok (Option.some _) => reborrowRes s a.2 s.mem l
  | .optionBorrow m inner, [(.ref inMut ty, .ptr p)], [t0] =>
    let ordinary := tbOptionData inner || isLeafCursor inner ||
      isLeafRun inner || isPathPosition inner ||
      (Mutability.beq m .shared && isServiceFieldV2 (.ref .shared inner))
    let borrowedArc := Mutability.beq m .shared && (tbByteArcRecordOffset inner).isSome &&
      tbByteArcOption inner ty && tbByteArcOption (.ref .shared inner) dstTy
    if !Mutability.beq m inMut || !(ordinary || borrowedArc) || !tbOptionMatches inner ty ||
        !tbOptionMatches (.ref m inner) dstTy || !tbFactsIsDefault recvFacts ||
        !tbFactsIsDefault dstFacts || (lookupPointeeSize dstId tmeta.pointeeSizes).isSome then
      (.fault .unsupported, .none, st)
    else match refValidInMemTb st.mem m ty (.ptr p) recvFacts Option.none with
      | .error k => (.fault k, .none, st)
      | .ok () =>
        runSlice m inMut ty (.ptr p) t0 fun st1 tag =>
          match tbBorrowOption st1 m ty inner dstTy p tag with
          | .error k => (.fault k, .none, st1)
          | .ok (st2, v, t) => reborrowRes st2 v st2.mem t
  | .optionExpect inner, [arg, msg], [t0, t1] =>
    if !MirTy.beq inner dstTy || !tbFactsIsDefault recvFacts || !tbFactsIsDefault dstFacts ||
        (lookupPointeeSize dstId tmeta.pointeeSizes).isSome then (.fault .unsupported, .none, st)
    else tbChooseOption tmeta st true inner arg msg t0 t1
  | .optionFallback false, [arg, (.ref .shared pt, v)], [t0, t1] =>
    if !tbFactsIsDefault recvFacts || !tbFactsIsDefault dstFacts ||
        (lookupPointeeSize dstId tmeta.pointeeSizes).isSome then (.fault .unsupported, .none, st)
    else tbChooseOption tmeta st false dstTy arg (.ref .shared pt, v) t0 t1
  | .optionFallback useDefault, _, _ =>
    (execOptionFallback st.mem useDefault args dstTy, .none, st)
  | .rangeNext, [(.ref .mut ty, .ptr p)], [t0] =>
    let reverse := match ty with
      | .struct_ ⟨_, 16, 3, [0]⟩ [.range (.int .isize false)] => true
      | _ => false
    if !(reverse || MirTy.beq ty (.range (.int .isize false))) then
      (.fault .unsupported, .none, st)
    else runSlice .mut .mut ty (.ptr p) t0 fun st1 tag =>
      let off := if reverse then p.offsetBytes.toNat + 8 else p.offsetBytes.toNat
      let loan := tbExtractPtrTag? tag
      match tbReadIntegerBytes st1 p tag 16 with
      | .error k => (.fault k, .none, st1)
      | .ok st2 =>
        match execCoreCallOpWithMemOutcome st2.mem op args dstTy with
        | .ok (.optionVal Option.none) mem2 => (.ok (.optionVal Option.none) mem2, .none, st2)
        | .ok v mem2 =>
          match tbAccessMem st2 p.allocId loan off 8 .write, p.allocId with
          | .error k, _ => (.fault k, .none, st2)
          | _, Option.none => (.fault .undefined, .none, st2)
          | .ok st3, Option.some aid =>
            let tags := tbClearMemTagsRange aid off 8 st3.memTags
            (.ok v mem2, .none, { st3 with mem := mem2, memTags := tags })
        | .fault k => (.fault k, .none, st2)
        | .panicked => (.fault .unsupported, .none, st2)
  | .sliceGetRange elem, [(.ref .shared (.slice inElem), .slicePtr p len), _], t0 :: _ =>
    if !MirTy.beq elem inElem then (.fault .unsupported, .none, st)
    else runSlice .shared .shared (.slice elem) (.slicePtr p len) t0 fun st1 selfTag =>
      match execSliceGetRange st1.mem elem args dstTy with
      | .ok (.adtVal 0 (.tuple [])) mem2 =>
        (.ok (.adtVal 0 (.tuple [])) mem2, .none, st1)
      | .ok resV mem2 =>
        -- Some wraps a one-field payload. Its new pointer descends from
        -- the protected receiver, with the bounds of the returned view.
        reborrowRes st1 resV mem2 (.some (.seq [selfTag]))
      | .fault k => (.fault k, .none, st1)
      | .panicked => (.fault .unsupported, .none, st1)
  | .sliceCopyFromSlice elem,
      [(.ref .mut (.slice (.int w s)), .slicePtr d n),
       (.ref .shared (.slice srcElem), .slicePtr p len)], [tDst, tSrc] =>
    if !MirTy.beq elem (.int w s) || !MirTy.beq elem srcElem then
      (.fault .unsupported, .none, st)
    else
      -- Both full slices are arguments to one call. Integer elements are
      -- Freeze. Keep both protectors through the copy or length panic.
      match tbBeginTransientSliceCall tmeta recvFacts st (.ref .mut (.slice elem))
          (.slicePtr d n) tDst vtables with
      | .error k => (.fault k, .none, st)
      | .ok (fid, st1, dstTag) =>
        match tbReborrowVal st1 (Option.some fid) .fnEntry tmeta.implicitWrites
            (.ref .shared (.slice elem)) (.slicePtr p len) tSrc { isFreeze := true }
            Option.none vtables with
        | .error k => (.fault k, .none, st1)
        | .ok (st2, srcTag) =>
          tbEndTransientSliceCall fid
            (execPtrCopyTb st2 op elem p d srcTag dstTag n.toNat args dstTy)
  | .sliceCopyWithin elem,
      [(.ref .mut (.slice inElem), .slicePtr p len), _, _], t0 :: _ =>
    if !MirTy.beq elem inElem then (.fault .unsupported, .none, st)
    else runSlice .mut .mut (.slice elem) (.slicePtr p len) t0 fun st1 selfTag =>
      match sliceCopyWithinRegion st1.mem elem args dstTy with
      | .error k => (.fault k, .none, st1)
      | .ok Option.none => (.panicked, .none, st1)
      | .ok (Option.some (src, dst, count)) =>
        tbFinishCopy st1 elem src dst selfTag selfTag count
          (CoreCallOutcome.ofExcept (execPtrCopy st1.mem elem src dst count))
  | .memReplace ty, [(.ref .mut argPt, .ptr p), (srcTy, srcVal)], t0 :: tSrc :: _ =>
    if !MirTy.beq ty argPt || !MirTy.beq ty srcTy || !MirTy.beq ty dstTy ||
        tyHasRefV2 ty then
      (.fault .unsupported, .none, st)
    else
      match layoutOfTyV2 ty, p.allocId with
      | Option.none, _ => (.fault .unsupported, .none, st)
      | Option.some _, Option.none => execPure .none
      | Option.some lay, Option.some aid =>
        match tbAccessMem st (Option.some aid) (tbExtractPtrTag? t0)
            p.offsetBytes.toNat lay.size .write with
        | .error k => (.fault k, .none, st)
        | .ok st1 =>
          match execMemReplace st1.mem ty p srcVal with
          | .error k => (.fault k, .none, st1)
          | .ok (oldVal, mem2) =>
            if !tbCheckMemProvOk st1.mem aid p.offsetBytes.toNat lay.size ty oldVal then
              (.fault .unsupported, .none, st1)
            else
              let oldTv := tbReadValTags aid p.offsetBytes.toNat ty oldVal st1.memTags
              let cleared := tbClearMemTagsRange aid p.offsetBytes.toNat lay.size st1.memTags
              let tags2 := tbRecordValTags aid p.offsetBytes.toNat ty srcVal tSrc cleared
              (.ok oldVal mem2, oldTv, { st1 with mem := mem2, memTags := tags2 })
  -- "Ok(v) => ControlFlow::Continue(v)," preserves every handle
  -- and nested view. "Err(e) => ControlFlow::Break(Err(e))," adds one
  -- single-field variant around the original Err. FromResidual moves
  -- that Err through "Err(e) => Err(From::from(e))," with unchanged
  -- error type. Preserve the active value's tag tree in both calls.
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/core/src/result.rs:2177-2195.
  | .resultMapSome, [(ty, v)], [t0] =>
    match tbBeginTransientSliceCall tmeta recvFacts st ty v t0 vtables with
    | .error k => (.fault k, .none, st)
    | .ok (fid, st1, tag) =>
      tbEndTransientSliceCall fid (
        match execCoreCallOpWithMemOutcome st1.mem op args dstTy with
        | .fault k => (.fault k, .none, st1)
        | .panicked => (.fault .unsupported, .none, st1)
        | .ok (.adtVal 0 fs) m =>
          reborrowRes st1 (.adtVal 0 fs) m (.some (.seq [tag]))
        | .ok result m => reborrowRes st1 result m tag)
  | .tryBranchResult ok err, [(.adtEnum l vs, v)], [t0] =>
    if !tbTaggedResultBranch ok err then
      if tyHasRefV2 dstTy || tyHasRawPtrTb dstTy then (.fault .unsupported, .none, st)
      else execPure .none
    else if !isOwnedDataTyV2 err || tyHasRawPtrTb dstTy then
      (.fault .unsupported, .none, st)
    else match tbBeginTransientSliceCall tmeta recvFacts st (.adtEnum l vs) v t0 vtables with
      | .error k => (.fault k, .none, st)
      | .ok (fid, st1, inputTag) =>
        tbEndTransientSliceCall fid (
          match (if hasUnfollowedRefsTb ok then
              tryBranchUnfollowedTb st1.mem ok err l vs v dstTy
            else execCoreCallOpWithMemOutcome st1.mem op args dstTy) with
          | .fault k => (.fault k, .none, st1)
          | .panicked => (.fault .unsupported, .none, st1)
          | .ok (.adtVal 0 fields) m =>
            -- Only the sequential model has a contract for such a payload.
            if valueOnlySequentialV2 ok then (.fault .unsupported, .none, st1)
            else reborrowRes st1 (.adtVal 0 fields) m inputTag
          | .ok result m => reborrowRes st1 result m (.some (.seq [inputTag])))
  | .fromResidualResult _ err, [(ty, v)], [t0] =>
    if !isBufferOwnerTb err then
      if tyHasRefV2 err || tyHasRawPtrTb err then (.fault .unsupported, .none, st)
      else execPure .none
    else if !isOwnedDataTyV2 err || tyHasRawPtrTb err then
      (.fault .unsupported, .none, st)
    else match tbBeginTransientSliceCall tmeta recvFacts st ty v t0 vtables with
      | .error k => (.fault k, .none, st)
      | .ok (fid, st1, inputTag) =>
        tbEndTransientSliceCall fid (
          match execCoreCallOpWithMemOutcome st1.mem op args dstTy with
          | .fault k => (.fault k, .none, st1)
          | .panicked => (.fault .unsupported, .none, st1)
          | .ok result m => reborrowRes st1 result m inputTag)
  -- Preserve the shared loan when ? takes the Some arm of a checked
  -- subslice. Both Some and Continue wrap a one-field payload.
  -- "Some(v) => ControlFlow::Continue(v),"
  -- "None => ControlFlow::Break(None),"
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/core/src/option.rs:2779-2784.
  | .tryBranchOption (.ref .shared (.slice (.int _ _))),
      [(.adtEnum l vs, v)], [t0] =>
    match tbBeginTransientSliceCall tmeta recvFacts st (.adtEnum l vs) v t0 vtables with
    | .error k => (.fault k, .none, st)
    | .ok (fid, st1, inputTag) =>
      tbEndTransientSliceCall fid (
        match execCoreCallOpWithMemOutcome st1.mem op args dstTy with
        | .fault k => (.fault k, .none, st1)
        | .panicked => (.fault .unsupported, .none, st1)
        | .ok (.adtVal 0 fields) mem2 => reborrowRes st1 (.adtVal 0 fields) mem2 inputTag
        | .ok result mem2 => (.ok result mem2, .none, st1))
  -- The owned array conversion reads through the protected slice on
  -- length equality. See execSliceToArrayCall for the pinned TryFrom impl.
  | .arrayTryFromSlice (.int w s) n,
      [(.ref .shared (.slice elem), .slicePtr p len)], [t0] =>
    if !MirTy.beq elem (.int w s) then (.fault .unsupported, .none, st)
    else runSlice .shared .shared (.slice elem) (.slicePtr p len) t0 fun st1 tag =>
      let readSt : Except FaultKind StateTb :=
        if Nat.beq len.toNat n && !Nat.beq n 0 then
          tbReadIntegerBytes st1 p tag (n * w.byteSize)
        else .ok st1
      match readSt with
      | .error k => (.fault k, .none, st1)
      | .ok st2 => (execSliceToArrayCall st2.mem op args dstTy, .none, st2)
  -- "matches!(*self, Ok(_))" and "!self.is_ok()"
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/core/src/result.rs:593-595,646-648.
  -- Keep the shared receiver protected during the discriminant read.
  -- Validate the receiver under the Tree Borrows pointee rules, then
  -- read the same tag bytes as MIR Discriminant. A payload containing
  -- a reference may supply a niche. The query never moves its loan.
  | .resultIsOk ok err, [(.ref .shared (.adtEnum l vs), .ptr p)], [t0]
  | .resultIsErr ok err, [(.ref .shared (.adtEnum l vs), .ptr p)], [t0] =>
    let ty := MirTy.adtEnum l vs
    if !adtResultShapeV2 ok err vs || !natListBeq l.discriminants [0, 1] ||
        !MirTy.beq dstTy .bool ||
        (refOnlySequentialV2 (.ref .shared ty) && !isTbOnlyPointeeTy .shared ty) then
      (.fault .unsupported, .none, st)
    else match refValidInMemTb st.mem .shared ty (.ptr p) recvFacts Option.none vtables with
    | .error k => (.fault k, .none, st)
    | .ok () => runSlice .shared .shared ty (.ptr p) t0 fun st1 tag =>
      match p.allocId with
      | Option.none => (.fault .unsupported, .none, st1)
      | Option.some id =>
        match tbReadMemDiscriminant st1 id p.offsetBytes.toNat (tbExtractPtrTag? tag)
            ty (.int l.discrWidth l.discrSigned) with
        | .error k => (.fault k, .none, st1)
        | .ok (.scalar v, st2) =>
          let index := match op with | .resultIsOk _ _ => 0 | _ => 1
          (.ok (.bool (Nat.beq v.bits.toNat index)) st2.mem, .none, st2)
        | .ok _ => (.fault .unsupported, .none, st1)
  -- The same discriminant test works for the primitive Option model.
  -- "matches!(*self, Some(_))" and "!self.is_some()"
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/core/src/option.rs:632-634,681-683.
  -- Keep the receiver loan over the whole Option. Reading a primitive
  -- discriminant only consumes its tag, even with an inactive payload.
  -- "self.read_immediate(&self.project_field(op, tag_field)?)?"
  -- compiler/rustc_const_eval/src/interpret/discriminant.rs:95-100,
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1.
  | .optionIsSome inner, [(.ref inMut optTy, .ptr p)], [t0]
  | .optionIsNone inner, [(.ref inMut optTy, .ptr p)], [t0] =>
    let valid := match optTy with
      | .adtEnum _ vs => adtOptionShapeV2 inner vs
      | .option (.int .isize false) => MirTy.beq inner (.int .isize false)
      | .option (.vec (.int .i8 false)) => MirTy.beq inner (.vec (.int .i8 false))
      | .option ty => isPendingInsert ty && MirTy.beq ty inner
      | _ => false
    if !valid || !MirTy.beq dstTy .bool then
      (.fault .unsupported, .none, st)
    else
      match layoutOfTyV2 optTy with
      | Option.none => (.fault .unsupported, .none, st)
      | Option.some lay =>
        runSlice .shared inMut optTy (.ptr p) t0 fun st1 selfTag =>
          let stReadRes : Except FaultKind StateTb :=
            if Nat.beq lay.size 0 then .ok st1
            else if MirTy.beq optTy (.option (.int .isize false)) ||
                MirTy.beq optTy (.option (.vec (.int .i8 false))) then
              tbReadIntegerBytes st1 p selfTag IntWidth.isize.byteSize
            else
              tbAccessMem st1 p.allocId (tbExtractPtrTag? selfTag)
                p.offsetBytes.toNat lay.size .read
          match stReadRes with
          | .error k => (.fault k, .none, st1)
          | .ok st2 =>
            -- Only the sequential model has a contract for such a pointee.
            if refOnlySequentialV2 (.ref .shared optTy) then
              (.fault .unsupported, .none, st2)
            else match execCoreCallOpWithMemOutcome st2.mem op args dstTy with
            | .fault k => (.fault k, .none, st2)
            | .panicked => (.panicked, .none, st2)
            | .ok resVal mem2 => (.ok resVal mem2, .none, { st2 with mem := mem2 })
  | .optionTake inner, [(.ref .mut optTy, .ptr p)], [t0] =>
    let empty : Option Val := match optTy with
      | .option ty =>
        if MirTy.beq ty (.vec (.int .i8 false)) &&
            MirTy.beq optTy (.option inner) then Option.some (.optionVal Option.none)
        else Option.none
      | .adtEnum _ vs =>
        if !adtOptionShapeV2 inner vs || (layoutOfTyV2 (.option inner)).isSome ||
            (tyHasRefV2 optTy && !(isPathPosition inner || isLeafRun inner)) then Option.none
        else Option.some (.adtVal 0 (.tuple []))
      | _ => Option.none
    if !MirTy.beq dstTy optTy then (.fault .unsupported, .none, st)
    else
      match empty, layoutOfTyV2 optTy, p.allocId with
      | Option.none, _, _ | _, Option.none, _ => (.fault .unsupported, .none, st)
      | Option.some _, Option.some _, Option.none => execPure .none
      | Option.some noneVal, Option.some lay, Option.some aid =>
        runSlice .mut .mut optTy (.ptr p) t0 fun st1 selfTag =>
          let stWriteRes : Except FaultKind StateTb :=
            if Nat.beq lay.size 0 then .ok st1
            else
              tbAccessMem st1 (Option.some aid) (tbExtractPtrTag? selfTag)
                p.offsetBytes.toNat lay.size .write
          match stWriteRes with
          | .error k => (.fault k, .none, st1)
          | .ok st2 =>
            match execMemReplace st2.mem optTy p noneVal with
            | .error k => (.fault k, .none, st2)
            | .ok (oldVal, mem2) =>
              if !tbCheckMemProvOk st2.mem aid p.offsetBytes.toNat lay.size optTy oldVal then
                (.fault .unsupported, .none, st2)
              else
                let oldTv := tbReadValTags aid p.offsetBytes.toNat optTy oldVal st2.memTags
                let cleared := tbClearMemTagsRange aid p.offsetBytes.toNat lay.size st2.memTags
                let tags2 := tbRecordValTags aid p.offsetBytes.toNat optTy noneVal .none cleared
                (.ok oldVal mem2, oldTv, { st2 with mem := mem2, memTags := tags2 })
  | .optionUnwrap inner, [(.option inInner, .optionVal value)], [t0] =>
    -- "None => unwrap_failed()," (see tbUnwrapSome for the source).
    if !MirTy.beq inner inInner || !MirTy.beq inner dstTy then
      (.fault .unsupported, .none, st)
    else match value with
      | Option.none => (.panicked, .none, st)
      | Option.some v =>
        if !tyHasRefV2 inner && !tyHasRawPtrTb inner then
          tbUnwrapSome tmeta dstId vtables st inner v .none
        else match t0 with
        | .some tag => tbUnwrapSome tmeta dstId vtables st inner v tag
        | _ => (.fault .unsupported, .none, st)
  | .optionUnwrap inner, [(.adtEnum _ vs, .adtVal i p)], [t0] =>
    if !adtOptionShapeV2 inner vs || !MirTy.beq inner dstTy ||
        optionTyIsNativeV2 inner then
      (.fault .unsupported, .none, st)
    else match i, p with
      | 0, .tuple [] => (.panicked, .none, st)
      | 1, .tuple [v] =>
        match tbUnwrapAdtOptionTag inner t0 with
        | .error k => (.fault k, .none, st)
        | .ok tag => tbUnwrapSome tmeta dstId vtables st inner v tag
      | _, _ => (.fault .undefined, .none, st)
  | .ptrCopyNonoverlapping _ elem,
      [(.rawPtr _ _, .ptr srcPtr), (.rawPtr .mut _, .ptr dstPtr),
       (.int .isize false, .scalar countSv)], tSrc :: tDst :: _ =>
    execPtrCopyTb st op elem srcPtr dstPtr tSrc tDst
      (truncateBits .isize countSv.bits).toNat args dstTy
  | .ptrCopyFromNonoverlapping elem,
      [(.rawPtr .mut _, .ptr dstPtr), (.rawPtr .shared _, .ptr srcPtr),
       (.int .isize false, .scalar countSv)], tDst :: tSrc :: _ =>
    execPtrCopyTb st op elem srcPtr dstPtr tSrc tDst
      (truncateBits .isize countSv.bits).toNat args dstTy
  | .unsafeCellNew inner, [(argTy, argVal)], t0 :: _ =>
    if !MirTy.beq argTy inner || !tbTransparent1WrapperOk dstTy inner ||
        !checkValV2 argVal inner then
      (.fault .unsupported, .none, st)
    else (.ok (.tuple [argVal]) st.mem, .seq [t0], st)
  | .unsafeCellGet inner, [(.ref .shared wrapperTy, .ptr p)], t0 :: _ =>
    if !tbTransparent1WrapperOk wrapperTy inner ||
        !MirTy.beq dstTy (.rawPtr .mut inner) then
      (.fault .unsupported, .none, st)
    else runCell .shared wrapperTy inner p t0 fun st1 selfTag _ =>
      (.ok (.ptr p) st1.mem, selfTag, st1)
  | .unsafeCellRawGet inner, [(.rawPtr .shared wrapperTy, .ptr p)], t0 :: _ =>
    if !tbTransparent1WrapperOk wrapperTy inner ||
        !MirTy.beq dstTy (.rawPtr .mut inner) then
      (.fault .unsupported, .none, st)
    else (.ok (.ptr p) st.mem, t0, st)
  | .unsafeCellGetMut inner, [(.ref .mut wrapperTy, .ptr p)], t0 :: _ =>
    if !tbTransparent1WrapperOk wrapperTy inner ||
        !MirTy.beq dstTy (.ref .mut inner) then
      (.fault .unsupported, .none, st)
    else runCell .mut wrapperTy inner p t0 fun st1 selfTag _ =>
      reborrowRes st1 (.ptr p) st1.mem selfTag
  | .unsafeCellIntoInner inner, [(wrapperTy, .tuple [v])], t0 :: _ =>
    if !tbTransparent1WrapperOk wrapperTy inner || !MirTy.beq dstTy inner ||
        !checkValV2 v inner then
      (.fault .unsupported, .none, st)
    else match tbUnwrap1Tag inner t0 with
      | .error k => (.fault k, .none, st)
      | .ok tv => (.ok v st.mem, tv, st)
  | .cellNew inner, [(argTy, argVal)], t0 :: _ =>
    if !MirTy.beq argTy inner || !tbTransparent2WrapperOk dstTy inner ||
        !checkValV2 argVal inner then
      (.fault .unsupported, .none, st)
    else (.ok (.tuple [.tuple [argVal]]) st.mem, .seq [.seq [t0]], st)
  | .cellAsPtr inner, [(.ref .shared wrapperTy, .ptr p)], t0 :: _ =>
    if !tbTransparent2WrapperOk wrapperTy inner ||
        !MirTy.beq dstTy (.rawPtr .mut inner) then
      (.fault .unsupported, .none, st)
    else runCell .shared wrapperTy inner p t0 fun st1 selfTag _ =>
      (.ok (.ptr p) st1.mem, selfTag, st1)
  | .cellGetMut inner, [(.ref .mut wrapperTy, .ptr p)], t0 :: _ =>
    if !tbTransparent2WrapperOk wrapperTy inner ||
        !MirTy.beq dstTy (.ref .mut inner) then
      (.fault .unsupported, .none, st)
    else runCell .mut wrapperTy inner p t0 fun st1 selfTag _ =>
      reborrowRes st1 (.ptr p) st1.mem selfTag
  | .cellIntoInner inner, [(wrapperTy, .tuple [.tuple [v]])], t0 :: _ =>
    if !tbTransparent2WrapperOk wrapperTy inner || !MirTy.beq dstTy inner ||
        !checkValV2 v inner then
      (.fault .unsupported, .none, st)
    else match tbUnwrap2Tag inner t0 with
      | .error k => (.fault k, .none, st)
      | .ok tv => (.ok v st.mem, tv, st)
  | .cellGet inner, [(.ref .shared wrapperTy, .ptr p)], t0 :: _ =>
    if !tbTransparent2WrapperOk wrapperTy inner || !MirTy.beq dstTy inner ||
        tyHasRefV2 inner || tyHasHeapHandleV2 inner then
      (.fault .unsupported, .none, st)
    else runCell .shared wrapperTy inner p t0 fun st1 selfTag lay =>
      match tbCellReadVal st1 inner p selfTag lay with
      | .error k => (.fault k, .none, st1)
      | .ok (v, tv, st2) => (.ok v st2.mem, tv, st2)
  | .cellSet inner, [(.ref .shared wrapperTy, .ptr p), (valTy, newVal)], t0 :: tVal :: _ =>
    if !tbTransparent2WrapperOk wrapperTy inner || !MirTy.beq valTy inner ||
        !MirTy.beq dstTy .unit || tyHasRefV2 inner || tyHasHeapHandleV2 inner then
      (.fault .unsupported, .none, st)
    else runCell .shared wrapperTy inner p t0 fun st1 selfTag lay =>
      match tbCellReadVal st1 inner p selfTag lay with
      | .error k => (.fault k, .none, st1)
      | .ok (_, _, st2) =>
        match tbCellWriteVal st2 inner p selfTag lay newVal tVal with
        | .error k => (.fault k, .none, st2)
        | .ok st3 => (.ok .unit st3.mem, .none, st3)
  | .cellReplace inner, [(.ref .shared wrapperTy, .ptr p), (valTy, newVal)], t0 :: tVal :: _ =>
    if !tbTransparent2WrapperOk wrapperTy inner || !MirTy.beq valTy inner ||
        !MirTy.beq dstTy inner || tyHasRefV2 inner || tyHasHeapHandleV2 inner then
      (.fault .unsupported, .none, st)
    else runCell .shared wrapperTy inner p t0 fun st1 selfTag lay =>
      match tbCellReadVal st1 inner p selfTag lay with
      | .error k => (.fault k, .none, st1)
      | .ok (oldVal, oldTv, st2) =>
        match tbCellWriteVal st2 inner p selfTag lay newVal tVal with
        | .error k => (.fault k, .none, st2)
        | .ok st3 => (.ok oldVal st3.mem, oldTv, st3)
  -- `MaybeUninit::<T>::{as_ptr, as_mut_ptr}` return `self`'s address with
  -- the transient `FnEntry` retag of `self` (neither method carries
  -- `#[rustc_no_writable]`).
  | .maybeUninitAsPtr _, [(.ref .shared muTy, .ptr p)], t0 :: _ =>
    runSlice .shared .shared muTy (.ptr p) t0 fun st1 selfTag =>
      match execCoreCallOp st1.mem op args dstTy with
      | .error k => (.fault k, .none, st1)
      | .ok resV => (.ok resV st1.mem, selfTag, st1)
  | .maybeUninitAsMutPtr _, [(.ref .mut muTy, .ptr p)], t0 :: _ =>
    runSlice .mut .mut muTy (.ptr p) t0 fun st1 selfTag =>
      match execCoreCallOp st1.mem op args dstTy with
      | .error k => (.fault k, .none, st1)
      | .ok resV => (.ok resV st1.mem, selfTag, st1)
  | .maybeUninitAssumeInitRef _, [(.ref .shared muTy, .ptr p)], t0 :: _ =>
    runSlice .shared .shared muTy (.ptr p) t0 fun st1 selfTag =>
      match execCoreCallOp st1.mem op args dstTy with
      | .error k => (.fault k, .none, st1)
      | .ok resV => reborrowRes st1 resV st1.mem selfTag
  | .maybeUninitAssumeInitMut _, [(.ref .mut muTy, .ptr p)], t0 :: _ =>
    runSlice .mut .mut muTy (.ptr p) t0 fun st1 selfTag =>
      match execCoreCallOp st1.mem op args dstTy with
      | .error k => (.fault k, .none, st1)
      | .ok resV => reborrowRes st1 resV st1.mem selfTag
  -- `assume_init_read` reads `T` through `self.as_ptr()`, a Tree Borrows
  -- read access with `self`'s retagged tag. A pointer-free `T` carries no
  -- tags.
  | .maybeUninitAssumeInitRead ty, [(.ref .shared muTy, .ptr p)], t0 :: _ =>
    runSlice .shared .shared muTy (.ptr p) t0 fun st1 selfTag =>
      match execCoreCallOp st1.mem op args dstTy with
      | .error k => (.fault k, .none, st1)
      | .ok resV =>
        match p.allocId, layoutOfTyV2 ty with
        | Option.none, _ => (.ok resV st1.mem, .none, st1)
        | Option.some _, Option.none => (.fault .unsupported, .none, st1)
        | Option.some aid, Option.some lay =>
          match tbAccessMem st1 (Option.some aid) (tbExtractPtrTag? selfTag)
              p.offsetBytes.toNat lay.size .read with
          | .error k => (.fault k, .none, st1)
          | .ok st2 => (.ok resV st2.mem, .none, st2)
  -- `write` stores through `self` (a Tree Borrows write access with
  -- `self`'s retagged tag), clears the overwritten tags, and returns
  -- `&mut T` reborrowed from `self`.
  | .maybeUninitWrite ty, [(.ref .mut muTy, .ptr p), _], t0 :: _ =>
    runSlice .mut .mut muTy (.ptr p) t0 fun st1 selfTag =>
      match layoutOfTyV2 ty with
      | Option.none => (.fault .unsupported, .none, st1)
      | Option.some lay =>
        let accessed : Except FaultKind StateTb :=
          match p.allocId with
          | Option.none => .ok st1
          | Option.some aid =>
            tbAccessMem st1 (Option.some aid) (tbExtractPtrTag? selfTag)
              p.offsetBytes.toNat lay.size .write
        match accessed with
        | .error k => (.fault k, .none, st1)
        | .ok st2 =>
          match execCoreCallOpWithMemOutcome st2.mem op args dstTy with
          | .fault k => (.fault k, .none, st2)
          | .panicked => (.panicked, .none, st2)
          | .ok resV mem2 =>
            let tags2 :=
              match p.allocId with
              | Option.some aid =>
                tbClearMemTagsRange aid p.offsetBytes.toNat lay.size st2.memTags
              | Option.none => st2.memTags
            reborrowRes { st2 with memTags := tags2 } resV mem2 selfTag
  | .ptrRead _ _, _, _
  | .ptrReadUnaligned _ _, _, _
  | .ptrWrite _, _, _
  | .ptrWriteUnaligned _, _, _
  | .x86 .mm512MaskzLoaduEpi8, _, _
  | .x86 .mm512MaskStoreuEpi8, _, _ => execRawAccessTb st op args argTags dstTy
  | .ptrAdd _ _, _, t0 :: _
  | .ptrOffset _ _, _, t0 :: _
  | .ptrSub _ _, _, t0 :: _
  | .ptrByteOffset _ _, _, t0 :: _
  | .ptrByteAdd _ _, _, t0 :: _
  | .ptrByteSub _ _, _, t0 :: _
  | .ptrSliceFromRawParts _ _, _, t0 :: _
  | .ptrCast _, _, t0 :: _
  | .nonNullNewUnchecked _, _, t0 :: _ => execPure t0
  | .ptrWrappingOffset _ _, _, t0 :: _
  | .ptrWrappingAdd _ _, _, t0 :: _
  | .ptrWrappingSub _ _, _, t0 :: _
  | .ptrWrappingByteOffset _ _, _, t0 :: _
  | .ptrWrappingByteAdd _ _, _, t0 :: _
  | .ptrWrappingByteSub _ _, _, t0 :: _ =>
    if st.run.fnPtrs && movesFnAddressTb args then
      (.fault .unsupported, .none, st)
    else execPure t0
  | .ptrNull _ _, _, _ => execPure (.ptrTag Option.none)
  | .ptrIsNull _ _, _, _
  | .ptrIsAligned _ _, _, _ => execPure .none
  | .defaultVal (.vec _), [], [] => execPure (.ptrTag Option.none)
  | .defaultVal (.struct_ _ _), [], [] => execPure (.seq [.ptrTag Option.none, .none])
  -- batchDefaultV2 admits only None here. Its inactive payload
  -- can own buffers, but no pointer or tag is live in that variant.
  -- Use the same tag tree as an empty aggregateAdtEnum or Option.
  | .defaultVal (.adtEnum _ _), [], [] => execPure (.some (.seq []))
  | .defaultVal (.option _), [], [] => execPure .none
  | .defaultVal _, _, _ =>
    if !tyHasRefV2 dstTy && !tyHasRawPtrTb dstTy then execPure .none
    else (.fault .unsupported, .none, st)
  | .memSizeOf ty, _, _ =>
    if sizeOnlySequentialV2 ty then (.fault .unsupported, .none, st)
    else execPure .none
  | _, _, _ =>
    if isPureValueCoreCallOpTb op && !tyHasRefV2 dstTy && !tyHasRawPtrTb dstTy then
      execPure .none
    else (.fault .unsupported, .none, st)

end Trusted.MirSemantics

end
