-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_ast
module
prelude
public import Init.NotationExtra
public import Init.Data.BitVec.BasicAux
public import Trusted.MirAst.Types
public import Trusted.MirAst.Places
public import Trusted.MirAst.Rvalues
public import Trusted.MirAst.X86

@[expose] public section

namespace Trusted.MirAst

/-!
# MIR Terminators (`Trusted.MirAst.Terminators`)

Control-flow terminators, switch targets, unwind actions, and assertion kinds
for captured `Runtime(PostCleanup)` MIR.
-/

/-- Branch table for `TerminatorKind.switchInt`
(`rustc_middle::mir::SwitchTargets` in
`compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "pub struct SwitchTargets {
>     pub(super) values: SmallVec<[Pu128; 1]>,
>     pub(super) targets: SmallVec<[BasicBlock; 2]>,
> }"

Represented explicitly as `branches : List (BitVec 128 × BasicBlockId)` paired
with the fallback target `otherwise : BasicBlockId` (matching the comment in
`syntax.rs`: `normal: SmallVec<[(Pu128, BasicBlock); 1]>, otherwise:
BasicBlock`). -/
structure SwitchTargets where
  branches : List (BitVec 128 × BasicBlockId)
  otherwise : BasicBlockId

/-- Unwind continuation action on panicking terminators
(`rustc_middle::mir::UnwindAction` in
`compiler/rustc_middle/src/mir/syntax.rs:1030-1044`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub enum UnwindAction {
>     /// No action is to be taken. Continue unwinding.
>     ...
>     Continue,
>     /// Triggers undefined behavior if unwind happens.
>     Unreachable,
>     /// Terminates the execution if unwind happens.
>     ...
>     Terminate(UnwindTerminateReason),
>     /// Cleanups to be done.
>     Cleanup(BasicBlock),
> }"

Constructor correspondence: `.continue_`, `.unreachable`, `.terminate`, and
`.cleanup` correspond 1:1 to `Continue`, `Unreachable`, `Terminate(_)`, and
`Cleanup(_)`. Capture drops the `UnwindTerminateReason`, which only selects the
panic message. Under `--panic abort`, where no panic unwinds, capture maps
`Cleanup(_)` to `.unreachable`.

Profile v1 fails closed as `.fault .unsupported` on every failing `Assert`
terminator. In Profile v2, these are panics unless the crate has its own
`#[panic_handler]`: eligible non-optional failed `Assert`s, failed optional
overflow `Assert`s when `overflowChecks = true`, diverging `core::panicking::*`
calls, and safe panics of admitted `core`/`alloc` contracts
(`execCoreCallOpWithMemOutcome` returning `.panicked`). Under `--panic abort`,
they step to `.done (.aborted _)`. Under `--panic unwind`, they do what this
action says (`evalUnwindPanicV2`). Every other panic path
(including `AssertKind.misalignedPtrDeref` and `AssertKind.nullPtrDeref`, which
are defined nounwind panics) faults with `.unsupported` (never `.undefined`). -/
inductive UnwindAction where
  | continue_
  | unreachable
  | terminate
  | cleanup (block : BasicBlockId)

/-- Built-in MIR `Assert` condition kind (`rustc_middle::mir::AssertKind` in
`compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "pub enum AssertKind<O> {
>     BoundsCheck { len: O, index: O },
>     Overflow(BinOp, O, O),
>     OverflowNeg(O),
>     DivisionByZero(O),
>     RemainderByZero(O),
>     ResumedAfterReturn(CoroutineKind),
>     ResumedAfterPanic(CoroutineKind),
>     ResumedAfterDrop(CoroutineKind),
>     MisalignedPointerDereference { required: O, found: O },
>     NullPointerDereference,
>     NullReferenceConstructed,
>     InvalidEnumConstruction(O),
> }"

Constructor correspondence:
- `.overflow op` corresponds to `AssertKind::Overflow(op, _, _)`.
- `.overflowNeg` corresponds to `AssertKind::OverflowNeg(_)`.
- `.divByZero` corresponds to `AssertKind::DivisionByZero(_)`.
- `.remByZero` corresponds to `AssertKind::RemainderByZero(_)`.
- `.boundsCheck` corresponds to `AssertKind::BoundsCheck { .. }`.
- `.misalignedPtrDeref` corresponds to
  `AssertKind::MisalignedPointerDereference { .. }`.
- `.nullPtrDeref` corresponds to `AssertKind::NullPointerDereference`.
- `.unsupported` represents all other `AssertKind` variants
  (`ResumedAfterReturn`, `ResumedAfterPanic`, `ResumedAfterDrop`,
  `NullReferenceConstructed`, and `InvalidEnumConstruction`), as well as
  `AssertKind::Overflow(BinOp::Cmp, _, _)` whose `BinOp` lowers to
  `.unsupported`. -/
inductive AssertKind where
  | overflow (op : BinOp)
  | overflowNeg
  | divByZero
  | remByZero
  | boundsCheck
  | misalignedPtrDeref
  | nullPtrDeref
  | unsupported

/-- Operations on the iterators whose state is private to their contracts, other
than those that `CoreCallOp` lists (`Trusted.MirSemantics.execIteratorOp`):
- `.sizeHint` is `Iterator::size_hint` of any of them.
- `.sliceNextBack` and `.sliceNth` are `DoubleEndedIterator::next_back` and
  `Iterator::nth` of `core::slice::Iter` and `IterMut`.
- `.arrayIntoIter` is `<[T; N] as IntoIterator>::into_iter`, and `.arrayNext`
  is `Iterator::next` of the `core::array::IntoIter` that it returns.
- `.vecIntoIter` is `<Vec<T> as IntoIterator>::into_iter`, and `.vecNext` is
  `Iterator::next` of the `alloc::vec::IntoIter` that it returns.
- `.vecDrain` is `Vec::drain` with a `Range<usize>`, and `.drainNext` and
  `.drainDrop` are `Iterator::next` and `Drop::drop` of the `alloc::vec::Drain`
  that it returns. -/
inductive IteratorOp where
  | sizeHint
  | sliceNextBack
  | sliceNth
  | arrayIntoIter
  | arrayNext
  | vecIntoIter
  | vecNext
  | vecDrain
  | drainNext
  | drainDrop

/-! ## Families of `CoreCallOp`

The number of constructors with fields is limited (see the end of `CoreCallOp`).
New operations therefore go into a family, which takes one constructor of
`CoreCallOp`. In this section, every `library/` citation is `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`. -/

/-- Trait methods whose impl for `ty` is structural: it handles a value part by
part and calls no hand-written impl of the captured crate. Capture checks this
through every part before it emits one of these
(`Trusted.MirSemantics.StructuralContracts`).
- `.clone ty copies` is `<ty as Clone>::clone`. `copies` says how the library
  clones the elements of the buffers in the value: by copying their bytes, or
  one by one (`Trusted.MirSemantics.clonesBytesV2`).
- `.eq ty isNe` is `<ty as PartialEq>::eq`, or `ne` if `isNe`.
- `.cmp ty` is `<ty as Ord>::cmp`.

The arguments of the last two are `&ty`, or `&&ty` if the impl for `&ty`
forwards to the one for `ty`. -/
inductive StructuralOp where
  | clone (ty : MirTy) (copies : Bool)
  | eq (ty : MirTy) (isNe : Bool)
  | cmp (ty : MirTy)

/-- The types that a `StructuralOp` names. -/
noncomputable def StructuralOp.types : StructuralOp → List MirTy
  | .clone ty _ | .eq ty _ | .cmp ty => [ty]

/-- Operations on the elements of a slice
(`Trusted.MirSemantics.SliceContracts`).
- `.swap elem` and `.reverse elem` are `<[elem]>::swap` and `<[elem]>::reverse`
  (`library/core/src/slice/mod.rs:906-918,979-1020`).
- `.binarySearch width signed` is `<[int]>::binary_search`, for the integer
  type `int = .int width signed`
  (`library/core/src/slice/mod.rs:2920-2925`). -/
inductive SliceOp where
  | swap (elem : MirTy)
  | reverse (elem : MirTy)
  | binarySearch (width : IntWidth) (signed : Bool)

/-- The types that a `SliceOp` names. -/
noncomputable def SliceOp.types : SliceOp → List MirTy
  | .swap elem | .reverse elem => [elem]
  | .binarySearch _ _ => []

/-- Operations of `alloc::collections::BTreeSet<elem>`
(`library/alloc/src/collections/btree/set.rs`), each the method of the same
name with `Q = elem` for `contains`. They model what the documentation of the
set promises, over a stand-in representation
(`Trusted.MirSemantics.CollectionContracts`). -/
inductive BTreeSetOp where
  | new (elem : MirTy)
  | len (elem : MirTy)
  | contains (elem : MirTy)
  | insert (elem : MirTy)

/-- The types that a `BTreeSetOp` names. -/
noncomputable def BTreeSetOp.types : BTreeSetOp → List MirTy
  | .new elem | .len elem | .contains elem | .insert elem => [elem]

/-- Operations that clone, move, or drop the elements of a `Vec`
(`Trusted.MirSemantics.VecContracts`).
- `.isEmpty`, `.clear`, `.truncate`, `.pop`, `.insert`, `.remove`, and
  `.swapRemove` are the methods of the same names of `Vec<T>`
  (`library/alloc/src/vec/mod.rs`). `T` is read from the receiver argument.
- `.pushDrop` is `Vec::<T>::push` for a `T` whose drop glue the model does not
  run, such as one with a `Drop` impl. `MirTy` does not record this, so capture
  has to say it. For any other `T`, `push` is `CoreCallOp.vecPush` or
  `CoreCallOp.vecPushPath`.
- `.extendVec` is `<Vec<T> as Extend<&T>>::extend::<&Vec<T>>`.
- `.indexRange mutability` indexes a `Vec<T>` by a range, whose kind is read
  from the index argument. Capture has `CoreCallOp.vecIndexFull` instead for
  `[..]` through a `&Vec<u8>`.
- `.fromElem elem copies zeroes` is `alloc::vec::from_elem::<elem>`, which
  `vec![x; n]` expands to. `copies` is as in `StructuralOp.clone`, for the
  buffers in `x`. `zeroes` says whether the library fills the new buffer with
  zero bytes if `x` is zero.
- `.fromSlice elem copies` is `<[elem]>::to_vec`, and also
  `<Vec<elem> as From<&[elem]>>::from`, which calls it. `copies` is as in
  `StructuralOp.clone`, and also covers the slice.
- `.memTake ty` is `core::mem::take::<ty>`
  (`library/core/src/mem/mod.rs:849-851`). -/
inductive VecOp where
  | isEmpty
  | clear
  | truncate
  | pop
  | insert
  | pushDrop
  | remove
  | swapRemove
  | extendVec
  | indexRange (mutability : Mutability)
  | fromElem (elem : MirTy) (copies : Bool) (zeroes : Bool)
  | fromSlice (elem : MirTy) (copies : Bool)
  | memTake (ty : MirTy)

/-- The types that a `VecOp` names. -/
noncomputable def VecOp.types : VecOp → List MirTy
  | .fromElem ty _ _ | .fromSlice ty _ | .memTake ty => [ty]
  | .isEmpty | .clear | .truncate | .pop | .insert | .pushDrop | .remove
  | .swapRemove | .extendVec | .indexRange _ => []

/-- The integer vector types `__m128i`, `__m256i`, and `__m512i`. -/
inductive X86Vector where
  | m128i
  | m256i
  | m512i

/-- An intrinsic of `core::arch::x86_64` with the semantics
`Trusted.MirSemantics.execX86OpV2`, which quotes its definition. The name of the
constructor is that of the intrinsic. The first two stand for the `_mm`,
`_mm256`, and `_mm512` intrinsics on a vector type `v`. `imm` is the
monomorphized `const B: i32`.

Intrinsics that do the same as another `CoreCallOp` have no constructor here.
For example, `_mm256_and_si256` is `.simdAnd`, `_mm_loadu_si128` is
`.ptrReadUnaligned`, and `_mm256_setzero_si256` is `.memZeroed`. -/
inductive X86Op where
  | set1Epi8 (v : X86Vector)
  | shuffleEpi8 (v : X86Vector)
  | mm256AndnotSi256
  | mm256CmpeqEpi8
  | mm512BroadcastI32x4
  | mm512MaskzMovEpi8
  | mm512Gf2p8affineEpi64Epi8 (imm : Nat)
  | mm512MaskzLoaduEpi8
  | mm512MaskStoreuEpi8
  | bextr2U32

/-- Closed set of modeled sysroot calls shared by Profile v2 and Tree
Borrows (`TerminatorKind.coreCall`). Each profile admits its own subset.
Capture checks the direct `FnDef` against the pinned `core` or `alloc`
definition and the supported instantiation. See `extract/calls.rs` and its
returning call handlers in `trusted/rustc-capture/src/extract/calls/`.

- `.sliceLen` is `core::slice::<impl [T]>::len` (`execCoreCallOp`).
- `.sliceAsPtr elem` and `.sliceAsMutPtr elem` are
  `core::slice::<impl [T]>::as_ptr` and `core::slice::<impl [T]>::as_mut_ptr`
  (`library/core/src/slice/mod.rs:722-760`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), stripping slice length metadata
  into a thin `*const T` / `*mut T` preserving provenance (with
  `#[rustc_no_writable]` on `as_mut_ptr` under Tree Borrows).
- `.sliceFromRawParts elem` and `.sliceFromRawPartsMut elem` are
  `core::slice::from_raw_parts` and `core::slice::from_raw_parts_mut`
  (`library/core/src/slice/raw.rs:124-196`, same pin), validating non-null,
  alignment, `len * size_of::<T>() <= isize::MAX`, single live allocation
  bounds, mutability, and initialized valid elements (`refValidInMem`), and
  reborrowing the raw pointer tag into a shared `&[T]` / mutable `&mut [T]`
  under Tree Borrows (`execCoreCallTb`).
- `.sliceGetUncheckedRangeTo`, `.sliceGetUncheckedRangeFrom`,
  `.sliceGetUncheckedRange`, and `.sliceGetUncheckedIndex` are
  `core::slice::<impl [T]>::get_unchecked` with `core::ops::RangeTo<usize>`,
  `RangeFrom<usize>`, `Range<usize>` (over integer slices), and `usize` index
  (over sized ref-free elements and owned data). With a mutable receiver,
  `.sliceGetUncheckedIndex` is `get_unchecked_mut`. No other
  `get_unchecked_mut` is captured.
- `.ptrAdd mutability pointee` is `core::ptr::const_ptr::<impl *const T>::add`
  (`.shared`) or `core::ptr::mut_ptr::<impl *mut T>::add` (`.mut`) with
  `T = pointee` (`ptrAddInMem`).
- `.ptrOffset mutability pointee` and `.ptrSub mutability pointee` are
  `<*const T>::{offset,sub}` (`.shared`) and `<*mut T>::{offset,sub}` (`.mut`)
  with sized `T = pointee` (`ptrOffsetInMem`, `ptrSubInMem`).
- `.ptrWrappingOffset`, `.ptrWrappingAdd`, and `.ptrWrappingSub` are
  `<*const T>::wrapping_{offset,add,sub}` (`.shared`) and
  `<*mut T>::wrapping_{offset,add,sub}` (`.mut`) with sized `T = pointee`
  (`ptrWrappingAdd`, `ptrWrappingSub`), performing modular 64-bit arithmetic
  that preserves provenance and never triggers UB.
- `.ptrByteOffset`, `.ptrByteAdd`, `.ptrByteSub`, `.ptrWrappingByteOffset`,
  `.ptrWrappingByteAdd`, and `.ptrWrappingByteSub` are the byte-stride
  `<*const T>::{byte_*,wrapping_byte_*}` (`.shared`) and
  `<*mut T>::{byte_*,wrapping_byte_*}` (`.mut`) methods (`elemSize = 1`),
  admitting both sized pointees and unsized `[T]` / `str` wide pointers while
  preserving metadata.
- `.usizeUncheckedSub` is `core::num::<impl usize>::unchecked_sub`.
- `.intToLeBytes width signed`, `.intFromLeBytes width signed`,
  `.intToBeBytes width signed`, `.intFromBeBytes width signed`,
  `.intToNeBytes width signed`, and `.intFromNeBytes width signed` are
  `core::num::<impl int>::{to,from}_{le,be,ne}_bytes`
  (`library/core/src/num/{uint_macros,int_macros}.rs`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "Returns the memory representation of this integer as a byte array in
  > little-endian byte order."
  > "Returns the memory representation of this integer as a byte array in
  > big-endian (network) byte order."
  > "Returns the memory representation of this integer as a byte array in
  > native byte order."
- `.intFrom srcWidth srcSigned dstWidth dstSigned` is the lossless integer
  conversion `<$large as core::convert::From<$small>>::from` generated by
  `impl_from!` (`library/core/src/convert/num.rs:72-86`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), with
  `$small = .int srcWidth srcSigned` and `$large = .int dstWidth dstSigned`:

  ```rust
  impl const From<$small> for $large {
      #[doc = concat!("Converts from [`", stringify!($small), "`] to [`", stringify!($large), "`] losslessly.")]
      #[inline(always)]
      fn from(small: $small) -> Self {
          debug_assert!(<$large>::MIN as i128 <= <$small>::MIN as i128);
          debug_assert!(<$small>::MAX as u128 <= <$large>::MAX as u128);
          small as Self
      }
  }
  ```

  Only the pairs the same file instantiates (`convert/num.rs:89-131`) are
  modeled; `Trusted.MirSemantics.intFromPairAdmitted` enumerates them. The
  capture also lowers `<$small as core::convert::Into<$large>>::into` to this
  op, because the blanket impl (`library/core/src/convert/mod.rs:767-780`, same
  commit) only forwards:

  ```rust
  impl<T, U> const Into<U> for T
  where
      U: [const] From<T>,
  {
      /// Calls `U::from(self)`.
      ///
      /// That is, this conversion is whatever the implementation of
      /// <code>[From]&lt;T&gt; for U</code> chooses to do.
      #[inline]
      #[track_caller]
      fn into(self) -> U {
          U::from(self)
      }
  }
  ```
- `.intTryFrom srcWidth srcSigned dstWidth dstSigned` is the checked integer
  conversion `<$target as core::convert::TryFrom<$source>>::try_from` with
  `type Error = TryFromIntError`, generated by the four
  `impl_try_from_*!` macros (`library/core/src/convert/num.rs:247-336`,
  `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), with
  `$source = .int srcWidth srcSigned` and
  `$target = .int dstWidth dstSigned`. The call returns
  `Result<$target, TryFromIntError>`: `Ok` of the converted value when the
  source value is in the range of `$target`, and otherwise `Err` of
  `TryFromIntError(IntErrorKind::NegOverflow)` or
  `TryFromIntError(IntErrorKind::PosOverflow)`
  (`Trusted.MirSemantics.execIntTryFrom`, which quotes the macros). `core`
  implements it for each ordered pair of distinct integer types without a
  lossless `From` impl (`Trusted.MirSemantics.intTryFromPairAdmitted`). The
  capture also lowers `<$source as core::convert::TryInto<$target>>::try_into`
  to this op, because the blanket impl
  (`library/core/src/convert/mod.rs:808-821`, same commit) only forwards:

  ```rust
  // TryFrom implies TryInto
  #[stable(feature = "try_from", since = "1.34.0")]
  #[rustc_const_unstable(feature = "const_convert", issue = "143773")]
  impl<T, U> const TryInto<U> for T
  where
      U: [const] TryFrom<T>,
  {
      type Error = U::Error;

      #[inline]
      fn try_into(self) -> Result<U, U::Error> {
          U::try_from(self)
      }
  }
  ```
- `.resultUnwrap ok err` is `core::result::Result::<ok, err>::unwrap`
  (`library/core/src/result.rs:1224-1235`, same commit), which returns the
  `Ok` value and panics on `Err`
  (`Trusted.MirSemantics.execCoreContractOpOutcome`). The panic message
  formats the error with `<err as fmt::Debug>::fmt`, so the capture admits
  the op only for an error type whose `Debug` impl is a `core` derive on
  plain data (`core::num::TryFromIntError`).
- `.simdSplat ty`, `.simdFromArray ty`, and `.simdToArray ty` are the pure
  value-level portable SIMD constructors and conversions for an admitted
  `MirTy.simd` vector `ty`: `core::intrinsics::simd::simd_splat` /
  `core::simd::Simd::<T, N>::splat` (`library/core/src/intrinsics/simd/mod.rs`
  and `library/portable-simd/crates/core_simd/src/vector.rs`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), `Simd::<T, N>::from_array`, and
  `Simd::<T, N>::to_array`. The same splat models `vdup_n_u32` and
  `vdupq_n_u64` at the same pin in
  `library/stdarch/crates/core_arch/src/arm_shared/neon/generated.rs`
  (12463-12465 and 12715-12717).
  > "uint32x2_t::splat(value)"
  > "uint64x2_t::splat(value)"
- `.x86MulEpu32`, `.x86Set1Epi32`, `.x86SetEpi64`, `.x86SrliEpi64`,
  `.x86SlliEpi64`, and `.x86ShuffleEpi32` carry the packed i64 vector type.
  The last three also carry the monomorphized 8-bit immediate, per
  `static_assert_uimm_bits!(IMM8, 8);` in `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`,
  `library/stdarch/crates/core_arch/src/x86/avx2.rs:2867`. The dispatch
  rules cite the corresponding implementations of the vector widths.
- `.x86 op` is one of the other `core::arch::x86_64` intrinsics (`X86Op`).
- `.neonReinterpretU64U8`, `.neonMovnU64`, `.neonShrnU64 imm`,
  `.neonExtU64 imm`, `.neonShrU64 imm`, `.neonShlU64 imm`, `.neonMullU32`, and
  `.neonMlalU32` are the `core::arch::aarch64` functions
  `vreinterpretq_u64_u8`, `vmovn_u64`, `vshrn_n_u64`, `vextq_u64`,
  `vshrq_n_u64`, `vshlq_n_u64`, `vmull_u32`, and `vmlal_u32`. Each has one
  signature, so no type is carried. `imm` is the monomorphized `const N: i32`.
  Five more operations have fixed signatures. `.neonReinterpretU32U8`,
  `.neonUzp1U32`, `.neonUzp2U32`, `.neonGetLowU32`, and `.neonMlalHighU32`
  model `vreinterpretq_u32_u8`, `vuzp1q_u32`, `vuzp2q_u32`,
  `vget_low_u32`, and `vmlal_high_u32`. `Trusted.MirSemantics.execNeonV2`
  quotes their bodies.
- `.neonLd1 ty` is `vld1q_u8` or `vld1q_u64` with the vector result `ty`, and
  `.neonSt1 ty` is `vst1q_u64` with the vector argument `ty`. The pointer
  argument points to one element of `ty`. See
  `Trusted.MirSemantics.neonPtrCastV2`.
- `.neonDetect` is the runtime detector behind
  `is_aarch64_feature_detected!("neon")`. The macro expands to
  "$(cfg!(target_feature = $target_feature_lit) ||)*
  $crate::detect::__is_feature_detected::$feature()" with the feature
  "asimd: \"neon\"" (`library/std_detect/src/detect/macros.rs:9-10` and
  `library/std_detect/src/detect/arch/aarch64.rs:115`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). The aarch64 target enables
  `neon`, so the call is dead code. Capture refuses one that is not, and
  executing it faults with `.unsupported`.
- `.simdAdd ty`, `.simdSub ty`, `.simdMul ty`, `.simdDiv ty`, `.simdRem ty`,
  `.simdShl ty`, `.simdShr ty`, `.simdAnd ty`, `.simdOr ty`, `.simdXor ty`,
  `.simdEq ty`, `.simdNe ty`, `.simdLt ty`, `.simdLe ty`, `.simdGt ty`, and
  `.simdGe ty` are the lane-wise `core::intrinsics::simd` intrinsics
  `simd_add`, `simd_sub`, `simd_mul`, `simd_div`, `simd_rem`, `simd_shl`,
  `simd_shr`, `simd_and`, `simd_or`, `simd_xor`, `simd_eq`, `simd_ne`,
  `simd_lt`, `simd_le`, `simd_gt`, and `simd_ge` on two operands of the
  admitted `MirTy.simd` vector `ty`
  (`library/core/src/intrinsics/simd/mod.rs:64-134,182-201,279-343`, same
  pin):

  > "For integers, wrapping arithmetic is used."
  > "For integers, `rhs` must not contain any zero elements.
  > Additionally for signed integers, `<int>::MIN / -1` is undefined
  > behavior."
  > "Each element of `rhs` must be less than `<int>::BITS`."
  > "`U` must be a vector of integers with the same number of elements and
  > element size as `T`.
  > Returns `0` for false and `!0` for true."

  `ty` names the operand vector `T`; the comparisons return the integer mask
  vector `U`. See `execSimdLanewiseV2`.
- `.memSizeOf ty` is `core::mem::size_of::<T>()` for sized Profile v2 types
  (`library/core/src/mem/mod.rs:373-375`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`).
- `.memZeroed ty` is `core::mem::zeroed::<T>()` for sized, non-heap-handle
  Profile v2 types (`library/core/src/mem/mod.rs:710-716`, same pin); fails
  closed with `.unsupported` whenever all-zero bytes are invalid for `ty`
  (covering both `rustc`'s `assert_zero_valid` `panic_nounwind` aborts and
  lax-check UB cases).
- `.memSizeOfVal pointee` and `.memAlignOfVal pointee` are
  `core::mem::size_of_val<T: ?Sized>(val: &T)`
  (`library/core/src/mem/mod.rs:401-404`, same pin) and
  `core::mem::align_of_val<T: ?Sized>(val: &T)`
  (`library/core/src/mem/mod.rs:548-551`, same pin), returning dynamic size
  and alignment from `VTableDesc` for `&dyn Trait`, from slice length for
  `&str` and `&[T]` (over sized-no-ref or owned-data elements whose layout
  matches `rustc`), and from `layoutOfTyV2` for sized Profile v2 pointees.
- `.strAsBytes` is `core::str::<impl str>::as_bytes(&self) -> &[u8]`
  (`library/core/src/str/mod.rs:498-501`, same pin).
- `.fmtWriteStr` is `core::fmt::Formatter::<'_>::write_str(&mut self,
  data: &str) -> Result<(), core::fmt::Error>`
  (`library/core/src/fmt/mod.rs:2098-2100`, same pin), modeled as a 3-way
  demonic choice via `ValidChoiceV2` (`Ok(())`, `Err(core::fmt::Error)`, or
  underlying `<dyn core::fmt::Write>::write_str` panic/abort) after validating
  `&mut Formatter` and `&str`.
- `.ptrCast mutability` is `core::ptr::const_ptr::<impl *const T>::cast::<U>`
  (`.shared`, `library/core/src/ptr/const_ptr.rs:48-50`, same pin) or
  `core::ptr::mut_ptr::<impl *mut T>::cast::<U>` (`.mut`,
  `library/core/src/ptr/mut_ptr.rs:31-33`, same pin). With `.mut`, it is also
  `core::ptr::NonNull::<T>::cast::<U>` and `NonNull::<T>::as_ptr` on the
  `*mut T` model of `NonNull<T>`, both of which keep the address and
  provenance (`library/core/src/ptr/non_null.rs:398-404,499-502`, same pin).
- `.arrayEq elem len` is structural `<[T; N] as PartialEq>::eq`
  (`library/core/src/array/equality.rs`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "Arrays are compared element-wise, and don't add any padding between
  > elements, so when the elements are `BytewiseEq`, we can compare the entire
  > array at once."
- `.sliceFirstChunk elem len`, `.sliceLastChunk elem len`, and
  `.sliceAsChunks elem len` are `<[elem]>::first_chunk::<len>`,
  `<[elem]>::last_chunk::<len>`, and `<[elem]>::as_chunks::<len>` on a shared
  slice (`library/core/src/slice/mod.rs:327-335,509-517,1397-1407`,
  `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`).
  `.arrayRefTryFromSlice elem len` and `.arrayTryFromSlice elem len` are the
  slice-to-array conversions
  `<&[elem; len] as TryFrom<&[elem]>>::try_from` and
  `<[elem; len] as TryFrom<&[elem]>>::try_from`, which return
  `Err(TryFromSliceError(()))` unless the slice has exactly `len` elements
  (`library/core/src/array/mod.rs:252-262,304-311`, same pin).
- `.iterator op` is an operation of an iterator with private state
  (`IteratorOp`, `Trusted.MirSemantics.execIteratorOp`).
- `.sliceSortByKey path` is `<[elem]>::sort_unstable_by_key` with a closure
  that returns the integer at the field path `path` of the element, such as
  `|x| *x` for `[]` and `|x| x.0` for `[0]`. The slice is the only argument,
  because the closure holds no value
  (`Trusted.MirSemantics.execSliceSortByKey`).
- `.sliceIndexRange`, `.sliceIndexRangeFrom`, `.sliceIndexRangeTo`,
  `.sliceLast`, `.sliceGet`, `.sliceGetRange`, `.sliceCopyFromSlice`,
  `.sliceCopyWithin`, `.sliceAsChunksMut`,
  `.sliceIsEmpty`, `.sliceSplitAt`,
  `.numIsMultipleOf`, `.numNextMultipleOf`, `.numDivCeil`, `.numMidpoint`,
  `.numCheckedAdd`,
  `.numCheckedMul`, `.numCheckedSub`, `.numCheckedShl`, `.numSaturatingAdd`,
  `.numSaturatingSub`, `.numSaturatingMul`, `.numWrappingShl`,
  `.numWrappingShr`, `.numRotateLeft`, `.numRotateRight`, `.numLeadingZeros`,
  `.numCountOnes`, `.numTrailingZeros`, `.numCountZeros`, `.numSwapBytes`,
  `.numReverseBits`, `.numToLe`, `.numFromLe`, `.numToBe`, `.numFromBe`,
  `.numNextPowerOfTwo`, `.numIsPowerOfTwo`,
  `.numOverflowingAdd`, `.numOverflowingSub`, `.numOverflowingMul`,
  `.nonZeroGet`, `.nonZeroNew`, `.nonZeroNewUnchecked`, `.cmpMin`, `.cmpMax`,
  `.cmpClamp`, `.memReplace`, `.memSwap`, `.optionIsSome`, `.optionIsNone`,
  `.optionTake`, `.optionUnwrap`, `.optionBorrow`, `.optionExpect`,
  `.optionFallback`, `.defaultVal`,
  `.refIntPartialEq`,
  `.byteSliceCmp`, `.orderingTest`, `.orderingEq`, `.arrayAsSlice`,
  `.sliceAsRefBytes`, `.refIntOrdCmp`, and `.unitPartialEq`
  model the corresponding `core` slice, scalar, `NonZero`, `cmp`, `default`,
  `mem`, and `Option` operations (`Trusted.MirSemantics.CoreContracts`).
- `.tryBranchResult ok err` and `.tryBranchOption inner` are
  `<Result<ok, err> as Try>::branch` and `<Option<inner> as Try>::branch`,
  and `.fromResidualResult ok err` and `.fromResidualOption inner` are
  `FromResidual::from_residual` of their residuals, as `?` calls them
  (`library/core/src/result.rs`, `library/core/src/option.rs`), with the
  error converted by the identity `From` (`Trusted.MirSemantics.CoreContracts`).
- `.partialEqNe ty` is the provided `core::cmp::PartialEq::ne` method
  (`!self.eq(other)`, quoted at `TerminatorKind.callNe`) on `T = ty`, a
  primitive type or a fixed array thereof, whose `eq` is structural.
- `.scalarClone ty` models `<T as core::clone::Clone>::clone(&self) -> Self`
  for primitive `Copy` scalars (`bool`, `char`, and integer widths), whose
  pinned `library/core/src/clone.rs` body (`impl_clone!`, same pin) is:

  > "fn clone(&self) -> Self {"
  > "    *self"
  > "}"
- `.ptrIsNull mutability pointee` models `<*const T>::is_null` and
  `<*mut T>::is_null` (`library/core/src/ptr/{const_ptr,mut_ptr}.rs:22`,
  `library/core/src/ptr/docs/is_null.md`; see `execCoreCallOp`).
- `.ptrNull mutability pointee` models `core::ptr::null::<T>` (`.shared`) and
  `core::ptr::null_mut::<T>` (`.mut`) (`library/core/src/ptr/mod.rs:1488-1519`,
  same pin; see `execCoreCallOp`), constructing a provenance-free zero-address
  thin raw pointer for any sized admitted pointee `T` without memory access or
  UB.
- `.ptrSliceFromRawParts mutability elem` models
  `core::ptr::slice_from_raw_parts::<T>` (`.shared`) and
  `core::ptr::slice_from_raw_parts_mut::<T>` (`.mut`)
  (`library/core/src/ptr/mod.rs:1596-1636`, same pin; see `execCoreCallOp`),
  constructing `*const [T]` / `*mut [T]` carrying the data pointer's address
  and provenance plus `len` metadata with no dereference, bounds, null, or
  alignment checks.
- `.ptrIsAligned mutability pointee` models `<*const T>::is_aligned` and
  `<*mut T>::is_aligned` (`library/core/src/ptr/const_ptr.rs:1332`,
  `library/core/src/ptr/mut_ptr.rs:1598`; see `execCoreCallOp`).
- `.ptrAlignOffset mutability pointee` models `<*const T>::align_offset` and
  `<*mut T>::align_offset` (`library/core/src/ptr/const_ptr.rs:1289-1310`,
  `library/core/src/ptr/mut_ptr.rs:1557-1578`, same pin) as a choice among the
  results that the model permits (`ValidChoiceV2`), because the model does not
  know the address of an allocation. See `execPtrAlignOffsetOutcome`.
- `.ptrReadUnaligned mutability ty` models `core::ptr::read_unaligned`,
  `<*const T>::read_unaligned`, and `<*mut T>::read_unaligned`
  (`library/core/src/ptr/mod.rs:1812`, `const_ptr.rs:1207`, `mut_ptr.rs:1299`;
  see `execCoreCallOp`).
- `.ptrWriteUnaligned ty` models `core::ptr::write_unaligned` and
  `<*mut T>::write_unaligned` (`library/core/src/ptr/mod.rs:2014`,
  `mut_ptr.rs:1473`; see `execCoreContractOpInfallible`).
- `.ptrCopyNonoverlapping srcMutability elem` models
  `core::ptr::copy_nonoverlapping`, `<*const T>::copy_to_nonoverlapping`, and
  `<*mut T>::copy_to_nonoverlapping` (`library/core/src/ptr/mod.rs:530`,
  `const_ptr.rs:1247`, `mut_ptr.rs:1339`), and
  `.ptrCopyFromNonoverlapping elem` models
  `<*mut T>::copy_from_nonoverlapping` (`mut_ptr.rs:1379`, reversed
  destination/source argument order; see `execPtrCopyNonoverlapping` and
  `execCoreContractOpInfallible`).
- `.ptrRead mutability ty` models `core::ptr::read`, `<*const T>::read`, and
  `<*mut T>::read` (`library/core/src/ptr/mod.rs:1694`, `const_ptr.rs:1166`,
  `mut_ptr.rs:1258`; see `execCoreCallOp`).
- `.ptrWrite ty` models `core::ptr::write` and `<*mut T>::write`
  (`library/core/src/ptr/mod.rs:1910`, `mut_ptr.rs:1413`; see
  `execCoreContractOpInfallible`).
- `.ptrCopy srcMutability elem` models `core::ptr::copy`,
  `<*const T>::copy_to`, and `<*mut T>::copy_to`
  (`library/core/src/ptr/mod.rs:627`, `const_ptr.rs:1227`, `mut_ptr.rs:1319`),
  and `.ptrCopyFrom elem` models `<*mut T>::copy_from` (`mut_ptr.rs:1359`,
  reversed destination/source argument order; see `execPtrCopy` and
  `execCoreContractOpInfallible`).
- `.ptrSwap ty` models `core::ptr::swap` and `<*mut T>::swap`
  (`library/core/src/ptr/mod.rs:1316`, `mut_ptr.rs:1508`; see `execPtrSwap`
  and `execCoreContractOpInfallible`).
- `.nonNullNewUnchecked pointee` models
  `core::ptr::NonNull::<T>::new_unchecked(ptr: *mut T)` on the `*mut T` model
  of `NonNull<T>` (`library/core/src/ptr/non_null.rs:230-239`, same pin; see
  `execCoreCallOp`).
- `.panicAbort` is a diverging call (`target = none`) to
  `core::panicking::{panic, panic_nounwind}` taking its evaluated shared
  `&'static str` operand (`args = [expr]`,
  `library/core/src/panicking.rs:138,224`, same pin; see `evalUnwindPanicV2`
  and `validatePanicAbortArgs`):

  > "pub const fn panic(expr: &'static str) -> !"
  > "pub const fn panic_nounwind(expr: &'static str) -> !"
- A constructor with a parameter `op`, such as `.vec op`, stands for the
  operations of a family: the inductive type of `op`, which see.
- `.unsafeCellNew`, `.unsafeCellGet`, `.unsafeCellRawGet`, `.unsafeCellGetMut`,
  and `.unsafeCellIntoInner` model `core::cell::UnsafeCell::<T>::{new, get,
  raw_get, get_mut, into_inner}` (`library/core/src/cell.rs`, same pin) under
  Profile v3 Tree Borrows (`MirProfileV3Tb`), failing closed with
  `.fault .unsupported` in Profile v2.
- `.cellNew`, `.cellAsPtr`, `.cellGet`, `.cellSet`, `.cellReplace`,
  `.cellGetMut`, and `.cellIntoInner` model `core::cell::Cell::<T>::{new,
  as_ptr, get, set, replace, get_mut, into_inner}` (`library/core/src/cell.rs`,
  same pin) under Profile v3 Tree Borrows (`MirProfileV3Tb`), failing closed
  with `.fault .unsupported` in Profile v2.
- `.maybeUninitUninit`, `.maybeUninitNew`, `.maybeUninitZeroed`,
  `.maybeUninitWrite`, `.maybeUninitAsPtr`, `.maybeUninitAsMutPtr`,
  `.maybeUninitAssumeInit`, `.maybeUninitAssumeInitRead`,
  `.maybeUninitAssumeInitRef`, and `.maybeUninitAssumeInitMut` model
  `core::mem::MaybeUninit::<T>::{uninit, new, zeroed, write, as_ptr,
  as_mut_ptr, assume_init, assume_init_read, assume_init_ref,
  assume_init_mut}` (`library/core/src/mem/maybe_uninit.rs`, same pin) for a
  pointer-free, `Freeze` data type `T = ty`. `MaybeUninit<T>` is the
  `.union_` with fields `[.unit, ManuallyDrop<T>]` and `T`'s layout (see
  `isMaybeUninitTyV2` and `execCoreCallOp`).

Each semantic definition cited above quotes the corresponding `core` safety
contract at `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`. -/
inductive CoreCallOp where
  | sliceIndexRange (mutability : Mutability) (elem : MirTy)
  | sliceIndexRangeFrom (mutability : Mutability) (elem : MirTy)
  | sliceIndexRangeTo (mutability : Mutability) (elem : MirTy)
  | sliceLast (elem : MirTy)
  | sliceGet (elem : MirTy)
  | sliceGetRange (elem : MirTy)
  | sliceCopyFromSlice (elem : MirTy)
  | sliceCopyWithin (elem : MirTy)
  | sliceSortByKey (path : List Nat)
  | sliceAsChunksMut (elem : MirTy) (len : Nat)
  | sliceIsEmpty (elem : MirTy)
  | sliceSplitAt (mutability : Mutability) (elem : MirTy)
  | slice (op : SliceOp)
  | sliceAsPtr (elem : MirTy)
  | sliceAsMutPtr (elem : MirTy)
  | sliceFromRawParts (elem : MirTy)
  | sliceFromRawPartsMut (elem : MirTy)
  | numIsMultipleOf (width : IntWidth) (signed : Bool)
  | numNextMultipleOf (width : IntWidth) (signed : Bool)
  | numDivCeil (width : IntWidth) (signed : Bool)
  | numMidpoint (width : IntWidth) (signed : Bool)
  | numCheckedAdd (width : IntWidth) (signed : Bool)
  | numCheckedMul (width : IntWidth) (signed : Bool)
  | numCheckedSub (width : IntWidth) (signed : Bool)
  | numCheckedShl (width : IntWidth) (signed : Bool)
  | numSaturatingAdd (width : IntWidth) (signed : Bool)
  | numSaturatingSub (width : IntWidth) (signed : Bool)
  | numSaturatingMul (width : IntWidth) (signed : Bool)
  | numWrappingShl (width : IntWidth) (signed : Bool)
  | numWrappingShr (width : IntWidth) (signed : Bool)
  | numRotateLeft (width : IntWidth) (signed : Bool)
  | numRotateRight (width : IntWidth) (signed : Bool)
  | numLeadingZeros (width : IntWidth) (signed : Bool)
  | numCountOnes (width : IntWidth) (signed : Bool)
  | numTrailingZeros (width : IntWidth) (signed : Bool)
  | numCountZeros (width : IntWidth) (signed : Bool)
  | numSwapBytes (width : IntWidth) (signed : Bool)
  | numReverseBits (width : IntWidth) (signed : Bool)
  | numToLe (width : IntWidth) (signed : Bool)
  | numFromLe (width : IntWidth) (signed : Bool)
  | numToBe (width : IntWidth) (signed : Bool)
  | numFromBe (width : IntWidth) (signed : Bool)
  | numNextPowerOfTwo (width : IntWidth) (signed : Bool)
  | numIsPowerOfTwo (width : IntWidth)
  | numOverflowingAdd (width : IntWidth) (signed : Bool)
  | numOverflowingSub (width : IntWidth) (signed : Bool)
  | numOverflowingMul (width : IntWidth) (signed : Bool)
  | nonZeroGet (width : IntWidth) (signed : Bool)
  | nonZeroNew (width : IntWidth) (signed : Bool)
  | nonZeroNewUnchecked (width : IntWidth) (signed : Bool)
  | cmpMin (width : IntWidth) (signed : Bool)
  | cmpMax (width : IntWidth) (signed : Bool)
  | cmpClamp (width : IntWidth) (signed : Bool)
  | memReplace (ty : MirTy)
  | memSwap (ty : MirTy)
  | manuallyDropNew (ty : MirTy)
  | manuallyDropIntoInner (ty : MirTy)
  | manuallyDropDeref (mutability : Mutability) (ty : MirTy)
  | maybeUninitUninit (ty : MirTy)
  | maybeUninitNew (ty : MirTy)
  | maybeUninitZeroed (ty : MirTy)
  | maybeUninitWrite (ty : MirTy)
  | maybeUninitAsPtr (ty : MirTy)
  | maybeUninitAsMutPtr (ty : MirTy)
  | maybeUninitAssumeInit (ty : MirTy)
  | maybeUninitAssumeInitRead (ty : MirTy)
  | maybeUninitAssumeInitRef (ty : MirTy)
  | maybeUninitAssumeInitMut (ty : MirTy)
  | memSizeOf (ty : MirTy)
  | memZeroed (ty : MirTy)
  | memSizeOfVal (pointee : MirTy)
  | memAlignOfVal (pointee : MirTy)
  /-- The detector for `feature`. Its answer `detected` is instantiated
  uniformly by `Trusted.MirSemantics.everyX86Machine`. -/
  | x86Detect (feature : X86Feature) (detected : Bool)
  | ptrCast (mutability : Mutability)
  | optionIsSome (inner : MirTy)
  | optionIsNone (inner : MirTy)
  | optionTake (inner : MirTy)
  | optionUnwrap (inner : MirTy)
  | optionBorrow (mutability : Mutability) (inner : MirTy)
  | optionExpect (inner : MirTy)
  | optionFallback (useDefault : Bool)
  | tryBranchResult (ok err : MirTy)
  | tryBranchOption (inner : MirTy)
  | fromResidualResult (ok err : MirTy)
  | fromResidualOption (inner : MirTy)
  | defaultVal (ty : MirTy)
  | refIntPartialEq (width : IntWidth) (signed : Bool) (isNe : Bool)
  | refIntOrdCmp (width : IntWidth) (signed : Bool)
  | byteSliceCmp (op : BinOp) (byRef : Bool)
  | orderingTest (op : BinOp)
  | orderingEq (isNe : Bool)
  | unitPartialEq (isNe : Bool)
  | ptrAdd (mutability : Mutability) (pointee : MirTy)
  | ptrOffset (mutability : Mutability) (pointee : MirTy)
  | ptrSub (mutability : Mutability) (pointee : MirTy)
  | ptrWrappingOffset (mutability : Mutability) (pointee : MirTy)
  | ptrWrappingAdd (mutability : Mutability) (pointee : MirTy)
  | ptrWrappingSub (mutability : Mutability) (pointee : MirTy)
  | ptrByteOffset (mutability : Mutability) (pointee : MirTy)
  | ptrByteAdd (mutability : Mutability) (pointee : MirTy)
  | ptrByteSub (mutability : Mutability) (pointee : MirTy)
  | ptrWrappingByteOffset (mutability : Mutability) (pointee : MirTy)
  | ptrWrappingByteAdd (mutability : Mutability) (pointee : MirTy)
  | ptrWrappingByteSub (mutability : Mutability) (pointee : MirTy)
  | ptrIsNull (mutability : Mutability) (pointee : MirTy)
  | ptrNull (mutability : Mutability) (pointee : MirTy)
  | ptrSliceFromRawParts (mutability : Mutability) (elem : MirTy)
  | ptrIsAligned (mutability : Mutability) (pointee : MirTy)
  | ptrAlignOffset (mutability : Mutability) (pointee : MirTy)
  | ptrReadUnaligned (mutability : Mutability) (ty : MirTy)
  | ptrWriteUnaligned (ty : MirTy)
  | ptrCopyNonoverlapping (srcMutability : Mutability) (elem : MirTy)
  | ptrCopyFromNonoverlapping (elem : MirTy)
  | ptrRead (mutability : Mutability) (ty : MirTy)
  | ptrWrite (ty : MirTy)
  | ptrCopy (srcMutability : Mutability) (elem : MirTy)
  | ptrCopyFrom (elem : MirTy)
  | ptrSwap (ty : MirTy)
  | nonNullNewUnchecked (pointee : MirTy)
  | iterator (op : IteratorOp)
  | intToLeBytes (width : IntWidth) (signed : Bool)
  | intFromLeBytes (width : IntWidth) (signed : Bool)
  | intToBeBytes (width : IntWidth) (signed : Bool)
  | intFromBeBytes (width : IntWidth) (signed : Bool)
  | intToNeBytes (width : IntWidth) (signed : Bool)
  | intFromNeBytes (width : IntWidth) (signed : Bool)
  | intFrom (srcWidth : IntWidth) (srcSigned : Bool)
      (dstWidth : IntWidth) (dstSigned : Bool)
  | intTryFrom (srcWidth : IntWidth) (srcSigned : Bool)
      (dstWidth : IntWidth) (dstSigned : Bool)
  | arrayEq (elem : MirTy) (len : Nat)
  | sliceFirstChunk (elem : MirTy) (len : Nat)
  | sliceLastChunk (elem : MirTy) (len : Nat)
  | sliceAsChunks (elem : MirTy) (len : Nat)
  | arrayRefTryFromSlice (elem : MirTy) (len : Nat)
  | arrayTryFromSlice (elem : MirTy) (len : Nat)
  | vecNew (elem : MirTy)
  | vecWithCapacity (elem : MirTy)
  /-- `Vec::as_ptr` (`.shared`) and `Vec::as_mut_ptr` (`.mut`). -/
  | vecAsPtr (mutability : Mutability) (elem : MirTy)
  | vec (op : VecOp)
  | structural (op : StructuralOp)
  | boxNew (pointee : MirTy)
  | btreeSet (op : BTreeSetOp)
  | partialEqNe (ty : MirTy)
  | scalarClone (ty : MirTy)
  | unsafeCellNew (inner : MirTy)
  | unsafeCellGet (inner : MirTy)
  | unsafeCellRawGet (inner : MirTy)
  | unsafeCellGetMut (inner : MirTy)
  | unsafeCellIntoInner (inner : MirTy)
  | cellNew (inner : MirTy)
  | cellAsPtr (inner : MirTy)
  | cellGet (inner : MirTy)
  | cellSet (inner : MirTy)
  | cellReplace (inner : MirTy)
  | cellGetMut (inner : MirTy)
  | cellIntoInner (inner : MirTy)
  | simdSplat (ty : MirTy)
  | simdFromArray (ty : MirTy)
  | simdToArray (ty : MirTy)
  | x86MulEpu32 (ty : MirTy)
  | x86Set1Epi32 (ty : MirTy)
  | x86SetEpi64 (ty : MirTy)
  | x86SrliEpi64 (ty : MirTy) (imm : Nat)
  | x86SlliEpi64 (ty : MirTy) (imm : Nat)
  | x86ShuffleEpi32 (ty : MirTy) (imm : Nat)
  | x86 (op : X86Op)
  | neonLd1 (ty : MirTy)
  | neonSt1 (ty : MirTy)
  | neonShrnU64 (imm : Nat)
  | neonExtU64 (imm : Nat)
  | neonShrU64 (imm : Nat)
  | neonShlU64 (imm : Nat)
  | simdAdd (ty : MirTy)
  | simdSub (ty : MirTy)
  | simdMul (ty : MirTy)
  | simdDiv (ty : MirTy)
  | simdRem (ty : MirTy)
  | simdShl (ty : MirTy)
  | simdShr (ty : MirTy)
  | simdAnd (ty : MirTy)
  | simdOr (ty : MirTy)
  | simdXor (ty : MirTy)
  | simdEq (ty : MirTy)
  | simdNe (ty : MirTy)
  | simdLt (ty : MirTy)
  | simdLe (ty : MirTy)
  | simdGt (ty : MirTy)
  | simdGe (ty : MirTy)
  | atomicNew (inner : MirTy)
  | atomicLoad (inner : MirTy)
  | atomicStore (inner : MirTy)
  | atomicSwap (inner : MirTy)
  | atomicCompareExchange (inner : MirTy)
  | atomicCompareExchangeWeak (inner : MirTy)
  | atomicFetchAdd (inner : MirTy)
  | atomicFetchSub (inner : MirTy)
  | atomicFetchAnd (inner : MirTy)
  | atomicFetchOr (inner : MirTy)
  | atomicFetchXor (inner : MirTy)
  | atomicFetchMax (inner : MirTy)
  | atomicFetchMin (inner : MirTy)
  | atomicAsPtr (inner : MirTy)
  | atomicGetMut (inner : MirTy)
  | atomicIntoInner (inner : MirTy)
  | resultIsOk (okTy errTy : MirTy)
  | resultIsErr (okTy errTy : MirTy)
  | resultUnwrap (okTy errTy : MirTy)
  /-- "Included(&self.start)" or "Excluded(&self.end)" (rust-lang/rust
  f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  library/core/src/ops/range.rs:1105-1112). -/
  | rangeKeyBound (upper : Bool)
  -- Keep constructors with fields above the trailing nullary ones.
  -- Lean caps heap constructor tags at 243. The compiler checks
  -- "if info.cidx > maxCtorTag && info.isRef then" (Lean/Compiler/LCNF/
  -- Basic.lean:163 and lean.h:101, leanprover/lean4
  -- eb6cafb7290e8bd5f2937522d8d804f58f02bafc).
  -- `ci/gen_stdlib_intrinsics.py --check` enforces the order and the cap.
  | sliceLen
  | sliceGetUncheckedRangeTo
  | sliceGetUncheckedRangeFrom
  | sliceGetUncheckedRange
  | sliceGetUncheckedIndex
  | strAsBytes
  | fmtWriteStr
  | neonDetect
  | usizeUncheckedSub
  | sliceIter
  | sliceIntoIter
  | sliceEnumerate
  | sliceZip
  | sliceChunksExact
  | sliceNext
  | rangeInclusiveNew
  | rangeRev
  | resultMapSome
  | boolThenSome
  | rangeIntoIter
  | rangeNext
  | cowAsBytes
  | cowClone
  | vecIntoIter
  | vecIntoIterNext
  | vecCollectOwned
  | sliceTake
  | sliceMap
  | rangeLen
  | rangeClone
  | sliceWindows
  | panicAbort
  | vecLen
  | vecPush
  -- Vec::push of a cursor frame transfers the page owner. Check
  -- the move before evaluating the arguments. See the push contract
  -- in AllocContracts for growth and writes.
  | vecPushPath
  | vecResize
  | vecExtendFromSlice
  | vecIndex
  | vecIndexRange
  | vecIndexMut
  | vecDeref
  | vecDerefMut
  | vecReserve
  | boxFromVec
  | boxDeref
  | boxDerefMut
  | boxClone
  | neonReinterpretU64U8
  | neonMovnU64
  | neonMullU32
  | neonMlalU32
  | neonReinterpretU32U8
  | neonUzp1U32
  | neonUzp2U32
  | neonGetLowU32
  | neonMlalHighU32
  | atomicFence
  | atomicCompilerFence
  | spinLoop
  | arrayAsSlice
  | sliceAsRefBytes
  | cowFromSlice
  | cowFromVec
  | cowIdentity
  | cowIntoOwned
  | boundAsRef
  /-- Reflexive Borrow<T> on a word or shared slice. "fn borrow(&self) -> &T"
  returns "self" (rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  library/core/src/borrow.rs:212-217). -/
  | borrowKey
  /-- Both endpoints return "Unbounded" (rust-lang/rust
  f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  library/core/src/ops/range.rs:1048-1055). -/
  | rangeFullBound
  | vecIndexFull
  | strToString
  | stringAsStr
  | sliceTakeWhile
  /-- Project the service out of the private ArcInner allocation.
  "&self.inner().data" (rust-lang/rust
  f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  library/alloc/src/sync.rs:2445-2452). -/
  | arcServiceRef
  | arcAsBytes
  | arcCloneBytes
  | boundMapBytes
  | sliceToVecBytes
  | iterChain
  | rangeIsEmpty
  | optionOrRange
  | optionEqWordRef
  | vecIsEmpty
  | vecClearWord
  | vecTakeWord
  | sliceFirstWord
  | sliceReverseWord
  | optionGtWordRef
  | dequeExtend
  | dequePushFront
  | dequeReserve
  | dequeLen
  | vecExtendMove
  | optionMapToVec
  | vecIntoIterNextBack
  | vecIntoIterRev
  | optionVecAsDeref
  | optionCloneVec
  | sliceLastMut
  | vecPop
  | sliceToVecUsize

/-- Closed set of `core::num` primitive arithmetic operations supported via
pinned sysroot-body lowering (verified at capture time against `core`'s
`tcx.instance_mir`): checked-UB (`unchecked_{add,sub,mul}`) and wrapping
(`wrapping_{add,sub,mul}`) integer arithmetic.

This terminator (`TerminatorKind.sysrootCall`) executes in both Profile v1
(by pushing `sysrootNumBody`) and Profile v2 (atomically via `evalBinOp` in
`evalTerminatorV2`). -/
inductive SysrootNumKind where
  | uncheckedAdd
  | uncheckedSub
  | uncheckedMul
  | wrappingAdd
  | wrappingSub
  | wrappingMul

/-- Typed `core::num` sysroot call descriptor (`op : SysrootNumOp`), specifying
the operation kind (`SysrootNumKind`) and the integer operand/return width and
signedness. -/
structure SysrootNumOp where
  kind : SysrootNumKind
  width : IntWidth
  signed : Bool

/-- How a `TerminatorKind.callVia` reaches its captured callee. Capture
identifies the sysroot method and the local method or closure it invokes.
For the forwarding implementations below, capture checks `tcx.instance_mir`.
For callbacks, it resolves the concrete Fn trait method, and the Tree
Borrows contract controls when to invoke it. Sources use `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`.

- `.refPartialEq negate` is `<&A as PartialEq<&B>>::{eq, ne}`, `core`'s
  forwarding impl for shared references (`library/core/src/cmp.rs`, same
  pin):

  > "fn eq(&self, other: &&B) -> bool {
  >     PartialEq::eq(*self, *other)
  > }"

  and likewise for `ne`. It takes `args = [a, b]` with `a b : &&A` and calls
  `callee`, the crate-local `A::eq` (or an overriding `A::ne`), with `*a` and
  `*b`. With `negate`, the call is `ne` and `A`'s `ne` is the provided
  `!self.eq(other)`, so the result of `A::eq` is negated (as for
  `TerminatorKind.callNe`).
- `.boxClone pointee` is `<Box<T> as Clone>::clone` for `T = pointee` that
  is not `TrivialClone`, with the global allocator
  (`library/alloc/src/boxed.rs:2043-2049`, same pin):

  > "let mut boxed = Self::new_uninit_in(self.1.clone());
  > unsafe {
  >     (**self).clone_to_uninit(boxed.as_mut_ptr().cast());
  >     boxed.assume_init()
  > }"

  where `clone_to_uninit` is `CopySpec::clone_one`, whose body for such a
  `T` is (`library/core/src/clone/uninit.rs:12-22`, same pin):

  > "ptr::write(dst, src.clone());"

  It takes `args = [self]` with `self : &Box<T>` and calls `callee`, the
  crate-local `T::clone`, with `&**self`, between allocating the box and
  writing the result into it.
- `.partialOrd greater orEqual` is `PartialOrd`'s provided `lt` (`false`,
  `false`), `le` (`false`, `true`), `gt` (`true`, `false`), or `ge`
  (`true`, `true`) for `Self = Rhs = A` with a crate-local `A`
  (`library/core/src/cmp.rs:1410-1412,1428-1430,1446-1448,1464-1466`, same
  pin):

  > "fn ge(&self, other: &Rhs) -> bool {
  >     self.partial_cmp(other).is_some_and(Ordering::is_ge)
  > }"

  and likewise with `is_lt`, `is_le`, and `is_gt`, which compare the
  `Ordering`'s discriminant (`Less = -1`, `Equal = 0`, `Greater = 1`,
  `cmp.rs:408-414`) with zero (`cmp.rs:481-483,500-502,519-521,538-540`):

  > "pub const fn is_ge(self) -> bool {
  >     self.as_raw() >= 0
  > }"

  It takes `args = [a, b]` with `a b : &A` and calls `callee`, the
  crate-local `A::partial_cmp`, with them unchanged. A `None` result gives
  `false` (`Option::is_some_and`, `library/core/src/option.rs:658-663`), and
  `Some(o)` gives `greater` for `Greater`, `orEqual` for `Equal`, and
  `!greater` for `Less`.
- `.optionNoneOr` returns true on an empty Option. On Some the
  predicate borrows a leaf without captures or a removal index with
  a shared gap bound. Both loans must survive the callback.
  rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  library/core/src/option.rs:707-712:
  > None => true,
  > Some(x) => f(x),
- `.optionMapOr` evaluates the default eagerly and enters the
  capture-free FnOnce body only on Some. See `selectOptionMapOrV2`.
  rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  library/core/src/option.rs:1221-1230:
  > F: [const] FnOnce(T) -> U + [const] Destruct,
  > Some(t) => f(t),
  > None => default,
- `.boolThen` consumes the closure, entering it only on true. Its
  environment contains a shared lease and a pair of bounds, so no drop
  is required on false. The callback's owned result becomes Some.
  rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  library/core/src/bool.rs:65-67:
  > if self { Some(f()) } else { None }
- `.optionMap` handles inherent `Option::map` on an index or a pair of
  indices with a capture-free callback returning an index. Both sequential
  profiles also support two nonempty, pointer-free structs. Tree Borrows
  additionally supports a pair as output.
  For a single index and an owned guard, accept a by-value environment
  containing only two shared loans. No destructor can run on None.
  rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  library/core/src/option.rs:1157-1165:
  > Some(x) => Some(f(x)),
  > None => None,
- `.windowsAll` calls a capture-free predicate on successive
  `Windows<usize>` items until it returns false or the cursor is empty.
  Both methods are the trait defaults. See `sliceNextValue` for the
  advancement of the borrowed cursor, including on a failing predicate.
  rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  library/core/src/iter/traits/iterator.rs:2486-2497,2831-2843:
  > while let Some(x) = self.next() {
  >     accum = f(accum, x)?;
  > if f(x) { ControlFlow::Continue(()) } else { ControlFlow::Break(()) }
  > self.try_fold((), check(f)) == ControlFlow::Continue(())
- `.prefixCount` counts a zipped byte prefix under a captured
  predicate. TakeWhile::fold uses try_fold. Only a true result
  increments the counter, which is bounded by both slice lengths.
  rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  library/core/src/iter/adapters/take_while.rs:69-99
  > if p(&x) {
  >     ControlFlow::from_try(fold(acc, x))
  >     ControlFlow::Break(try { acc })
  library/core/src/iter/traits/iterator.rs:224-233
  > const |accum, _elem| accum + 1,
- `.collectMap` Collect a mapped ring or range with a static callback.
- `.mapNext` Advance a borrowed map and invoke its callback once on Some.
- `.chainNext` Choose the preserved or inserted mapper on a private Chain.
- `.extendMap` appends the results of a static mapper on a range.
- `.mappedSum` applies the mapper to each element of a bounded slice
  iterator, in order, and adds its result with the caller's overflow
  checks. See `tbBufferMapInput` for the specialized Take loop.
  rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  library/core/src/iter/traits/accum.rs:51-57:
  > iter.fold(
  >     $zero,
  >     #[rustc_inherit_overflow_checks]
  >     |a, b| a + b,
  library/core/src/iter/adapters/map.rs:84-89,124-129:
  > move |acc, elt| g(acc, f(elt))
  > self.iter.fold(init, map_fold(self.f, g))
-/
inductive CallVia where
  | boolThen
  /-- Run the static encoder on the inner loan. Keep "Unbounded => Unbounded",
  "Included(x) => Included(f(x))" and "Excluded(x) => Excluded(f(x))".
  rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  library/core/src/ops/range.rs:751-757. -/
  | boundMap
  | optionMap
  | optionMapOr
  | optionNoneOr
  /-- The stored function-item type and the local body name come from
  the same monomorphic mapper. Check both before reading the vector. -/
  | pathCollect (mapper : Nat) (identity : String)
  | resultAndThen
  | resultInspectErr
  | optionInsertWith
  | windowsAll
  | mappedSum
  | extendMap
  | chainNext (inserted : DefId)
  | mapNext
  | collectMap
  | prefixCount
  | refPartialEq (negate : Bool)
  | boxClone (pointee : MirTy)
  | partialOrd (greater : Bool) (orEqual : Bool)

/-- Call-site calling-convention ABI tag on `TerminatorKind.callIndirect`,
mirroring `Trusted.MirAst.AbiKind` (`Trusted.MirAst.Body`) so
`Trusted.MirAst.Terminators` remains acyclic with `Trusted.MirAst.Body`. -/
inductive CallAbi where
  | rust
  | c (unwind : Bool)
  | system (unwind : Bool)

/-- Futex effect of an OS synchronization call (`TerminatorKind.osSync`).
Capture (`os_sync_futex_eff` in `trusted/rustc-capture/src/extract/calls.rs`)
maps a direct call to one of these constructors only under `--concurrent`,
and only when the callee is a crate-local `unsafe extern "Rust"` foreign
declaration whose definition path ends in `sys::futex::futex_wait` or
`sys::futex::futex_wake` with exactly the signature below. Every other
foreign call remains refused by capture.

- `.futexWait` is `futex_wait` with parameters `futex: &Atomic<u32>`,
  `expected: u32`, and `timeout: Option<u64>`, returning `bool`.
- `.futexWake` is `futex_wake` with parameter `futex: &Atomic<u32>`,
  returning `bool`. -/
inductive FutexEff where
  | futexWait
  | futexWake

/-- Explicit structural equality on `FutexEff`. -/
noncomputable def FutexEff.beq : FutexEff → FutexEff → Bool
  | .futexWait, .futexWait => true
  | .futexWake, .futexWake => true
  | _, _ => false

/-- A MIR basic-block terminator (`rustc_middle::mir::TerminatorKind` in
`compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "pub enum TerminatorKind<'tcx> {
>     Goto { target: BasicBlock, loop_hint_attrs: ThinVec<UnrollAttr> },
>     SwitchInt { discr: Operand<'tcx>, targets: SwitchTargets },
>     UnwindResume,
>     UnwindTerminate(UnwindTerminateReason),
>     Return,
>     Unreachable,
>     Drop { place: Place<'tcx>, target: BasicBlock, unwind: UnwindAction,
>            replace: bool, drop: Option<BasicBlock> },
>     Call { func: Operand<'tcx>, args: Box<[Spanned<Operand<'tcx>>]>,
>            destination: Place<'tcx>, target: Option<BasicBlock>,
>            unwind: UnwindAction, call_source: CallSource, fn_span: Span },
>     TailCall { ... },
>     Assert { cond: Operand<'tcx>, expected: bool,
>              msg: Box<AssertMessage<'tcx>>,
>              target: BasicBlock, unwind: UnwindAction },
>     Yield { ... },
>     CoroutineDrop,
>     FalseEdge { real_target: BasicBlock, imaginary_target: BasicBlock },
>     FalseUnwind { real_target: BasicBlock, unwind: UnwindAction },
>     InlineAsm { ... },
> }"

Constructor correspondence:
- `.goto target` corresponds to `TerminatorKind::Goto { target, .. }`
  (`loop_hint_attrs` are diagnostic/optimization hints with no operational
  effect).
- `.switchInt discr targets` corresponds to
  `TerminatorKind::SwitchInt { discr, targets }`.
- `.return_` corresponds to `TerminatorKind::Return`.
- `.unreachable` corresponds to `TerminatorKind::Unreachable`.
- `.unwindResume` corresponds to `TerminatorKind::UnwindResume`.
- `.assert cond expected msg target unwind` corresponds to
  `TerminatorKind::Assert { cond, expected, msg, target, unwind }`.
- `.call callee args dst target unwind` corresponds to a direct intra-crate
  `FnDef` `TerminatorKind::Call` whose callee is the captured body
  `Program.bodies[callee]`, executed in a new frame.
- `.coreCall op args dst target unwind` corresponds to a direct `FnDef`
  `TerminatorKind::Call` whose callee is the sysroot `core` function that
  `op` names (Profile v2).
- `.sysrootCall op args dst target unwind` corresponds to a pinned `core::num`
  `FnDef` `TerminatorKind::Call` verified against `core`'s `tcx.instance_mir`
  (Profile v1 and Profile v2).
- `.callNe eqCallee args dst target unwind` corresponds to a direct `FnDef`
  `TerminatorKind::Call` of the provided `core::cmp::PartialEq::ne` method,
  executed as a call to the captured `PartialEq::eq` body
  `Program.bodies[eqCallee]` whose result is negated (Profile v2;
  `library/core/src/cmp.rs`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "fn ne(&self, other: &Rhs) -> bool {
  >     !self.eq(other)
  > }"
- `.callVia via callee args dst target unwind` corresponds to a direct `FnDef`
  `TerminatorKind::Call` of the sysroot function that `via` names, executed
  with a `CallVia` contract that can invoke `Program.bodies[callee]`
  (v2 forwarding methods or Tree Borrows callbacks).
- `.drop place target unwind` corresponds to
  `TerminatorKind::Drop { place, target, unwind, .. }` after drop elaboration
  (Profile v2; `compiler/rustc_middle/src/mir/syntax.rs:744-746`,
  `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "After drop elaboration: `Drop` terminators are a complete nop for types
  > that have no drop glue. For other types, `Drop` terminators behave exactly
  > like a call to `core::mem::drop_glue` with a reference to the given
  > place."

  The place is an unprojected local, or `*r` with `r : &mut Vec<T>` or
  `r : &mut Box<P>`; `Trusted.MirSemantics.dropGlueV2` models the drop
  glue.
- `.vtableCall traitId slotIdx args dst target unwind` is a virtual method call
  on a `&dyn Trait` or `&mut dyn Trait` receiver (`args[0]`), corresponding to
  `TerminatorKind::Call` resolved to `rustc_middle::ty::InstanceKind::Virtual`
  at vtable slot `slotIdx` from `TyCtxt::vtable_entries`
  (`Trusted.MirSemantics.evalVtableCallV2`).
- `.callIndirect abi func args dst target unwind` is an indirect call through a
  `MirTy.fnPtr _` operand `func` with call-site calling convention `abi`,
  corresponding to `TerminatorKind::Call` whose callee operand has type
  `TyKind::FnPtr` with an admitted non-variadic non-unwinding ABI
  (`ExternAbi::Rust`, `ExternAbi::C { unwind: false }`, or Linux
  `ExternAbi::System { unwind: false }`)
  (`Trusted.MirSemantics.evalCallIndirectV2`, `evalCallIndirectTb`).
- `.osSync eff args dst target unwind` is a direct `FnDef`
  `TerminatorKind::Call` of the crate-local `unsafe extern "Rust"` futex
  declaration that `eff` names (`FutexEff`), captured only under
  `--concurrent`. No profile executes it yet: every evaluator faults with
  `.unsupported`.
- `.unsupported` represents all other `TerminatorKind` variants
  (`UnwindTerminate`, other `Drop`s, unadmitted-ABI indirect or unverified
  external `Call`, `TailCall`, `Yield`, `CoroutineDrop`, `FalseEdge`,
  `FalseUnwind`, and `InlineAsm`). -/
inductive TerminatorKind where
  | goto (target : BasicBlockId)
  | switchInt (discr : Operand) (targets : SwitchTargets)
  | return_
  | unreachable
  | unwindResume
  | assert (cond : Operand) (expected : Bool) (msg : AssertKind)
      (target : BasicBlockId) (unwind : UnwindAction)
  | call (callee : DefId) (args : List Operand) (dst : Place)
      (target : Option BasicBlockId) (unwind : UnwindAction)
  | coreCall (op : CoreCallOp) (args : List Operand) (dst : Place)
      (target : Option BasicBlockId) (unwind : UnwindAction)
  | sysrootCall (op : SysrootNumOp) (args : List Operand) (dst : Place)
      (target : Option BasicBlockId) (unwind : UnwindAction)
  | callNe (eqCallee : DefId) (args : List Operand) (dst : Place)
      (target : Option BasicBlockId) (unwind : UnwindAction)
  | callVia (via : CallVia) (callee : DefId) (args : List Operand)
      (dst : Place) (target : Option BasicBlockId) (unwind : UnwindAction)
  | vtableCall (traitId : Nat) (slotIdx : Nat) (args : List Operand)
      (dst : Place) (target : Option BasicBlockId) (unwind : UnwindAction)
  | callIndirect (abi : CallAbi) (func : Operand) (args : List Operand)
      (dst : Place) (target : Option BasicBlockId) (unwind : UnwindAction)
  | osSync (eff : FutexEff) (args : List Operand) (dst : Place)
      (target : Option BasicBlockId) (unwind : UnwindAction)
  | drop (place : Place) (target : BasicBlockId) (unwind : UnwindAction)
  | unsupported

end Trusted.MirAst

end
