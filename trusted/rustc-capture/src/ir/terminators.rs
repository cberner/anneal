// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::BTreeSet;

use serde::Serialize;

use super::{
    body::Body,
    library_ops::{self, BTreeSetOp, SliceOp, StructuralOp, VecOp},
    rvalues::{BinOp, Operand, Place},
    serialize::serialize_switch_targets_decimal,
    types::{IntTy, IntWidth, Mutability, Ty, is_unicode_scalar},
    x86::{X86Feature, X86Op},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum AssertKind {
    Overflow { op: BinOp },
    OverflowNeg,
    DivByZero,
    RemByZero,
    BoundsCheck,
    MisalignedPtrDeref,
    NullPtrDeref,
}

/// Reason a MIR `UnwindAction::Terminate` edge aborts execution, matching
/// `rustc_middle::mir::UnwindTerminateReason` in
/// `compiler/rustc_middle/src/mir/syntax.rs` (`rust-lang/rust` commit
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum UnwindTerminateReason {
    Abi,
    InCleanup,
}

/// Unwind action of a captured `Assert`, `Drop`, or `Call`, matching the
/// constructors of `Trusted.MirAst.UnwindAction` 1:1 while preserving rustc's
/// `UnwindTerminateReason` in the capture IR/JSON.
///
/// Upstream `UnwindAction::Continue` is "No action is to be taken. Continue
/// unwinding.", `Unreachable` "Triggers undefined behavior if unwind
/// happens.", `Terminate(UnwindTerminateReason)` "Terminates the execution if
/// unwind happens.", and `Cleanup(BasicBlock)` names "Cleanups to be done."
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1027-L1055
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnwindAction {
    Continue,
    Unreachable,
    Terminate { reason: UnwindTerminateReason },
    Cleanup { block: u32 },
}

impl Serialize for UnwindAction {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        match self {
            Self::Continue => serializer.serialize_str("continue"),
            Self::Unreachable => serializer.serialize_str("unreachable"),
            Self::Terminate { reason } => {
                let mut map = serializer.serialize_map(Some(2))?;
                map.serialize_entry("kind", "terminate")?;
                map.serialize_entry("reason", reason)?;
                map.end()
            }
            Self::Cleanup { block } => {
                let mut map = serializer.serialize_map(Some(2))?;
                map.serialize_entry("kind", "cleanup")?;
                map.serialize_entry("block", block)?;
                map.end()
            }
        }
    }
}

impl UnwindAction {
    /// The Lean expression representing this `Trusted.MirAst.UnwindAction`.
    pub fn lean_expr(self) -> String {
        match self {
            Self::Continue => "Trusted.MirAst.UnwindAction.continue_".into(),
            Self::Unreachable => "Trusted.MirAst.UnwindAction.unreachable".into(),
            Self::Terminate { .. } => "Trusted.MirAst.UnwindAction.terminate".into(),
            Self::Cleanup { block } => format!("(Trusted.MirAst.UnwindAction.cleanup {block})"),
        }
    }
}

/// Function calling-convention ABI tag matching `Trusted.MirAst.AbiKind`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum AbiKind {
    #[default]
    Rust,
    C {
        unwind: bool,
    },
    System {
        unwind: bool,
    },
}

impl AbiKind {
    pub const fn is_rust(&self) -> bool {
        matches!(self, Self::Rust)
    }

    pub const fn lean_expr(self) -> &'static str {
        match self {
            Self::Rust => "Trusted.MirAst.AbiKind.rust",
            Self::C { unwind: false } => "(Trusted.MirAst.AbiKind.c false)",
            Self::C { unwind: true } => "(Trusted.MirAst.AbiKind.c true)",
            Self::System { unwind: false } => "(Trusted.MirAst.AbiKind.system false)",
            Self::System { unwind: true } => "(Trusted.MirAst.AbiKind.system true)",
        }
    }

    pub const fn lean_call_abi_expr(self) -> &'static str {
        match self {
            Self::Rust => "Trusted.MirAst.CallAbi.rust",
            Self::C { unwind: false } => "(Trusted.MirAst.CallAbi.c false)",
            Self::C { unwind: true } => "(Trusted.MirAst.CallAbi.c true)",
            Self::System { unwind: false } => "(Trusted.MirAst.CallAbi.system false)",
            Self::System { unwind: true } => "(Trusted.MirAst.CallAbi.system true)",
        }
    }
}

/// Futex effect of [`Terminator::OsSync`], matching
/// `Trusted.MirAst.FutexEff` 1:1.
///
/// `extract::calls::os_sync_futex_eff` produces one only under `--concurrent`
/// for a crate-local `unsafe extern "Rust"` declaration whose definition path
/// ends in `sys::futex::futex_wait` or `sys::futex::futex_wake`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum FutexEff {
    /// `futex_wait` with parameters `futex: &Atomic<u32>`, `expected: u32`,
    /// and `timeout: Option<u64>`, returning `bool`.
    FutexWait,
    /// `futex_wake` with parameter `futex: &Atomic<u32>`, returning `bool`.
    FutexWake,
}

impl FutexEff {
    pub const fn lean_expr(self) -> &'static str {
        match self {
            Self::FutexWait => "Trusted.MirAst.FutexEff.futexWait",
            Self::FutexWake => "Trusted.MirAst.FutexEff.futexWake",
        }
    }

    /// The exact argument types of the futex declaration that this effect
    /// names. Both capture and IR validation compare against this list, and
    /// the return type is always `bool`.
    pub fn arg_tys(self) -> Vec<Ty> {
        let u32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
        let futex_ty = Ty::Ref {
            mutability: Mutability::Shared,
            pointee: Box::new(Ty::Atomic { inner: Box::new(u32_ty.clone()) }),
        };
        match self {
            Self::FutexWait => {
                let u64_ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
                vec![futex_ty, u32_ty, Ty::Option { elem: Box::new(u64_ty) }]
            }
            Self::FutexWake => vec![futex_ty],
        }
    }
}

/// Sysroot calls shared by Profile v2 and Tree Borrows, matching
/// `Trusted.MirAst.CoreCallOp` 1:1. Each profile admits its own subset.
/// The call handlers in `extract::calls` check pinned `core` and `alloc`
/// definitions, including diverging [`Self::PanicAbort`] calls.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CoreCallOp {
    SliceLen,
    SliceGetUncheckedRangeTo,
    SliceGetUncheckedRangeFrom,
    SliceGetUncheckedRange,
    SliceGetUncheckedIndex,
    SliceIndexRange {
        mutability: Mutability,
        elem: Ty,
    },
    SliceIndexRangeFrom {
        mutability: Mutability,
        elem: Ty,
    },
    SliceIndexRangeTo {
        mutability: Mutability,
        elem: Ty,
    },
    SliceLast {
        elem: Ty,
    },
    SliceGet {
        elem: Ty,
    },
    SliceGetRange {
        elem: Ty,
    },
    SliceCopyFromSlice {
        elem: Ty,
    },
    SliceCopyWithin {
        elem: Ty,
    },
    /// `<[T]>::sort_unstable_by_key` with a closure that returns the integer at
    /// the field path `path` of the element.
    SliceSortByKey {
        path: Vec<usize>,
    },
    SliceAsChunksMut {
        elem: Ty,
        len: usize,
    },
    SliceIsEmpty {
        elem: Ty,
    },
    SliceSplitAt {
        mutability: Mutability,
        elem: Ty,
    },
    Slice {
        op: SliceOp,
    },
    NumIsMultipleOf(IntTy),
    NumNextMultipleOf(IntTy),
    NumDivCeil(IntTy),
    NumMidpoint(IntTy),
    NumCheckedAdd(IntTy),
    NumCheckedMul(IntTy),
    NumCheckedSub(IntTy),
    NumCheckedShl(IntTy),
    NumSaturatingAdd(IntTy),
    NumSaturatingSub(IntTy),
    NumSaturatingMul(IntTy),
    NumWrappingShl(IntTy),
    NumWrappingShr(IntTy),
    NumRotateLeft(IntTy),
    NumRotateRight(IntTy),
    NumLeadingZeros(IntTy),
    NumCountOnes(IntTy),
    NumTrailingZeros(IntTy),
    NumCountZeros(IntTy),
    NumSwapBytes(IntTy),
    NumReverseBits(IntTy),
    NumToLe(IntTy),
    NumFromLe(IntTy),
    NumToBe(IntTy),
    NumFromBe(IntTy),
    NumNextPowerOfTwo(IntTy),
    NumIsPowerOfTwo(IntTy),
    NonZeroGet(IntTy),
    NonZeroNew(IntTy),
    NonZeroNewUnchecked(IntTy),
    NumOverflowingAdd(IntTy),
    NumOverflowingSub(IntTy),
    NumOverflowingMul(IntTy),
    CmpMin(IntTy),
    CmpMax(IntTy),
    CmpClamp(IntTy),
    MemReplace {
        ty: Ty,
    },
    MemSwap {
        ty: Ty,
    },
    /// `core::mem::ManuallyDrop::<T>::new(value: T) -> ManuallyDrop<T>`.
    ManuallyDropNew {
        ty: Ty,
    },
    /// `core::mem::ManuallyDrop::<T>::into_inner(slot: ManuallyDrop<T>) -> T`.
    ManuallyDropIntoInner {
        ty: Ty,
    },
    /// `<core::mem::ManuallyDrop<T> as Deref>::deref` (`Shared`) or
    /// `<core::mem::ManuallyDrop<T> as DerefMut>::deref_mut` (`Mut`).
    ManuallyDropDeref {
        mutability: Mutability,
        ty: Ty,
    },
    /// `core::mem::MaybeUninit::<T>::uninit() -> MaybeUninit<T>`.
    MaybeUninitUninit {
        ty: Ty,
    },
    /// `core::mem::MaybeUninit::<T>::new(val: T) -> MaybeUninit<T>`.
    MaybeUninitNew {
        ty: Ty,
    },
    /// `core::mem::MaybeUninit::<T>::zeroed() -> MaybeUninit<T>`.
    MaybeUninitZeroed {
        ty: Ty,
    },
    /// `core::mem::MaybeUninit::<T>::write(&mut self, val: T) -> &mut T`.
    MaybeUninitWrite {
        ty: Ty,
    },
    /// `core::mem::MaybeUninit::<T>::as_ptr(&self) -> *const T`.
    MaybeUninitAsPtr {
        ty: Ty,
    },
    /// `core::mem::MaybeUninit::<T>::as_mut_ptr(&mut self) -> *mut T`.
    MaybeUninitAsMutPtr {
        ty: Ty,
    },
    /// `core::mem::MaybeUninit::<T>::assume_init(self) -> T`.
    MaybeUninitAssumeInit {
        ty: Ty,
    },
    /// `core::mem::MaybeUninit::<T>::assume_init_read(&self) -> T`.
    MaybeUninitAssumeInitRead {
        ty: Ty,
    },
    /// `core::mem::MaybeUninit::<T>::assume_init_ref(&self) -> &T`.
    MaybeUninitAssumeInitRef {
        ty: Ty,
    },
    /// `core::mem::MaybeUninit::<T>::assume_init_mut(&mut self) -> &mut T`.
    MaybeUninitAssumeInitMut {
        ty: Ty,
    },
    MemSizeOf {
        ty: Ty,
    },
    MemZeroed {
        ty: Ty,
    },
    MemSizeOfVal {
        pointee: Ty,
    },
    StrAsBytes,
    /// `core::fmt::Formatter::write_str(&mut self, s: &str) -> fmt::Result`,
    /// modeled as a 3-way demonic choice (`Ok(())`, `Err(fmt::Error)`, or
    /// panic/abort) after validating `&mut Formatter` and `&str`.
    FmtWriteStr,
    /// Machine-wide std_detect result. See everyX86Machine in Lean.
    X86Detect { feature: X86Feature },
    /// `core::intrinsics::simd::simd_splat`, `core::simd::Simd::<T, N>::splat`,
    /// or the NEON splats `vdup_n_u32` and `vdupq_n_u64`.
    SimdSplat {
        ty: Ty,
    },
    /// `core::simd::Simd::<T, N>::from_array`.
    SimdFromArray {
        ty: Ty,
    },
    /// `core::simd::Simd::<T, N>::to_array`.
    SimdToArray {
        ty: Ty,
    },
    /// Multiply unsigned low dwords in each 64-bit lane.
    X86MulEpu32 {
        ty: Ty,
    },
    /// Broadcast the same dword into both halves of every lane.
    X86Set1Epi32 {
        ty: Ty,
    },
    /// Construct the vector with the highest lane first.
    X86SetEpi64 {
        ty: Ty,
    },
    /// Logical right shift by an immediate, zeroing for counts >= 64.
    X86SrliEpi64 {
        ty: Ty,
        imm: usize,
    },
    /// Logical left shift by an immediate, zeroing for counts >= 64.
    X86SlliEpi64 {
        ty: Ty,
        imm: usize,
    },
    /// Shuffle dwords within each 128-bit block.
    X86ShuffleEpi32 {
        ty: Ty,
        imm: usize,
    },
    /// Another x86 intrinsic.
    X86 {
        op: X86Op,
    },
    /// The std_detect detector for `neon`, in dead code only. See
    /// `is_dead_detector`. Lean gives it no result.
    NeonDetect,
    /// `vld1q_u8` or `vld1q_u64`: load the vector `ty` from a pointer to one
    /// of its elements.
    NeonLd1 {
        ty: Ty,
    },
    /// `vst1q_u64`: store the vector `ty` to a pointer to one of its elements.
    NeonSt1 {
        ty: Ty,
    },
    /// `vreinterpretq_u64_u8`. This and the variants below have one signature
    /// each, see `neon_signature`.
    NeonReinterpretU64U8,
    /// `vreinterpretq_u32_u8` preserves the bytes in target byte order.
    NeonReinterpretU32U8,
    /// `vuzp1q_u32` selects even NEON lanes from both vectors.
    NeonUzp1U32,
    /// `vuzp2q_u32` selects odd NEON lanes from both vectors.
    NeonUzp2U32,
    /// `vget_low_u32` returns the low half in NEON lane order.
    NeonGetLowU32,
    /// `vmovn_u64`: keep the low half of each lane.
    NeonMovnU64,
    /// `vshrn_n_u64`: shift right, then keep the low half of each lane.
    NeonShrnU64 {
        imm: usize,
    },
    /// `vextq_u64`: lanes `imm` and `imm + 1` of the two vectors in a row.
    NeonExtU64 {
        imm: usize,
    },
    /// `vshrq_n_u64`: logical right shift, zeroing for a count of 64.
    NeonShrU64 {
        imm: usize,
    },
    /// `vshlq_n_u64`: left shift.
    NeonShlU64 {
        imm: usize,
    },
    /// `vmull_u32`: multiply to lanes of double width.
    NeonMullU32,
    /// `vmlal_u32`: add the product of `vmull_u32` to the first vector.
    NeonMlalU32,
    /// `vmlal_high_u32` uses the high halves of both multiplicands.
    NeonMlalHighU32,
    /// `core::intrinsics::simd::simd_add` on two `ty` operands.
    SimdAdd {
        ty: Ty,
    },
    /// `core::intrinsics::simd::simd_sub` on two `ty` operands.
    SimdSub {
        ty: Ty,
    },
    /// `core::intrinsics::simd::simd_mul` on two `ty` operands.
    SimdMul {
        ty: Ty,
    },
    /// `core::intrinsics::simd::simd_div` on two `ty` operands.
    SimdDiv {
        ty: Ty,
    },
    /// `core::intrinsics::simd::simd_rem` on two `ty` operands.
    SimdRem {
        ty: Ty,
    },
    /// `core::intrinsics::simd::simd_shl` on two `ty` operands.
    SimdShl {
        ty: Ty,
    },
    /// `core::intrinsics::simd::simd_shr` on two `ty` operands.
    SimdShr {
        ty: Ty,
    },
    /// `core::intrinsics::simd::simd_and` on two `ty` operands.
    SimdAnd {
        ty: Ty,
    },
    /// `core::intrinsics::simd::simd_or` on two `ty` operands.
    SimdOr {
        ty: Ty,
    },
    /// `core::intrinsics::simd::simd_xor` on two `ty` operands.
    SimdXor {
        ty: Ty,
    },
    /// `core::intrinsics::simd::simd_eq` on two `ty` operands.
    SimdEq {
        ty: Ty,
    },
    /// `core::intrinsics::simd::simd_ne` on two `ty` operands.
    SimdNe {
        ty: Ty,
    },
    /// `core::intrinsics::simd::simd_lt` on two `ty` operands.
    SimdLt {
        ty: Ty,
    },
    /// `core::intrinsics::simd::simd_le` on two `ty` operands.
    SimdLe {
        ty: Ty,
    },
    /// `core::intrinsics::simd::simd_gt` on two `ty` operands.
    SimdGt {
        ty: Ty,
    },
    /// `core::intrinsics::simd::simd_ge` on two `ty` operands.
    SimdGe {
        ty: Ty,
    },
    PtrCast {
        mutability: Mutability,
    },
    OptionIsSome {
        inner: Ty,
    },
    OptionIsNone {
        inner: Ty,
    },
    OptionTake {
        inner: Ty,
    },
    OptionUnwrap {
        inner: Ty,
    },
    /// Option::as_ref or Option::as_mut returns a loan on the
    /// active field.
    OptionBorrow {
        mutability: Mutability,
        inner: Ty,
    },
    /// Option::expect. Preserve the message as the second argument.
    OptionExpect {
        inner: Ty,
    },
    /// Option::unwrap_or (explicit argument) or Option::unwrap_or_default.
    OptionFallback {
        use_default: bool,
    },
    /// `<Result<ok, err> as Try>::branch`.
    TryBranchResult {
        ok: Ty,
        err: Ty,
    },
    /// `<Option<inner> as Try>::branch`.
    TryBranchOption {
        inner: Ty,
    },
    /// `FromResidual<Result<Infallible, err>>::from_residual` for
    /// `Result<ok, err>` (the identity `From` on `err`).
    FromResidualResult {
        ok: Ty,
        err: Ty,
    },
    /// `<Option<inner> as FromResidual<Option<Infallible>>>::from_residual`.
    FromResidualOption {
        inner: Ty,
    },
    DefaultVal {
        ty: Ty,
    },
    RefIntPartialEq {
        int_ty: IntTy,
        is_ne: bool,
    },
    /// `<int as core::cmp::Ord>::cmp(&self, other: &Self) -> Ordering` for
    /// primitive integers (`i8..=i128`, `isize`, `u8..=u128`, `usize`).
    RefIntOrdCmp {
        int_ty: IntTy,
    },
    /// Two &[u8] arguments, or two &&[u8] for forwarding impls.
    ByteSliceCmp {
        op: BinOp,
        by_ref: bool,
    },
    OrderingTest {
        op: BinOp,
    },
    OrderingEq {
        is_ne: bool,
    },
    ArrayAsSlice,
    SliceAsRefBytes,
    UnitPartialEq {
        is_ne: bool,
    },
    /// `<T as core::clone::Clone>::clone(&self) -> Self` for primitive `Copy`
    /// scalars (`bool`, `char`, and integer widths).
    ScalarClone {
        ty: Ty,
    },
    PtrAdd {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrOffset {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrSub {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrWrappingOffset {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrWrappingAdd {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrWrappingSub {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrByteOffset {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrByteAdd {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrByteSub {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrWrappingByteOffset {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrWrappingByteAdd {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrWrappingByteSub {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrIsNull {
        mutability: Mutability,
        pointee: Ty,
    },
    /// `core::ptr::null::<T>() -> *const T` (`.shared`) or
    /// `core::ptr::null_mut::<T>() -> *mut T` (`.mut`).
    PtrNull {
        mutability: Mutability,
        pointee: Ty,
    },
    /// `core::ptr::slice_from_raw_parts::<T>(data: *const T, len: usize) -> *const [T]`
    /// (`.shared`) or `core::ptr::slice_from_raw_parts_mut::<T>(data: *mut T, len: usize) -> *mut [T]`
    /// (`.mut`).
    PtrSliceFromRawParts {
        mutability: Mutability,
        elem: Ty,
    },
    PtrIsAligned {
        mutability: Mutability,
        pointee: Ty,
    },
    /// `<*const T>::align_offset(self, align: usize) -> usize` (`.shared`) or
    /// `<*mut T>::align_offset` (`.mut`).
    PtrAlignOffset {
        mutability: Mutability,
        pointee: Ty,
    },
    PtrReadUnaligned {
        mutability: Mutability,
        ty: Ty,
    },
    PtrWriteUnaligned {
        ty: Ty,
    },
    PtrCopyNonoverlapping {
        src_mutability: Mutability,
        elem: Ty,
    },
    PtrCopyFromNonoverlapping {
        elem: Ty,
    },
    PtrRead {
        mutability: Mutability,
        ty: Ty,
    },
    PtrWrite {
        ty: Ty,
    },
    PtrCopy {
        src_mutability: Mutability,
        elem: Ty,
    },
    PtrCopyFrom {
        elem: Ty,
    },
    PtrSwap {
        ty: Ty,
    },
    /// `core::ptr::NonNull::<T>::new_unchecked(ptr: *mut T)`, on the `*mut T`
    /// model of `NonNull<T>` (`extract::non_null_core_call_op`).
    NonNullNewUnchecked {
        pointee: Ty,
    },
    /// `core::slice::<impl [T]>::as_ptr(&self) -> *const T`.
    SliceAsPtr {
        elem: Ty,
    },
    /// `core::slice::<impl [T]>::as_mut_ptr(&mut self) -> *mut T`.
    SliceAsMutPtr {
        elem: Ty,
    },
    /// `core::slice::from_raw_parts<'a, T>(data: *const T, len: usize) -> &'a [T]`.
    SliceFromRawParts {
        elem: Ty,
    },
    /// `core::slice::from_raw_parts_mut<'a, T>(data: *mut T, len: usize) -> &'a mut [T]`.
    SliceFromRawPartsMut {
        elem: Ty,
    },
    UsizeUncheckedSub,
    SliceIter,
    SliceIntoIter,
    SliceEnumerate,
    SliceZip,
    SliceChunksExact,
    SliceNext,
    Iterator {
        op: super::IteratorOp,
    },
    RangeInclusiveNew,
    RangeRev,
    ResultMapSome,
    BoolThenSome,
    RangeIntoIter,
    RangeNext,
    CowAsBytes,
    CowClone,
    CowFromSlice,
    CowFromVec,
    CowIdentity,
    CowIntoOwned,
    BoundAsRef,
    /// Both endpoints on core::ops::RangeFull are unbounded.
    RangeFullBound,
    /// start_bound or end_bound on a half-open word or byte-key range.
    RangeKeyBound {
        end: bool,
    },
    /// The reflexive Borrow impl on a word or shared byte slice.
    BorrowKey,
    /// Bound<&Vec<u8>>::map(Vec::as_slice), with a checked function item.
    BoundMapBytes,
    VecIndexFull,
    ArcAsBytes,
    /// Read the data pointer behind a borrowed Arc of a service.
    ArcServiceRef,
    /// Checked sequential clone of a byte Arc into a returned wrapper.
    ArcCloneBytes,
    /// Copy a shared slice into a fresh Vec using TrivialClone.
    SliceToVecBytes,
    IterChain,
    RangeIsEmpty,
    OptionOrRange,
    OptionEqWordRef,
    VecIsEmpty,
    VecClearWord,
    VecTakeWord,
    SliceFirstWord,
    SliceReverseWord,
    OptionGtWordRef,
    DequeExtend,
    DequePushFront,
    DequeReserve,
    DequeLen,
    VecExtendMove,
    OptionMapToVec,
    VecIntoIterNextBack,
    VecIntoIterRev,
    OptionVecAsDeref,
    OptionCloneVec,
    SliceLastMut,
    VecPop,
    SliceToVecUsize,
    StrToString,
    StringAsStr,
    VecIntoIter,
    VecIntoIterNext,
    /// Collect Map<IntoIter<Cow<[u8]>>, Cow::into_owned> in place.
    VecCollectOwned,
    SliceTake,
    SliceMap,
    /// Attach a static predicate to a zip of two shared byte iterators.
    SliceTakeWhile,
    RangeLen,
    RangeClone,
    SliceWindows,
    IntToLeBytes {
        int_ty: IntTy,
    },
    IntFromLeBytes {
        int_ty: IntTy,
    },
    IntToBeBytes {
        int_ty: IntTy,
    },
    IntFromBeBytes {
        int_ty: IntTy,
    },
    IntToNeBytes {
        int_ty: IntTy,
    },
    IntFromNeBytes {
        int_ty: IntTy,
    },
    /// `<$large as core::convert::From<$small>>::from(small: $small) -> $large`
    /// with `src = $small` and `dst = $large`, one of the lossless integer
    /// conversions that [`IntTy::lossless_from_admitted`] lists. Capture also
    /// emits it for `<$small as core::convert::Into<$large>>::into`, whose
    /// blanket impl forwards to that `from`
    /// (`extract::try_verify_sysroot_int_from_call`).
    IntFrom {
        src: IntTy,
        dst: IntTy,
    },
    /// `<$target as core::convert::TryFrom<$source>>::try_from`, which takes
    /// a `$source` and returns
    /// `Result<$target, core::num::TryFromIntError>`, with `src = $source`
    /// and `dst = $target`: one of the checked integer conversions that
    /// [`IntTy::checked_try_from_admitted`] admits. Capture also emits it for
    /// `<$source as core::convert::TryInto<$target>>::try_into`, whose blanket
    /// impl forwards to that `try_from`
    /// (`extract::try_verify_sysroot_int_try_from_call`).
    IntTryFrom {
        src: IntTy,
        dst: IntTy,
    },
    ArrayEq {
        elem: Ty,
        len: usize,
    },
    /// `<[elem]>::first_chunk::<len>`, which takes `&[elem]` and returns
    /// `Option<&[elem; len]>`: `None` when the slice is shorter than `len`,
    /// else a reference to its first `len` elements.
    SliceFirstChunk {
        elem: Ty,
        len: usize,
    },
    /// `<[elem]>::last_chunk::<len>`, which takes `&[elem]` and returns
    /// `Option<&[elem; len]>`: `None` when the slice is shorter than `len`,
    /// else a reference to its last `len` elements.
    SliceLastChunk {
        elem: Ty,
        len: usize,
    },
    /// `<[elem]>::as_chunks::<len>`, which takes `&[elem]` and returns
    /// `(&[[elem; len]], &[elem])`: the longest prefix whose length is a
    /// multiple of `len`, viewed as chunks, and the remainder. Panics when
    /// `len == 0`.
    SliceAsChunks {
        elem: Ty,
        len: usize,
    },
    /// `<&[elem; len] as core::convert::TryFrom<&[elem]>>::try_from`, which
    /// takes `&[elem]` and returns
    /// `Result<&[elem; len], core::array::TryFromSliceError>`: `Ok` exactly
    /// when the slice length is `len`. Capture also emits it for the
    /// `core::convert::TryInto` call that forwards to it
    /// (`extract::try_verify_sysroot_slice_to_array_call`).
    ArrayRefTryFromSlice {
        elem: Ty,
        len: usize,
    },
    /// `<[elem; len] as core::convert::TryFrom<&[elem]>>::try_from`, which
    /// takes `&[elem]` and returns
    /// `Result<[elem; len], core::array::TryFromSliceError>`: `Ok` with a copy
    /// of the elements exactly when the slice length is `len`. Capture also
    /// emits it for the `core::convert::TryInto` call that forwards to it.
    ArrayTryFromSlice {
        elem: Ty,
        len: usize,
    },
    VecNew {
        elem: Ty,
    },
    VecWithCapacity {
        elem: Ty,
    },
    VecLen,
    /// `alloc::vec::Vec::<T>::as_ptr(&self) -> *const T` or
    /// `as_mut_ptr(&mut self) -> *mut T`. Tree Borrows only.
    VecAsPtr {
        mutability: Mutability,
        elem: Ty,
    },
    VecPush,
    VecPushPath,
    VecResize,
    VecExtendFromSlice,
    VecIndex,
    VecIndexRange,
    VecIndexMut,
    VecDeref,
    VecDerefMut,
    VecReserve,
    Vec {
        op: VecOp,
    },
    Structural {
        op: StructuralOp,
    },
    BoxFromVec,
    BoxDeref,
    BoxDerefMut,
    BoxClone,
    BoxNew {
        pointee: Ty,
    },
    BtreeSet {
        op: BTreeSetOp,
    },
    PanicAbort,
    PartialEqNe {
        ty: Ty,
    },
    MemAlignOfVal {
        pointee: Ty,
    },
    /// `core::cell::UnsafeCell::<T>::new(value: T) -> UnsafeCell<T>`
    /// (Profile v3 TB).
    UnsafeCellNew {
        inner: Ty,
    },
    /// `core::cell::UnsafeCell::<T>::get(&self) -> *mut T` (Profile v3 TB).
    UnsafeCellGet {
        inner: Ty,
    },
    /// `core::cell::UnsafeCell::<T>::raw_get(this: *const Self) -> *mut T`
    /// (Profile v3 TB).
    UnsafeCellRawGet {
        inner: Ty,
    },
    /// `core::cell::UnsafeCell::<T>::get_mut(&mut self) -> &mut T`
    /// (Profile v3 TB).
    UnsafeCellGetMut {
        inner: Ty,
    },
    /// `core::cell::UnsafeCell::<T>::into_inner(self) -> T` (Profile v3 TB).
    UnsafeCellIntoInner {
        inner: Ty,
    },
    /// `core::cell::Cell::<T>::new(value: T) -> Cell<T>` (Profile v3 TB).
    CellNew {
        inner: Ty,
    },
    /// `core::cell::Cell::<T>::as_ptr(&self) -> *mut T` (Profile v3 TB).
    CellAsPtr {
        inner: Ty,
    },
    /// `core::cell::Cell::<T>::get(&self) -> T` (Profile v3 TB).
    CellGet {
        inner: Ty,
    },
    /// `core::cell::Cell::<T>::set(&self, val: T)` (Profile v3 TB).
    CellSet {
        inner: Ty,
    },
    /// `core::cell::Cell::<T>::replace(&self, val: T) -> T` (Profile v3 TB).
    CellReplace {
        inner: Ty,
    },
    /// `core::cell::Cell::<T>::get_mut(&mut self) -> &mut T` (Profile v3 TB).
    CellGetMut {
        inner: Ty,
    },
    /// `core::cell::Cell::<T>::into_inner(self) -> T` (Profile v3 TB).
    CellIntoInner {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::new(v: T) -> Atomic<T>`.
    AtomicNew {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::load(&self, order: Ordering) -> T`.
    AtomicLoad {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::store(&self, val: T, order: Ordering)`.
    AtomicStore {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::swap(&self, val: T, order: Ordering) -> T`.
    AtomicSwap {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::compare_exchange`.
    AtomicCompareExchange {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::compare_exchange_weak`.
    AtomicCompareExchangeWeak {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::fetch_add`.
    AtomicFetchAdd {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::fetch_sub`.
    AtomicFetchSub {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::fetch_and`.
    AtomicFetchAnd {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::fetch_or`.
    AtomicFetchOr {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::fetch_xor`.
    AtomicFetchXor {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::fetch_max`.
    AtomicFetchMax {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::fetch_min`.
    AtomicFetchMin {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::as_ptr(&self) -> *mut T`.
    AtomicAsPtr {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::get_mut(&mut self) -> &mut T`.
    AtomicGetMut {
        inner: Ty,
    },
    /// `core::sync::atomic::Atomic::<T>::into_inner(self) -> T`.
    AtomicIntoInner {
        inner: Ty,
    },
    /// `core::sync::atomic::fence(order: Ordering)`.
    AtomicFence,
    /// `core::sync::atomic::compiler_fence(order: Ordering)`.
    AtomicCompilerFence,
    /// `core::hint::spin_loop()`.
    SpinLoop,
    /// `core::result::Result::<T, E>::is_ok(&self) -> bool`.
    ResultIsOk {
        ok_ty: Ty,
        err_ty: Ty,
    },
    /// `core::result::Result::<T, E>::is_err(&self) -> bool`.
    ResultIsErr {
        ok_ty: Ty,
        err_ty: Ty,
    },
    /// `core::result::Result::<T, E>::unwrap(self) -> T`, for plain-data `T`
    /// and an `E` whose `Debug` impl capture admits
    /// (`core::num::TryFromIntError`).
    ResultUnwrap {
        ok_ty: Ty,
        err_ty: Ty,
    },
}

impl CoreCallOp {
    /// For a lane-wise `core::intrinsics::simd` binary intrinsic
    /// (`simd_{add, sub, mul, div, rem, shl, shr, and, or, xor}` and the
    /// comparisons `simd_{eq, ne, lt, le, gt, ge}`), its operand vector type
    /// and whether it is a comparison, which returns an integer mask vector
    /// instead of the operand type.
    pub fn simd_lanewise(&self) -> Option<(&Ty, bool)> {
        match self {
            CoreCallOp::SimdAdd { ty }
            | CoreCallOp::SimdSub { ty }
            | CoreCallOp::SimdMul { ty }
            | CoreCallOp::SimdDiv { ty }
            | CoreCallOp::SimdRem { ty }
            | CoreCallOp::SimdShl { ty }
            | CoreCallOp::SimdShr { ty }
            | CoreCallOp::SimdAnd { ty }
            | CoreCallOp::SimdOr { ty }
            | CoreCallOp::SimdXor { ty } => Some((ty, false)),
            CoreCallOp::SimdEq { ty }
            | CoreCallOp::SimdNe { ty }
            | CoreCallOp::SimdLt { ty }
            | CoreCallOp::SimdLe { ty }
            | CoreCallOp::SimdGt { ty }
            | CoreCallOp::SimdGe { ty } => Some((ty, true)),
            _ => None,
        }
    }
}

/// A `core::num` arithmetic method that Profile v1 calls through its pinned
/// sysroot body (`Trusted.MirAst.SysrootNumKind`). Profile v2 instead models
/// its `core` calls atomically through [`CoreCallOp`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SysrootNumKind {
    UncheckedAdd,
    UncheckedSub,
    UncheckedMul,
    WrappingAdd,
    WrappingSub,
    WrappingMul,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct SysrootNumOp {
    pub kind: SysrootNumKind,
    pub ty: IntTy,
}

/// Return slot followed by the callback's complete formal parameter list.
/// Each call takes the captured environment by value, even on the branch
/// where the closure is discarded. No admitted environment needs drop.
pub(super) fn edit_callback(via: &CallVia, args: &[Ty], dst: &Ty) -> Option<Vec<Ty>> {
    let [src, env] = args else { return None };
    match via {
        CallVia::ResultAndThen if env.is_edit_env() => {
            let (Ty::Unit, err) = src.adt_result_payloads()? else { return None };
            let (_, out_err) = dst.adt_result_payloads()?;
            (err == out_err && dst.is_edit_result())
                .then(|| vec![dst.clone(), env.clone(), Ty::Unit])
        }
        CallVia::ResultInspectErr if env.is_edit_env() && src == dst => {
            let (Ty::Bool, err) = src.adt_result_payloads()? else { return None };
            err.is_storage_error().then(|| {
                vec![
                    Ty::Unit,
                    env.clone(),
                    Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(err.clone()) },
                ]
            })
        }
        CallVia::OptionInsertWith if env.is_run_env() => {
            let Ty::Ref { mutability: Mutability::Mut, pointee } = src else { return None };
            let inner = pointee.adt_option_payload()?;
            (inner.is_leaf_run()
                && matches!(dst, Ty::Ref { mutability: Mutability::Mut, pointee }
                if &**pointee == inner))
            .then(|| vec![inner.clone(), env.clone()])
        }
        _ => None,
    }
}

/// How a [`Terminator::CallVia`] reaches its captured callee
/// (`Trusted.MirAst.CallVia`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CallVia {
    /// bool::then on an owned, drop-free FnOnce environment.
    BoolThen,
    /// Bound::map keeps the tag and skips the callback on Unbounded.
    BoundMap,
    /// Option::map calls the static FnOnce body only on Some.
    OptionMap,
    /// Option::map_or uses the default on None and calls the mapper on Some.
    OptionMapOr,
    /// Option::is_none_or calls a predicate only on the active payload.
    OptionNoneOr,
    /// Call the captured consuming closure only on Ok(()).
    ResultAndThen,
    /// Retain the error while calling the observer on a shared loan.
    ResultInspectErr,
    /// Evaluate a deferred initializer only for the vacant variant.
    OptionInsertWith,
    /// Iterator::all on a borrowed Windows<usize>, calling FnMut per item.
    WindowsAll,
    /// Default Iterator::sum over a private Map cursor on a shared
    /// usize slice or a Take-bounded byte-Cow slice.
    MappedSum,
    /// Extend the destination with a statically mapped range of children.
    ExtendMap,
    /// Choose the preserved or inserted mapper on a private Chain.
    ChainNext { inserted: usize },
    /// Advance a borrowed map and invoke its callback once on Some.
    MapNext,
    /// Collect a mapped ring or range with a static callback.
    CollectMap,
    /// Apply the captured frame converter in place. Keep the nominal
    /// FnDef on the map and the selected local body's canonical name
    /// together, even when two items have the same signature.
    PathCollect { mapper: u32, identity: String },
    /// Invoke a static predicate until it fails or one input is exhausted.
    PrefixCount,
    /// `<&A as PartialEq<&B>>::{eq, ne}`, calling `A::eq` (or an overriding
    /// `A::ne`) with the two dereferenced arguments; `negate` negates the
    /// result for the provided `ne`.
    RefPartialEq { negate: bool },
    /// `<Box<T> as Clone>::clone` for a crate-local `T = pointee` that is not
    /// `TrivialClone`, calling `T::clone` with `&**self` between allocating
    /// the box and writing the result into it.
    BoxClone { pointee: Ty },
    /// `PartialOrd`'s provided `lt` (`greater = false`, `or_equal = false`),
    /// `le` (`false`, `true`), `gt` (`true`, `false`), or `ge` (`true`, `true`)
    /// for `Self = Rhs = A` with a crate-local `A`, calling `A::partial_cmp`
    /// with the two arguments unchanged and mapping its `Option<Ordering>` to
    /// a `bool`.
    PartialOrd { greater: bool, or_equal: bool },
}

/// A single virtual method slot inside [`VTableDesc`]
/// (`Trusted.MirAst.VTableMethodEntry`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VTableMethodEntry {
    pub slot_idx: usize,
    pub callee: usize,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub requires_mut: bool,
}

/// Static vtable descriptor for one `(trait_id, concrete_ty)` pair
/// (`Trusted.MirAst.VTableDesc`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VTableDesc {
    pub trait_id: u32,
    pub concrete_ty: Ty,
    pub size: usize,
    pub align_log2: u32,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub methods: Vec<VTableMethodEntry>,
}

impl VTableDesc {
    pub(super) fn ast_nodes(&self) -> usize {
        4 + self.concrete_ty.ast_nodes() + self.methods.len() * 3
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Terminator {
    Goto {
        block: u32,
    },
    SwitchInt {
        operand: Operand,
        #[serde(serialize_with = "serialize_switch_targets_decimal")]
        targets: Vec<(u128, u32)>,
        otherwise: u32,
    },
    Assert {
        cond: Operand,
        expected: bool,
        msg: AssertKind,
        target: u32,
        unwind: UnwindAction,
    },
    CoreCall {
        op: CoreCallOp,
        args: Vec<Operand>,
        dst: Place,
        target: Option<u32>,
        unwind: UnwindAction,
    },
    Call {
        callee: usize,
        args: Vec<Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: UnwindAction,
    },
    SysrootCall {
        op: SysrootNumOp,
        args: Vec<Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: UnwindAction,
    },
    /// Call to `core::cmp::PartialEq::ne`'s default body on a crate-local
    /// type whose `PartialEq` impl does not override `ne`, executed as a call
    /// to that impl's `eq` (`Program::bodies[eq_callee]`) whose result is
    /// negated. Like [`Terminator::Call`], it is resolved from a crate-local
    /// callee when the program is assembled.
    CallNe {
        eq_callee: usize,
        args: Vec<Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: UnwindAction,
    },
    /// Call of the sysroot function that `via` names, executed as the call
    /// of `Program::bodies[callee]` that its body makes. Like
    /// [`Terminator::Call`], it is resolved from a crate-local callee when the
    /// program is assembled.
    CallVia {
        via: CallVia,
        callee: usize,
        args: Vec<Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: UnwindAction,
    },
    /// Dynamic dispatch through a trait-object vtable slot
    /// (`Trusted.MirAst.TerminatorKind.vtableCall`).
    VtableCall {
        trait_id: u32,
        slot_idx: usize,
        args: Vec<Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: UnwindAction,
    },
    /// Indirect call through a `Ty::FnPtr` operand
    /// (`Trusted.MirAst.TerminatorKind.callIndirect`).
    CallIndirect {
        #[serde(default, skip_serializing_if = "AbiKind::is_rust")]
        abi: AbiKind,
        func: Operand,
        args: Vec<Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: UnwindAction,
    },
    /// OS synchronization call to an authenticated crate-local futex
    /// declaration (`Trusted.MirAst.TerminatorKind.osSync`), admitted only
    /// under `AliasingMode::ConcurrentV2`.
    OsSync {
        eff: FutexEff,
        args: Vec<Operand>,
        dst: Place,
        target: Option<u32>,
        unwind: UnwindAction,
    },
    /// `Drop` of an unprojected local or `*r` dereference (`r: &mut Vec<T>` or
    /// `&mut Box<P>`) whose drop glue is admitted in Profile v2.
    Drop {
        place: Place,
        target: u32,
        unwind: UnwindAction,
    },
    Ret,
    Unreachable,
    UnwindResume,
    Unsupported,
}

/// Pairwise local-disjointness of `.move` call operands and `dst`, allowing
/// projected `.copyPlace` operands while rejecting projected `.movePlace`,
/// duplicate `.move` locals, and `dst` aliasing a `.move` local — matching
/// `Trusted.MirSemantics.moveDefinitelyDisjoint` 1:1.
pub(super) fn check_move_definitely_disjoint(args: &[Operand], dst: u32) -> Result<(), String> {
    let mut seen = BTreeSet::new();
    for arg in args {
        match arg {
            Operand::Move { local } if !seen.insert(*local) => {
                return Err(format!("duplicate Move operand local _{local} in call"));
            }
            Operand::MovePlace { .. } => {
                return Err("projected MovePlace operand is unsupported in call".into());
            }
            _ => {}
        }
    }
    if !seen.insert(dst) {
        return Err(format!("call destination _{dst} aliases a Move operand"));
    }
    Ok(())
}

/// Pairwise local-disjointness of `.move` call operands and `dst`, matching
/// `Trusted.MirSemantics.moveDefinitelyDisjoint`.
pub(super) fn check_move_disjoint(args: &[Operand], dst: u32) -> Result<(), String> {
    let mut seen = BTreeSet::new();
    for arg in args {
        match arg {
            Operand::Move { local } if !seen.insert(*local) => {
                return Err(format!("duplicate Move operand local _{local} in call"));
            }
            Operand::CopyPlace { .. } | Operand::MovePlace { .. } => {
                return Err("call operands must be unprojected locals or constants".into());
            }
            _ => {}
        }
    }
    if !seen.insert(dst) {
        return Err(format!("call destination _{dst} aliases a Move operand"));
    }
    Ok(())
}

/// Check a [`Terminator::CallVia`] against its resolved callee, mirroring
/// the signature checks of `evalCallViaV2` and `evalCallTb`.
pub(super) fn check_call_via_callee(
    local_tys: &[Ty],
    via: &CallVia,
    args: &[Operand],
    dst: u32,
    callee_body: &Body,
    bodies: &[Body],
) -> Result<(), String> {
    let arg_ty = |op: &Operand| match op {
        Operand::Copy { local } | Operand::Move { local } => {
            local_tys.get(*local as usize).cloned()
        }
        Operand::Constant { ty, .. } => Some(ty.clone()),
        Operand::CopyPlace { .. } | Operand::MovePlace { .. } => None,
    };
    let params = callee_body.local_tys.iter().skip(1).take(callee_body.arg_count);
    match via {
        CallVia::ChainNext { inserted } => {
            let [Operand::Move { local }] = args else {
                return Err("chain requires a moved mutable reference".into());
            };
            let Some(Ty::Ref { mutability: Mutability::Mut, pointee }) =
                local_tys.get(*local as usize)
            else {
                return Err("missing chain receiver".into());
            };
            let Some([_, f, view, g, _, _]) = pointee.slice_iterator_fields() else {
                return Err("incomplete chain cursor".into());
            };
            let out = local_tys
                .get(dst as usize)
                .and_then(Ty::child_option)
                .ok_or("expected optional child")?;
            let middle = bodies.get(*inserted).ok_or("missing inserted child mapper")?;
            let word = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
            if !pointee.complete_child_chain()
                || callee_body.arg_count != 2
                || middle.arg_count != 2
                || !matches!(callee_body.local_tys.as_slice(), [ret, env, item, ..]
                    if ret.child_fields() == Some(out) && env == f && item == &word)
                || !matches!(middle.local_tys.as_slice(),
                    [ret, Ty::Ref { pointee: recv, .. },
                        Ty::Ref { mutability: Mutability::Shared, pointee: input }, ..]
                    if ret.child_fields() == Some(out) && **recv == *g
                        && view.record_slice_element() == Some(input))
            {
                return Err("incompatible chain callbacks".into());
            }
        }
        CallVia::PrefixCount => {
            let [Operand::Move { local }] = args else {
                return Err("prefix count consumes its iterator".into());
            };
            let Some(env) = local_tys.get(*local as usize).and_then(Ty::prefix_env) else {
                return Err("invalid prefix count cursor".into());
            };
            let word = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
            let [
                Ty::Bool,
                Ty::Ref { pointee: closure, .. },
                Ty::Ref { mutability: Mutability::Shared, pointee: item },
                ..,
            ] = callee_body.local_tys.as_slice()
            else {
                return Err("invalid prefix predicate parameters".into());
            };
            if callee_body.arg_count != 2
                || local_tys.get(dst as usize) != Some(&word)
                || closure.as_ref() != env
                || !item.is_prefix_pair()
            {
                return Err("prefix count predicate signature mismatch".into());
            }
        }
        CallVia::PathCollect { mapper, identity } => {
            let [it @ Operand::Move { .. }] = args else {
                return Err("expected one moved path argument".into());
            };
            let map = arg_ty(it).ok_or("indirect path map")?;
            let input =
                map.path_input(*mapper, identity).ok_or("missing path frame or wrong mapper")?;
            if identity.is_empty() || callee_body.identity() != identity {
                return Err("path mapper body mismatch".into());
            }
            let Some(Ty::Vec { elem }) = local_tys.get(dst as usize) else {
                return Err("expected an owned path destination".into());
            };
            if callee_body.arg_count != 1
                || callee_body.local_tys.first() != Some(&**elem)
                || callee_body.local_tys.get(1) != Some(input)
            {
                return Err("path mapper signature mismatch".into());
            }
        }
        CallVia::CollectMap | CallVia::MapNext => {
            let [Operand::Move { local }] = args else {
                return Err("mapped iterator needs a single move".into());
            };
            let src = local_tys.get(*local as usize).ok_or("missing mapped iterator")?;
            let out = local_tys.get(dst as usize).ok_or("missing mapped result")?;
            let [ret, Ty::Ref { mutability, pointee: env }, item, ..] =
                callee_body.local_tys.as_slice()
            else {
                return Err("invalid mapped callback parameters".into());
            };
            let word = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
            let borrow =
                |t: &Ty| Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(t.clone()) };
            let valid = match (via, src, out) {
                (
                    CallVia::MapNext,
                    Ty::Ref { mutability: Mutability::Mut, pointee },
                    Ty::Option { elem },
                ) => {
                    ret == &word
                        && **elem == word
                        && pointee.mapped_slice().is_some_and(|(e, f)| {
                            e.is_byte_pair() && **env == *f && *item == borrow(e)
                        })
                }
                (CallVia::CollectMap, it, Ty::Vec { elem }) if it.is_entry_map() => {
                    // Only the mutable receiver is modeled for the entry
                    // mapper. An Fn body would need a shared reborrow.
                    *mutability == Mutability::Mut
                        && matches!(it.slice_iterator_fields(), Some([a, _, f])
                            if **env == *f && a.record_slice_element().is_some_and(|e| *item == borrow(e)))
                        && elem.is_byte_pair()
                        && (**elem == *ret
                            || matches!(ret, Ty::Tuple { fields } if fields.len() == 2
                        && fields.iter().all(Ty::is_shared_bytes)))
                }
                (CallVia::CollectMap, it, Ty::Vec { elem }) if it.is_bound_iter() => {
                    matches!(it.slice_iterator_fields(), Some([Ty::Vec { elem: e }, f])
                        if **env == *f && *item == **e)
                        && elem.is_spliced_child()
                        && elem.v2_layout() == Some((64, 4))
                        && **elem == *ret
                }
                (CallVia::CollectMap, it, Ty::Vec { elem }) => {
                    elem.is_storage_record()
                        && **elem == *ret
                        && *item == word
                        && it.branch_mapper() == Some(env.as_ref())
                }
                _ => false,
            };
            if !valid || callee_body.arg_count != 2 {
                return Err("mapped callback signature mismatch".into());
            }
        }
        CallVia::ExtendMap => {
            let [Operand::Move { local: first }, Operand::Move { local: second }] = args else {
                return Err("mapped extend requires two moves".into());
            };
            let Some(Ty::Ref { mutability: Mutability::Mut, pointee }) =
                local_tys.get(*first as usize)
            else {
                return Err("invalid extend receiver".into());
            };
            let Ty::Vec { elem } = &**pointee else { return Err("expected a vector".into()) };
            let Some(env) = local_tys.get(*second as usize).and_then(Ty::branch_mapper) else {
                return Err("missing range mapper".into());
            };
            let [ret, Ty::Ref { pointee: closure, .. }, item, ..] =
                callee_body.local_tys.as_slice()
            else {
                return Err("invalid extension mapper parameters".into());
            };
            if callee_body.arg_count != 2
                || !elem.is_spliced_child()
                || local_tys.get(dst as usize) != Some(&Ty::Unit)
                || closure.as_ref() != env
                || ret != elem.as_ref()
                || *item != Ty::Int(IntTy { width: IntWidth::Isize, signed: false })
            {
                return Err("extension mapper signature mismatch".into());
            }
        }
        CallVia::MappedSum => {
            let [Operand::Move { local }] = args else {
                return Err("mapped sum consumes its iterator".into());
            };
            let Some((elem, env)) = local_tys.get(*local as usize).and_then(Ty::mapped_slice) else {
                return Err("invalid mapped sum cursor".into());
            };
            let word = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
            let [
                ret,
                Ty::Ref { pointee: closure, mutability },
                Ty::Ref { mutability: Mutability::Shared, pointee: item },
                ..,
            ] = callee_body.local_tys.as_slice()
            else {
                return Err("invalid mapper parameters".into());
            };
            if callee_body.arg_count != 2
                || local_tys.get(dst as usize) != Some(&word)
                || *ret != word
                || closure.as_ref() != env
                || (*elem == word && *mutability != Mutability::Mut)
                || item.as_ref() != elem
            {
                return Err("mapped sum callback signature mismatch".into());
            }
        }
        CallVia::WindowsAll => {
            let [cursor, closure] = args else {
                return Err("Windows::all expects a cursor and a closure".into());
            };
            let [Ty::Bool, Ty::Ref { pointee: env, .. }, item, ..] =
                callee_body.local_tys.as_slice()
            else {
                return Err("invalid Windows predicate parameters".into());
            };
            if callee_body.arg_count != 2
                || local_tys.get(dst as usize) != Some(&Ty::Bool)
                || !env.is_empty_env()
                || arg_ty(closure).as_ref() != Some(&**env)
                || arg_ty(cursor).as_ref().and_then(Ty::window_item) != Some(item)
            {
                return Err("Windows predicate signature mismatch".into());
            }
        }
        CallVia::ResultAndThen | CallVia::ResultInspectErr | CallVia::OptionInsertWith => {
            let tys = args
                .iter()
                .map(arg_ty)
                .collect::<Option<Vec<_>>>()
                .ok_or("indirect edit callback operand")?;
            let out = local_tys.get(dst as usize).ok_or("missing callback destination")?;
            let want = edit_callback(via, &tys, out).ok_or("invalid edit callback operands")?;
            if callee_body.arg_count + 1 != want.len() || !callee_body.local_tys.starts_with(&want)
            {
                return Err("edit callback signature mismatch".into());
            }
        }
        CallVia::OptionNoneOr => {
            let [opt, pred] = args else { return Err("is_none_or expects two arguments".into()) };
            let [ret, receiver, param, ..] = callee_body.local_tys.as_slice() else {
                return Err("missing is_none_or callback parameters".into());
            };
            let Some(env) = arg_ty(pred) else { return Err("missing predicate".into()) };
            if callee_body.arg_count != 2
                || *ret != Ty::Bool
                || local_tys.get(dst as usize) != Some(ret)
                || !(matches!(param, Ty::Ref { mutability: Mutability::Shared, pointee }
                    if pointee.is_leaf_cursor() && env.is_empty_env())
                    || param.shared_word() && env.is_gap_env() && receiver == &env)
                || !arg_ty(opt).is_some_and(|t| super::body::tb_option_input(&t, param))
                || !(receiver == &env
                    || matches!(receiver, Ty::Ref { pointee, .. } if **pointee == env))
            {
                return Err("is_none_or callback signature mismatch".into());
            }
        }
        CallVia::OptionMapOr => {
            let [opt, fallback, closure] = args else {
                return Err("Option::map_or expects an Option, default and closure".into());
            };
            let src = arg_ty(opt);
            let (Some(input), Some(env)) = (src.as_ref().and_then(Ty::struct_option_payload), arg_ty(closure))
            else {
                return Err("invalid Option::map_or operands".into());
            };
            let [ret, receiver, param, ..] = callee_body.local_tys.as_slice() else {
                return Err("missing Option::map_or callback parameters".into());
            };
            if callee_body.arg_count != 2
                || !matches!(ret, Ty::Int(IntTy { width: IntWidth::I64, signed: false }))
                || local_tys.get(dst as usize) != Some(ret)
                || arg_ty(fallback).as_ref() != Some(ret)
                || param != input
                || !env.is_empty_env()
                || !(receiver == &env
                    || matches!(receiver, Ty::Ref { pointee, .. } if **pointee == env))
            {
                return Err("Option::map_or callback signature mismatch".into());
            }
        }
        CallVia::BoolThen => {
            let [test, f] = args else {
                return Err("bool::then expects a bool and a closure".into());
            };
            let Some(env) = arg_ty(f) else { return Err("missing bool::then callback".into()) };
            if arg_ty(test) != Some(Ty::Bool)
                || !env.is_guard_env()
                || callee_body.arg_count != 1
                || callee_body.local_tys.get(1) != Some(&env)
                || local_tys.get(dst as usize).and_then(Ty::adt_option_payload)
                    != callee_body.local_tys.first()
            {
                return Err("bool::then callback signature mismatch".into());
            }
        }
        CallVia::BoundMap => {
            let [bound, closure] = args else {
                return Err("Bound::map expects a bound and a closure".into());
            };
            let env = arg_ty(closure).ok_or("missing Bound::map environment")?;
            let src = arg_ty(bound);
            let [ret, receiver, param, ..] = callee_body.local_tys.as_slice() else {
                return Err("missing Bound::map callback parameters".into());
            };
            if callee_body.arg_count != 2
                || !env.is_empty_env()
                || !matches!(receiver, Ty::Ref { mutability: Mutability::Shared, pointee }
                    if **pointee == env)
                || !param.is_bound_key_ref()
                || src.as_ref().and_then(Ty::bound_payload) != Some(param)
                || !ret.is_byte_vec()
                || local_tys.get(dst as usize).and_then(Ty::bound_payload) != Some(ret)
            {
                return Err("Bound::map callback signature mismatch".into());
            }
        }
        CallVia::OptionMap => {
            let [opt, closure] = args else {
                return Err("Option::map expects an Option and a closure".into());
            };
            let src = arg_ty(opt);
            let env = arg_ty(closure).ok_or("missing Option::map environment")?;
            let types = src.as_ref().and_then(|ty| {
                let output = local_tys.get(dst as usize)?;
                ty.lease_map_types(output, &env).or_else(|| ty.option_map_types(output))
            });
            let Some((input, output)) = types else {
                return Err("invalid Option::map operands".into());
            };
            let [ret, receiver, param, ..] = callee_body.local_tys.as_slice() else {
                return Err("missing Option::map callback parameters".into());
            };
            if callee_body.arg_count != 2
                || ret != output
                || param != input
                || !(env.is_lease_mapper() && receiver == &env || env.is_empty_env())
                || !(receiver == &env
                    || matches!(receiver, Ty::Ref { pointee, .. } if **pointee == env))
            {
                return Err("Option::map callback signature mismatch".into());
            }
        }
        // `A::eq(&A, &A) -> bool` (or an overriding `A::ne`), called with the
        // `&A`s that the two `&&A` arguments point to.
        CallVia::RefPartialEq { .. } => {
            let derefed: Vec<Option<Ty>> = args
                .iter()
                .map(|op| match arg_ty(op) {
                    Some(Ty::Ref { mutability: Mutability::Shared, pointee }) => Some(*pointee),
                    _ => None,
                })
                .collect();
            let params: Vec<Option<Ty>> = params.cloned().map(Some).collect();
            if derefed != params
                || callee_body.local_tys[0] != Ty::Bool
                || local_tys.get(dst as usize) != Some(&Ty::Bool)
            {
                return Err(format!(
                    "reference PartialEq call of {} with {derefed:?} disagrees with its \
                     signature",
                    callee_body.identity
                ));
            }
        }
        // `A::partial_cmp(&A, &A) -> Option<Ordering>`, called with the two
        // `&A` arguments unchanged.
        CallVia::PartialOrd { .. } => {
            let arg_tys: Vec<Option<Ty>> = args.iter().map(arg_ty).collect();
            let params: Vec<Option<Ty>> = params.cloned().map(Some).collect();
            if arg_tys != params
                || callee_body.local_tys[0].adt_option_payload() != Some(&Ty::Ordering)
                || local_tys.get(dst as usize) != Some(&Ty::Bool)
            {
                return Err(format!(
                    "PartialOrd comparison call of {} with {arg_tys:?} disagrees with its \
                     signature",
                    callee_body.identity
                ));
            }
        }
        // `T::clone(&T) -> T`, called with `&**self`.
        CallVia::BoxClone { pointee } => {
            let param =
                Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pointee.clone()) };
            let params: Vec<&Ty> = params.collect();
            if params != [&param] || callee_body.local_tys[0] != *pointee {
                return Err(format!(
                    "Box::clone call of {} disagrees with its signature",
                    callee_body.identity
                ));
            }
        }
    }
    Ok(())
}

impl Terminator {
    pub(super) fn ast_nodes(&self) -> usize {
        match self {
            Self::Goto { .. }
            | Self::Ret
            | Self::Unreachable
            | Self::UnwindResume
            | Self::Unsupported => 1,
            Self::SwitchInt { operand, targets, .. } => 2 + operand.ast_nodes() + targets.len(),
            Self::Assert { cond, .. } => 2 + cond.ast_nodes(),
            Self::CoreCall { op, args, dst, .. } => {
                let op_nodes = match op {
                    CoreCallOp::PtrAdd { pointee, .. }
                    | CoreCallOp::PtrOffset { pointee, .. }
                    | CoreCallOp::PtrSub { pointee, .. }
                    | CoreCallOp::PtrWrappingOffset { pointee, .. }
                    | CoreCallOp::PtrWrappingAdd { pointee, .. }
                    | CoreCallOp::PtrWrappingSub { pointee, .. }
                    | CoreCallOp::PtrByteOffset { pointee, .. }
                    | CoreCallOp::PtrByteAdd { pointee, .. }
                    | CoreCallOp::PtrByteSub { pointee, .. }
                    | CoreCallOp::PtrWrappingByteOffset { pointee, .. }
                    | CoreCallOp::PtrWrappingByteAdd { pointee, .. }
                    | CoreCallOp::PtrWrappingByteSub { pointee, .. }
                    | CoreCallOp::MemSizeOfVal { pointee }
                    | CoreCallOp::PtrIsNull { pointee, .. }
                    | CoreCallOp::PtrNull { pointee, .. }
                    | CoreCallOp::PtrIsAligned { pointee, .. }
                    | CoreCallOp::PtrAlignOffset { pointee, .. }
                    | CoreCallOp::NonNullNewUnchecked { pointee }
                    | CoreCallOp::MemAlignOfVal { pointee }
                    | CoreCallOp::BoxNew { pointee } => 1 + pointee.ast_nodes(),
                    CoreCallOp::SliceIndexRange { elem, .. }
                    | CoreCallOp::SliceIndexRangeFrom { elem, .. }
                    | CoreCallOp::SliceIndexRangeTo { elem, .. }
                    | CoreCallOp::SliceLast { elem }
                    | CoreCallOp::SliceGet { elem }
                    | CoreCallOp::SliceGetRange { elem }
                    | CoreCallOp::SliceCopyFromSlice { elem }
                    | CoreCallOp::SliceCopyWithin { elem }
                    | CoreCallOp::SliceAsChunksMut { elem, .. }
                    | CoreCallOp::SliceIsEmpty { elem }
                    | CoreCallOp::SliceSplitAt { elem, .. }
                    | CoreCallOp::SliceAsPtr { elem }
                    | CoreCallOp::SliceAsMutPtr { elem }
                    | CoreCallOp::SliceFromRawParts { elem }
                    | CoreCallOp::SliceFromRawPartsMut { elem }
                    | CoreCallOp::PtrCopyNonoverlapping { elem, .. }
                    | CoreCallOp::PtrCopyFromNonoverlapping { elem }
                    | CoreCallOp::PtrSliceFromRawParts { elem, .. }
                    | CoreCallOp::PtrCopy { elem, .. }
                    | CoreCallOp::PtrCopyFrom { elem }
                    | CoreCallOp::ArrayEq { elem, .. }
                    | CoreCallOp::SliceFirstChunk { elem, .. }
                    | CoreCallOp::SliceLastChunk { elem, .. }
                    | CoreCallOp::SliceAsChunks { elem, .. }
                    | CoreCallOp::ArrayRefTryFromSlice { elem, .. }
                    | CoreCallOp::ArrayTryFromSlice { elem, .. }
                    | CoreCallOp::VecNew { elem }
                    | CoreCallOp::VecWithCapacity { elem }
                    | CoreCallOp::VecAsPtr { elem, .. } => 1 + elem.ast_nodes(),
                    CoreCallOp::SliceSortByKey { path } => 1 + path.len(),
                    CoreCallOp::MemReplace { ty }
                    | CoreCallOp::MemSwap { ty }
                    | CoreCallOp::ManuallyDropNew { ty }
                    | CoreCallOp::ManuallyDropIntoInner { ty }
                    | CoreCallOp::ManuallyDropDeref { ty, .. }
                    | CoreCallOp::MaybeUninitUninit { ty }
                    | CoreCallOp::MaybeUninitNew { ty }
                    | CoreCallOp::MaybeUninitZeroed { ty }
                    | CoreCallOp::MaybeUninitWrite { ty }
                    | CoreCallOp::MaybeUninitAsPtr { ty }
                    | CoreCallOp::MaybeUninitAsMutPtr { ty }
                    | CoreCallOp::MaybeUninitAssumeInit { ty }
                    | CoreCallOp::MaybeUninitAssumeInitRead { ty }
                    | CoreCallOp::MaybeUninitAssumeInitRef { ty }
                    | CoreCallOp::MaybeUninitAssumeInitMut { ty }
                    | CoreCallOp::MemSizeOf { ty }
                    | CoreCallOp::MemZeroed { ty }
                    | CoreCallOp::SimdSplat { ty }
                    | CoreCallOp::SimdFromArray { ty }
                    | CoreCallOp::SimdToArray { ty }
                    | CoreCallOp::X86MulEpu32 { ty }
                    | CoreCallOp::X86Set1Epi32 { ty }
                    | CoreCallOp::X86SetEpi64 { ty }
                    | CoreCallOp::X86SrliEpi64 { ty, .. }
                    | CoreCallOp::X86SlliEpi64 { ty, .. }
                    | CoreCallOp::X86ShuffleEpi32 { ty, .. }
                    | CoreCallOp::NeonLd1 { ty }
                    | CoreCallOp::NeonSt1 { ty }
                    | CoreCallOp::SimdAdd { ty }
                    | CoreCallOp::SimdSub { ty }
                    | CoreCallOp::SimdMul { ty }
                    | CoreCallOp::SimdDiv { ty }
                    | CoreCallOp::SimdRem { ty }
                    | CoreCallOp::SimdShl { ty }
                    | CoreCallOp::SimdShr { ty }
                    | CoreCallOp::SimdAnd { ty }
                    | CoreCallOp::SimdOr { ty }
                    | CoreCallOp::SimdXor { ty }
                    | CoreCallOp::SimdEq { ty }
                    | CoreCallOp::SimdNe { ty }
                    | CoreCallOp::SimdLt { ty }
                    | CoreCallOp::SimdLe { ty }
                    | CoreCallOp::SimdGt { ty }
                    | CoreCallOp::SimdGe { ty }
                    | CoreCallOp::PtrReadUnaligned { ty, .. }
                    | CoreCallOp::PtrWriteUnaligned { ty }
                    | CoreCallOp::PtrRead { ty, .. }
                    | CoreCallOp::PtrWrite { ty }
                    | CoreCallOp::PtrSwap { ty }
                    | CoreCallOp::PartialEqNe { ty }
                    | CoreCallOp::DefaultVal { ty }
                    | CoreCallOp::ScalarClone { ty } => 1 + ty.ast_nodes(),
                    CoreCallOp::OptionIsSome { inner }
                    | CoreCallOp::OptionIsNone { inner }
                    | CoreCallOp::OptionTake { inner }
                    | CoreCallOp::OptionBorrow { inner, .. }
                    | CoreCallOp::OptionExpect { inner }
                    | CoreCallOp::OptionUnwrap { inner }
                    | CoreCallOp::TryBranchOption { inner }
                    | CoreCallOp::FromResidualOption { inner }
                    | CoreCallOp::UnsafeCellNew { inner }
                    | CoreCallOp::UnsafeCellGet { inner }
                    | CoreCallOp::UnsafeCellRawGet { inner }
                    | CoreCallOp::UnsafeCellGetMut { inner }
                    | CoreCallOp::UnsafeCellIntoInner { inner }
                    | CoreCallOp::CellNew { inner }
                    | CoreCallOp::CellAsPtr { inner }
                    | CoreCallOp::CellGet { inner }
                    | CoreCallOp::CellSet { inner }
                    | CoreCallOp::CellReplace { inner }
                    | CoreCallOp::CellGetMut { inner }
                    | CoreCallOp::CellIntoInner { inner }
                    | CoreCallOp::AtomicNew { inner }
                    | CoreCallOp::AtomicLoad { inner }
                    | CoreCallOp::AtomicStore { inner }
                    | CoreCallOp::AtomicSwap { inner }
                    | CoreCallOp::AtomicCompareExchange { inner }
                    | CoreCallOp::AtomicCompareExchangeWeak { inner }
                    | CoreCallOp::AtomicFetchAdd { inner }
                    | CoreCallOp::AtomicFetchSub { inner }
                    | CoreCallOp::AtomicFetchAnd { inner }
                    | CoreCallOp::AtomicFetchOr { inner }
                    | CoreCallOp::AtomicFetchXor { inner }
                    | CoreCallOp::AtomicFetchMax { inner }
                    | CoreCallOp::AtomicFetchMin { inner }
                    | CoreCallOp::AtomicAsPtr { inner }
                    | CoreCallOp::AtomicGetMut { inner }
                    | CoreCallOp::AtomicIntoInner { inner } => 1 + inner.ast_nodes(),
                    CoreCallOp::TryBranchResult { ok, err }
                    | CoreCallOp::FromResidualResult { ok, err }
                    | CoreCallOp::ResultIsOk { ok_ty: ok, err_ty: err }
                    | CoreCallOp::ResultIsErr { ok_ty: ok, err_ty: err }
                    | CoreCallOp::ResultUnwrap { ok_ty: ok, err_ty: err } => {
                        1 + ok.ast_nodes() + err.ast_nodes()
                    }
                    CoreCallOp::SliceLen
                    | CoreCallOp::SliceGetUncheckedRangeTo
                    | CoreCallOp::SliceGetUncheckedRangeFrom
                    | CoreCallOp::SliceGetUncheckedRange
                    | CoreCallOp::SliceGetUncheckedIndex
                    | CoreCallOp::NumIsMultipleOf(_)
                    | CoreCallOp::NumNextMultipleOf(_)
                    | CoreCallOp::NumDivCeil(_)
                    | CoreCallOp::NumMidpoint(_)
                    | CoreCallOp::NumCheckedAdd(_)
                    | CoreCallOp::NumCheckedMul(_)
                    | CoreCallOp::NumCheckedSub(_)
                    | CoreCallOp::NumCheckedShl(_)
                    | CoreCallOp::NumSaturatingAdd(_)
                    | CoreCallOp::NumSaturatingSub(_)
                    | CoreCallOp::NumSaturatingMul(_)
                    | CoreCallOp::NumWrappingShl(_)
                    | CoreCallOp::NumWrappingShr(_)
                    | CoreCallOp::NumRotateLeft(_)
                    | CoreCallOp::NumRotateRight(_)
                    | CoreCallOp::NumLeadingZeros(_)
                    | CoreCallOp::NumCountOnes(_)
                    | CoreCallOp::NumTrailingZeros(_)
                    | CoreCallOp::NumCountZeros(_)
                    | CoreCallOp::NumSwapBytes(_)
                    | CoreCallOp::NumReverseBits(_)
                    | CoreCallOp::NumToLe(_)
                    | CoreCallOp::NumFromLe(_)
                    | CoreCallOp::NumToBe(_)
                    | CoreCallOp::NumFromBe(_)
                    | CoreCallOp::NumNextPowerOfTwo(_)
                    | CoreCallOp::NumIsPowerOfTwo(_)
                    | CoreCallOp::NonZeroGet(_)
                    | CoreCallOp::NonZeroNew(_)
                    | CoreCallOp::NonZeroNewUnchecked(_)
                    | CoreCallOp::NumOverflowingAdd(_)
                    | CoreCallOp::NumOverflowingSub(_)
                    | CoreCallOp::NumOverflowingMul(_)
                    | CoreCallOp::CmpMin(_)
                    | CoreCallOp::CmpMax(_)
                    | CoreCallOp::CmpClamp(_)
                    | CoreCallOp::RangeInclusiveNew
                    | CoreCallOp::RangeRev
                    | CoreCallOp::OptionFallback { .. }
                    | CoreCallOp::ResultMapSome
                    | CoreCallOp::BoolThenSome
                    | CoreCallOp::RangeIntoIter
                    | CoreCallOp::RangeNext
                    | CoreCallOp::CowAsBytes
                    | CoreCallOp::CowClone
                    | CoreCallOp::CowFromSlice
                    | CoreCallOp::CowFromVec
                    | CoreCallOp::CowIdentity
                    | CoreCallOp::CowIntoOwned
                    | CoreCallOp::BoundAsRef
                    | CoreCallOp::BoundMapBytes
                    | CoreCallOp::RangeFullBound
                    | CoreCallOp::RangeKeyBound { .. }
                    | CoreCallOp::BorrowKey
                    | CoreCallOp::VecIndexFull
                    | CoreCallOp::VecIndexRange
                    | CoreCallOp::SliceToVecBytes
                    | CoreCallOp::IterChain
                    | CoreCallOp::RangeIsEmpty
                    | CoreCallOp::OptionOrRange
                    | CoreCallOp::VecIsEmpty
                    | CoreCallOp::VecClearWord
                    | CoreCallOp::VecTakeWord
                    | CoreCallOp::SliceFirstWord
                    | CoreCallOp::SliceReverseWord
                    | CoreCallOp::OptionGtWordRef
                    | CoreCallOp::OptionEqWordRef
                    | CoreCallOp::DequeExtend
                    | CoreCallOp::DequePushFront
                    | CoreCallOp::DequeReserve
                    | CoreCallOp::DequeLen
                    | CoreCallOp::VecExtendMove
                    | CoreCallOp::OptionMapToVec
                    | CoreCallOp::VecIntoIterNextBack
                    | CoreCallOp::VecIntoIterRev
                    | CoreCallOp::OptionVecAsDeref
                    | CoreCallOp::OptionCloneVec
                    | CoreCallOp::SliceLastMut
                    | CoreCallOp::VecPop
                    | CoreCallOp::SliceToVecUsize
                    | CoreCallOp::ArcCloneBytes
                    | CoreCallOp::ArcAsBytes
                    | CoreCallOp::ArcServiceRef
                    | CoreCallOp::StrToString
                    | CoreCallOp::StringAsStr
                    | CoreCallOp::VecIntoIter
                    | CoreCallOp::VecIntoIterNext
                    | CoreCallOp::VecCollectOwned
                    | CoreCallOp::SliceTake
                    | CoreCallOp::SliceMap
                    | CoreCallOp::SliceTakeWhile
                    | CoreCallOp::RangeLen
                    | CoreCallOp::RangeClone
                    | CoreCallOp::SliceWindows
                    | CoreCallOp::SliceIter
                    | CoreCallOp::SliceIntoIter
                    | CoreCallOp::SliceEnumerate
                    | CoreCallOp::SliceZip
                    | CoreCallOp::SliceChunksExact
                    | CoreCallOp::SliceNext
                    | CoreCallOp::Iterator { .. }
                    | CoreCallOp::UsizeUncheckedSub
                    | CoreCallOp::IntToLeBytes { .. }
                    | CoreCallOp::IntFromLeBytes { .. }
                    | CoreCallOp::IntToBeBytes { .. }
                    | CoreCallOp::IntFromBeBytes { .. }
                    | CoreCallOp::IntToNeBytes { .. }
                    | CoreCallOp::IntFromNeBytes { .. }
                    | CoreCallOp::IntFrom { .. }
                    | CoreCallOp::IntTryFrom { .. }
                    | CoreCallOp::StrAsBytes
                    | CoreCallOp::X86Detect { .. }
                    | CoreCallOp::X86 { .. }
                    | CoreCallOp::NeonDetect
                    | CoreCallOp::NeonReinterpretU64U8
                    | CoreCallOp::NeonReinterpretU32U8
                    | CoreCallOp::NeonUzp1U32
                    | CoreCallOp::NeonUzp2U32
                    | CoreCallOp::NeonGetLowU32
                    | CoreCallOp::NeonMovnU64
                    | CoreCallOp::NeonShrnU64 { .. }
                    | CoreCallOp::NeonExtU64 { .. }
                    | CoreCallOp::NeonShrU64 { .. }
                    | CoreCallOp::NeonShlU64 { .. }
                    | CoreCallOp::NeonMullU32
                    | CoreCallOp::NeonMlalU32
                    | CoreCallOp::NeonMlalHighU32
                    | CoreCallOp::FmtWriteStr
                    | CoreCallOp::PtrCast { .. }
                    | CoreCallOp::PanicAbort
                    | CoreCallOp::VecLen
                    | CoreCallOp::VecPush
                    | CoreCallOp::VecPushPath
                    | CoreCallOp::VecResize
                    | CoreCallOp::VecExtendFromSlice
                    | CoreCallOp::VecIndex
                    | CoreCallOp::VecIndexMut
                    | CoreCallOp::VecDeref
                    | CoreCallOp::VecDerefMut
                    | CoreCallOp::VecReserve
                    | CoreCallOp::BoxFromVec
                    | CoreCallOp::BoxDeref
                    | CoreCallOp::BoxDerefMut
                    | CoreCallOp::BoxClone
                    | CoreCallOp::RefIntPartialEq { .. }
                    | CoreCallOp::RefIntOrdCmp { .. }
                    | CoreCallOp::ByteSliceCmp { .. }
                    | CoreCallOp::OrderingTest { .. }
                    | CoreCallOp::OrderingEq { .. }
                    | CoreCallOp::ArrayAsSlice
                    | CoreCallOp::SliceAsRefBytes
                    | CoreCallOp::UnitPartialEq { .. }
                    | CoreCallOp::AtomicFence
                    | CoreCallOp::AtomicCompilerFence
                    | CoreCallOp::SpinLoop => 1,
                    CoreCallOp::Slice { op } => library_ops::ast_nodes(&op.types()),
                    CoreCallOp::Vec { op } => library_ops::ast_nodes(&op.types()),
                    CoreCallOp::Structural { op } => library_ops::ast_nodes(&op.types()),
                    CoreCallOp::BtreeSet { op } => library_ops::ast_nodes(&op.types()),
                };
                1 + op_nodes + args.iter().map(Operand::ast_nodes).sum::<usize>() + dst.ast_nodes()
            }
            Self::Call { args, .. }
            | Self::SysrootCall { args, .. }
            | Self::CallNe { args, .. } => 2 + args.iter().map(Operand::ast_nodes).sum::<usize>(),
            Self::CallVia { args, .. } | Self::VtableCall { args, .. } => {
                3 + args.iter().map(Operand::ast_nodes).sum::<usize>()
            }
            Self::CallIndirect { func, args, .. } => {
                2 + func.ast_nodes() + args.iter().map(Operand::ast_nodes).sum::<usize>()
            }
            Self::OsSync { args, dst, .. } => {
                2 + args.iter().map(Operand::ast_nodes).sum::<usize>() + dst.ast_nodes()
            }
            Self::Drop { place, .. } => 2 + place.ast_nodes(),
        }
    }

    pub(crate) fn try_visit_fn_ptr_callees_mut<E>(
        &mut self,
        f: &mut impl FnMut(&mut usize) -> Result<(), E>,
    ) -> Result<(), E> {
        match self {
            Self::SwitchInt { operand, .. } => operand.try_visit_fn_ptr_callees_mut(f),
            Self::Assert { cond, .. } => cond.try_visit_fn_ptr_callees_mut(f),
            Self::CoreCall { args, .. }
            | Self::OsSync { args, .. }
            | Self::Call { args, .. }
            | Self::SysrootCall { args, .. }
            | Self::CallNe { args, .. }
            | Self::CallVia { args, .. }
            | Self::VtableCall { args, .. } => {
                for a in args {
                    a.try_visit_fn_ptr_callees_mut(f)?;
                }
                Ok(())
            }
            Self::CallIndirect { func, args, .. } => {
                func.try_visit_fn_ptr_callees_mut(f)?;
                for a in args {
                    a.try_visit_fn_ptr_callees_mut(f)?;
                }
                Ok(())
            }
            Self::Goto { .. }
            | Self::Drop { .. }
            | Self::Ret
            | Self::Unreachable
            | Self::UnwindResume
            | Self::Unsupported => Ok(()),
        }
    }

    pub(crate) fn for_each_fn_ptr_callee(&self, f: &mut impl FnMut(usize)) {
        match self {
            Self::SwitchInt { operand, .. } => operand.for_each_fn_ptr_callee(f),
            Self::Assert { cond, .. } => cond.for_each_fn_ptr_callee(f),
            Self::CoreCall { args, .. }
            | Self::OsSync { args, .. }
            | Self::Call { args, .. }
            | Self::SysrootCall { args, .. }
            | Self::CallNe { args, .. }
            | Self::CallVia { args, .. }
            | Self::VtableCall { args, .. } => {
                for a in args {
                    a.for_each_fn_ptr_callee(f);
                }
            }
            Self::CallIndirect { func, args, .. } => {
                func.for_each_fn_ptr_callee(f);
                for a in args {
                    a.for_each_fn_ptr_callee(f);
                }
            }
            Self::Goto { .. }
            | Self::Drop { .. }
            | Self::Ret
            | Self::Unreachable
            | Self::UnwindResume
            | Self::Unsupported => {}
        }
    }
}

/// Check static operand and case-value typing for [`Terminator::SwitchInt`],
/// matching `Trusted.MirSemantics.evalTerminator`.
pub(super) fn check_switch_targets(discr_ty: &Ty, targets: &[(u128, u32)]) -> Result<(), String> {
    match discr_ty {
        Ty::Int(ity) => {
            let mask = ity.width.mask();
            for &(val, _) in targets {
                if val > mask {
                    return Err(format!(
                        "SwitchInt case {val:#x} exceeds {}-bit operand width",
                        ity.width.bits()
                    ));
                }
            }
            Ok(())
        }
        Ty::Bool => {
            for &(val, _) in targets {
                if val > 1 {
                    return Err(format!("invalid Boolean SwitchInt case {val:#x}"));
                }
            }
            Ok(())
        }
        Ty::Char => {
            for &(val, _) in targets {
                if !is_unicode_scalar(val) {
                    return Err(format!(
                        "invalid char SwitchInt case {val:#x}: outside Unicode scalar range"
                    ));
                }
            }
            Ok(())
        }
        Ty::OverflowPair(_) => {
            if targets.is_empty() {
                Ok(())
            } else {
                Err("non-empty SwitchInt branches on overflow-pair tuple are unsupported".into())
            }
        }
        Ty::Unit
        | Ty::Never
        | Ty::Ordering
        | Ty::Enum(_)
        | Ty::Struct(_)
        | Ty::Union(_)
        | Ty::Array { .. }
        | Ty::Tuple { .. }
        | Ty::Ref { .. }
        | Ty::RawPtr { .. }
        | Ty::Slice { .. }
        | Ty::Str
        | Ty::FmtFormatter
        | Ty::OpaqueBoxedError
        | Ty::OpaquePanicLocation
        | Ty::OpaqueHandle(_)
        | Ty::Simd { .. }
        | Ty::Vec { .. }
        | Ty::Box { .. }
        | Ty::RangeTo { .. }
        | Ty::RangeFrom { .. }
        | Ty::Range { .. }
        | Ty::Option { .. }
        | Ty::RecAdt { .. }
        | Ty::RecSelf { .. }
        | Ty::NonZero(_)
        | Ty::Float { .. }
        | Ty::DynTrait { .. }
        | Ty::DynMetadata { .. }
        | Ty::FnDef { .. }
        | Ty::FnPtr { .. }
        | Ty::AdtEnum(_)
        | Ty::UnsafeCell { .. }
        | Ty::Atomic { .. } => {
            Err(format!("SwitchInt operand type {discr_ty:?} is not primitive-switchable"))
        }
    }
}
