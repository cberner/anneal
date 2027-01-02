// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Where the references and buffers of a program come from.
//!
//! The memory that a `&mut` argument of a call leads to must be disjoint from
//! that of the other arguments, and a buffer has one owner. The model tests
//! this at a call of a captured function (`spansPairwiseDisjoint`), but not at
//! a library operation, nor where a library body has replaced a call
//! (`extract::expand`). There it follows from how a program gets references:
//! the arguments of the captured functions are disjoint, a borrow is unique for
//! as long as it is used, which the borrow checker makes sure of, and a library
//! operation adds no second way to reach a place. [`CoreCallOp::ref_source`]
//! says of every operation why. The rule of Rust that this keeps
//! (`src/behavior-considered-undefined.md:36-39`, `rust-lang/reference`
//! `ad35aca481751a06afeb23820a672b0f3b11a476`):
//!
//! > "`&mut T` must point to memory that is not read or written by any pointer
//! > not derived from the reference and that no other reference points to while
//! > they are live."
//!
//! In a program that runs a library body, [`check_ref_sources`] refuses a
//! result with references from any other operation, and from the two ways by
//! which `unsafe` code can give a shared reference a longer lifetime than the
//! borrow checker knows of, which no check of the model sees (#142). One is a
//! `transmute`. The other is a call through a function pointer, because Tree
//! Borrows lets a program read one through a raw pointer to another type. The
//! model has no `transmute` to a `&mut`.

use super::{
    BTreeSetOp, IteratorOp, Mutability, SliceOp, StructuralOp, Ty, VecOp,
    body::Body,
    rvalues::{CastKind, Operand, Rvalue, Statement},
    terminators::{CoreCallOp, Terminator},
};

/// Why the references in the result of an operation, and the buffers that it
/// owns, conflict with nothing that the caller still has.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RefSource {
    /// The operation takes them out of an argument, or out of a place that it
    /// overwrites.
    Moved,
    /// They lead to a part of what a reference argument leads to, and Rust
    /// gives them its lifetime. Two of them lead to disjoint parts.
    Reborrowed,
    /// They are copies of shared references.
    Copied,
    /// The operation allocates the buffer.
    New,
    /// The result is an empty variant of an enum whose other
    /// variants can hold references. It supplies no loan.
    EmptyVariant,
    /// The bytes are zero, and no pointer is among them.
    Zero,
}

impl CoreCallOp {
    /// Where the references and buffers in the result come from. `None` for an
    /// operation without any in its result type, or one that makes a reference
    /// from a raw pointer or a copy of an owner. The match lists every
    /// operation, so that a new one has to be put in its place.
    pub(crate) fn ref_source(&self) -> Option<RefSource> {
        Some(match self {
            Self::MemReplace { .. }
            | Self::ManuallyDropNew { .. }
            | Self::ManuallyDropIntoInner { .. }
            | Self::OptionTake { .. }
            | Self::OptionUnwrap { .. }
            | Self::OptionExpect { .. }
            | Self::ResultMapSome
            | Self::VecTakeWord
            | Self::OptionFallback { .. }
            | Self::TryBranchResult { .. }
            | Self::TryBranchOption { .. }
            | Self::FromResidualResult { .. }
            | Self::FromResidualOption { .. }
            | Self::ResultUnwrap { .. }
            | Self::SliceIter
            | Self::SliceIntoIter
            | Self::SliceEnumerate
            | Self::SliceZip
            | Self::SliceChunksExact
            | Self::SliceWindows
            | Self::SliceTake
            | Self::SliceMap
            | Self::SliceTakeWhile
            | Self::VecIntoIter
            | Self::VecIntoIterNext
            | Self::VecIntoIterNextBack
            | Self::VecIntoIterRev
            | Self::VecCollectOwned
            | Self::VecPop
            | Self::CowIdentity
            | Self::IterChain
            | Self::CowFromSlice
            | Self::CowFromVec
            | Self::BoxFromVec => RefSource::Moved,
            Self::Iterator { op } => match op {
                IteratorOp::ArrayIntoIter
                | IteratorOp::ArrayNext
                | IteratorOp::VecIntoIter
                | IteratorOp::VecNext
                | IteratorOp::DrainNext => RefSource::Moved,
                IteratorOp::SliceNextBack | IteratorOp::SliceNth | IteratorOp::VecDrain => {
                    RefSource::Reborrowed
                }
                IteratorOp::SizeHint | IteratorOp::DrainDrop => return None,
            },
            Self::Vec { op } => match op {
                VecOp::Pop | VecOp::Remove | VecOp::SwapRemove | VecOp::MemTake { .. } => {
                    RefSource::Moved
                }
                VecOp::IndexRange { .. } => RefSource::Reborrowed,
                // `vec![x; n]` also moves `x` into the new buffer.
                VecOp::FromElem { .. } | VecOp::FromSlice { .. } => RefSource::New,
                VecOp::IsEmpty
                | VecOp::Clear
                | VecOp::Truncate
                | VecOp::Insert
                | VecOp::PushDrop
                | VecOp::ExtendVec => return None,
            },
            Self::Slice { op } => match op {
                SliceOp::Swap { .. } | SliceOp::Reverse { .. } | SliceOp::BinarySearch(_) => {
                    return None;
                }
            },
            Self::BtreeSet { op } => match op {
                BTreeSetOp::New { .. } => RefSource::New,
                BTreeSetOp::Len { .. }
                | BTreeSetOp::Contains { .. }
                | BTreeSetOp::Insert { .. } => {
                    return None;
                }
            },
            Self::Structural { op } => match op {
                StructuralOp::Clone { .. } => RefSource::New,
                StructuralOp::Eq { .. } | StructuralOp::Cmp { .. } => return None,
            },
            Self::SliceGetUncheckedRangeTo
            | Self::SliceGetUncheckedRangeFrom
            | Self::SliceGetUncheckedRange
            | Self::SliceGetUncheckedIndex
            | Self::SliceIndexRange { .. }
            | Self::SliceIndexRangeFrom { .. }
            | Self::SliceIndexRangeTo { .. }
            | Self::SliceFirstWord
            | Self::SliceLast { .. }
            | Self::SliceGet { .. }
            | Self::SliceGetRange { .. }
            | Self::SliceAsChunksMut { .. }
            | Self::SliceSplitAt { .. }
            | Self::SliceFirstChunk { .. }
            | Self::SliceLastChunk { .. }
            | Self::SliceAsChunks { .. }
            | Self::SliceNext
            | Self::ArrayAsSlice
            | Self::ArrayRefTryFromSlice { .. }
            | Self::StrAsBytes
            | Self::StringAsStr
            | Self::CowAsBytes
            | Self::RangeKeyBound { .. }
            | Self::BorrowKey
            | Self::BoundAsRef
            | Self::BoundMapBytes
            | Self::ArcAsBytes
            | Self::OptionBorrow { .. }
            | Self::SliceAsRefBytes
            | Self::ArcServiceRef
            | Self::OptionVecAsDeref
            | Self::SliceLastMut
            | Self::VecIndexRange
            | Self::VecIndex
            | Self::VecIndexMut
            | Self::VecIndexFull
            | Self::VecDeref
            | Self::VecDerefMut
            | Self::BoxDeref
            | Self::BoxDerefMut
            | Self::ManuallyDropDeref { .. }
            | Self::MaybeUninitWrite { .. }
            | Self::MaybeUninitAssumeInitRef { .. }
            | Self::MaybeUninitAssumeInitMut { .. } => RefSource::Reborrowed,
            // Both RangeBounds methods on RangeFull always return
            // Bound::Unbounded. See CoreCallOp::RangeFullBound.
            Self::RangeFullBound => RefSource::EmptyVariant,
            Self::MemZeroed { .. } => RefSource::Zero,
            Self::CowClone | Self::OptionOrRange => RefSource::Copied,
            Self::CowIntoOwned
            | Self::SliceToVecUsize
            | Self::OptionCloneVec
            | Self::OptionMapToVec
            | Self::SliceToVecBytes
            | Self::StrToString
            | Self::VecNew { .. }
            | Self::VecWithCapacity { .. }
            | Self::BoxClone
            | Self::BoxNew { .. } => RefSource::New,
            Self::RangeIsEmpty
            | Self::OptionEqWordRef
            | Self::DequeExtend
            | Self::DequePushFront
            | Self::DequeReserve
            | Self::DequeLen
            | Self::VecExtendMove
            | Self::SliceLen
            | Self::SliceCopyFromSlice { .. }
            | Self::SliceCopyWithin { .. }
            | Self::SliceSortByKey { .. }
            | Self::SliceIsEmpty { .. }
            | Self::NumIsMultipleOf(_)
            | Self::NumNextMultipleOf(_)
            | Self::NumDivCeil(_)
            | Self::NumMidpoint(_)
            | Self::NumCheckedAdd(_)
            | Self::NumCheckedMul(_)
            | Self::NumCheckedSub(_)
            | Self::NumCheckedShl(_)
            | Self::NumSaturatingAdd(_)
            | Self::NumSaturatingSub(_)
            | Self::NumSaturatingMul(_)
            | Self::NumWrappingShl(_)
            | Self::NumWrappingShr(_)
            | Self::NumRotateLeft(_)
            | Self::NumRotateRight(_)
            | Self::NumLeadingZeros(_)
            | Self::NumCountOnes(_)
            | Self::NumTrailingZeros(_)
            | Self::NumCountZeros(_)
            | Self::NumSwapBytes(_)
            | Self::NumReverseBits(_)
            | Self::NumToLe(_)
            | Self::NumFromLe(_)
            | Self::NumToBe(_)
            | Self::NumFromBe(_)
            | Self::NumNextPowerOfTwo(_)
            | Self::NumIsPowerOfTwo(_)
            | Self::NonZeroGet(_)
            | Self::NonZeroNew(_)
            | Self::NonZeroNewUnchecked(_)
            | Self::NumOverflowingAdd(_)
            | Self::NumOverflowingSub(_)
            | Self::NumOverflowingMul(_)
            | Self::CmpMin(_)
            | Self::CmpMax(_)
            | Self::CmpClamp(_)
            | Self::MemSwap { .. }
            | Self::MaybeUninitUninit { .. }
            | Self::MaybeUninitNew { .. }
            | Self::MaybeUninitZeroed { .. }
            | Self::MaybeUninitAsPtr { .. }
            | Self::MaybeUninitAsMutPtr { .. }
            | Self::MaybeUninitAssumeInit { .. }
            | Self::MaybeUninitAssumeInitRead { .. }
            | Self::MemSizeOf { .. }
            | Self::MemSizeOfVal { .. }
            | Self::FmtWriteStr
            | Self::X86Detect { .. }
            | Self::SimdSplat { .. }
            | Self::SimdFromArray { .. }
            | Self::SimdToArray { .. }
            | Self::X86MulEpu32 { .. }
            | Self::X86Set1Epi32 { .. }
            | Self::X86SetEpi64 { .. }
            | Self::X86SrliEpi64 { .. }
            | Self::X86SlliEpi64 { .. }
            | Self::X86ShuffleEpi32 { .. }
            | Self::X86 { .. }
            | Self::NeonDetect
            | Self::NeonLd1 { .. }
            | Self::NeonSt1 { .. }
            | Self::NeonReinterpretU64U8
            | Self::NeonReinterpretU32U8
            | Self::NeonUzp1U32
            | Self::NeonUzp2U32
            | Self::NeonGetLowU32
            | Self::NeonMovnU64
            | Self::NeonShrnU64 { .. }
            | Self::NeonExtU64 { .. }
            | Self::NeonShrU64 { .. }
            | Self::NeonShlU64 { .. }
            | Self::NeonMullU32
            | Self::NeonMlalU32
            | Self::NeonMlalHighU32
            | Self::SimdAdd { .. }
            | Self::SimdSub { .. }
            | Self::SimdMul { .. }
            | Self::SimdDiv { .. }
            | Self::SimdRem { .. }
            | Self::SimdShl { .. }
            | Self::SimdShr { .. }
            | Self::SimdAnd { .. }
            | Self::SimdOr { .. }
            | Self::SimdXor { .. }
            | Self::SimdEq { .. }
            | Self::SimdNe { .. }
            | Self::SimdLt { .. }
            | Self::SimdLe { .. }
            | Self::SimdGt { .. }
            | Self::SimdGe { .. }
            | Self::PtrCast { .. }
            | Self::OptionIsSome { .. }
            | Self::OptionIsNone { .. }
            | Self::DefaultVal { .. }
            | Self::RefIntPartialEq { .. }
            | Self::RefIntOrdCmp { .. }
            | Self::ByteSliceCmp { .. }
            | Self::OrderingTest { .. }
            | Self::OrderingEq { .. }
            | Self::UnitPartialEq { .. }
            | Self::ScalarClone { .. }
            | Self::PtrAdd { .. }
            | Self::PtrOffset { .. }
            | Self::PtrSub { .. }
            | Self::PtrWrappingOffset { .. }
            | Self::PtrWrappingAdd { .. }
            | Self::PtrWrappingSub { .. }
            | Self::PtrByteOffset { .. }
            | Self::PtrByteAdd { .. }
            | Self::PtrByteSub { .. }
            | Self::PtrWrappingByteOffset { .. }
            | Self::PtrWrappingByteAdd { .. }
            | Self::PtrWrappingByteSub { .. }
            | Self::PtrIsNull { .. }
            | Self::PtrNull { .. }
            | Self::PtrSliceFromRawParts { .. }
            | Self::PtrIsAligned { .. }
            | Self::PtrAlignOffset { .. }
            | Self::PtrReadUnaligned { .. }
            | Self::PtrWriteUnaligned { .. }
            | Self::PtrCopyNonoverlapping { .. }
            | Self::PtrCopyFromNonoverlapping { .. }
            | Self::PtrRead { .. }
            | Self::PtrWrite { .. }
            | Self::PtrCopy { .. }
            | Self::PtrCopyFrom { .. }
            | Self::PtrSwap { .. }
            | Self::NonNullNewUnchecked { .. }
            | Self::SliceAsPtr { .. }
            | Self::SliceAsMutPtr { .. }
            | Self::VecAsPtr { .. }
            | Self::SliceFromRawParts { .. }
            | Self::SliceFromRawPartsMut { .. }
            | Self::UsizeUncheckedSub
            | Self::RangeInclusiveNew
            | Self::RangeRev
            | Self::RangeIntoIter
            | Self::RangeNext
            | Self::RangeLen
            | Self::RangeClone
            | Self::IntToLeBytes { .. }
            | Self::IntFromLeBytes { .. }
            | Self::IntToBeBytes { .. }
            | Self::IntFromBeBytes { .. }
            | Self::IntToNeBytes { .. }
            | Self::IntFromNeBytes { .. }
            | Self::IntFrom { .. }
            | Self::IntTryFrom { .. }
            | Self::ArrayEq { .. }
            | Self::ArrayTryFromSlice { .. }
            | Self::VecLen
            | Self::BoolThenSome
            | Self::OptionGtWordRef
            | Self::VecIsEmpty
            | Self::VecClearWord
            | Self::SliceReverseWord
            | Self::VecPushPath
            | Self::VecPush
            | Self::VecResize
            | Self::VecExtendFromSlice
            | Self::VecReserve
            | Self::ArcCloneBytes
            | Self::PanicAbort
            | Self::PartialEqNe { .. }
            | Self::MemAlignOfVal { .. }
            | Self::UnsafeCellNew { .. }
            | Self::UnsafeCellGet { .. }
            | Self::UnsafeCellRawGet { .. }
            | Self::UnsafeCellGetMut { .. }
            | Self::UnsafeCellIntoInner { .. }
            | Self::CellNew { .. }
            | Self::CellAsPtr { .. }
            | Self::CellGet { .. }
            | Self::CellSet { .. }
            | Self::CellReplace { .. }
            | Self::CellGetMut { .. }
            | Self::CellIntoInner { .. }
            | Self::AtomicNew { .. }
            | Self::AtomicLoad { .. }
            | Self::AtomicStore { .. }
            | Self::AtomicSwap { .. }
            | Self::AtomicCompareExchange { .. }
            | Self::AtomicCompareExchangeWeak { .. }
            | Self::AtomicFetchAdd { .. }
            | Self::AtomicFetchSub { .. }
            | Self::AtomicFetchAnd { .. }
            | Self::AtomicFetchOr { .. }
            | Self::AtomicFetchXor { .. }
            | Self::AtomicFetchMax { .. }
            | Self::AtomicFetchMin { .. }
            | Self::AtomicAsPtr { .. }
            | Self::AtomicGetMut { .. }
            | Self::AtomicIntoInner { .. }
            | Self::AtomicFence
            | Self::AtomicCompilerFence
            | Self::SpinLoop
            | Self::ResultIsOk { .. }
            | Self::ResultIsErr { .. } => return None,
        })
    }
}

/// Refuse a program with a body in which a library body has replaced a call, if
/// a reference or a buffer in one of its bodies has no known source. A program
/// without a replaced call needs no answer, because the model tests the
/// arguments of each call in it that runs a body.
pub(super) fn check_ref_sources(bodies: &[Body]) -> Result<(), String> {
    let Some(caller) = bodies.iter().find(|body| body.runs_library_body) else {
        return Ok(());
    };
    for body in bodies {
        let refuse = |what: String| {
            Err(format!(
                "{what} in `{}` holds a reference or a buffer, which may conflict with another \
                 argument of a library function that `{}` calls",
                body.identity, caller.identity
            ))
        };
        let local_ty = |local: u32| &body.local_tys[local as usize];
        for block in &body.blocks {
            for stmt in &block.statements {
                let (Statement::Assign { value, .. } | Statement::AssignPlace { value, .. }) = stmt
                else {
                    continue;
                };
                if let Rvalue::Cast { cast_kind: CastKind::Transmute, ty, .. } = value
                    && ty.has_ref_v2()
                {
                    return refuse(format!("the result {ty:?} of a `transmute`"));
                }
            }
            match &block.terminator {
                Terminator::CoreCall { op, dst, .. } => {
                    // `Body::try_new` admits only a whole local here.
                    let ty = local_ty(dst.local);
                    if op.ref_source().is_none() && ty.has_ref_v2() {
                        return refuse(format!("the result {ty:?} of core call {op:?}"));
                    }
                }
                Terminator::CallIndirect { args, dst, .. } => {
                    let ty = local_ty(*dst);
                    if ty.has_ref_leaf_v2() {
                        return refuse(format!(
                            "the result {ty:?} of a call through a function pointer"
                        ));
                    }
                    // Through such an argument, the function could store a
                    // reference that it gets.
                    for arg in args {
                        let ty = match arg {
                            Operand::Copy { local } | Operand::Move { local } => local_ty(*local),
                            Operand::CopyPlace { place } | Operand::MovePlace { place } => {
                                local_ty(place.local)
                            }
                            Operand::Constant { ty, .. } => ty,
                        };
                        let mut takes_refs = false;
                        ty.for_each_nested(&mut |ty| {
                            takes_refs |= matches!(ty, Ty::Ref { mutability: Mutability::Mut, pointee }
                                if pointee.has_ref_leaf_v2());
                        });
                        if takes_refs {
                            return refuse(format!(
                                "the argument {ty:?} of a call through a function pointer"
                            ));
                        }
                    }
                }
                _ => {}
            }
        }
    }
    Ok(())
}
