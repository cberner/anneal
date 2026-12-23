// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The data layout of the capture target, on which the layout of `usize`,
//! pointers, and every type that contains them depends.

use std::cell::Cell;

use super::IntWidth;

/// Pointer width and ABI alignments of a capture target, as
/// `Trusted.MirAst.TargetLayoutProfile` gives them. Alignments are base-2
/// logarithms of bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TargetLayout {
    /// Width of a pointer, `usize`, and `isize`, in bits.
    pub pointer_bits: u32,
    pub i8_align_log2: u32,
    pub i16_align_log2: u32,
    pub i32_align_log2: u32,
    pub i64_align_log2: u32,
    pub i128_align_log2: u32,
    pub pointer_align_log2: u32,
    pub aggregate_align_log2: u32,
}

impl TargetLayout {
    /// `Trusted.MirAst.lp64Layout`.
    pub const LP64: Self = Self {
        pointer_bits: 64,
        i8_align_log2: 0,
        i16_align_log2: 1,
        i32_align_log2: 2,
        i64_align_log2: 3,
        i128_align_log2: 4,
        pointer_align_log2: 3,
        aggregate_align_log2: 0,
    };

    /// `Trusted.MirAst.arm32Layout`.
    pub const ARM32: Self = Self {
        pointer_bits: 32,
        i8_align_log2: 0,
        i16_align_log2: 1,
        i32_align_log2: 2,
        i64_align_log2: 3,
        i128_align_log2: 3,
        pointer_align_log2: 2,
        aggregate_align_log2: 0,
    };

    /// `Trusted.MirAst.s390xLayout`.
    pub const S390X: Self = Self {
        pointer_bits: 64,
        i8_align_log2: 0,
        i16_align_log2: 1,
        i32_align_log2: 2,
        i64_align_log2: 3,
        i128_align_log2: 3,
        pointer_align_log2: 3,
        aggregate_align_log2: 0,
    };

    /// `Trusted.MirAst.ilp32Layout`.
    pub const ILP32: Self = Self {
        pointer_bits: 32,
        i8_align_log2: 0,
        i16_align_log2: 1,
        i32_align_log2: 2,
        i64_align_log2: 3,
        i128_align_log2: 4,
        pointer_align_log2: 2,
        aggregate_align_log2: 0,
    };

    /// `Trusted.MirAst.msp430Layout`.
    pub const MSP430: Self = Self {
        pointer_bits: 16,
        i8_align_log2: 0,
        i16_align_log2: 1,
        i32_align_log2: 1,
        i64_align_log2: 1,
        i128_align_log2: 1,
        pointer_align_log2: 1,
        aggregate_align_log2: 0,
    };

    /// `Trusted.MirAst.i686Layout`.
    pub const I686: Self = Self {
        pointer_bits: 32,
        i8_align_log2: 0,
        i16_align_log2: 1,
        i32_align_log2: 2,
        i64_align_log2: 2,
        i128_align_log2: 4,
        pointer_align_log2: 2,
        aggregate_align_log2: 0,
    };

    /// The layout in effect on this thread, [`Self::LP64`] outside
    /// [`with_target_layout`]. `capture::driver::verified_profile_config`
    /// refuses a compiler session whose data layout is not the one in effect,
    /// so a capture that enters no scope, or the wrong one, fails.
    pub fn current() -> Self {
        CURRENT.with(Cell::get)
    }

    /// Size of a pointer in bytes.
    pub const fn pointer_bytes(self) -> usize {
        (self.pointer_bits / 8) as usize
    }

    /// `isize::MAX`, the largest number of bytes that a reference covers
    /// (`Trusted.MirSemantics.isizeMaxBytes`).
    pub const fn isize_max(self) -> u64 {
        (1 << (self.pointer_bits - 1)) - 1
    }

    /// Alignment of an integer type.
    pub const fn int_align_log2(self, width: IntWidth) -> u32 {
        match width {
            IntWidth::I8 => self.i8_align_log2,
            IntWidth::I16 => self.i16_align_log2,
            IntWidth::I32 => self.i32_align_log2,
            IntWidth::I64 => self.i64_align_log2,
            IntWidth::I128 => self.i128_align_log2,
            IntWidth::Isize => self.pointer_align_log2,
        }
    }

    /// Exclusive upper bound on the size in bytes of a type, matching
    /// `Trusted.MirAst.TargetLayoutProfile.objSizeBound` and
    /// `TargetDataLayout::obj_size_bound` ("Returns **exclusive** upper bound
    /// on object size in bytes").
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L597-L615
    pub const fn obj_size_bound(self) -> u64 {
        match self.pointer_bits {
            16 => 1 << 15,
            32 => 1 << 31,
            _ => 1 << 61,
        }
    }
}

thread_local! {
    static CURRENT: Cell<TargetLayout> = const { Cell::new(TargetLayout::LP64) };
}

/// Run `f` with [`TargetLayout::current`] set to `layout`, restoring the
/// previous layout on normal return or unwind. rustc runs its callbacks on a
/// thread of its own, which needs a scope of its own.
pub fn with_target_layout<R>(layout: TargetLayout, f: impl FnOnce() -> R) -> R {
    struct ResetGuard(TargetLayout);
    impl Drop for ResetGuard {
        fn drop(&mut self) {
            CURRENT.with(|cell| cell.set(self.0));
        }
    }
    let _guard = ResetGuard(CURRENT.with(|cell| cell.replace(layout)));
    f()
}
