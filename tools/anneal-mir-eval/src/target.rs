// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The data layout of the target that a program was captured for, on which the
//! layout of `usize`, pointers, and every type that contains them depends.
//!
//! The functions that take a [`Program`](crate::ir::Program) evaluate it with
//! the layout of its target. The ones that take only types and values use the
//! layout in effect on the thread, which [`with_target_layout`] sets. A caller
//! that builds the arguments of a program or formats its results needs it too.

extern crate std;

use core::cell::Cell;

use crate::{ir::IntWidth, memory::LayoutData};

/// Pointer width and ABI alignments, matching
/// `Trusted.MirAst.TargetLayoutProfile`. Alignments are base-2 logarithms of
/// bytes.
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
    };

    /// The layout in effect on this thread, [`Self::LP64`] outside
    /// [`with_target_layout`].
    pub fn current() -> Self {
        CURRENT.with(Cell::get)
    }

    /// Size of a pointer in bytes.
    pub const fn pointer_bytes(self) -> usize {
        (self.pointer_bits / 8) as usize
    }

    /// Layout of `n` pointer-sized words: a thin pointer is one, a wide pointer
    /// two, and a `Vec` handle three.
    pub const fn words(self, n: u64) -> LayoutData {
        LayoutData { size: n * self.pointer_bytes() as u64, align_log2: self.pointer_align_log2 }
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

    /// The target's `usize::MAX`.
    pub const fn usize_max(self) -> u64 {
        u64::MAX >> (64 - self.pointer_bits)
    }

    /// The target's `isize::MAX + 1`, matching
    /// `Trusted.MirSemantics.isizeMaxBytes`.
    pub const fn isize_max_bytes(self) -> u64 {
        1 << (self.pointer_bits - 1)
    }

    /// Exclusive upper bound on the size of a type in bytes, matching
    /// `Trusted.MirAst.TargetLayoutProfile.objSizeBound`.
    pub const fn obj_size_bound(self) -> u64 {
        match self.pointer_bits {
            16 => 1 << 15,
            32 => 1 << 31,
            _ => 1 << 61,
        }
    }

    /// Whether the synthetic addresses of `crate::memory::alloc_base_addr`
    /// fit the pointer width, as `Trusted.MirSemantics.allocAddrRepresentable`
    /// and `Trusted.MirSemantics.danglingAddrRefusedV2` decide it. Without them
    /// the address of an allocation is not modeled, and exposing one is
    /// refused.
    pub const fn has_synthetic_addrs(self) -> bool {
        self.pointer_bits == 64
    }
}

std::thread_local! {
    static CURRENT: Cell<TargetLayout> = const { Cell::new(TargetLayout::LP64) };
}

/// Run `f` with [`TargetLayout::current`] set to `layout`, restoring the
/// previous layout on normal return or unwind.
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
