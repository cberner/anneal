// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Concrete runtime values.

use alloc::{boxed::Box, vec, vec::Vec};

use serde::{Deserialize, Serialize};

use crate::ir::{EnumTy, IntWidth};

/// Canonical scalar value with explicit width, signedness, and 128-bit payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ScalarVal {
    pub width: IntWidth,
    pub signed: bool,
    #[serde(
        serialize_with = "crate::ir::serialize_u128_decimal",
        deserialize_with = "crate::ir::deserialize_u128_decimal"
    )]
    pub bits: u128,
}

impl ScalarVal {
    /// Construct a scalar value truncating `bits` to `width`.
    pub fn new(width: IntWidth, signed: bool, bits: u128) -> Self {
        Self { width, signed, bits: bits & width.mask() }
    }

    /// Construct a scalar value from raw bits without truncating (useful for
    /// negative `wf()` validation tests).
    pub const fn from_raw_untruncated(width: IntWidth, signed: bool, bits: u128) -> Self {
        Self { width, signed, bits }
    }

    /// Whether `bits` fits inside `width` bits (`ScalarVal.wf`).
    pub fn wf(self) -> bool {
        (self.bits & self.width.mask()) == self.bits
    }

    /// Mask raw bits to `self.width`.
    pub fn truncated_bits(self) -> u128 {
        self.bits & self.width.mask()
    }

    /// Sign-extended `i128` interpretation when `self.signed == true`.
    pub fn to_signed_i128(self) -> i128 {
        let masked = self.truncated_bits();
        let shift = 128 - self.width.bits();
        ((masked << shift) as i128) >> shift
    }
}

/// Canonical pointer/reference value (`alloc_id` provenance + byte offset).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct PtrVal {
    pub alloc_id: Option<u64>,
    pub offset_bytes: u64,
    pub width: IntWidth,
}

/// Abstract memory byte: uninitialized or initialized byte with optional
/// provenance allocation id.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum AllocByte {
    Uninit,
    Init { byte: u8, prov: Option<u64> },
}

/// Runtime value of `core::cmp::Ordering` matching `OrderingVal`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum OrderingVal {
    Less,
    Equal,
    Greater,
}

impl OrderingVal {
    /// Canonical `#[repr(i8)]` tag bit pattern (`255`, `0`, `1`).
    pub const fn tag_bits(self) -> u128 {
        match self {
            Self::Less => 255,
            Self::Equal => 0,
            Self::Greater => 1,
        }
    }

    /// Decode an 8-bit `Ordering` tag pattern, or `None` on invalid tags.
    pub const fn from_tag_bits(bits: u128) -> Option<Self> {
        match bits {
            255 => Some(Self::Less),
            0 => Some(Self::Equal),
            1 => Some(Self::Greater),
            _ => None,
        }
    }
}

impl From<core::cmp::Ordering> for OrderingVal {
    fn from(order: core::cmp::Ordering) -> Self {
        match order {
            core::cmp::Ordering::Less => Self::Less,
            core::cmp::Ordering::Equal => Self::Equal,
            core::cmp::Ordering::Greater => Self::Greater,
        }
    }
}

impl From<OrderingVal> for core::cmp::Ordering {
    fn from(order: OrderingVal) -> Self {
        match order {
            OrderingVal::Less => Self::Less,
            OrderingVal::Equal => Self::Equal,
            OrderingVal::Greater => Self::Greater,
        }
    }
}

/// Canonical boundary and runtime value matching `Trusted.MirModel.Val`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case")]
pub enum Val {
    Scalar(ScalarVal),
    Ptr(PtrVal),
    SlicePtr {
        ptr: PtrVal,
        len: u64,
    },
    Vec {
        ptr: PtrVal,
        cap: u64,
        len: u64,
    },
    BoxPtr {
        ptr: PtrVal,
        len: Option<u64>,
    },
    /// Wide pointer to a trait object: the data pointer and the index of its
    /// [`crate::ir::VtableDesc`] (`Trusted.MirModel.Val.dynPtr`).
    DynPtr {
        ptr: PtrVal,
        vtable: u64,
    },
    /// Metadata of a trait-object pointer (`Trusted.MirModel.Val.dynMeta`).
    DynMeta(u64),
    Bool(bool),
    Char(char),
    Ordering(OrderingVal),
    Unit,
    EnumVal {
        ty: EnumTy,
        variant: usize,
    },
    AdtVal {
        variant: usize,
        payload: Box<Val>,
    },
    /// Fields of a tuple or of a [`crate::ir::Ty::Struct`].
    Tuple(Vec<Val>),
    /// Elements of an array, or lanes of a [`crate::ir::Ty::Simd`] vector.
    Array(Vec<Val>),
    /// `core::ops::Range<usize>` value (`start..end`).
    Range {
        start: u64,
        end: u64,
    },
    RangeTo(u64),
    RangeFrom(u64),
    /// `Option<T>` value (`Trusted.MirSemantics.Val.optionVal`).
    OptionVal(Option<Box<Val>>),
    /// Bytes of a [`crate::ir::Ty::Union`], such as a `MaybeUninit`.
    Bytes(Vec<AllocByte>),
}

impl Val {
    pub fn u8(v: u8) -> Self {
        Self::Scalar(ScalarVal::new(IntWidth::I8, false, v as u128))
    }

    pub fn u16(v: u16) -> Self {
        Self::Scalar(ScalarVal::new(IntWidth::I16, false, v as u128))
    }

    pub fn u32(v: u32) -> Self {
        Self::Scalar(ScalarVal::new(IntWidth::I32, false, v as u128))
    }

    pub fn u64(v: u64) -> Self {
        Self::Scalar(ScalarVal::new(IntWidth::I64, false, v as u128))
    }

    pub fn u128(v: u128) -> Self {
        Self::Scalar(ScalarVal::new(IntWidth::I128, false, v))
    }

    pub fn usize_val(v: u64) -> Self {
        Self::Scalar(ScalarVal::new(IntWidth::Isize, false, v as u128))
    }

    pub fn i8(v: i8) -> Self {
        Self::Scalar(ScalarVal::new(IntWidth::I8, true, (v as i128) as u128))
    }

    pub fn i16(v: i16) -> Self {
        Self::Scalar(ScalarVal::new(IntWidth::I16, true, (v as i128) as u128))
    }

    pub fn i32(v: i32) -> Self {
        Self::Scalar(ScalarVal::new(IntWidth::I32, true, (v as i128) as u128))
    }

    pub fn i64(v: i64) -> Self {
        Self::Scalar(ScalarVal::new(IntWidth::I64, true, (v as i128) as u128))
    }

    pub fn i128(v: i128) -> Self {
        Self::Scalar(ScalarVal::new(IntWidth::I128, true, v as u128))
    }

    pub fn isize_val(v: i64) -> Self {
        Self::Scalar(ScalarVal::new(IntWidth::Isize, true, (v as i128) as u128))
    }

    /// Construct a wide slice pointer `(ptr, len)` value.
    pub fn slice_ptr(ptr: PtrVal, len: u64) -> Self {
        Self::SlicePtr { ptr, len }
    }

    /// Construct a `core::ops::Range<usize>` value (`start..end`).
    pub const fn range(start: u64, end: u64) -> Self {
        Self::Range { start, end }
    }

    /// Construct a `core::ops::RangeTo<usize>` value (`..end`).
    pub const fn range_to(end: u64) -> Self {
        Self::RangeTo(end)
    }

    /// Construct a `core::ops::RangeFrom<usize>` value (`start..`).
    pub const fn range_from(start: u64) -> Self {
        Self::RangeFrom(start)
    }

    /// Construct an `(T, bool)` overflow pair runtime tuple.
    pub fn overflow_pair(sv: ScalarVal, overflowed: bool) -> Self {
        Self::Tuple(vec![Self::Scalar(sv), Self::Bool(overflowed)])
    }
}
