// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Schema v5 struct and payload-enum layout descriptors mirroring
//! `anneal-rustc-capture` and `Trusted.MirAst`.

use alloc::vec::Vec;

use serde::{Deserialize, Serialize};

use super::{
    IntTy, Ty, deserialize_u128_decimal, deserialize_u128_vec_decimal, serialize_u128_decimal,
    serialize_u128_slice_decimal,
};

/// Struct layout descriptor matching `Trusted.MirAst.StructLayout`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct StructLayout {
    pub id: u32,
    pub size: usize,
    pub align_log2: u32,
    pub field_offsets: Vec<usize>,
}

/// Crate-local struct (or layout-lowered tuple) type matching
/// `Trusted.MirAst.MirTy.struct_`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct StructTy {
    pub layout: StructLayout,
    pub fields: Vec<Ty>,
    /// The id of the struct in Lean, if it is not the one in `layout`. Capture
    /// keeps the ids above `u32::MAX` for `String` and for iterators, whose
    /// values obey more rules than those of a struct with the same fields.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lean_id: Option<u64>,
}

impl StructTy {
    /// The `lean_id`s of the private states of iterators
    /// (`Trusted.MirSemantics.StructIdRangeV2.iteratorState`).
    pub const ITERATOR_IDS: core::ops::Range<u64> = 1 << 32..2 << 32;

    /// `lean_id` of `alloc::string::String`.
    pub const STRING_ID: u64 = 2 << 32;

    /// The `lean_id`s of the `Enumerate`s that the library's own methods run on
    /// (`Trusted.MirSemantics.StructIdRangeV2.enumerate`).
    pub const ENUMERATE_IDS: core::ops::Range<u64> = 5 << 32..6 << 32;

    /// Whether the `lean_id` of `self` lies in `ids`.
    pub fn has_id_in(&self, ids: &core::ops::Range<u64>) -> bool {
        self.lean_id.is_some_and(|id| ids.contains(&id))
    }
}

/// Pointer-free union type matching `Trusted.MirAst.MirTy.union_`, whose fields
/// all start at offset 0.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct UnionTy {
    pub layout: StructLayout,
    pub fields: Vec<Ty>,
}

/// Tag encoding of a payload enum matching `Trusted.MirAst.AdtTagEncoding`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum AdtTagEncoding {
    /// An enum with no variants, which has no values.
    Empty,
    Single,
    Direct,
    Niche {
        untagged: u32,
        first: u32,
        last: u32,
        #[serde(
            serialize_with = "serialize_u128_decimal",
            deserialize_with = "deserialize_u128_decimal"
        )]
        start: u128,
    },
}

/// Layout of a payload enum matching `Trusted.MirAst.AdtEnumLayout`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct AdtEnumLayout {
    pub id: u32,
    pub size: usize,
    pub align_log2: u32,
    pub discr: IntTy,
    #[serde(
        serialize_with = "serialize_u128_slice_decimal",
        deserialize_with = "deserialize_u128_vec_decimal"
    )]
    pub discriminants: Vec<u128>,
    pub tag_offset: usize,
    pub tag: IntTy,
    #[serde(
        serialize_with = "serialize_u128_decimal",
        deserialize_with = "deserialize_u128_decimal"
    )]
    pub tag_valid_start: u128,
    #[serde(
        serialize_with = "serialize_u128_decimal",
        deserialize_with = "deserialize_u128_decimal"
    )]
    pub tag_valid_end: u128,
    pub encoding: AdtTagEncoding,
}

impl AdtEnumLayout {
    /// The valid tag interval may wrap around the end of the tag width.
    pub(crate) fn tag_in_range(&self, tag: u128) -> bool {
        if self.tag_valid_start <= self.tag_valid_end {
            self.tag_valid_start <= tag && tag <= self.tag_valid_end
        } else {
            self.tag_valid_start <= tag || tag <= self.tag_valid_end
        }
    }
}

/// Payload enum type descriptor matching `Trusted.MirAst.MirTy.adtEnum`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct AdtEnumTy {
    pub layout: AdtEnumLayout,
    #[serde(default)]
    pub local: bool,
    pub variants: Vec<Ty>,
}
