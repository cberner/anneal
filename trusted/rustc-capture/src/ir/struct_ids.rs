// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The ids of struct types in the model. Rust has no such number, so there is
//! no source to quote.

/// The owner of the ids of a range, with the first of them. The id of a struct
/// type is a number of 32 bits, the digest of its name, plus the first id of
/// the range of its owner ([`super::StructTy::lean_data_id`]). The model has
/// rules that it applies by the id, so the types of two owners must never share
/// one. `Trusted.MirSemantics.StructIdRangeV2` is the same table, with the
/// rules, and `ci/test_struct_id_ranges.py` compares the two.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u64)]
pub(super) enum StructIdRange {
    /// Structs, tuples, and closures without rules of their own.
    Plain = 0,
    /// The private states of iterators.
    IteratorState = 4294967296,
    /// `String`, which has the number 0, and `Arc<[u8]>`, which has 1.
    OwnedBytes = 8589934592,
    /// Stand-ins for the fields that a body never reads (Tree Borrows).
    UnreadStorage = 12884901888,
    /// Structs in which other fields have such a stand-in (Tree Borrows).
    VectorView = 17179869184,
    /// The `Enumerate`s that the library's own methods run on.
    Enumerate = 21474836480,
    /// A page-store Arc with its checked payload layout.
    ServiceArc = 25769803776,
    /// Pairs of byte-slice loans stored in page builders.
    StoredPair = 30064771072,
}

impl StructIdRange {
    /// The id of the type of this owner that has the number `number`.
    pub(super) fn id(self, number: u32) -> u64 {
        self as u64 + u64::from(number)
    }
}
