// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Families of `CoreCallOp`: library calls that share one of its
//! constructors, each mirroring the type of the same name in `Trusted.MirAst`.

use serde::{Deserialize, Serialize};

use super::{IntTy, Mutability, Ty};

/// `Clone::clone`, `PartialEq::{eq, ne}`, and `Ord::cmp` that handle a value
/// part by part.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum StructuralOp {
    Clone { ty: Ty, copies: bool },
    Eq { ty: Ty, is_ne: bool },
    Cmp { ty: Ty },
}

/// `<[T]>::{swap, reverse, binary_search}`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum SliceOp {
    Swap { elem: Ty },
    Reverse { elem: Ty },
    BinarySearch(IntTy),
}

/// Operations on a `Vec`, and `core::mem::take`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum VecOp {
    IsEmpty,
    Clear,
    Truncate,
    Pop,
    Insert,
    PushDrop,
    Remove,
    SwapRemove,
    ExtendVec,
    IndexRange { mutability: Mutability },
    FromElem { elem: Ty, copies: bool, zeroes: bool },
    FromSlice { elem: Ty, copies: bool },
    MemTake { ty: Ty },
}

/// Operations on a `BTreeSet`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum BTreeSetOp {
    New { elem: Ty },
    Len { elem: Ty },
    Contains { elem: Ty },
    Insert { elem: Ty },
}
