// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Wrapper-dispatch descriptors for `Terminator::CallVia` mirroring
//! `Trusted.MirAst.CallVia`.

use alloc::string::String;

use serde::{Deserialize, Serialize};

use super::Ty;

/// How a `Terminator::CallVia` reaches its captured crate-local callee.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CallVia {
    /// `<&A as PartialEq<&B>>::{eq, ne}` forwarding to `A::eq` (or `A::ne`).
    RefPartialEq { negate: bool },
    /// `<Box<T> as Clone>::clone` forwarding to a crate-local `T::clone`.
    BoxClone { pointee: Ty },
    /// `PartialOrd` default comparison (`lt`/`le`/`gt`/`ge`) forwarding to
    /// `partial_cmp`.
    PartialOrd { greater: bool, or_equal: bool },
    /// `bool::then` calls the captured closure only on true.
    BoolThen,
    /// Map each bounded key through a captureless encoder.
    BoundMap,
    /// `Option::map`, which calls the closure on `Some`.
    OptionMap,
    /// `Option::map_or` forwarding to the captured closure on `Some`.
    OptionMapOr,
    /// `Option::is_none_or` tests the borrowed item only on `Some`.
    OptionNoneOr,
    /// `Result::and_then` forwards a successful seek to the edit callback.
    ResultAndThen,
    /// `Result::inspect_err` lends the original error to the observer.
    ResultInspectErr,
    /// `Option::get_or_insert_with` initializes a vacant leaf run.
    OptionInsertWith,
    /// `Iterator::all` over `core::slice::Windows`.
    WindowsAll,
    /// `Iterator::sum` over mapped slice elements.
    MappedSum,
    /// Extend a vector with a mapped range.
    ExtendMap,
    /// Choose the preserved or inserted mapper on a private Chain.
    ChainNext { inserted: u32 },
    /// Advance a borrowed map and invoke its callback once on Some.
    MapNext,
    /// Collect a mapped ring or range with a static callback.
    CollectMap,
    /// Convert a vector of path frames in place using the captured mapper.
    PathCollect { mapper: u32, identity: String },
    /// Count a prefix of a zipped byte iterator under a captured predicate.
    PrefixCount,
}
