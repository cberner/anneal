// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The iterator adapters of `core`, such as `Rev`, `Skip`, and `Map`.
//!
//! An adapter is a struct of the iterator that it wraps and some state of its
//! own, such as `Skip<I> { iter: I, n: usize }`. Capture lowers it field by
//! field with `rustc`'s layout, as it does a struct of the crate, and
//! [`super::expand`] runs the library's own methods on it. Their bodies reach
//! the wrapped iterator only through its `Iterator` methods, which end in a
//! contract for the slice iterators and ranges.
//! https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/adapters/skip.rs#L21-L46

use rustc_hir::def::DefKind;
use rustc_middle::ty::{self, TyCtxt};
use rustc_span::def_id::DefId;

use super::{
    calls::core_def_path,
    types::{current_aliasing_mode, std_adt_key},
};
use crate::ir;

#[cfg(test)]
mod tests;

/// Whether `adt` is a struct of `core` that wraps an iterator, or that is a
/// part of one: the public adapters, `Once`, the iterators of `Option`, and the
/// private structs in their fields. Only the default profile has them.
pub(super) fn is_adapter(tcx: TyCtxt<'_>, adt: DefId) -> bool {
    current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
        && tcx.def_kind(adt) == DefKind::Struct
        && matches!(
            core_def_path(tcx, adt).as_deref(),
            Some(
                "core::iter::adapters::chain::Chain"
                    | "core::iter::adapters::cloned::Cloned"
                    | "core::iter::adapters::copied::Copied"
                    | "core::iter::adapters::enumerate::Enumerate"
                    | "core::iter::adapters::filter::Filter"
                    | "core::iter::adapters::filter_map::FilterMap"
                    | "core::iter::adapters::flatten::FlatMap"
                    | "core::iter::adapters::flatten::Flatten"
                    | "core::iter::adapters::flatten::FlattenCompat"
                    | "core::iter::adapters::fuse::Fuse"
                    | "core::iter::adapters::map::Map"
                    | "core::iter::adapters::rev::Rev"
                    | "core::iter::adapters::skip::Skip"
                    | "core::iter::adapters::take::Take"
                    | "core::iter::sources::once::Once"
                    | "core::option::IntoIter"
                    | "core::option::Item"
                    | "core::option::Iter"
                    | "core::option::IterMut"
            )
        )
}

/// The key of the adapter `t`. An `Enumerate` has a count that the library
/// keeps, so its key marks it ([`ir::Ty::is_enumerate`]).
pub(super) fn adapter_key<'tcx>(tcx: TyCtxt<'tcx>, adt: DefId, t: ty::Ty<'tcx>) -> String {
    let key = std_adt_key(t);
    match core_def_path(tcx, adt).as_deref() {
        Some("core::iter::adapters::enumerate::Enumerate") => {
            format!("{}{key}", ir::Ty::ENUMERATE_KEY)
        }
        _ => key,
    }
}

/// Whether `t` is an adapter, or a reference to one.
pub(super) fn is_adapter_ty(tcx: TyCtxt<'_>, t: ty::Ty<'_>) -> bool {
    matches!(t.peel_refs().kind(), ty::Adt(adt, _) if is_adapter(tcx, adt.did()))
}
