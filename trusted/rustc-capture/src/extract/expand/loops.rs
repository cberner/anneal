// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! When a method of `Iterator` does what a loop over `next` does.
//!
//! The trait provides `fold` and `try_fold` as such a loop, and `for_each`,
//! `find`, `any`, and their relatives by a call of one of the two. An iterator
//! may override them to "do something better than the default `for` loop
//! implementation". The overrides of the library use what the model represents
//! by other fields, such as the pointers in a slice iterator. So capture runs
//! what the trait provides where it can.
//!
//! That is the same program only if the override calls the closures and the
//! functions of the crate the same number of times and in the same order, and,
//! for a method that borrows the iterator, leaves the same state behind.
//! [`Pass::is_loop`] has the iterators for which this holds. A method of any
//! other iterator runs the library's own code, or it is refused.
//! https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/traits/iterator.rs#L2589-L2674

use rustc_middle::ty::{self, TyCtxt};

use super::super::calls::{core_or_alloc_def_path, is_int_range, slice_iter_local};

#[cfg(test)]
mod tests;

/// A way to go through an iterator until it has no more items, or until the
/// closure stops it.
#[derive(Clone, Copy)]
pub(super) struct Pass {
    /// Whether the items come from the back, as in `rfold`, which `Rev` calls.
    back: bool,
    /// Whether the method only borrows the iterator, as `find` does. Then the
    /// iterator can still be used after the method has returned or unwound.
    borrows: bool,
}

impl Pass {
    pub(super) const FOLD: Self = Self { back: false, borrows: false };
    /// That of `try_fold`, and of the methods that the trait builds on it.
    pub(super) const TRY_FOLD: Self = Self { back: false, borrows: true };

    /// Whether every such method of the iterator type `t` does what a loop over
    /// `next` does (or over `next_back`).
    ///
    /// - The iterators over slices and integer ranges call the closure for one
    ///   item after another. A method that borrows one steps past the item
    ///   first, as `next` does.
    /// - `Enumerate` calls the closure and then counts,
    ///   "`let acc = fold(acc, (*count, item)); *count += 1;`", while `next`
    ///   counts first. So a borrowed one has another count when the closure
    ///   panics.
    ///
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/adapters/enumerate.rs#L77-L147
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/range.rs#L1299-L1343
    // RUSTC-WORKAROUND(#177): relies on private facts about these iterators.
    // No interface says what the `fold` of an iterator does.
    pub(super) fn is_loop<'tcx>(self, tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
        let (adt, args) = match *t.kind() {
            ty::Adt(adt, args) => (adt, args),
            // "impl<I: Iterator + ?Sized> Iterator for &mut I", whose `fold`
            // is the `try_fold` of `I`.
            ty::Ref(_, inner, ty::Mutability::Mut) => {
                return Self { borrows: true, ..self }.is_loop(tcx, inner);
            }
            _ => return false,
        };
        let Some(path) = core_or_alloc_def_path(tcx, adt.did()) else { return false };
        match path.as_str() {
            "core::iter::adapters::rev::Rev" => {
                Self { back: !self.back, ..self }.is_loop(tcx, args.type_at(0))
            }
            "core::iter::adapters::enumerate::Enumerate" if !self.back && self.borrows => false,
            _ => {
                is_int_range(tcx, t) || slice_iter_local(tcx, t).is_ok_and(|state| state.is_some())
            }
        }
    }
}
