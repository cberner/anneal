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
//! by other fields, such as the pointers in a slice iterator, or nest one
//! closure per adapter. So capture runs what the trait provides where it can.
//!
//! That is the same program only if the override calls the closures and the
//! functions of the crate the same number of times and in the same order, and,
//! for a method that borrows the iterator, leaves the same state behind.
//! [`Pass::is_loop`] has the iterators for which this holds. A method of any
//! other iterator runs the library's own code, or it is refused.
//! https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/traits/iterator.rs#L2589-L2674

use rustc_hir::LangItem;
use rustc_middle::{
    traits::ImplSource,
    ty::{self, TyCtxt, TypingEnv},
};
use rustc_span::{DUMMY_SP, def_id::DefId};

use super::{
    super::calls::{core_or_alloc_def_path, is_int_range, iterator_state_ty},
    collect::implements,
};

#[cfg(test)]
mod tests;

/// The trait of iterators whose items the library may read by index.
const RANDOM_ACCESS: &str = "core::iter::adapters::zip::TrustedRandomAccessNoCoerce";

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
    /// - The iterators over slices, arrays, vectors, integer ranges, and
    ///   `Option`s call the closure for one item after another. A method that
    ///   borrows one steps past the item first, as `next` does.
    /// - `Map`, `Filter`, `FilterMap`, `Cloned`, `Copied`, and `Rev` pass on a
    ///   closure that does for one item what `next` does. They have no state of
    ///   their own that changes at another time.
    /// - So do `Fuse` and `Chain`, which also drop the iterator in them once it
    ///   has no more items: "`self.a = None;`" in `try_fold` as in `next`.
    ///   Their `fold` moves it into its own `fold`. Only the drop of the
    ///   callable can come before that in a `fold` and after it in the loop, or
    ///   the other way round, and the callable has no drop glue
    ///   ([`super::runs_provided_loop`]).
    /// - `Skip` first calls "`self.iter.nth(self.n - 1)`" where `next` calls
    ///   `nth(self.n)`. Both take the items one by one.
    /// - `Enumerate` calls the closure and then counts,
    ///   "`let acc = fold(acc, (*count, item)); *count += 1;`", while `next`
    ///   counts first. That matters if the count overflows. A borrowed one also
    ///   has another count when the closure panics, and at the end of a `Skip`
    ///   that skips all items, because its `nth` counts only up to an item that
    ///   it finds. None of this applies to `next_back`, which does not count.
    /// - `Take` lowers its limit when it has an item, while `next` does so
    ///   before it asks for one. So a borrowed `Take` ends in another state.
    ///   For a source with random access it reads
    ///   "`self.n.min(self.iter.size())`" items by index, and if there is none
    ///   it does not run the closures over the items that a `Skip` skips.
    /// - An iterator of the crate has only the default methods, if its impl
    ///   defines nothing but `next` and specializes no other. If it had random
    ///   access, `Take` would read as many items as its `size_hint` says.
    ///
    /// A closure in an adapter may have no drop glue. The nested closures drop
    /// it at another time than the adapter does.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/adapters/chain.rs#L81-L128
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/adapters/fuse.rs#L93-L322
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/adapters/enumerate.rs#L77-L147
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/adapters/skip.rs#L39-L133
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/adapters/take.rs#L35-L319
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/range.rs#L1299-L1343
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/array/iter/iter_inner.rs#L250-L267
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/into_iter.rs#L347-L405
    // RUSTC-WORKAROUND(#177): relies on private facts about these iterators.
    // No interface says what the `fold` of an iterator does.
    pub(super) fn is_loop<'tcx>(
        self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        t: ty::Ty<'tcx>,
    ) -> bool {
        let (adt, args) = match *t.kind() {
            ty::Adt(adt, args) => (adt, args),
            // "impl<I: Iterator + ?Sized> Iterator for &mut I", whose `fold`
            // is the `try_fold` of `I`.
            ty::Ref(_, inner, ty::Mutability::Mut) => {
                return Self { borrows: true, ..self }.is_loop(tcx, typing_env, inner);
            }
            _ => return false,
        };
        let is_loop = |i| self.is_loop(tcx, typing_env, args.type_at(i));
        let plain_closure = || !args.type_at(1).needs_drop(tcx, typing_env);
        let Some(path) = core_or_alloc_def_path(tcx, adt.did()) else {
            let by_index = implements(tcx, typing_env, RANDOM_ACCESS, t).unwrap_or(true);
            return !self.back
                && !by_index
                && iterator_impl(tcx, typing_env, t).is_some_and(|i| defines_only_next(tcx, i));
        };
        let Some(name) = path.strip_prefix("core::iter::adapters::") else {
            return is_int_range(tcx, t)
                || is_iterator_of_one(&path)
                || iterator_state_ty(tcx, t, &mut Vec::new()).is_ok_and(|state| state.is_some());
        };
        match name {
            "map::Map" | "filter::Filter" | "filter_map::FilterMap" => {
                plain_closure() && is_loop(0)
            }
            "cloned::Cloned" | "copied::Copied" | "fuse::Fuse" | "skip::Skip" => is_loop(0),
            "chain::Chain" => is_loop(0) && is_loop(1),
            "rev::Rev" => {
                Self { back: !self.back, ..self }.is_loop(tcx, typing_env, args.type_at(0))
            }
            "enumerate::Enumerate" => {
                let same_count = self.back
                    || !self.borrows
                        && (counts_in_usize(tcx, typing_env, t) || !tcx.sess.overflow_checks());
                same_count && is_loop(0)
            }
            "take::Take" => !self.borrows && !skips_calls(tcx, args.type_at(0)) && is_loop(0),
            // Only the `Zip` of slice iterators has a state in the model. It
            // reads them by index, which nothing can observe.
            "zip::Zip" => {
                iterator_state_ty(tcx, t, &mut Vec::new()).is_ok_and(|state| state.is_some())
            }
            _ => false,
        }
    }
}

/// Whether `path` is an iterator over at most one item: `Once`, or an iterator
/// of an `Option`.
fn is_iterator_of_one(path: &str) -> bool {
    matches!(
        path,
        "core::iter::sources::once::Once"
            | "core::option::IntoIter"
            | "core::option::Iter"
            | "core::option::IterMut"
            | "core::option::Item"
    )
}

/// The impl of `Iterator` for `t`, if there is one and it specializes no other.
/// A method that a specialization does not define comes from the impl that it
/// specializes, before the one that the trait provides.
fn iterator_impl<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    t: ty::Ty<'tcx>,
) -> Option<DefId> {
    let next = tcx.require_lang_item(LangItem::IteratorNext, DUMMY_SP);
    let iterator = tcx.trait_of_assoc(next)?;
    let of = typing_env.as_query_input(ty::TraitRef::new(tcx, iterator, [t]));
    let ImplSource::UserDefined(found) = tcx.codegen_select_candidate(of).ok()? else {
        return None;
    };
    let parent = tcx.specialization_graph_of(iterator).ok()?.parent(found.impl_def_id);
    (parent == iterator).then_some(found.impl_def_id)
}

/// Whether `imp` defines no function but `next`. Then every other method of
/// `Iterator` is the one that the trait provides.
fn defines_only_next(tcx: TyCtxt<'_>, imp: DefId) -> bool {
    tcx.associated_items(imp).in_definition_order().filter(|item| item.is_fn()).count() == 1
}

/// Whether `t` has a `Skip` over an iterator that calls a closure or a `clone`
/// for its items.
fn skips_calls<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    let ty::Adt(adt, args) = *t.kind() else { return false };
    let path = core_or_alloc_def_path(tcx, adt.did());
    let inner = |test: fn(TyCtxt<'tcx>, ty::Ty<'tcx>) -> bool| args.types().any(|t| test(tcx, t));
    if path.as_deref() == Some("core::iter::adapters::skip::Skip") {
        return inner(calls_for_items);
    }
    inner(skips_calls)
}

fn calls_for_items<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    let ty::Adt(adt, args) = *t.kind() else { return false };
    matches!(
        core_or_alloc_def_path(tcx, adt.did()).as_deref(),
        Some("core::iter::adapters::map::Map" | "core::iter::adapters::cloned::Cloned")
    ) || args.types().any(|t| calls_for_items(tcx, t))
}

/// Whether `usize` is wide enough to count the items of the iterator type `t`,
/// however many there are.
pub(super) fn counts_in_usize<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    t: ty::Ty<'tcx>,
) -> bool {
    let max = tcx.data_layout.pointer_size().unsigned_int_max();
    max_items(tcx, typing_env, t).is_some_and(|n| n <= max)
}

/// An upper bound of the number of items of an iterator of type `t`. No object
/// has more than `isize::MAX` bytes, and a slice of zero-sized elements has at
/// most `usize::MAX` of them.
fn max_items<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    t: ty::Ty<'tcx>,
) -> Option<u128> {
    let (adt, args) = match *t.kind() {
        ty::Adt(adt, args) => (adt, args),
        ty::Ref(_, inner, ty::Mutability::Mut) => return max_items(tcx, typing_env, inner),
        _ => return None,
    };
    let first = args.types().next();
    let of = |i| max_items(tcx, typing_env, args.type_at(i));
    let path = core_or_alloc_def_path(tcx, adt.did())?;
    if is_iterator_of_one(&path) {
        return Some(1);
    }
    let in_memory = |elem| {
        let pointer = tcx.data_layout.pointer_size();
        let size = tcx.layout_of(typing_env.as_query_input(elem)).ok()?.size.bytes();
        Some(match u128::from(size) {
            0 => pointer.unsigned_int_max(),
            size => pointer.signed_int_max() as u128 / size,
        })
    };
    let values = |index: ty::Ty<'tcx>| {
        let bits = index.primitive_size(tcx).bits() as u32;
        1u128.checked_shl(bits)
    };
    match path.as_str() {
        "core::slice::iter::Iter"
        | "core::slice::iter::IterMut"
        | "core::slice::iter::ChunksExact"
        | "alloc::vec::into_iter::IntoIter"
        | "alloc::vec::drain::Drain" => in_memory(first?),
        "core::array::iter::IntoIter" => args.const_at(1).try_to_target_usize(tcx).map(u128::from),
        "core::ops::range::Range" if first?.is_integral() => {
            Some(values(first?).map_or(u128::MAX, |n| n - 1))
        }
        "core::ops::range::RangeInclusive" if first?.is_integral() => values(first?),
        "core::iter::adapters::chain::Chain" => of(0)?.checked_add(of(1)?),
        "core::iter::adapters::cloned::Cloned"
        | "core::iter::adapters::copied::Copied"
        | "core::iter::adapters::enumerate::Enumerate"
        | "core::iter::adapters::filter::Filter"
        | "core::iter::adapters::filter_map::FilterMap"
        | "core::iter::adapters::fuse::Fuse"
        | "core::iter::adapters::map::Map"
        | "core::iter::adapters::rev::Rev"
        | "core::iter::adapters::skip::Skip"
        | "core::iter::adapters::take::Take"
        | "core::iter::adapters::zip::Zip" => of(0),
        _ => None,
    }
}

/// Whether `Iterator::size_hint` of the iterator type `t` runs only code of the
/// library, which computes the hint and does nothing else.
pub(super) fn has_library_hint<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    t: ty::Ty<'tcx>,
) -> bool {
    let (adt, args) = match *t.kind() {
        ty::Adt(adt, args) => (adt, args),
        ty::Ref(_, inner, _) => return has_library_hint(tcx, typing_env, inner),
        _ => return false,
    };
    let of = |i| has_library_hint(tcx, typing_env, args.type_at(i));
    let Some(path) = core_or_alloc_def_path(tcx, adt.did()) else {
        return iterator_impl(tcx, typing_env, t).is_some_and(|imp| defines_only_next(tcx, imp));
    };
    match path.strip_prefix("core::iter::adapters::") {
        None => true,
        Some("chain::Chain" | "zip::Zip") => of(0) && of(1),
        // The hint of a `Flatten` asks the iterators in it, too.
        Some(name) => !name.starts_with("flatten::") && of(0),
    }
}
