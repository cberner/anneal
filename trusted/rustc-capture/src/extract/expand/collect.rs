// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `Iterator::collect` and `Extend::extend` into a `Vec`,
//! `IntoIterator::into_iter` of a reference to one, `Vec::drain`, and
//! `ExactSizeIterator::len`.
//!
//! The library writes these with raw pointers or with `assert_eq!`, so
//! [`Collect::body`] builds their MIR again from methods that have a contract.

use rustc_abi::{BackendRepr, FieldIdx, Scalar, Size, VariantIdx};
use rustc_hir::LangItem;
use rustc_index::IndexVec;
use rustc_infer::infer::TyCtxtInferExt;
use rustc_middle::{
    mir,
    ty::{
        self, TyCtxt, TypeVisitableExt, TypingEnv, fast_reject::SimplifiedType, layout::LayoutCx,
    },
};
use rustc_span::{DUMMY_SP, def_id::DefId};
use rustc_trait_selection::infer::InferCtxtExt;

use super::{
    super::calls::{core_def_path, core_or_alloc_def_path},
    Result,
    build::Builder,
    loops::{Pass, has_library_hint},
};
use crate::mir_shared::is_global_allocator;

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Collect {
    /// `IntoIterator::into_iter` of `&Vec<T>` or `&mut Vec<T>`:
    ///
    /// > fn into_iter(self) -> Self::IntoIter {
    /// >     self.iter()
    /// > }
    ///
    /// `iter` is a method of the slice that the `Vec` dereferences to.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/mod.rs#L3976-L3994
    IterVec,
    /// `FromIterator::from_iter` of a `Vec<T>`.
    FromIter,
    /// `Extend::extend` of a `Vec<T>` with items `T`, or `&T` for a `T` that
    /// its `Clone` copies.
    Extend,
    /// `Vec::drain` with a range that lacks a start or an end, as the call with
    /// the `Range` that the library makes of it. "`Bound::Unbounded`" stands
    /// for 0 as the start and for the length of the `Vec` as the end.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/index.rs#L1011-L1038
    Drain,
    /// `ExactSizeIterator::len` of an iterator over a slice or an array, or as
    /// the trait provides it:
    ///
    /// > fn len(&self) -> usize {
    /// >     let (lower, upper) = self.size_hint();
    /// >     ...
    /// >     assert_eq!(upper, Some(lower));
    /// >     lower
    /// > }
    ///
    /// The others override it by the number that their `size_hint` returns for
    /// both bounds.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/traits/exact_size.rs#L116-L124
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/iter/macros.rs#L141-L144
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/array/iter/iter_inner.rs#L223-L227
    Len,
}

/// How many elements a `Vec` makes room for before it takes the items.
///
/// A `Vec` grows by "amortized" steps if it is not told the number of items,
/// and the capacity that it ends up with shows in `Vec::capacity`. So the body
/// must reserve as the library does.
// RUSTC-WORKAROUND(#177): no interface says how a `Vec` collects and extends,
// so this repeats what the library does in private.
#[derive(Clone, Copy)]
enum Room {
    /// The upper bound of the size hint of an iterator that is `TrustedLen`,
    /// whose hint is exact. The library takes the items with `for_each`, which
    /// has to be a loop over `next` ([`Pass::is_loop`]).
    ///
    /// The library counts the items in a local variable, "Since the loop
    /// executes user code which can panic", and sets the length of the `Vec`
    /// when the loop is over or unwinds. Here the length grows with each item.
    /// Only a panic that aborts could show the difference, in the memory of the
    /// caller at that point ([`may_panic`]).
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/mod.rs#L4056-L4085
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/set_len_on_drop.rs#L28-L33
    Exact,
    /// Nothing for an iterator whose size hint always has the lower bound 0
    /// ([`has_no_lower_bound`]). A full `Vec` then makes room for one more
    /// element, as `push` does. The library asks for the hint each time, which
    /// must not run a function of the crate ([`has_library_hint`]).
    Unknown,
}

impl Collect {
    pub(super) fn of(path: &str) -> Option<Self> {
        Some(match path {
            "<&'a alloc::vec::Vec<T, A> as core::iter::traits::collect::IntoIterator>::into_iter"
            | "<&'a mut alloc::vec::Vec<T, A> as core::iter::traits::collect::IntoIterator>::into_iter" => {
                Self::IterVec
            }
            "<alloc::vec::Vec<T> as core::iter::traits::collect::FromIterator<T>>::from_iter" => {
                Self::FromIter
            }
            "<alloc::vec::Vec<T, A> as core::iter::traits::collect::Extend<T>>::extend"
            | "<alloc::vec::Vec<T, A> as core::iter::traits::collect::Extend<&'a T>>::extend" => {
                Self::Extend
            }
            "alloc::vec::Vec::<T, A>::drain" => Self::Drain,
            "core::iter::traits::exact_size::ExactSizeIterator::len"
            | "<core::slice::iter::Iter<'_, T> as core::iter::traits::exact_size::ExactSizeIterator>::len"
            | "<core::slice::iter::IterMut<'_, T> as core::iter::traits::exact_size::ExactSizeIterator>::len"
            | "<core::array::iter::IntoIter<T, N> as core::iter::traits::exact_size::ExactSizeIterator>::len" => {
                Self::Len
            }
            _ => return None,
        })
    }

    /// The MIR of the trait method `method` with the generic arguments `args`,
    /// the first of which is the `Self` type.
    pub(super) fn body<'tcx>(
        self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        method: DefId,
        args: ty::GenericArgsRef<'tcx>,
    ) -> Result<mir::Body<'tcx>> {
        let mut b = Builder::new(tcx, typing_env, method, args)?;
        let self_ty = args.type_at(0);
        match self {
            Self::IterVec => {
                let ty::Ref(_, vec, mutability) = *self_ty.kind() else {
                    return Err("it does not iterate over a reference".into());
                };
                let (_, elem) = vec_elem(tcx, vec)?;
                let (deref, iter) = match mutability {
                    ty::Mutability::Not => (LangItem::Deref, "iter"),
                    ty::Mutability::Mut => (LangItem::DerefMut, "iter_mut"),
                };
                let deref = tcx.associated_item_def_ids(tcx.require_lang_item(deref, DUMMY_SP));
                let deref = *deref
                    .iter()
                    .find(|&&d| tcx.def_kind(d).is_fn_like())
                    .ok_or("the trait has no method")?;
                let slice = ty::Ty::new_ref(
                    tcx,
                    tcx.lifetimes.re_erased,
                    ty::Ty::new_slice(tcx, elem),
                    mutability,
                );
                let slice = b.local(slice);
                let operand = b.mov(b.params()[0]);
                b.call(deref, &[vec.into()], vec![operand], slice);
                let iter = method_of(tcx, tcx.incoherent_impls(SimplifiedType::Slice), iter)?;
                let operand = b.mov(slice);
                b.call(iter, &[elem.into()], vec![operand], mir::RETURN_PLACE);
            }
            Self::FromIter => {
                let (vec_adt, elem) = vec_elem(tcx, self_ty)?;
                let (iter, room) = into_iter(&mut b, typing_env, args.type_at(2))?;
                if implements(tcx, typing_env, "core::iter::adapters::SourceIter", b.ty(iter))? {
                    return Err("it may reuse the memory of the iterator".into());
                }
                let vec = b.local(self_ty);
                b.unwind_dropping(&[iter]);
                let with_capacity = method_of(tcx, tcx.inherent_impls(vec_adt), "with_capacity")?;
                match room {
                    Room::Exact => {
                        let upper = upper_bound(&mut b, iter)?;
                        b.call(with_capacity, &[elem.into()], vec![upper], vec);
                    }
                    Room::Unknown => {
                        let room = min_non_zero_cap(tcx, typing_env, elem)?;
                        let new = method_of(tcx, tcx.inherent_impls(vec_adt), "new")?;
                        let [none, some, done] = std::array::from_fn(|_| b.reserve());
                        let polled = poll(&mut b, iter, none, some)?;
                        b.enter(some);
                        // If this unwound, it would have to drop the item. But
                        // `room` elements are never too many for a `Vec`, and
                        // an allocation that fails aborts.
                        b.call(with_capacity, &[elem.into()], vec![b.usize(room)], vec);
                        b.unwind_dropping(&[iter, vec]);
                        push(&mut b, vec_adt, elem, vec.into(), polled)?;
                        let filled = b.current();
                        b.enter(none);
                        b.unwind_dropping(&[]);
                        b.drop(iter);
                        b.call(new, &[elem.into()], Vec::new(), mir::RETURN_PLACE);
                        b.goto(done);
                        b.enter(done);
                        b.ret();
                        b.enter(filled);
                    }
                }
                b.unwind_dropping(&[iter, vec]);
                push_all(&mut b, vec_adt, elem, vec.into(), iter)?;
                b.unwind_dropping(&[vec]);
                b.drop(iter);
                b.set(mir::RETURN_PLACE, b.mov(vec));
            }
            Self::Extend => {
                let (vec_adt, elem) = vec_elem(tcx, self_ty)?;
                let (iter, room) = into_iter(&mut b, typing_env, args.type_at(2))?;
                if args.type_at(1) != elem {
                    // Items `&T`, which the library clones.
                    let trivial = tcx.require_lang_item(LangItem::TrivialClone, DUMMY_SP);
                    if !holds(tcx, typing_env, trivial, elem) {
                        return Err(format!("it calls `<{elem:?} as Clone>::clone`"));
                    }
                }
                if copies_bytes(tcx, b.ty(iter)) && !has_no_padding(tcx, typing_env, elem) {
                    return Err(format!("the library copies the bytes of a {elem:?} with padding"));
                }
                let vec = tcx.mk_place_deref(b.params()[0].into());
                b.unwind_dropping(&[iter]);
                if let Room::Exact = room {
                    let iter_ty = b.ty(iter);
                    let trivial = tcx.require_lang_item(LangItem::TrivialClone, DUMMY_SP);
                    if !tcx.sess.panic_strategy().unwinds()
                        && may_panic(tcx, iter_ty, holds(tcx, typing_env, trivial, elem))
                    {
                        return Err(format!(
                            "the library sets the length of the `Vec` last, so it still has the \
                             old one if {iter_ty:?} panics, which aborts"
                        ));
                    }
                    let upper = upper_bound(&mut b, iter)?;
                    let reserve = method_of(tcx, tcx.inherent_impls(vec_adt), "reserve")?;
                    let vec = b.reference(ty::Mutability::Mut, vec);
                    let unit = b.local(tcx.types.unit);
                    b.call(reserve, &vec_args(self_ty)?, vec![b.mov(vec), upper], unit);
                }
                push_all(&mut b, vec_adt, elem, vec, iter)?;
                b.unwind_dropping(&[]);
                b.drop(iter);
                b.assign(mir::RETURN_PLACE, b.unit());
            }
            Self::Drain => {
                let &[vec, range] = &*b.params() else {
                    return Err("it does not take one range".into());
                };
                let vec_ty = b.place_ty(tcx.mk_place_deref(vec.into()));
                let len = b.local(tcx.types.usize);
                let by_ref = b.reference(ty::Mutability::Not, tcx.mk_place_deref(vec.into()));
                let (vec_adt, _) = vec_elem(tcx, vec_ty)?;
                let len_of = method_of(tcx, tcx.inherent_impls(vec_adt), "len")?;
                b.call(len_of, &vec_args(vec_ty)?, vec![b.mov(by_ref)], len);
                let range_ty = b.ty(range);
                let bound = tcx.mk_place_field(range.into(), FieldIdx::ZERO, tcx.types.usize);
                let bound = mir::Operand::Copy(bound);
                let (path, index) = match *range_ty.kind() {
                    ty::Adt(adt, args) => (core_def_path(tcx, adt.did()), args.types().next()),
                    _ => (None, None),
                };
                let over_usize = index == Some(tcx.types.usize);
                let (start, end) = match path.as_deref() {
                    Some("core::ops::range::RangeFull") => (b.usize(0), b.mov(len)),
                    Some("core::ops::range::RangeFrom") if over_usize => (bound, b.mov(len)),
                    Some("core::ops::range::RangeTo") if over_usize => (b.usize(0), bound),
                    _ => return Err(format!("it drains a {range_ty:?}")),
                };
                let range = tcx.require_lang_item(LangItem::Range, DUMMY_SP);
                let index = tcx.mk_args(&[tcx.types.usize.into()]);
                let range_ty = ty::Ty::new_adt(tcx, tcx.adt_def(range), index);
                let kind = mir::AggregateKind::Adt(range, VariantIdx::ZERO, index, None, None);
                let range = b.local(range_ty);
                let fields = IndexVec::from_raw(vec![start, end]);
                b.assign(range, mir::Rvalue::Aggregate(Box::new(kind), fields));
                let mut generic_args = vec_args(vec_ty)?;
                generic_args.push(range_ty.into());
                b.call(method, &generic_args, vec![b.mov(vec), b.mov(range)], mir::RETURN_PLACE);
            }
            Self::Len => {
                let hint = b.value(mir::Operand::Copy(b.params()[0].into()));
                let hint = size_hint(&mut b, self_ty, hint)?;
                let [some, equal, fail] = std::array::from_fn(|_| b.reserve());
                let upper = b.value(hint.upper);
                b.branch_option(upper, fail, some);
                b.enter(some);
                let sides = Box::new((hint.lower.clone(), b.payload(upper)?));
                let same = b.local(tcx.types.bool);
                b.assign(same, mir::Rvalue::BinaryOp(mir::BinOp::Eq, sides));
                b.branch(same, equal, fail);
                b.enter(fail);
                b.panic("assertion `left == right` failed");
                b.enter(equal);
                b.set(mir::RETURN_PLACE, hint.lower);
            }
        }
        b.ret();
        Ok(b.finish())
    }
}

/// `Vec` and `T`, if `t` is `Vec<T>` with the global allocator.
pub(super) fn vec_elem<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Result<(DefId, ty::Ty<'tcx>)> {
    match *t.kind() {
        ty::Adt(adt, args)
            if core_or_alloc_def_path(tcx, adt.did()).as_deref() == Some("alloc::vec::Vec")
                && is_global_allocator(tcx, args.type_at(1)) =>
        {
            Ok((adt.did(), args.type_at(0)))
        }
        _ => Err(format!("{t:?} is not a `Vec` with the global allocator")),
    }
}

/// The generic arguments `[T, Global]` of `Vec<T>`.
fn vec_args<'tcx>(vec: ty::Ty<'tcx>) -> Result<Vec<ty::GenericArg<'tcx>>> {
    match *vec.kind() {
        ty::Adt(_, args) => Ok(args.to_vec()),
        _ => Err(format!("{vec:?} is not a `Vec`")),
    }
}

/// The method `name` in one of the inherent impls `impls`.
pub(super) fn method_of(tcx: TyCtxt<'_>, impls: &[DefId], name: &str) -> Result<DefId> {
    impls.iter().find_map(|&i| named(tcx, i, name)).ok_or_else(|| format!("no method `{name}`"))
}

pub(super) fn named(tcx: TyCtxt<'_>, parent: DefId, name: &str) -> Option<DefId> {
    let items = tcx.associated_items(parent);
    items.in_definition_order().find(|i| i.is_fn() && i.name().as_str() == name).map(|i| i.def_id)
}

/// The trait of `core` with the path `path`.
pub(super) fn core_trait(tcx: TyCtxt<'_>, path: &str) -> Result<DefId> {
    let core = tcx.require_lang_item(LangItem::IteratorNext, DUMMY_SP).krate;
    let traits = tcx.traits(core).iter().copied();
    traits
        .into_iter()
        .find(|&d| core_def_path(tcx, d).as_deref() == Some(path))
        .ok_or_else(|| format!("no trait `{path}`"))
}

fn holds<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    trait_def: DefId,
    t: ty::Ty<'tcx>,
) -> bool {
    let (infcx, param_env) = tcx.infer_ctxt().build_with_typing_env(typing_env);
    infcx.type_implements_trait(trait_def, [t], param_env).must_apply_modulo_regions()
}

/// Whether `t` implements the trait of `core` with the path `path`.
pub(super) fn implements<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    path: &str,
    t: ty::Ty<'tcx>,
) -> Result<bool> {
    Ok(holds(tcx, typing_env, core_trait(tcx, path)?, t))
}

/// Call `IntoIterator::into_iter` on the last parameter, of type `into`.
fn into_iter<'tcx>(
    b: &mut Builder<'tcx>,
    typing_env: TypingEnv<'tcx>,
    into: ty::Ty<'tcx>,
) -> Result<(mir::Local, Room)> {
    let tcx = b.tcx;
    let into_iter = tcx.require_lang_item(LangItem::IntoIterIntoIter, DUMMY_SP);
    let iter_ty = b.output(into_iter, &[into.into()])?;
    if iter_ty.has_non_region_param() || iter_ty.has_escaping_bound_vars() {
        return Err("it iterates over an unknown type".into());
    }
    let room = if implements(tcx, typing_env, "core::iter::traits::marker::TrustedLen", iter_ty)? {
        if !Pass::FOLD.is_loop(tcx, typing_env, iter_ty) {
            return Err(format!("`for_each` of {iter_ty:?} does not take one item after another"));
        }
        Room::Exact
    } else if has_no_lower_bound(tcx, iter_ty) {
        if !has_library_hint(tcx, typing_env, iter_ty) {
            return Err(format!("it calls a `size_hint` that the crate defines for {iter_ty:?}"));
        }
        Room::Unknown
    } else {
        return Err(format!("it makes room for a guess of the items of {iter_ty:?}"));
    };
    let iter = b.local(iter_ty);
    let param = *b.params().last().ok_or("it has no parameter")?;
    b.call(into_iter, &[into.into()], vec![b.mov(param)], iter);
    Ok((iter, room))
}

/// Whether `Extend::extend` of a `Vec` copies the buffer of the iterator `t`,
/// an `IntoIter` or an `Iter` over items whose `Clone` copies them:
///
/// > unsafe { self.append_elements(slice) };
///
/// It moves the items of every other iterator one after another, like the loop
/// of [`push_all`], and this loses their padding.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/spec_extend.rs#L20-L58
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/mod.rs#L2934-L2947
// RUSTC-WORKAROUND(#177): no interface says which items a `Vec` copies whole.
fn copies_bytes<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    let ty::Adt(adt, _) = *t.kind() else { return false };
    let path = core_or_alloc_def_path(tcx, adt.did());
    matches!(path.as_deref(), Some("core::slice::iter::Iter" | "alloc::vec::into_iter::IntoIter"))
}

/// Whether every byte of a value of type `t` belongs to a scalar in it, so that
/// a move of the value keeps them all.
fn has_no_padding<'tcx>(tcx: TyCtxt<'tcx>, typing_env: TypingEnv<'tcx>, t: ty::Ty<'tcx>) -> bool {
    let Ok(layout) = tcx.layout_of(typing_env.as_query_input(t)) else { return false };
    if let BackendRepr::Scalar(scalar @ Scalar::Initialized { .. }) = layout.backend_repr {
        return scalar.size(&tcx) == layout.size;
    }
    match *t.kind() {
        ty::Ref(..) | ty::RawPtr(..) => true,
        ty::Array(elem, _) => has_no_padding(tcx, typing_env, elem),
        ty::Adt(adt, _) if !adt.is_struct() => false,
        ty::Adt(..) | ty::Tuple(_) => {
            let cx = LayoutCx::new(tcx, typing_env);
            let fields = (0..layout.fields.count()).map(|i| layout.field(&cx, i));
            fields.clone().map(|f| f.size).fold(Size::ZERO, |a, b| a + b) == layout.size
                && fields.clone().all(|f| has_no_padding(tcx, typing_env, f.ty))
        }
        _ => false,
    }
}

/// Whether `next` of the iterator type `t`, a `TrustedLen` one, may panic. The
/// library's iterators do not panic by themselves, but the closure of a `Map`
/// may, and so may a `clone` that does more than to copy the item.
fn may_panic<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>, trivial_clone: bool) -> bool {
    let ty::Adt(adt, args) = *t.peel_refs().kind() else { return true };
    let wraps = || args.types().any(|inner| may_panic(tcx, inner, trivial_clone));
    match core_or_alloc_def_path(tcx, adt.did()).as_deref() {
        Some("core::iter::adapters::cloned::Cloned") => !trivial_clone || wraps(),
        Some(
            "core::iter::adapters::chain::Chain"
            | "core::iter::adapters::copied::Copied"
            | "core::iter::adapters::enumerate::Enumerate"
            | "core::iter::adapters::fuse::Fuse"
            | "core::iter::adapters::rev::Rev"
            | "core::iter::adapters::skip::Skip"
            | "core::iter::adapters::take::Take"
            | "core::iter::adapters::zip::Zip",
        ) => wraps(),
        Some(path) => path.starts_with("core::iter::") && path != "core::iter::sources::once::Once",
        None => true,
    }
}

/// Whether the lower bound in the size hint of the iterator `t` is always 0:
///
/// - `Filter` and `FilterMap` return "(0, upper) // can't know a lower bound,
///   due to the predicate".
/// - `Cloned`, `Copied`, `Enumerate`, `Map`, and `Rev` return the hint of the
///   iterator that they wrap.
///
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/adapters/filter.rs#L118-L121
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/adapters/filter_map.rs#L126-L129
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/adapters/map.rs#L111-L113
fn has_no_lower_bound<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    let ty::Adt(adt, args) = *t.kind() else { return false };
    let wraps = || args.types().next().is_some_and(|inner| has_no_lower_bound(tcx, inner));
    match core_def_path(tcx, adt.did()).as_deref() {
        Some(
            "core::iter::adapters::filter::Filter" | "core::iter::adapters::filter_map::FilterMap",
        ) => true,
        Some(
            "core::iter::adapters::cloned::Cloned"
            | "core::iter::adapters::copied::Copied"
            | "core::iter::adapters::enumerate::Enumerate"
            | "core::iter::adapters::map::Map"
            | "core::iter::adapters::rev::Rev",
        ) => wraps(),
        _ => false,
    }
}

/// The result of `Iterator::size_hint`.
struct SizeHint<'tcx> {
    lower: mir::Operand<'tcx>,
    upper: mir::Operand<'tcx>,
}

/// Call `Iterator::size_hint` of the iterator type `iter_ty` on the reference
/// `iter`.
fn size_hint<'tcx>(
    b: &mut Builder<'tcx>,
    iter_ty: ty::Ty<'tcx>,
    iter: mir::Local,
) -> Result<SizeHint<'tcx>> {
    let tcx = b.tcx;
    let iterator = core_trait(tcx, "core::iter::traits::iterator::Iterator")?;
    let size_hint = named(tcx, iterator, "size_hint").ok_or("no `Iterator::size_hint`")?;
    let hint = b.local(b.output(size_hint, &[iter_ty.into()])?);
    b.call(size_hint, &[iter_ty.into()], vec![b.mov(iter)], hint);
    let field = |i, t| tcx.mk_place_field(hint.into(), FieldIdx::from_u32(i), t);
    Ok(SizeHint {
        lower: mir::Operand::Copy(field(0, tcx.types.usize)),
        upper: mir::Operand::Move(field(1, ty::Ty::new_option(tcx, tcx.types.usize))),
    })
}

/// The upper bound of `Iterator::size_hint`. Without one there are more items
/// than a `Vec` can hold: "the other branch already panics eagerly".
fn upper_bound<'tcx>(b: &mut Builder<'tcx>, iter: mir::Local) -> Result<mir::Operand<'tcx>> {
    let iter_ty = b.ty(iter);
    let iter = b.reference(ty::Mutability::Not, iter);
    let upper = size_hint(b, iter_ty, iter)?.upper;
    let upper = b.value(upper);
    let [none, some] = std::array::from_fn(|_| b.reserve());
    b.branch_option(upper, none, some);
    b.enter(none);
    b.panic("capacity overflow");
    b.enter(some);
    b.payload(upper)
}

/// `RawVec::<T>::MIN_NON_ZERO_CAP`:
///
/// > const fn min_non_zero_cap(size: usize) -> usize {
/// >     if size == 1 {
/// >         8
/// >     } else if size <= 1024 {
/// >         4
/// >     } else {
/// >         1
/// >     }
/// > }
///
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/raw_vec/mod.rs#L158-L166
// RUSTC-WORKAROUND(#177): no interface gives the first capacity of a `Vec`.
fn min_non_zero_cap<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    elem: ty::Ty<'tcx>,
) -> Result<u64> {
    let layout = tcx.layout_of(typing_env.as_query_input(elem)).map_err(|e| e.to_string())?;
    Ok(match layout.size.bytes() {
        1 => 8,
        0..=1024 => 4,
        _ => 1,
    })
}

/// Call `Iterator::next` and go to `none` or `some`. The result is the item in
/// the block `some`.
fn poll<'tcx>(
    b: &mut Builder<'tcx>,
    iter: mir::Local,
    none: mir::BasicBlock,
    some: mir::BasicBlock,
) -> Result<mir::Local> {
    let next = b.tcx.require_lang_item(LangItem::IteratorNext, DUMMY_SP);
    let iter_ty = b.ty(iter);
    let opt = b.local(b.output(next, &[iter_ty.into()])?);
    let iter = b.reference(ty::Mutability::Mut, iter);
    b.call(next, &[iter_ty.into()], vec![b.mov(iter)], opt);
    b.branch_option(opt, none, some);
    Ok(opt)
}

/// Push the item in the `Option` `polled`.
fn push<'tcx>(
    b: &mut Builder<'tcx>,
    vec_adt: DefId,
    elem: ty::Ty<'tcx>,
    vec: mir::Place<'tcx>,
    polled: mir::Local,
) -> Result<()> {
    let tcx = b.tcx;
    let method = method_of(tcx, tcx.inherent_impls(vec_adt), "push")?;
    let item = b.payload(polled)?;
    let item = b.value(item);
    let item = if b.ty(item) == elem {
        b.mov(item)
    } else {
        mir::Operand::Copy(tcx.mk_place_deref(item.into()))
    };
    let vec_ty = b.place_ty(vec);
    let vec = b.reference(ty::Mutability::Mut, vec);
    let unit = b.local(tcx.types.unit);
    b.call(method, &vec_args(vec_ty)?, vec![b.mov(vec), item], unit);
    Ok(())
}

/// Push every item that is left:
///
/// > // This function should be the moral equivalent of:
/// > //
/// > //      for item in iterator {
/// > //          self.push(item);
/// > //      }
///
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/mod.rs#L4029-L4085
fn push_all<'tcx>(
    b: &mut Builder<'tcx>,
    vec_adt: DefId,
    elem: ty::Ty<'tcx>,
    vec: mir::Place<'tcx>,
    iter: mir::Local,
) -> Result<()> {
    let [head, some, none] = std::array::from_fn(|_| b.reserve());
    b.goto(head);
    b.enter(head);
    let first = b.next_local();
    let polled = poll(b, iter, none, some)?;
    b.enter(some);
    push(b, vec_adt, elem, vec, polled)?;
    let last = b.current();
    b.goto(head);
    b.one_round(first, head, last, none);
    b.enter(none);
    Ok(())
}
