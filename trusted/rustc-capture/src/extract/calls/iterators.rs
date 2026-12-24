// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_span::def_id::DefId;

use super::super::types::{RecVisit, std_adt_key, ty as lower_ty, ty_in};
use super::{Result, current_aliasing_mode};
use crate::ir::{self, AliasingMode, CoreCallOp, IteratorOp, Mutability, Ty};
use crate::mir_shared::{
    CoreRange, core_def_path, core_or_alloc_def_path, core_range, is_global_allocator,
};

/// `Range<T>` or `RangeInclusive<T>` over a primitive integer `T`. `Step` is
/// also implemented for `char`, which skips the surrogates, and for the IP
/// address types. Neither has the modeled order and successor.
pub(in crate::extract) fn is_int_range<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    matches!(*t.kind(), ty::Adt(adt, args)
        if matches!(core_range(tcx, adt.did()), Some(CoreRange::Range | CoreRange::Inclusive))
        && args.len() == 1 && args[0].as_type().is_some_and(|idx| idx.is_integral()))
}

/// Restrict the Iterator blanket impl ("impl<I: Iterator> IntoIterator for I")
/// to closed sysroot types with primitive Step and no local dispatch. The
/// implicit next_back in Rev ("self.iter.next_back()") is covered by the
/// same test on the inner type.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/traits/collect.rs#L319-L332
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/adapters/rev.rs#L34-L44
pub(in crate::extract) fn iterator_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<CoreCallOp>> {
    let mode = current_aliasing_mode();
    if mode == AliasingMode::ConcurrentV2 {
        return Ok(None);
    }
    let Some(path) = core_def_path(tcx, def) else { return Ok(None) };
    let Some(t) = args.first().and_then(|x| x.as_type()) else { return Ok(None) };
    let zip = path == "core::iter::traits::iterator::Iterator::zip";
    if args.len() != if zip { 2 } else { 1 } {
        return Ok(None);
    }

    let range = is_int_range(tcx, t);
    let rev = matches!(*t.kind(), ty::Adt(adt, params)
        if core_def_path(tcx, adt.did()).as_deref() == Some("core::iter::adapters::rev::Rev")
        && params.len() == 1 && params[0].as_type().is_some_and(|x| is_int_range(tcx, x)));
    let state = iterator_state_ty(tcx, t, &mut Vec::new())?;
    let is_slice_state = state.as_ref().is_some_and(|s| s.slice_iterator_fields().is_some());
    let is_array = state.as_ref().is_some_and(|s| s.array_iterator_items().is_some());
    let is_drain = state.as_ref().is_some_and(|s| s.drain_item().is_some());
    let op = match path.as_str() {
        "core::ops::range::RangeInclusive::<Idx>::new" if t.is_integral() => {
            CoreCallOp::RangeInclusiveNew
        }
        "core::iter::traits::iterator::Iterator::rev" if range => CoreCallOp::RangeRev,
        "core::iter::traits::collect::IntoIterator::into_iter" if range || rev => {
            CoreCallOp::RangeIntoIter
        }
        "core::iter::traits::iterator::Iterator::next" if range || rev => CoreCallOp::RangeNext,
        "core::slice::<impl [T]>::iter" | "core::slice::<impl [T]>::iter_mut" => {
            CoreCallOp::SliceIter
        }
        "core::slice::<impl [T]>::chunks_exact" => CoreCallOp::SliceChunksExact,
        "core::iter::traits::collect::IntoIterator::into_iter" if slice_ref(tcx, t).is_some() => {
            CoreCallOp::SliceIter
        }
        "core::iter::traits::collect::IntoIterator::into_iter" if t.is_array() => {
            CoreCallOp::Iterator { op: IteratorOp::ArrayIntoIter }
        }
        "core::iter::traits::collect::IntoIterator::into_iter" if vec_elem(tcx, t).is_some() => {
            CoreCallOp::Iterator { op: IteratorOp::VecIntoIter }
        }
        "core::iter::traits::collect::IntoIterator::into_iter" if is_slice_state => {
            CoreCallOp::SliceIntoIter
        }
        "core::iter::traits::iterator::Iterator::enumerate"
            if is_slice_iter(tcx, t) || chunks_exact_elem(tcx, t).is_some() =>
        {
            CoreCallOp::SliceEnumerate
        }
        "core::iter::traits::iterator::Iterator::zip"
            if (is_slice_iter(tcx, t) || zip_pair(tcx, t).is_some())
                && args[1].as_type().is_some_and(|other| {
                    slice_ref(tcx, other).is_some() || is_slice_iter(tcx, other)
                }) =>
        {
            CoreCallOp::SliceZip
        }
        "core::iter::traits::iterator::Iterator::next" if is_slice_state => CoreCallOp::SliceNext,
        "core::iter::traits::iterator::Iterator::next" if is_array => {
            CoreCallOp::Iterator { op: IteratorOp::ArrayNext }
        }
        "core::iter::traits::iterator::Iterator::next" if is_drain => {
            CoreCallOp::Iterator { op: IteratorOp::DrainNext }
        }
        "core::iter::traits::iterator::Iterator::next" if state.is_some() => {
            CoreCallOp::Iterator { op: IteratorOp::VecNext }
        }
        "core::iter::traits::iterator::Iterator::size_hint" if state.is_some() => {
            CoreCallOp::Iterator { op: IteratorOp::SizeHint }
        }
        "core::iter::traits::double_ended::DoubleEndedIterator::next_back"
            if is_slice_iter(tcx, t) =>
        {
            CoreCallOp::Iterator { op: IteratorOp::SliceNextBack }
        }
        "core::iter::traits::iterator::Iterator::nth" if is_slice_iter(tcx, t) => {
            CoreCallOp::Iterator { op: IteratorOp::SliceNth }
        }
        _ => return Ok(None),
    };
    // Tree Borrows has rules for ranges, but not for slice iterators.
    let range_op = matches!(
        op,
        CoreCallOp::RangeInclusiveNew
            | CoreCallOp::RangeRev
            | CoreCallOp::RangeIntoIter
            | CoreCallOp::RangeNext
    );
    if mode == AliasingMode::TreeBorrowsV3 && !range_op {
        return Ok(None);
    }
    let inst = ty::Instance::try_resolve(tcx, env, def, args)
        .map_err(|err| format!("failed to resolve iterator call: {err:?}"))?
        .ok_or_else(|| format!("unresolved iterator call: {path}"))?;
    if !matches!(inst.def, ty::InstanceKind::Item(d) if core_or_alloc_def_path(tcx, d).is_some()) {
        return Err(format!("non-core iterator impl: {path}"));
    }
    Ok(Some(op))
}

fn slice_ref<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Option<Ty> {
    if !matches!(*t.kind(), ty::Ref(_, x, _) if matches!(x.kind(), ty::Slice(_))) {
        return None;
    }
    lower_ty(tcx, t).ok()
}

/// The element type and mutability of `core::slice::Iter` or `IterMut`.
fn slice_iter_elem<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
) -> Option<(ty::Ty<'tcx>, Mutability)> {
    let ty::Adt(adt, args) = *t.kind() else { return None };
    let mutability = match core_def_path(tcx, adt.did())?.as_str() {
        "core::slice::iter::Iter" => Mutability::Shared,
        "core::slice::iter::IterMut" => Mutability::Mut,
        _ => return None,
    };
    Some((args.types().next()?, mutability))
}

/// Whether `t` is `core::slice::Iter` or `core::slice::IterMut`.
pub(in crate::extract) fn is_slice_iter<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    slice_iter_elem(tcx, t).is_some()
}

/// The slice reference that stands for a slice iterator over `elem`, whose
/// items are references to it.
fn slice_left<'tcx>(
    tcx: TyCtxt<'tcx>,
    (elem, mutability): (ty::Ty<'tcx>, Mutability),
    visiting: &mut Vec<RecVisit>,
) -> Result<Ty> {
    let ir_elem = ty_in(tcx, elem, visiting)?;
    if !ir_elem.is_sized_no_ref() && !ir_elem.is_owned_data() {
        return Err(format!("iterating over a slice of {elem:?} is unsupported"));
    }
    Ok(Ty::Ref { mutability, pointee: Box::new(Ty::Slice { elem: Box::new(ir_elem) }) })
}

/// The element type of `core::slice::ChunksExact`.
fn chunks_exact_elem<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Option<ty::Ty<'tcx>> {
    let ty::Adt(adt, args) = *t.kind() else { return None };
    (core_def_path(tcx, adt.did())? == "core::slice::iter::ChunksExact")
        .then(|| args.types().next())?
}

/// Specialization of `Zip<Zip<A, B>, C>` retains trusted random access
/// when both inner iterators have it. Admit only concrete slice iterators
/// in all three positions, never an arbitrary adapter or a user impl.
/// "unsafe impl<A, B> TrustedRandomAccess for Zip<A, B>"
/// "A::MAY_HAVE_SIDE_EFFECT || B::MAY_HAVE_SIDE_EFFECT;"
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/adapters/zip.rs#L416-L431
fn zip_pair<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
) -> Option<[(ty::Ty<'tcx>, Mutability); 2]> {
    let ty::Adt(adt, args) = *t.kind() else { return None };
    if core_def_path(tcx, adt.did())? != "core::iter::adapters::zip::Zip" {
        return None;
    }
    let [a, b] = args.as_slice() else { return None };
    Some([slice_iter_elem(tcx, a.as_type()?)?, slice_iter_elem(tcx, b.as_type()?)?])
}

/// `T`, if `t` is the type `path<T, Global>`.
fn vec_elem_of<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>, path: &str) -> Option<ty::Ty<'tcx>> {
    let ty::Adt(adt, args) = *t.kind() else { return None };
    if core_or_alloc_def_path(tcx, adt.did())? != path {
        return None;
    }
    let mut types = args.types();
    let elem = types.next()?;
    is_global_allocator(tcx, types.next()?).then_some(elem)
}

fn vec_elem<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Option<ty::Ty<'tcx>> {
    vec_elem_of(tcx, t, "alloc::vec::Vec")
}

/// The state of an `array::IntoIter<T, N>` with the arguments `args`
/// (`Trusted.MirSemantics.arrayIterItemsV2`): the indices of the next item and
/// of the end of the items, which the library keeps as "alive: IndexRange", and
/// the array, "data: [MaybeUninit<T>; N]".
///
/// Nothing drops the items that are left, so an item may not have drop glue,
/// whether from an impl of `Drop` or from a `Vec` or `Box` in it.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/array/iter.rs#L15-L23
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/array/iter/iter_inner.rs#L30-L60
fn array_iter_fields<'tcx>(
    tcx: TyCtxt<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
    visiting: &mut Vec<RecVisit>,
) -> Result<Vec<Ty>> {
    let item = args.type_at(0);
    let items = ty::Ty::new_array_with_const_len(tcx, item, args.const_at(1));
    let data = ty_in(tcx, items, visiting)?;
    if !data.is_supported_v2_data() || item.needs_drop(tcx, TypingEnv::fully_monomorphized()) {
        return Err(format!("iterating over an array of {item:?} by value is unsupported"));
    }
    let index = Ty::Int(ir::IntTy { width: ir::IntWidth::Isize, signed: false });
    Ok(vec![index.clone(), index, data])
}

/// The state of a `vec::IntoIter` over items `item`
/// (`Trusted.MirSemantics.vecIterItemV2`): the `Vec` that it was made from, as
/// one of slots with the size and alignment of an item, the index of the next
/// item, and `[item; 0]`, which names the item type. The library keeps "buf",
/// "cap", "ptr", and "end" instead, in as many bytes.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/into_iter.rs#L43-L60
fn vec_iter_fields<'tcx>(
    tcx: TyCtxt<'tcx>,
    item: ty::Ty<'tcx>,
    visiting: &mut Vec<RecVisit>,
) -> Result<Vec<Ty>> {
    let elem = ty_in(tcx, item, visiting)?;
    let Some((size @ 1.., align_log2)) = elem.v2_layout().filter(|_| elem.is_owned_data()) else {
        return Err(format!("iterating over a `Vec` of {item:?} by value is unsupported"));
    };
    let key = format!("anneal:slot:{size}:{align_log2}");
    let slot = ir::StructTy::try_new_synthetic(key, size, align_log2, Vec::new(), Vec::new())?;
    Ok(vec![
        Ty::Vec { elem: Box::new(Ty::Struct(slot)) },
        Ty::Int(ir::IntTy { width: ir::IntWidth::Isize, signed: false }),
        Ty::Array { elem: Box::new(elem), len: 0 },
    ])
}

/// The state of a `vec::Drain` over items `item`
/// (`Trusted.MirSemantics.drainItemV2`): the `Vec`, the indices of the next
/// item and of the end of the items, and the number of elements after them. The
/// library keeps the items as a slice iterator ("iter") and the rest in "vec",
/// "tail_start", and "tail_len".
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/drain.rs#L21-L33
fn drain_fields<'tcx>(
    tcx: TyCtxt<'tcx>,
    item: ty::Ty<'tcx>,
    visiting: &mut Vec<RecVisit>,
) -> Result<Vec<Ty>> {
    let elem = ty_in(tcx, item, visiting)?;
    if !elem.is_owned_data() || elem.v2_layout().is_none_or(|(size, _)| size == 0) {
        return Err(format!("draining a `Vec` of {item:?} is unsupported"));
    }
    let vec = Ty::Vec { elem: Box::new(elem) };
    let index = Ty::Int(ir::IntTy { width: ir::IntWidth::Isize, signed: false });
    Ok(vec![
        Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(vec) },
        index.clone(),
        index.clone(),
        index,
    ])
}

/// The private state of a slice iterator, or of an iterator over the items of
/// an array ([`array_iter_fields`]) or a `Vec` ([`vec_iter_fields`],
/// [`drain_fields`]). `None` if `t` is no such iterator.
///
/// The private pointer pair ("ptr: NonNull<T>", "end_or_len: *const T") of a
/// slice iterator represents the remaining slice. Keep that slice with its
/// provenance even for ZSTs, where the second word is already a length.
/// Adapters retain the remaining slice(s) and, for Enumerate and ChunksExact, a
/// count or width. Enumerate of ChunksExact retains the slice, the width, and
/// the count. These are *logical* fields. The checks of `crate::ir::iterators`
/// prevent observing these bytes.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/iter.rs#L67-L103
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/iter.rs#L192-L244
pub(in crate::extract) fn iterator_state_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    visiting: &mut Vec<RecVisit>,
) -> Result<Option<Ty>> {
    if current_aliasing_mode() != AliasingMode::NoAliasingV2 {
        return Ok(None);
    }
    let ty::Adt(adt, args) = *t.kind() else { return Ok(None) };
    let u = Ty::Int(ir::IntTy { width: ir::IntWidth::Isize, signed: false });
    let mut left = |iter| slice_left(tcx, iter, visiting);
    let fields = match core_or_alloc_def_path(tcx, adt.did()).as_deref() {
        Some("core::slice::iter::Iter" | "core::slice::iter::IterMut") => {
            let Some(iter) = slice_iter_elem(tcx, t) else { return Ok(None) };
            vec![left(iter)?]
        }
        Some("core::slice::iter::ChunksExact") => {
            let Some(elem) = chunks_exact_elem(tcx, t) else { return Ok(None) };
            vec![left((elem, Mutability::Shared))?, u, Ty::Unit]
        }
        Some("core::iter::adapters::enumerate::Enumerate") => {
            let Some(inner) = args.types().next() else { return Ok(None) };
            if let Some(iter) = slice_iter_elem(tcx, inner) {
                vec![left(iter)?, u]
            } else if let Some(elem) = chunks_exact_elem(tcx, inner) {
                vec![left((elem, Mutability::Shared))?, u.clone(), u]
            } else {
                return Ok(None);
            }
        }
        Some("core::iter::adapters::zip::Zip") => {
            if let Some([a, b]) = zip_pair(tcx, t) {
                vec![left(a)?, left(b)?]
            } else {
                let [lhs, rhs] = args.as_slice() else { return Ok(None) };
                let Some([a, b]) = lhs.as_type().and_then(|t| zip_pair(tcx, t)) else {
                    return Ok(None);
                };
                let Some(c) = rhs.as_type().and_then(|t| slice_iter_elem(tcx, t)) else {
                    return Ok(None);
                };
                vec![left(a)?, left(b)?, left(c)?]
            }
        }
        Some("core::array::iter::IntoIter") => array_iter_fields(tcx, args, visiting)?,
        Some(path @ "alloc::vec::into_iter::IntoIter") => {
            let Some(item) = vec_elem_of(tcx, t, path) else { return Ok(None) };
            vec_iter_fields(tcx, item, visiting)?
        }
        Some(path @ "alloc::vec::drain::Drain") => {
            let Some(item) = vec_elem_of(tcx, t, path) else { return Ok(None) };
            drain_fields(tcx, item, visiting)?
        }
        _ => return Ok(None),
    };
    let layout = tcx
        .layout_of(TypingEnv::fully_monomorphized().as_query_input(t))
        .map_err(|e| format!("cannot determine iterator layout: {e}"))?;
    let key = format!("anneal:iterator:{}", std_adt_key(t));
    let align_log2 = layout.align.abi.bytes().trailing_zeros();
    // The logical fields lie one after another. None takes more than the
    // library's own fields.
    let mut offsets = Vec::with_capacity(fields.len());
    let mut end = 0usize;
    for field in &fields {
        let (size, field_align_log2) =
            field.v2_layout().ok_or_else(|| format!("no layout for {field:?} in {t:?}"))?;
        let offset = end.next_multiple_of(1 << field_align_log2.min(align_log2));
        offsets.push(offset);
        end = offset + size;
    }
    Ok(Some(Ty::Struct(ir::StructTy::try_new_synthetic_ptr_or_ref(
        key,
        layout.size.bytes() as usize,
        align_log2,
        offsets,
        fields,
    )?)))
}
