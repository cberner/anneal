// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use rustc_middle::mir::{
    self,
    visit::{PlaceContext, Visitor},
};
use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_span::def_id::DefId;

use super::{
    super::types::{RecVisit, std_adt_key, ty as lower_ty, ty_in},
    Result, current_aliasing_mode,
};
use crate::{
    ir::{self, AliasingMode, CoreCallOp, IteratorOp, Mutability, Ty},
    mir_shared::{
        CoreRange, core_def_path, core_or_alloc_def_path, core_range, is_global_allocator,
    },
};

#[cfg(test)]
mod tests;

pub(in crate::extract) fn is_usize_range<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    matches!(*t.kind(), ty::Adt(adt, args)
        if matches!(core_range(tcx, adt.did()), Some(CoreRange::Range | CoreRange::Inclusive))
        && args.len() == 1 && args[0].as_type() == Some(tcx.types.usize))
}

/// `Range<T>` or `RangeInclusive<T>` over a primitive integer `T`, which has to
/// be `usize` outside the default profile. `Step` is also implemented for
/// `NonZero`, `char`, `AsciiChar`, `Ipv4Addr`, and `Ipv6Addr`. The model steps
/// integers only, so ranges over these are none here.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/range.rs#L509-L741
pub(in crate::extract) fn is_int_range<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    if current_aliasing_mode() != AliasingMode::NoAliasingV2 {
        return is_usize_range(tcx, t);
    }
    matches!(*t.kind(), ty::Adt(adt, args)
        if matches!(core_range(tcx, adt.did()), Some(CoreRange::Range | CoreRange::Inclusive))
        && args.len() == 1 && args[0].as_type().is_some_and(|idx| idx.is_integral()))
}

// In V2 a range or an ordinary owned record uses vec_iter_fields for
// construction, next and shared borrows such as size_hint. Only pairs
// need the private borrowed-element or reversible cursor.
fn uses_pair_cursor(elem: &Ty) -> bool {
    if current_aliasing_mode() == AliasingMode::NoAliasingV2 {
        elem.is_byte_pair() || elem.is_range_pair()
    } else {
        elem.is_cursor_element()
    }
}

/// A range pair or page bound uses the ordinary V2 vector iterator
/// unless that cursor feeds the private Rev or child Map protocol.
/// Follow moves and borrows in both directions. An unrelated cursor
/// of the same Rust type in the same body must keep its own layout.
pub(in crate::extract) fn ordinary_owned_iter<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    local: mir::Local,
) -> bool {
    if current_aliasing_mode() != AliasingMode::NoAliasingV2 {
        return false;
    }
    let locals = &body.local_decls;
    let state = |i: mir::Local| match *locals[i].ty.kind() {
        ty::Ref(_, inner, _) => inner,
        _ => locals[i].ty,
    };
    let it = state(local);
    let Some(item) = vec_elem_of(tcx, it, "alloc::vec::into_iter::IntoIter") else {
        return false;
    };
    let Ok(elem) = lower_ty(tcx, item) else { return false };
    if !elem.is_range_pair() && !elem.is_page_bound() {
        return false;
    }

    // Adapter calls are checked again by ordinary terminator lowering.
    // Map returning an ordinary value may expand in place. Only the
    // authenticated page-bound mapper uses a private source cursor.
    let mut private = Vec::new();
    let mut links = vec![Vec::new(); locals.len()];
    let mut link = |a: mir::Local, b: mir::Local| {
        links[a.as_usize()].push(b);
        links[b.as_usize()].push(a);
    };
    for block in body.basic_blocks.iter() {
        if let mir::TerminatorKind::Call { func, args, destination, .. } = &block.terminator().kind
            && let Some(src) = args.first().and_then(|a| a.node.place()).and_then(|p| p.as_local())
            && locals[src].ty == it
            && let Some((_, ga, path)) = super::direct_core_call_callee(tcx, func)
        {
            let dst = destination.ty(body, tcx).ty;
            if (path == "core::iter::traits::iterator::Iterator::rev"
                && ga.len() == 1
                && ga[0].as_type() == Some(it)
                && pair_cursor(tcx, dst).is_some_and(|item| item.is_range_pair()))
                || (super::bound_map(tcx, dst).is_some()
                    && super::record_call(tcx, locals, func, args, dst))
            {
                private.push(src);
            } else if path == "core::iter::traits::collect::IntoIterator::into_iter"
                && dst == it
                && let Some(dest) = destination.as_local()
            {
                link(src, dest);
            }
        }
        for stmt in &block.statements {
            let mir::StatementKind::Assign(assign) = &stmt.kind else { continue };
            let Some(dst) = assign.0.as_local() else { continue };
            if state(dst) != it {
                continue;
            }
            let src = match &assign.1 {
                mir::Rvalue::Use(op, _) => op.place().and_then(|p| p.as_local()),
                mir::Rvalue::Ref(_, _, p) => Some(p.local),
                _ => None,
            };
            if let Some(src) = src
                && state(src) == it
            {
                link(src, dst);
            }
        }
    }
    // Drain each adjacency list once, even for a loop-carried move.
    while let Some(i) = private.pop() {
        if i == local {
            return false;
        }
        private.append(&mut links[i.as_usize()]);
    }
    true
}

/// IntoIter over these elements is a private owner. The elements
/// have no drop glue. The global allocation is
/// released on drop even if the cursor was only partly consumed.
/// "IntoIter { buf, phantom: PhantomData, cap, alloc, ptr: buf, end }"
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/mod.rs#L3959-L3973
pub(super) fn pair_cursor<'tcx>(tcx: TyCtxt<'tcx>, raw: ty::Ty<'tcx>) -> Option<Ty> {
    if !matches!(current_aliasing_mode(), AliasingMode::TreeBorrowsV3 | AliasingMode::NoAliasingV2)
    {
        return None;
    }
    let ty::Adt(adt, args) = *raw.kind() else { return None };
    if core_or_alloc_def_path(tcx, adt.did()).as_deref() == Some("core::iter::adapters::rev::Rev")
        && args.len() == 1
    {
        let base = args[0].as_type()?;
        let ty::Adt(adt, _) = *base.kind() else { return None };
        if core_or_alloc_def_path(tcx, adt.did()).as_deref()
            == Some("alloc::vec::into_iter::IntoIter")
        {
            return pair_cursor(tcx, base).filter(Ty::is_range_pair);
        }
        return None;
    }
    if core_or_alloc_def_path(tcx, adt.did()).as_deref() != Some("alloc::vec::into_iter::IntoIter")
        || args.len() != 2
        || !is_global_allocator(tcx, args[1].as_type()?)
    {
        return None;
    }
    let raw_elem = args[0].as_type()?;
    let elem = stored_element(tcx, raw_elem).ok()?;
    (uses_pair_cursor(&elem) && !raw_elem.needs_drop(tcx, TypingEnv::fully_monomorphized()))
        .then_some(elem)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::extract) enum PathKind {
    Vector,
    Forward,
    Reverse,
}

/// Only the Global vector of a local lease paired with a child index
/// can take this path. An opt-in destructor is required even when the
/// source loop appears to exhaust the iterator.
pub(in crate::extract) fn lease_path<'tcx>(
    tcx: TyCtxt<'tcx>,
    raw: ty::Ty<'tcx>,
) -> Option<(PathKind, ty::Ty<'tcx>, ty::Ty<'tcx>)> {
    if current_aliasing_mode() == AliasingMode::ConcurrentV2
        || ir::TargetLayout::current().pointer_bytes() != 8
        || tcx.sess.panic_strategy() != rustc_target::spec::PanicStrategy::Abort
    {
        return None;
    }
    let ty::Adt(adt, args) = *raw.kind() else { return None };
    let (kind, args) = match core_or_alloc_def_path(tcx, adt.did())?.as_str() {
        "alloc::vec::Vec" => (PathKind::Vector, args),
        "alloc::vec::into_iter::IntoIter" => (PathKind::Forward, args),
        "core::iter::adapters::rev::Rev" if args.len() == 1 => {
            let ty::Adt(ty, a) = *args[0].as_type()?.kind() else { return None };
            if core_or_alloc_def_path(tcx, ty.did())?.as_str() != "alloc::vec::into_iter::IntoIter"
            {
                return None;
            }
            (PathKind::Reverse, a)
        }
        _ => return None,
    };
    if args.len() != 2 || !is_global_allocator(tcx, args[1].as_type()?) {
        return None;
    }
    let pair = args[0].as_type()?;
    let ty::Tuple(fields) = *pair.kind() else { return None };
    if fields.len() != 2 || fields[1] != tcx.types.usize {
        return None;
    }
    let page = fields[0];
    let ty::Adt(adt, _) = *page.kind() else { return None };
    (adt.did().is_local()
        && super::super::has_lease_drop_contract(adt.did())
        && page.needs_drop(tcx, TypingEnv::fully_monomorphized())
        && lower_ty(tcx, pair).ok()?.is_path_element())
    .then_some((kind, pair, page))
}

/// The unadvanced IntoIter and Map are private owning temporaries.
/// Cow::into_owned is the only accepted mapper. Its function item (a
/// ZST) remains in the MIR argument list, including its nominal identity.
/// "const EXPAND_BY: Option<NonZero<usize>> = NonZero::new(1);"
/// "const MERGE_BY: Option<NonZero<usize>> = NonZero::new(1);"
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/into_iter.rs#L566-L569
fn byte_cow<'tcx>(tcx: TyCtxt<'tcx>, raw: ty::Ty<'tcx>) -> bool {
    matches!(*raw.kind(), ty::Adt(a, args)
        if super::super::types::is_byte_cow_adt(tcx, a, args))
}

fn cow_source<'tcx>(tcx: TyCtxt<'tcx>, raw: ty::Ty<'tcx>) -> Option<Ty> {
    let ty::Adt(adt, args) = *raw.kind() else { return None };
    if core_or_alloc_def_path(tcx, adt.did()).as_deref() != Some("alloc::vec::into_iter::IntoIter")
        || args.len() != 2
        || !is_global_allocator(tcx, args[1].as_type()?)
    {
        return None;
    }
    let raw_key = args[0].as_type()?;
    if !byte_cow(tcx, raw_key) {
        return None;
    }
    let key = lower_ty(tcx, raw_key).ok()?;
    (key.is_byte_cow() && key.v2_layout() == Some((24, 3)))
        .then_some(Ty::Vec { elem: Box::new(key) })
}

fn into_owned_item<'tcx>(tcx: TyCtxt<'tcx>, raw: ty::Ty<'tcx>) -> Option<Ty> {
    let ty::FnDef(did, args) = *raw.kind() else { return None };
    if core_or_alloc_def_path(tcx, did).as_deref()
        != Some("alloc::borrow::Cow::<'_, B>::into_owned")
        || !matches!(args.types().next(), Some(t) if matches!(*t.kind(), ty::Slice(e) if e == tcx.types.u8))
        || !tcx.is_mir_available(did)
    {
        return None;
    }
    let inst =
        ty::Instance::try_resolve(tcx, TypingEnv::fully_monomorphized(), did, args).ok()??;
    if !matches!(inst.def, ty::InstanceKind::Item(item) if item == did) {
        return None;
    }
    lower_ty(tcx, raw).ok()
}

fn cow_map<'tcx>(tcx: TyCtxt<'tcx>, raw: ty::Ty<'tcx>) -> Option<Vec<Ty>> {
    let ty::Adt(adt, args) = *raw.kind() else { return None };
    if core_def_path(tcx, adt.did()).as_deref() != Some("core::iter::adapters::map::Map")
        || args.len() != 2
    {
        return None;
    }
    Some(vec![cow_source(tcx, args.type_at(0))?, into_owned_item(tcx, args.type_at(1))?])
}

fn stored_element<'tcx>(tcx: TyCtxt<'tcx>, raw: ty::Ty<'tcx>) -> Result<Ty> {
    super::super::types::vec_element(tcx, raw, lower_ty(tcx, raw)?)
}

fn shared_vec<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    matches!(*t.kind(), ty::Ref(_, pt, rustc_ast::Mutability::Not)
        if matches!(*pt.kind(), ty::Adt(adt, args)
            if core_or_alloc_def_path(tcx, adt.did()).as_deref() == Some("alloc::vec::Vec")
                && args.len() == 2 && is_global_allocator(tcx, args.type_at(1))
                && lower_ty(tcx, pt).is_ok_and(|v| matches!(v,
                    Ty::Vec { elem } if elem.is_shared_record()))))
}

// Compare borrowed lease paths. The rhs is the pinned Global Vec
// reference impl, which forwards "self.iter()". No local adapter
// can expose or alter either slice cursor.
// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/mod.rs#L3977-L3984
fn path_iter<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Option<Ty> {
    let ty::Adt(adt, args) = *t.kind() else { return None };
    if core_def_path(tcx, adt.did())? != "core::slice::iter::Iter" {
        return None;
    }
    let elem = lower_ty(tcx, args.types().next()?).ok()?;
    elem.is_path_element().then_some(elem)
}

fn path_zip<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Option<Ty> {
    let ty::Adt(adt, args) = *t.kind() else { return None };
    if core_def_path(tcx, adt.did())? != "core::iter::adapters::zip::Zip" {
        return None;
    }
    let [a, b] = args.as_slice() else { return None };
    if a != b {
        return None;
    }
    path_iter(tcx, a.as_type()?)
}

fn shared_iter_element(elem: &Ty) -> bool {
    elem.is_path_element()
        || matches!(elem, Ty::Int(ir::IntTy { width: ir::IntWidth::Isize, signed: false }))
        || elem.is_shared_record()
        || elem.is_borrowing_vec_element()
        || elem.is_byte()
}

/// Authenticate the concrete shared iterator, not just a trait method
/// named next or an arbitrary IntoIterator impl. The reference blanket
/// impl calls "self.iter()", which creates a cursor on the entire slice.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/iter.rs#L20-L39
fn tb_iterator_op<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    path: &str,
) -> Result<Option<CoreCallOp>> {
    let range = is_usize_range(tcx, t)
        && matches!(*t.kind(), ty::Adt(adt, _)
            if matches!(core_range(tcx, adt.did()), Some(CoreRange::Range)));
    let rev = matches!(*t.kind(), ty::Adt(adt, params)
        if core_def_path(tcx, adt.did()).as_deref() == Some("core::iter::adapters::rev::Rev")
        && params.len() == 1 && params[0].as_type().is_some_and(|x|
            lower_ty(tcx, x).is_ok_and(|r| r.is_half_open_usize_range())));
    let elem = |t| stored_element(tcx, t).is_ok_and(|e| shared_iter_element(&e));
    let shared_slice = |t: ty::Ty<'tcx>| {
        matches!(*t.kind(), ty::Ref(_, s, rustc_ast::Mutability::Not)
            if matches!(*s.kind(), ty::Slice(e) if elem(e)))
    };
    let op = match path {
        "core::iter::traits::collect::IntoIterator::into_iter"
            if matches!(*t.kind(), ty::Adt(adt, _)
                if core_or_alloc_def_path(tcx, adt.did()).as_deref() == Some("alloc::vec::Vec"))
                && matches!(lower_ty(tcx, t), Ok(Ty::Vec { elem }) if uses_pair_cursor(&elem)) =>
        {
            CoreCallOp::VecIntoIter
        }
        "core::iter::traits::iterator::Iterator::next" if pair_cursor(tcx, t).is_some() => {
            CoreCallOp::VecIntoIterNext
        }
        "core::iter::traits::iterator::Iterator::rev" if range => CoreCallOp::RangeRev,
        "core::iter::traits::collect::IntoIterator::into_iter" if range || rev => {
            CoreCallOp::RangeIntoIter
        }
        "core::iter::traits::iterator::Iterator::next" if range || rev => CoreCallOp::RangeNext,
        // The blanket method forwards "(**self).len()" to the concrete
        // Range<usize>. Neither reference is moved out of its slot.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/traits/exact_size.rs#L154-L157
        "core::iter::traits::exact_size::ExactSizeIterator::len"
            if range
                || matches!(*t.kind(), ty::Ref(_, inner, rustc_ast::Mutability::Mut)
                if matches!(lower_ty(tcx, inner), Ok(e) if e.is_half_open_usize_range())) =>
        {
            CoreCallOp::RangeLen
        }
        "core::clone::Clone::clone" if range => CoreCallOp::RangeClone,
        "<core::ops::range::Range<Idx> as core::clone::Clone>::clone" if t == tcx.types.usize => {
            CoreCallOp::RangeClone
        }
        "core::iter::traits::collect::IntoIterator::into_iter"
            if super::folds::buffer_take(tcx, t).is_some() =>
        {
            CoreCallOp::SliceIntoIter
        }
        "core::iter::traits::iterator::Iterator::take"
            if super::folds::buffer_iter(tcx, t).is_some() =>
        {
            CoreCallOp::SliceTake
        }
        "core::slice::<impl [T]>::windows" if t == tcx.types.usize => CoreCallOp::SliceWindows,
        "core::slice::<impl [T]>::iter"
        | "core::slice::iter::<impl core::iter::traits::collect::IntoIterator for &'a [T]>::into_iter"
            if elem(t) =>
        {
            CoreCallOp::SliceIter
        }
        // "self.iter()" on &'a Vec<T, A>. Require Global and the
        // authenticated alloc impl below.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/mod.rs#L3977-L3984
        "core::iter::traits::collect::IntoIterator::into_iter" if shared_vec(tcx, t) => {
            CoreCallOp::SliceIter
        }
        "core::iter::traits::collect::IntoIterator::into_iter" if shared_slice(t) => {
            CoreCallOp::SliceIter
        }
        "core::iter::traits::iterator::Iterator::next"
            if !matches!(t.kind(), ty::Ref(..)) && slice_iter_local(tcx, t)?.is_some() =>
        {
            CoreCallOp::SliceNext
        }
        "<core::slice::iter::Iter<'a, T> as core::iter::traits::iterator::Iterator>::next"
            if elem(t) =>
        {
            CoreCallOp::SliceNext
        }
        _ => return Ok(None),
    };
    Ok(Some(op))
}

/// Restrict the Iterator blanket impl ("impl<I: [const] Iterator> const
/// IntoIterator for I") to closed sysroot types with primitive Step and no
/// local dispatch. The implicit next_back in Rev ("self.iter.next_back()") is
/// covered by the same test on the inner type.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/traits/collect.rs#L317-L325
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/adapters/rev.rs#L51-L54
pub(in crate::extract) fn iterator_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<CoreCallOp>> {
    let Some(path) = core_def_path(tcx, def) else { return Ok(None) };
    let Some(t) = args.first().and_then(|x| x.as_type()) else { return Ok(None) };
    if current_aliasing_mode() != AliasingMode::ConcurrentV2 {
        // Rev stores "Rev { iter }". The blanket IntoIterator impl
        // returns "self". Only next observes the opposite direction,
        // via "self.iter.next_back()". An early exit instead drops
        // the unvisited suffix in original order (see drop_lease_path).
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/adapters/rev.rs#L15-L23
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/adapters/rev.rs#L45-L54
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/traits/collect.rs#L316-L325
        let direction = lease_path(tcx, t)
            .map(|(k, _, _)| k)
            .or_else(|| super::frame_source(tcx, t, true).map(|_| PathKind::Vector))
            .or_else(|| {
                let ty::Adt(a, _) = *t.kind() else { return None };
                pair_cursor(tcx, t).filter(Ty::is_range_pair)?;
                Some(if core_or_alloc_def_path(tcx, a.did())? == "core::iter::adapters::rev::Rev" {
                    PathKind::Reverse
                } else {
                    PathKind::Forward
                })
            });
        if args.len() == 1
            && let Some(kind) = direction
        {
            let adapter = match (kind, path.as_str()) {
                (PathKind::Vector, "core::iter::traits::collect::IntoIterator::into_iter") => {
                    Some(CoreCallOp::VecIntoIter)
                }
                (PathKind::Forward, "core::iter::traits::iterator::Iterator::rev")
                | (PathKind::Reverse, "core::iter::traits::collect::IntoIterator::into_iter") => {
                    Some(CoreCallOp::VecIntoIterRev)
                }
                (PathKind::Reverse, "core::iter::traits::iterator::Iterator::next") => {
                    Some(CoreCallOp::VecIntoIterNextBack)
                }
                _ => None,
            };
            if let Some(op) = adapter {
                return checked_iterator_op(tcx, env, def, args, &path, op);
            }
        }
        let op = match path.as_str() {
            "core::iter::traits::collect::IntoIterator::into_iter"
                if args.len() == 1
                    && matches!(*t.kind(), ty::Adt(a, params)
                        if core_or_alloc_def_path(tcx, a.did()).as_deref() == Some("alloc::vec::Vec")
                        && params.types().next().is_some_and(|e| byte_cow(tcx, e)))
                    && matches!(lower_ty(tcx, t), Ok(Ty::Vec { elem })
                        if elem.is_byte_cow() && elem.v2_layout() == Some((24, 3))) =>
            {
                Some(CoreCallOp::VecIntoIter)
            }
            "core::iter::traits::collect::IntoIterator::into_iter"
                if args.len() == 1
                    && matches!(*t.kind(), ty::Adt(a, params)
                    if core_or_alloc_def_path(tcx, a.did()).as_deref() == Some("alloc::vec::Vec")
                        && params.len() == 2 && is_global_allocator(tcx, params.type_at(1)))
                    && matches!(lower_ty(tcx, t), Ok(Ty::Vec { elem }) if elem.is_page_bound()) =>
            {
                Some(CoreCallOp::VecIntoIter)
            }
            "core::iter::traits::iterator::Iterator::map"
                if args.len() == 3
                    && cow_source(tcx, t).is_some()
                    && lower_ty(tcx, args.type_at(1)).is_ok_and(|v| v.is_byte_vec())
                    && into_owned_item(tcx, args.type_at(2)).is_some() =>
            {
                Some(CoreCallOp::SliceMap)
            }
            "core::iter::traits::iterator::Iterator::collect"
                if args.len() == 2
                    && cow_map(tcx, t).is_some()
                    && matches!(lower_ty(tcx, args.type_at(1)), Ok(Ty::Vec { elem })
                        if elem.is_byte_vec() && elem.v2_layout() == Some((24, 3))) =>
            {
                Some(CoreCallOp::VecCollectOwned)
            }
            _ => None,
        };
        if let Some(op) = op {
            return checked_iterator_op(tcx, env, def, args, &path, op);
        }
    }
    if path == "core::iter::traits::iterator::Iterator::map" && super::folds::map_args(tcx, args) {
        return checked_iterator_op(tcx, env, def, args, &path, CoreCallOp::SliceMap);
    }
    let zip = path == "core::iter::traits::iterator::Iterator::zip";
    if current_aliasing_mode() != AliasingMode::ConcurrentV2 {
        if zip
            && args.len() == 2
            && let Some(frame) = path_iter(tcx, t)
            && let Some(rhs) = args[1].as_type()
            && matches!(*rhs.kind(), ty::Ref(_, vec, rustc_ast::Mutability::Not)
                if matches!(*vec.kind(), ty::Adt(a, ga)
                    if core_or_alloc_def_path(tcx, a.did()).as_deref() == Some("alloc::vec::Vec")
                    && ga.len() == 2 && is_global_allocator(tcx, ga.type_at(1))
                    && lower_ty(tcx, ga.type_at(0)).is_ok_and(|elem| elem == frame)))
        {
            return checked_iterator_op(tcx, env, def, args, &path, CoreCallOp::SliceZip);
        }
        if args.len() == 1 && path_zip(tcx, t).is_some() {
            let op = match path.as_str() {
                "core::iter::traits::collect::IntoIterator::into_iter" => CoreCallOp::SliceIntoIter,
                "core::iter::traits::iterator::Iterator::next" => CoreCallOp::SliceNext,
                _ => return Ok(None),
            };
            return checked_iterator_op(tcx, env, def, args, &path, op);
        }
    }
    if zip && super::zip_prefix::zip_args(tcx, args) {
        return checked_iterator_op(tcx, env, def, args, &path, CoreCallOp::SliceZip);
    }
    if path == "core::iter::traits::iterator::Iterator::take_while"
        && super::zip_prefix::prefix_args(tcx, args)
    {
        return checked_iterator_op(tcx, env, def, args, &path, CoreCallOp::SliceTakeWhile);
    }
    if args.len() != if zip { 2 } else { 1 } {
        return Ok(None);
    }

    if current_aliasing_mode() != AliasingMode::ConcurrentV2 {
        let op = match path.as_str() {
            "core::iter::traits::iterator::Iterator::enumerate" if range_iter(tcx, t) => {
                Some(CoreCallOp::SliceEnumerate)
            }
            "core::iter::traits::collect::IntoIterator::into_iter"
                if enumerated_ranges(tcx, t) || super::pair_map(tcx, t).is_some() =>
            {
                Some(CoreCallOp::SliceIntoIter)
            }
            _ => None,
        };
        if let Some(op) = op {
            return checked_iterator_op(tcx, env, def, args, &path, op);
        }
    }
    let range = is_int_range(tcx, t);
    // Under Tree Borrows, start with the concrete half-open iterator. The
    // blanket IntoIterator impl returns "self". The specialized next reads
    // both fields and only updates start if "self.start < self.end".
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/traits/collect.rs#L316-L325
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/range.rs#L899-L908
    if current_aliasing_mode() == AliasingMode::TreeBorrowsV3 {
        let Some(op) = tb_iterator_op(tcx, t, &path)? else { return Ok(None) };
        return checked_iterator_op(tcx, env, def, args, &path, op);
    }
    if current_aliasing_mode() != AliasingMode::NoAliasingV2 {
        return Ok(None);
    }
    if path == "core::iter::traits::collect::IntoIterator::into_iter" && shared_vec(tcx, t) {
        return checked_iterator_op(tcx, env, def, args, &path, CoreCallOp::SliceIter);
    }
    if let Some(
        op @ (CoreCallOp::VecIntoIter
        | CoreCallOp::VecIntoIterNext
        | CoreCallOp::RangeClone
        | CoreCallOp::RangeLen
        | CoreCallOp::SliceTake
        | CoreCallOp::SliceIntoIter),
    ) = tb_iterator_op(tcx, t, &path)?
    {
        return checked_iterator_op(tcx, env, def, args, &path, op);
    }
    if path == "core::slice::<impl [T]>::windows" && t == tcx.types.usize {
        return checked_iterator_op(tcx, env, def, args, &path, CoreCallOp::SliceWindows);
    }
    let rev = matches!(*t.kind(), ty::Adt(adt, params)
        if core_def_path(tcx, adt.did()).as_deref() == Some("core::iter::adapters::rev::Rev")
        && params.len() == 1 && params[0].as_type().is_some_and(|x| is_int_range(tcx, x)));
    // These states retain the loans of the borrowed elements. The
    // ordinary slice iterator only carries owned data or scalar elements.
    if super::folds::buffer_iter(tcx, t).is_some() || super::folds::buffer_take(tcx, t).is_some() {
        let Some(op) = tb_iterator_op(tcx, t, &path)? else { return Ok(None) };
        return checked_iterator_op(tcx, env, def, args, &path, op);
    }
    let state = iterator_state_ty(tcx, t, &mut Vec::new())?;
    let is_slice_state = state.as_ref().is_some_and(|s| s.slice_cursor_fields().is_some())
        || (state.is_none()
            && !matches!(t.kind(), ty::Ref(..))
            && slice_iter_local(tcx, t)?.is_some());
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
    checked_iterator_op(tcx, env, def, args, &path, op)
}

fn checked_iterator_op<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
    path: &str,
    op: CoreCallOp,
) -> Result<Option<CoreCallOp>> {
    let inst = ty::Instance::try_resolve(tcx, env, def, args)
        .map_err(|err| format!("failed to resolve iterator call: {err:?}"))?
        .ok_or_else(|| format!("unresolved iterator call: {path}"))?;
    let ty::InstanceKind::Item(did) = inst.def else {
        return Err(format!("unexpected iterator instance: {path}"));
    };
    let expected = match op {
        CoreCallOp::RangeLen if matches!(*args.type_at(0).kind(), ty::Ref(..)) => {
            Some("<&mut I as core::iter::traits::exact_size::ExactSizeIterator>::len")
        }
        CoreCallOp::SliceIter if shared_vec(tcx, args.type_at(0)) => Some(
            "<&'a alloc::vec::Vec<T, A> as core::iter::traits::collect::IntoIterator>::into_iter",
        ),
        CoreCallOp::VecIntoIter => {
            Some("<alloc::vec::Vec<T, A> as core::iter::traits::collect::IntoIterator>::into_iter")
        }
        CoreCallOp::VecIntoIterNextBack => Some(
            "<core::iter::adapters::rev::Rev<I> as core::iter::traits::iterator::Iterator>::next",
        ),
        CoreCallOp::SliceIntoIter
            if enumerated_ranges(tcx, args.type_at(0))
                || super::pair_map(tcx, args.type_at(0)).is_some() =>
        {
            Some("<I as core::iter::traits::collect::IntoIterator>::into_iter")
        }
        CoreCallOp::VecIntoIterRev if path.ends_with("::into_iter") => {
            Some("<I as core::iter::traits::collect::IntoIterator>::into_iter")
        }
        CoreCallOp::VecIntoIterRev => Some("core::iter::traits::iterator::Iterator::rev"),
        CoreCallOp::VecIntoIterNext => Some(
            "<alloc::vec::into_iter::IntoIter<T, A> as core::iter::traits::iterator::Iterator>::next",
        ),
        _ => None,
    };
    if let Some(impl_path) = expected {
        if core_or_alloc_def_path(tcx, did).as_deref() != Some(impl_path) {
            return Err(format!(
                "unexpected iterator impl for {path}: {:?}",
                core_or_alloc_def_path(tcx, did)
            ));
        }
    } else if core_def_path(tcx, did).is_none()
        && !(matches!(op, CoreCallOp::Iterator { .. })
            && core_or_alloc_def_path(tcx, did).is_some())
    {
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

fn range_iter<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    matches!(*t.kind(), ty::Adt(a, args)
        if core_def_path(tcx, a.did()).as_deref() == Some("core::slice::iter::Iter")
            && args.types().next().is_some_and(|e|
                matches!(*e.kind(), ty::Adt(adt, _)
                    if matches!(core_range(tcx, adt.did()), Some(CoreRange::Range)))
                    && is_usize_range(tcx, e)))
}

fn enumerated_ranges<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    matches!(*t.kind(), ty::Adt(a, args)
        if core_def_path(tcx, a.did()).as_deref()
            == Some("core::iter::adapters::enumerate::Enumerate")
            && args.types().next().is_some_and(|i| range_iter(tcx, i)))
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
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/array/iter.rs#L15-L22
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/array/iter/iter_inner.rs#L30-L60
fn array_iter_fields<'tcx>(
    tcx: TyCtxt<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
    visiting: &mut Vec<RecVisit>,
) -> Result<Vec<Ty>> {
    let item = args.type_at(0);
    let items = ty::Ty::new_array_with_const_len(tcx, item, args.const_at(1));
    let data = ty_in(tcx, items, visiting)?;
    let needs_drop = item.needs_drop(tcx, TypingEnv::fully_monomorphized());
    if !data.is_supported_v2_data() || needs_drop {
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
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/into_iter.rs#L45-L61
fn vec_iter_fields<'tcx>(
    tcx: TyCtxt<'tcx>,
    item: ty::Ty<'tcx>,
    visiting: &mut Vec<RecVisit>,
) -> Result<Vec<Ty>> {
    let elem = ty_in(tcx, item, visiting)?;
    let layout = elem.v2_layout().filter(|_| elem.is_owned_data());
    let Some((size @ 1.., align_log2)) = layout else {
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
    let has_size = elem.v2_layout().is_some_and(|(size, _)| size != 0);
    if !elem.is_owned_data() || !has_size {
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
    // The same monomorphic IntoIter can occur in two selected functions,
    // one using this slot representation and the other a private Rev or
    // Map cursor. Each logical representation needs its own synthetic id.
    let key = match fields.as_slice() {
        [Ty::Vec { .. }, _, Ty::Array { elem, len: 0 }]
            if elem.is_range_pair() || elem.is_page_bound() =>
        {
            format!("anneal:iterator:slots:v1:{}", std_adt_key(t))
        }
        _ => format!("anneal:iterator:{}", std_adt_key(t)),
    };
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

/// The private state of an iterator under Tree Borrows. The private pointer
/// pair ("ptr: NonNull<T>", "end_or_len: *const T") represents the remaining
/// slice, as in [`iterator_state_ty`]. These are *logical* fields. Only the
/// local-declaration path uses this translation. `check_iter_uses` prevents
/// observing these bytes or exporting a value in this representation.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/iter.rs#L67-L103
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/iter.rs#L192-L244
pub(in crate::extract) fn slice_iter_local<'tcx>(
    tcx: TyCtxt<'tcx>,
    raw: ty::Ty<'tcx>,
) -> Result<Option<Ty>> {
    let tb = current_aliasing_mode() == AliasingMode::TreeBorrowsV3;
    if !tb && current_aliasing_mode() != AliasingMode::NoAliasingV2 {
        return Ok(None);
    }
    // A size_hint borrow before Rev or Map sees the same private state
    // as the subsequent move. Ordinary V2 cursors bypass this function.
    if !tb
        && let ty::Ref(_, state, rustc_ast::Mutability::Not) = *raw.kind()
        && (pair_cursor(tcx, state).is_some_and(|e| e.is_range_pair())
            || super::bound_iter(tcx, state).is_some())
    {
        return Ok(slice_iter_local(tcx, state)?
            .map(|ty| Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(ty) }));
    }
    let (inner, borrow) = match *raw.kind() {
        ty::Ref(_, state, rustc_ast::Mutability::Mut) => (state, true),
        _ => (raw, false),
    };
    if let Some(cursor) = super::chain::local_ty(tcx, inner, borrow)? {
        return Ok(Some(cursor));
    }
    let ty::Adt(adt, args) = *inner.kind() else { return Ok(None) };
    let u = Ty::Int(ir::IntTy { width: ir::IntWidth::Isize, signed: false });
    let fields = match core_def_path(tcx, adt.did()).as_deref() {
        _ if (tb && super::zip_prefix::byte_zip(tcx, inner))
            || ((tb || !borrow) && super::prefix_predicate(tcx, inner).is_some()) =>
        {
            let slice = Ty::Ref {
                mutability: Mutability::Shared,
                pointee: Box::new(Ty::Slice { elem: Box::new(lower_ty(tcx, tcx.types.u8)?) }),
            };
            let mut fields = vec![slice.clone(), slice];
            if let Some(f) = super::prefix_predicate(tcx, inner) {
                fields.push(lower_ty(tcx, f)?);
            }
            fields
        }
        _ if let Some(elem) = super::folds::buffer_take(tcx, inner)
            .or_else(|| super::folds::buffer_iter(tcx, inner))
            .or_else(|| super::slice_map(tcx, inner).map(|(e, _)| e)) =>
        {
            let slice = Ty::Ref {
                mutability: Mutability::Shared,
                pointee: Box::new(Ty::Slice { elem: Box::new(stored_element(tcx, elem)?) }),
            };
            let mut fields = vec![slice];
            if super::folds::buffer_take(tcx, inner).is_some()
                || matches!(elem.kind(), ty::Adt(..)) && super::slice_map(tcx, inner).is_some()
            {
                fields.push(u.clone());
            }
            if let Some((_, f)) = super::slice_map(tcx, inner) {
                fields.push(lower_ty(tcx, f)?);
            }
            fields
        }
        _ if !borrow
            && let Some(pair) = super::ring_iter(tcx, inner).or_else(|| {
                super::entry_map(tcx, inner).and_then(|(it, _)| super::ring_iter(tcx, it))
            }) =>
        {
            let slice = Ty::Ref {
                mutability: Mutability::Shared,
                pointee: Box::new(Ty::Slice { elem: Box::new(lower_ty(tcx, pair)?) }),
            };
            let mut fields = vec![slice.clone(), slice];
            if let Some((_, f)) = super::entry_map(tcx, inner) {
                fields.push(lower_ty(tcx, f)?);
            }
            fields
        }
        _ if !borrow && let Some((range, f)) = super::range_map(tcx, inner) => {
            vec![lower_ty(tcx, range)?, lower_ty(tcx, f)?]
        }
        _ if !borrow
            && let Some(e) = super::bound_iter(tcx, inner).or_else(|| {
                super::bound_map(tcx, inner).and_then(|(it, _)| super::bound_iter(tcx, it))
            }) =>
        {
            let mut fields = vec![Ty::Vec { elem: Box::new(lower_ty(tcx, e)?) }];
            if let Some((_, f)) = super::bound_map(tcx, inner) {
                fields.push(lower_ty(tcx, f)?);
            }
            fields
        }
        _ if !borrow && let Some(src) = super::frame_source(tcx, inner, false) => {
            vec![Ty::Vec { elem: Box::new(lower_ty(tcx, src)?) }]
        }
        _ if !borrow && let Some((it, f, _)) = super::frame_map(tcx, inner) => {
            let elem = super::frame_source(tcx, it, false).ok_or("missing frame source")?;
            vec![Ty::Vec { elem: Box::new(lower_ty(tcx, elem)?) }, lower_ty(tcx, f)?]
        }
        _ if !borrow && let Some(src) = cow_source(tcx, inner) => vec![src],
        _ if !borrow && let Some(map) = cow_map(tcx, inner) => map,
        _ if let Some((PathKind::Forward | PathKind::Reverse, pair, _)) =
            lease_path(tcx, inner) =>
        {
            vec![Ty::Vec { elem: Box::new(lower_ty(tcx, pair)?) }, u.clone()]
        }
        _ if let Some(pair) = pair_cursor(tcx, inner) => {
            // The original Vec (including its capacity) and a logical
            // position determine buf, ptr and end for non-ZST pairs.
            vec![Ty::Vec { elem: Box::new(pair) }, u.clone()]
        }
        Some(name @ ("core::slice::iter::Iter" | "core::slice::iter::Windows"))
            if tb
                || name == "core::slice::iter::Windows"
                || args.types().next().is_some_and(|e| {
                    lower_ty(tcx, e).is_ok_and(|t| t.is_shared_record() || t.is_path_element())
                }) =>
        {
            let Some(raw_elem) = args.types().next() else { return Ok(None) };
            let elem = lower_ty(tcx, raw_elem)?;
            if !shared_iter_element(&elem) {
                return Ok(None);
            }
            let slice = Ty::Ref {
                mutability: Mutability::Shared,
                pointee: Box::new(Ty::Slice { elem: Box::new(elem) }),
            };
            if name == "core::slice::iter::Windows" {
                if raw_elem != tcx.types.usize {
                    return Ok(None);
                }
                // "v: &'a [T]," and "size: NonZero<usize>,". Retain
                // the nonzero width to distinguish this from Enumerate.
                // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/iter.rs#L1329-L1338
                vec![slice, Ty::NonZero(ir::IntTy { width: ir::IntWidth::Isize, signed: false })]
            } else {
                vec![slice]
            }
        }
        _ if let Some(elem) = path_zip(tcx, inner) => {
            let s = Ty::Ref {
                mutability: Mutability::Shared,
                pointee: Box::new(Ty::Slice { elem: Box::new(elem) }),
            };
            // The TrustedRandomAccess specialization keeps a
            // shared index and minimum length: "Zip { a, b, index: 0, len }".
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/adapters/zip.rs#L291-L315
            vec![s.clone(), s, u.clone(), u]
        }
        _ if enumerated_ranges(tcx, inner) => {
            let iter = args.type_at(0);
            let Some((e, mutability)) = slice_iter_elem(tcx, iter) else { return Ok(None) };
            let elem = Box::new(lower_ty(tcx, e)?);
            vec![Ty::Ref { mutability, pointee: Box::new(Ty::Slice { elem }) }, u]
        }
        _ => return Ok(None),
    };
    let layout = tcx
        .layout_of(TypingEnv::fully_monomorphized().as_query_input(inner))
        .map_err(|e| format!("cannot determine iterator layout: {e}"))?;
    // The debug spelling of a closure can contain a source location.
    // Use the same identity as its captured body. The accepted adapter
    // chain and callback signature are fixed by the cursor checks.
    let key = if let Some((elem, f)) = super::slice_map(tcx, inner) {
        let identity = super::super::closures::closure_identity(tcx, f)?;
        let kind = if elem == tcx.types.usize {
            "index"
        } else if matches!(elem.kind(), ty::Tuple(_)) {
            "pair"
        } else {
            "cow"
        };
        format!("anneal:iterator:{kind}-map:v1:{identity}")
    } else if let Some((_, f)) = super::bound_map(tcx, inner) {
        let id = super::super::closures::closure_identity(tcx, f)?;
        format!("anneal:iterator:bound-map:v1:{id}")
    } else if let Some((_, f)) = super::entry_map(tcx, inner) {
        let id = super::super::closures::closure_identity(tcx, f)?;
        format!("anneal:iterator:entry-map:v1:{id}")
    } else if let Some((_, f)) = super::range_map(tcx, inner) {
        let id = super::super::closures::closure_identity(tcx, f)?;
        format!("anneal:iterator:range-map:v1:{id}")
    } else if let Some((_, f, _)) = super::frame_map(tcx, inner) {
        let ty::FnDef(did, _) = *f.kind() else { return Err("missing frame mapper".into()) };
        let [_, Ty::FnDef { id }] = fields.as_slice() else {
            return Err("missing frame function item".into());
        };
        Ty::frame_map_key(*id, &crate::extract::item_identity(tcx, did))
    } else if let Some(f) = super::prefix_predicate(tcx, inner) {
        let identity = super::super::closures::closure_identity(tcx, f)?;
        format!("anneal:iterator:zip-prefix:v1:{identity}")
    } else {
        format!("anneal:iterator:{}", std_adt_key(inner))
    };
    // Each logical slice occupies two pointer-sized words. An owning cursor
    // keeps a three-word vector followed by its position.
    let word = ir::TargetLayout::current().pointer_bytes();
    let offsets = match fields.as_slice() {
        [Ty::Vec { .. }, _] => vec![0, 3 * word],
        [_, _, _, _] => {
            let offsets = vec![0, 2 * word, 4 * word, 5 * word];
            if layout.fields.count() != 4
                || offsets
                    .iter()
                    .enumerate()
                    .any(|(i, &offset)| layout.fields.offset(i).bytes() as usize != offset)
                || word != 8
                || layout.size.bytes() != 48
                || layout.align.abi.bytes() != 8
            {
                return Err(format!("unexpected random-access Zip layout: {inner:?}"));
            }
            offsets
        }
        [_, _, Ty::Ref { .. }] | [_, Ty::Ref { .. }, _] => vec![0, 2 * word, 4 * word],
        _ => [0, 2 * word, 3 * word][..fields.len()].to_vec(),
    };
    let checked_struct = if tb
        || super::slice_map(tcx, inner).is_some()
        || super::range_map(tcx, inner).is_some()
        || fields.first().is_some_and(|f| {
            f.buffer_slice_element().is_some() || f.record_slice_element().is_some()
        })
        || matches!(fields.first(), Some(Ty::Vec { .. }))
    {
        ir::StructTy::try_new_synthetic_ptr_or_ref_tb
    } else {
        ir::StructTy::try_new_synthetic_ptr_or_ref
    };
    let ty = Ty::Struct(checked_struct(
        key,
        layout.size.bytes() as usize,
        layout.align.abi.bytes().trailing_zeros(),
        offsets,
        fields,
    )?);
    Ok(Some(if borrow {
        Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(ty) }
    } else {
        ty
    }))
}

/// Permit only whole-local moves, &mut borrows/reborrows, and the closed
/// iterator protocol. No transmute, opaque fields, pointer comparisons,
/// storage in a larger object, other call or boundary use is permitted.
/// Debug info and StorageLive/StorageDead carry no value.
///
/// These are the rules under Tree Borrows. `crate::ir::iterators` has those of
/// the default profile, whose iterators may also lie in a larger object.
pub(in crate::extract) fn check_iter_uses<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    tys: &[Ty],
) -> Result<()> {
    iter_use_errors(tcx, env, body, tys).into_iter().next().map_or(Ok(()), |(_, e)| Err(e))
}

pub(in crate::extract) fn iter_use_errors<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    tys: &[Ty],
) -> Vec<(mir::Location, String)> {
    if current_aliasing_mode() != AliasingMode::TreeBorrowsV3
        || !tys.iter().any(Ty::is_slice_iterator_local)
    {
        return Vec::new();
    }
    struct Uses<'a, 'tcx> {
        tcx: TyCtxt<'tcx>,
        env: TypingEnv<'tcx>,
        body: &'a mir::Body<'tcx>,
        tys: &'a [Ty],
        errors: Vec<(mir::Location, String)>,
    }
    impl<'tcx> Visitor<'tcx> for Uses<'_, 'tcx> {
        fn visit_local(&mut self, local: mir::Local, ctx: PlaceContext, loc: mir::Location) {
            if !self.tys[local.as_usize()].is_slice_iterator_local()
                || matches!(ctx, PlaceContext::NonUse(_))
            {
                return;
            }
            let block = &self.body.basic_blocks[loc.block];
            if let Some(stmt) = block.statements.get(loc.statement_index) {
                // The match on IntoIterator::into_iter mentions the whole
                // scrutinee without inspecting any field or reading bytes.
                if let mir::StatementKind::PlaceMention(place) = &stmt.kind
                    && place.projection.is_empty()
                {
                    return;
                }
                if let mir::StatementKind::Assign(assign) = &stmt.kind
                    && assign.0.projection.is_empty()
                    && self.tys[assign.0.local.as_usize()].is_slice_iterator_local()
                    && match &assign.1 {
                        mir::Rvalue::Use(mir::Operand::Move(src), _) => src.projection.is_empty(),
                        mir::Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, src) => {
                            src.projection.is_empty()
                                || matches!(src.projection.as_ref(), [mir::ProjectionElem::Deref])
                        }
                        _ => false,
                    }
                {
                    return;
                }
            } else if matches!(
                block.terminator.as_ref().map(|x| &x.kind),
                Some(mir::TerminatorKind::Return)
            ) && local == mir::RETURN_PLACE
                && self.tys[0].is_entry_map()
            {
                return;
            } else if let Some(mir::TerminatorKind::Call { func, args, destination, .. }) =
                block.terminator.as_ref().map(|x| &x.kind)
                && destination.projection.is_empty()
                && self.tys[local.as_usize()].mapped_slice().is_some()
                && super::plan_call(
                    self.tcx,
                    &self.body.local_decls,
                    func,
                    args,
                    destination.ty(&self.body.local_decls, self.tcx).ty,
                )
            {
                return;
            } else if let Some(mir::TerminatorKind::Call { func, args, destination, .. }) =
                block.terminator.as_ref().map(|x| &x.kind)
                && *destination == mir::Place::from(local)
                && (super::entry_factory_call(
                    self.tcx,
                    &self.body.local_decls,
                    func,
                    args,
                    self.body.local_decls[local].ty,
                ) || super::records::ring_iter_call(
                    self.tcx,
                    &self.body.local_decls,
                    func,
                    args,
                    self.body.local_decls[local].ty,
                ))
            {
                return;
            } else if let Some(mir::TerminatorKind::Drop { place, .. }) =
                block.terminator.as_ref().map(|x| &x.kind)
                && place.projection.is_empty()
                && (super::pair_map(self.tcx, self.body.local_decls[local].ty).is_some()
                    || pair_cursor(self.tcx, self.body.local_decls[local].ty).is_some()
                    || lease_path(self.tcx, self.body.local_decls[local].ty).is_some())
            {
                return;
            } else if let Some(mir::TerminatorKind::Call { func, args, destination, .. }) =
                block.terminator.as_ref().map(|x| &x.kind)
                && destination.projection.is_empty()
                && let Some((def, params, _)) = super::direct_core_call_callee(self.tcx, func)
                && (super::is_windows_all(self.tcx, &self.body.local_decls, func, args)
                    || super::record_call(
                        self.tcx,
                        &self.body.local_decls,
                        func,
                        args,
                        destination.ty(&self.body.local_decls, self.tcx).ty,
                    )
                    || super::is_mapped_sum(self.tcx, &self.body.local_decls, func, args)
                    || super::is_prefix_count(self.tcx, &self.body.local_decls, func, args)
                    || matches!(
                        iterator_call(self.tcx, self.env, def, params),
                        Ok(Some(
                            CoreCallOp::SliceIter
                                | CoreCallOp::VecIntoIter
                                | CoreCallOp::VecIntoIterNextBack
                                | CoreCallOp::VecIntoIterRev
                                | CoreCallOp::VecIntoIterNext
                                | CoreCallOp::VecCollectOwned
                                | CoreCallOp::SliceWindows
                                | CoreCallOp::SliceTake
                                | CoreCallOp::SliceMap
                                | CoreCallOp::SliceTakeWhile
                                | CoreCallOp::SliceChunksExact
                                | CoreCallOp::SliceEnumerate
                                | CoreCallOp::SliceZip
                                | CoreCallOp::SliceIntoIter
                                | CoreCallOp::SliceNext
                        ))
                    ))
                && args.iter().all(|a| match &a.node {
                    mir::Operand::Move(p) | mir::Operand::Copy(p) => p.projection.is_empty(),
                    mir::Operand::Constant(_) => true,
                    _ => false,
                })
            {
                return;
            }
            // Several cursor operands at one site count as a single refusal.
            if self.errors.last().is_none_or(|(prev, _)| *prev != loc) {
                let reason = format!("unsupported slice iterator use of {local:?} at {loc:?}");
                self.errors.push((loc, reason));
            }
        }
    }
    let mut visitor = Uses { tcx, env, body, tys, errors: Vec::new() };
    visitor.visit_body(body);
    visitor.errors
}
