// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Handles that a body can pass on but not look into. A boxed error and a
//! panic location only have a name, so memory cannot hold them. A struct that
//! a stub gives a meaning is a string of bytes.
//!
//! Matches `Trusted.MirSemantics.Enum`.

use super::{AllocByte, PtrVal, Val};
use crate::{
    ir::{IntTy, IntWidth, Mutability, StructLayout, Ty},
    memory::offset_is_aligned,
    target::TargetLayout,
};

/// Whether the layout of an opaque struct is one that the target has
/// (`Trusted.MirSemantics.opaqueHandleAdmitted`).
pub fn is_opaque_handle_admitted(layout: &StructLayout) -> bool {
    let size = layout.size as u64;
    layout.field_offsets.is_empty()
        && size > 0
        && size < TargetLayout::current().obj_size_bound()
        && layout.align_log2 <= 29
        && offset_is_aligned(size, layout.align_log2)
}

/// Resolve the reserved Arc identity to its service layout. The private
/// pointer records the size of the whole allocation, including both counts.
pub(crate) fn arc_service_layout(ty: &Ty) -> Option<StructLayout> {
    let Ty::Struct(s) = ty else { return None };
    let [Ty::RawPtr { mutability: Mutability::Shared, pointee }] = s.fields.as_slice() else {
        return None;
    };
    let Ty::Array { elem, len } = &**pointee else { return None };
    if TargetLayout::current().pointer_bytes() != 8
        || s.layout.size != 8
        || s.layout.align_log2 != 3
        || s.layout.field_offsets != [0]
        || **elem != Ty::Int(IntTy::U8)
        || *len >= TargetLayout::current().obj_size_bound()
    {
        return None;
    }
    let layout = StructLayout {
        id: u32::try_from(s.lean_id?.checked_sub(6 << 32)?).ok()?,
        size: usize::try_from(len.checked_sub(16)?).ok()?,
        align_log2: 3,
        field_offsets: alloc::vec::Vec::new(),
    };
    is_opaque_handle_admitted(&layout).then_some(layout)
}

pub(crate) fn is_service_arc_ref(ty: &Ty) -> bool {
    matches!(ty, Ty::Ref { mutability: Mutability::Shared, pointee }
        if arc_service_layout(pointee).is_some())
}

/// Four live loans, optional owned edit state and zero-sized markers.
pub(crate) fn is_txn_record(ty: &Ty) -> bool {
    use super::{has_heap_handle_v2, is_data_ty_v2};
    let Ty::Struct(s) = ty else { return false };
    let [
        Ty::Ref { mutability: Mutability::Mut, pointee: root },
        Ty::Ref { mutability: Mutability::Shared, pointee: service },
        Ty::Ref { mutability: Mutability::Mut, pointee: queue },
        arc,
        extra @ ..,
        Ty::Unit,
        Ty::Unit,
        Ty::Struct(marker),
    ] = s.fields.as_slice()
    else {
        return false;
    };
    is_data_ty_v2(root)
        && !has_heap_handle_v2(root)
        && matches!(&**service, Ty::OpaqueHandle(l) if is_opaque_handle_admitted(l))
        && matches!(&**queue, Ty::Vec { elem } if is_data_ty_v2(elem) && !has_heap_handle_v2(elem))
        && is_service_arc_ref(arc)
        && (extra.is_empty() || matches!(extra, [state] if super::is_edit_state(state)))
        && marker.layout.size == 0
        && marker.layout.align_log2 == 0
        && marker.layout.field_offsets == [0]
        && marker.fields == [Ty::Unit]
}

/// Whether `bytes` may name an opaque struct
/// (`Trusted.MirSemantics.opaqueTokenV2`).
pub fn is_opaque_token(bytes: &[AllocByte]) -> bool {
    bytes.iter().all(|byte| matches!(byte, AllocByte::Init { prov: None, .. }))
}

/// Whether `ptr` may name a boxed error or a panic location. The names are
/// offsets in the allocation id 0, which no allocation has
/// (`Trusted.MirSemantics.opaqueErrorId`).
fn is_name(ptr: &PtrVal) -> bool {
    ptr.alloc_id == Some(0) && ptr.width == IntWidth::Isize && ptr.offset_bytes != 0
}

/// Whether `val` is a value of the opaque type `ty`
/// (`Trusted.MirSemantics.checkValV2`).
pub fn is_opaque_val(val: &Val, ty: &Ty) -> bool {
    match (val, ty) {
        (Val::Bytes(bytes), Ty::OpaqueHandle(layout)) => {
            is_opaque_handle_admitted(layout)
                && bytes.len() == layout.size
                && is_opaque_token(bytes)
        }
        (Val::Ptr(ptr), Ty::OpaquePanicLocation) => is_name(ptr),
        (Val::DynPtr { ptr, vtable }, Ty::OpaqueBoxedError) => {
            is_name(ptr) && *vtable <= TargetLayout::current().usize_max()
        }
        _ => false,
    }
}

/// Whether no value of `ty` in memory holds a boxed error or a panic location.
/// A value that is `stored` is in memory itself
/// (`Trusted.MirSemantics.opaqueErrorStorageOkV2`).
pub fn is_opaque_storage_ok(stored: bool, ty: &Ty) -> bool {
    let all = |tys: &[Ty]| tys.iter().all(|t| is_opaque_storage_ok(stored, t));
    match ty {
        Ty::OpaqueBoxedError | Ty::OpaquePanicLocation => !stored,
        Ty::Ref { pointee: inner, .. }
        | Ty::RawPtr { pointee: inner, .. }
        | Ty::Box { pointee: inner }
        | Ty::Vec { elem: inner }
        | Ty::Slice { elem: inner }
        | Ty::RecAdt { defn: inner, .. } => is_opaque_storage_ok(true, inner),
        Ty::Array { elem: inner, .. } | Ty::Option { elem: inner } | Ty::UnsafeCell { inner } => {
            is_opaque_storage_ok(stored, inner)
        }
        Ty::Tuple { fields } => all(fields),
        Ty::Struct(sty) => all(&sty.fields),
        Ty::Union(uty) => all(&uty.fields),
        Ty::AdtEnum(aty) => all(&aty.variants),
        _ => true,
    }
}
