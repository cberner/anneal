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
    ir::{IntWidth, StructLayout, Ty},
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
