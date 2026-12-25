// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Casts and aggregates of Profile v2 that build pointers or reinterpret
//! bytes, matching `evalTransmuteV2`, `evalCastKindV2`, and the corresponding
//! arms of `evalRvalueV2` in `Trusted.MirSemantics.Step.RvaluesV2`.

use alloc::vec::Vec;

use crate::{
    ir::{IntWidth, Mutability, StructTy, Ty},
    memory::{
        MemoryState, TargetEndian, decode_val, encode_val, layout_of_ty, ref_valid_in_mem,
        refs_valid_in_mem, str_slice_utf8_in_mem,
    },
    value::{
        AllocByte, FaultDetail, UbClass, Val, check_val, has_fn_ptr_v2, has_heap_handle_v2,
        has_provenance, is_data_ty_v2, is_dyn_concrete_ty_v2, is_ptr_or_ref_struct_field_v2,
        is_sized_no_ref_v2, is_supported_v2_local_ty, mentions_dyn_v2,
    },
};

type Checked<T> = Result<T, FaultDetail>;

fn unsupported(reason: &'static str) -> FaultDetail {
    FaultDetail::unsupported(reason)
}

/// Whether the bytes of a `ty` are all of its meaning, so that a transmute may
/// reinterpret them (`isTransmuteDataTyV2`).
fn is_transmute_data_ty_v2(ty: &Ty) -> bool {
    match ty {
        Ty::Bool
        | Ty::Int(_)
        | Ty::NonZero(_)
        | Ty::Float { .. }
        | Ty::Char
        | Ty::Ordering
        | Ty::Unit
        | Ty::Never
        | Ty::FnDef { .. }
        | Ty::FnPtr { .. } => true,
        Ty::Simd { .. } | Ty::Enum(_) => is_supported_v2_local_ty(ty),
        Ty::Option { .. } => is_sized_no_ref_v2(ty),
        Ty::Array { elem, .. } => is_transmute_data_ty_v2(elem),
        Ty::Struct(sty) => sty.fields.iter().all(is_transmute_data_ty_v2),
        Ty::Union(uty) => is_data_ty_v2(ty) && uty.fields.iter().all(is_transmute_data_ty_v2),
        Ty::AdtEnum(aty) => aty.variants.iter().all(is_transmute_data_ty_v2),
        _ => false,
    }
}

fn same_size(lhs: &Ty, rhs: &Ty) -> bool {
    matches!((layout_of_ty(lhs, true), layout_of_ty(rhs, true)), (Some(l), Some(r)) if l.size == r.size)
}

/// Size of an element of a slice or of `str`, whose elements are bytes
/// (`sharedWideRefElemSizeV2`).
fn wide_elem_size(pointee: &Ty) -> Option<u64> {
    match pointee {
        Ty::Str => Some(1),
        Ty::Slice { elem } if is_transmute_data_ty_v2(elem) => Some(layout_of_ty(elem, true)?.size),
        _ => None,
    }
}

/// Whether a transmute makes function pointers out of something else, such as
/// an integer (`transmuteMakesFnPtrV2`).
fn makes_fn_ptr(src: &Ty, dst: &Ty) -> bool {
    let both_fn_ptrs = matches!((src, dst), (Ty::FnPtr { .. }, Ty::FnPtr { .. }));
    !both_fn_ptrs && has_fn_ptr_v2(dst) && !src.structural_eq(dst)
}

/// Whether a transmute makes a `str` out of bytes that are not UTF-8
/// (`transmuteMakesBadStrV2`).
fn makes_bad_str(mem: &MemoryState, src: &Ty, val: &Val, dst: &Ty) -> bool {
    let is_str = |ty: &Ty| matches!(ty, Ty::Ref { pointee, .. } if **pointee == Ty::Str);
    let is_utf8 =
        matches!(val, Val::SlicePtr { ptr, len } if str_slice_utf8_in_mem(mem, *ptr, *len));
    is_str(dst) && !is_str(src) && !is_utf8
}

/// Whether a `&src` may become a `&dst` (`isSharedRefTransmutePairV2`).
fn is_shared_ref_pair(src: &Ty, dst: &Ty) -> bool {
    let has_fn_ptr = |ty: &Ty| has_fn_ptr_v2(if let Ty::Slice { elem } = ty { elem } else { ty });
    if (has_fn_ptr(src) || has_fn_ptr(dst)) && !src.structural_eq(dst) {
        return false;
    }
    match (wide_elem_size(src), wide_elem_size(dst)) {
        (Some(s), Some(d)) => s == d,
        (None, None) => {
            is_transmute_data_ty_v2(src) && is_transmute_data_ty_v2(dst) && same_size(src, dst)
        }
        _ => false,
    }
}

/// Whether a raw pointer to `src` may become one to `dst`
/// (`isRawPtrTransmutePairV2`, whose caller compares the mutabilities).
fn is_raw_pointee_pair(src: &Ty, dst: &Ty) -> bool {
    let thin = |ty: &Ty| !ty.is_unsized() && ty.as_overflow_pair().is_none();
    let wide = |ty: &Ty| match ty {
        Ty::Str => true,
        Ty::Slice { elem } => thin(elem),
        _ => false,
    };
    wide(src) && wide(dst) || thin(src) && thin(dst)
}

/// Whether the two structs differ only in that `&mut` fields of `src` are `&`
/// in `dst` (`isCoerceSharedFieldPairsV2`).
fn is_coerce_shared_pair(src: &StructTy, dst: &StructTy) -> bool {
    let field_pair = |src: &Ty, dst: &Ty| match (src, dst) {
        (Ty::Ref { pointee: s, .. }, Ty::Ref { mutability: Mutability::Shared, pointee: d }) => {
            s.structural_eq(d)
                && is_ptr_or_ref_struct_field_v2(src)
                && is_ptr_or_ref_struct_field_v2(dst)
        }
        (Ty::Struct(s), Ty::Struct(d)) => is_coerce_shared_pair(s, d),
        _ => src.structural_eq(dst) && is_transmute_data_ty_v2(src),
    };
    (src.layout.size, src.layout.align_log2) == (dst.layout.size, dst.layout.align_log2)
        && src.layout.field_offsets.len() == src.fields.len()
        && src.layout.field_offsets == dst.layout.field_offsets
        && src.fields.len() == dst.fields.len()
        && src.fields.iter().zip(&dst.fields).all(|(s, d)| field_pair(s, d))
}

/// Whether a transmute between the types only weakens unique references to
/// shared ones (`isCoerceSharedStructPairV2`).
fn is_coerce_shared_struct_pair(src: &Ty, dst: &Ty) -> bool {
    let only_refs = |ty: &Ty| ty.has_ref_v2() && !ty.has_raw_ptr_v2() && !has_heap_handle_v2(ty);
    matches!((src, dst), (Ty::Struct(s), Ty::Struct(d)) if is_coerce_shared_pair(s, d))
        && only_refs(src)
        && only_refs(dst)
}

/// `Transmute` of `val`.
pub(super) fn transmute_v2(
    mem: &MemoryState,
    endian: TargetEndian,
    src_ty: &Ty,
    val: &Val,
    cast_ty: &Ty,
) -> Checked<Val> {
    let coerces_struct = is_coerce_shared_struct_pair(src_ty, cast_ty);
    let shared_ref = match (src_ty, cast_ty) {
        (
            Ty::Ref { mutability: Mutability::Shared, pointee: src },
            Ty::Ref { mutability: Mutability::Shared, pointee: dst },
        ) if is_shared_ref_pair(src, dst) => Some(dst),
        _ => None,
    };
    let plain_bits = match (src_ty, cast_ty) {
        _ if is_transmute_data_ty_v2(src_ty) && is_transmute_data_ty_v2(cast_ty) => {
            same_size(src_ty, cast_ty)
        }
        (
            Ty::RawPtr { mutability: src_mut, pointee: src },
            Ty::RawPtr { mutability: dst_mut, pointee: dst },
        ) => {
            (*src_mut == Mutability::Mut || *dst_mut == Mutability::Shared)
                && is_raw_pointee_pair(src, dst)
        }
        _ => false,
    };
    if shared_ref.is_none() && !coerces_struct && !plain_bits {
        return Err(unsupported("transmute between types that the model does not relate"));
    }
    if shared_ref.is_none() && !coerces_struct && makes_fn_ptr(src_ty, cast_ty) {
        return Err(unsupported("transmute that makes a function pointer out of something else"));
    }
    if makes_bad_str(mem, src_ty, val, cast_ty) {
        return Err(unsupported("transmute that makes a `str` out of bytes that are not UTF-8"));
    }
    if coerces_struct {
        refs_valid_in_mem(mem, endian, src_ty, val)?;
    }
    let bytes = encode_val(endian, src_ty, val, true)?;
    if shared_ref.is_none() && !coerces_struct {
        // The address of a function or of a vtable is not a number here.
        let zero_prov = |b: &AllocByte| matches!(b, AllocByte::Init { prov: Some(0), .. });
        let both_fn_ptrs = matches!((src_ty, cast_ty), (Ty::FnPtr { .. }, Ty::FnPtr { .. }));
        let retypes_fn = !both_fn_ptrs && has_fn_ptr_v2(src_ty) && !src_ty.structural_eq(cast_ty);
        let holds_addresses = has_fn_ptr_v2(cast_ty) || mentions_dyn_v2(cast_ty);
        if retypes_fn && has_provenance(&bytes) || !holds_addresses && bytes.iter().any(zero_prov) {
            return Err(unsupported("transmute that exposes the address of a function"));
        }
    }
    let cast = decode_val(endian, cast_ty, &bytes, true)?.ok_or_else(|| {
        FaultDetail::undefined_classified(
            UbClass::InvalidMemoryValue,
            "transmute to a type for which the bits are invalid",
        )
    })?;
    if let Some(pointee) = shared_ref {
        ref_valid_in_mem(mem, endian, Mutability::Shared, pointee, &cast)?;
    } else if coerces_struct {
        refs_valid_in_mem(mem, endian, cast_ty, &cast)?;
    }
    Ok(cast)
}

/// `CastKind::BoxAsRef`: the shared reference to the contents of a box.
pub(super) fn box_as_ref_v2(
    mem: &MemoryState,
    endian: TargetEndian,
    src_ty: &Ty,
    val: &Val,
    cast_ty: &Ty,
) -> Checked<Val> {
    let (
        Ty::Box { pointee },
        Val::BoxPtr { ptr, len },
        Ty::Ref { mutability: Mutability::Shared, pointee: cast_pointee },
    ) = (src_ty, val, cast_ty)
    else {
        return Err(unsupported("BoxAsRef of a value that is not a box"));
    };
    let reference = match (pointee.as_ref(), len) {
        (Ty::Slice { .. }, Some(len)) => Val::SlicePtr { ptr: *ptr, len: *len },
        (sized, None) if !sized.is_unsized() => Val::Ptr(*ptr),
        _ => return Err(unsupported("BoxAsRef of a box of an unmodeled type")),
    };
    if !pointee.structural_eq(cast_pointee) {
        return Err(unsupported("BoxAsRef changes the type behind the box"));
    }
    ref_valid_in_mem(mem, endian, Mutability::Shared, pointee, &reference)?;
    Ok(reference)
}

/// `CastKind::Unsize` to a pointer to a trait object: from a pointer to a value
/// whose type implements the trait, or from a pointer to the same trait object.
pub(super) fn unsize_to_dyn_v2(
    mem: &MemoryState,
    endian: TargetEndian,
    src_ty: &Ty,
    val: &Val,
    cast_ty: &Ty,
) -> Checked<Val> {
    let (is_ref, src_mut, src, dst_mut, dst) = match (src_ty, cast_ty) {
        (
            Ty::Ref { mutability: src_mut, pointee: src },
            Ty::Ref { mutability: dst_mut, pointee: dst },
        ) => (true, *src_mut, src, *dst_mut, dst),
        (
            Ty::RawPtr { mutability: src_mut, pointee: src },
            Ty::RawPtr { mutability: dst_mut, pointee: dst },
        ) => (false, *src_mut, src, *dst_mut, dst),
        _ => return Err(unsupported("Unsize cast between unmodeled pointers")),
    };
    let Ty::DynTrait { trait_id } = dst.as_ref() else {
        return Err(unsupported("Unsize cast to an unmodeled type"));
    };
    if src_mut == Mutability::Shared && dst_mut == Mutability::Mut {
        return Err(FaultDetail::undefined("mutable Unsize cast of a shared pointer"));
    }
    let cast = match (src.as_ref(), val) {
        (Ty::DynTrait { trait_id: src_trait }, Val::DynPtr { vtable, .. }) => {
            if src_trait != trait_id {
                return Err(unsupported("Unsize cast to a supertrait"));
            }
            if mem.vtable(*vtable).is_none_or(|vt| vt.trait_id != *trait_id) {
                return Err(FaultDetail::undefined("trait object with a vtable of another trait"));
            }
            val.clone()
        }
        (concrete, Val::Ptr(ptr)) if !concrete.is_unsized() => {
            let vtable = mem
                .vtables()
                .iter()
                .position(|vt| vt.trait_id == *trait_id && vt.concrete_ty.structural_eq(concrete))
                .filter(|_| is_dyn_concrete_ty_v2(concrete))
                .ok_or_else(|| unsupported("capture has no vtable for the type of the value"))?;
            Val::DynPtr { ptr: *ptr, vtable: vtable as u64 }
        }
        _ => return Err(unsupported("Unsize cast of an unmodeled pointer")),
    };
    if is_ref {
        ref_valid_in_mem(mem, endian, src_mut, src, val)?;
        ref_valid_in_mem(mem, endian, dst_mut, dst, &cast)?;
    }
    Ok(cast)
}

/// `Aggregate(RawPtr)`: a raw pointer from its address and its metadata.
pub(super) fn raw_ptr_from_parts_v2(
    pointee: &Ty,
    mutability: Mutability,
    (data_ty, data): (&Ty, &Val),
    (meta_ty, meta): (&Ty, &Val),
) -> Checked<Val> {
    let ptr = match (data_ty, data) {
        (Ty::RawPtr { mutability: data_mut, pointee: data_pointee }, Val::Ptr(ptr))
            if !data_pointee.is_unsized()
                && (*data_mut == Mutability::Mut || mutability == Mutability::Shared) =>
        {
            *ptr
        }
        _ => return Err(unsupported("raw pointer built from an unmodeled address")),
    };
    let is_wide = match pointee {
        Ty::Str => true,
        Ty::Slice { elem } => !elem.is_unsized(),
        _ => false,
    };
    match (meta_ty, meta) {
        (Ty::Unit, Val::Unit) if !pointee.is_unsized() && pointee.as_overflow_pair().is_none() => {
            Ok(Val::Ptr(ptr))
        }
        (ty, Val::Scalar(len)) if is_wide && ty.is_usize() && len.width == IntWidth::Isize => {
            Ok(Val::SlicePtr { ptr, len: len.truncated_bits() as u64 })
        }
        _ => Err(unsupported("raw pointer built from unmodeled metadata")),
    }
}

/// `Aggregate(Union)`: a union whose field `field_idx` is `val` and whose other
/// bytes are uninitialized.
pub(super) fn union_from_field_v2(
    ty: &Ty,
    field_idx: usize,
    val_ty: &Ty,
    val: &Val,
    endian: TargetEndian,
) -> Checked<Val> {
    let field_ty = match ty {
        Ty::Union(uty) if is_data_ty_v2(ty) => uty.fields.get(field_idx),
        _ => None,
    };
    let (Some(field_ty), Some(lay)) = (field_ty, layout_of_ty(ty, true)) else {
        return Err(unsupported("aggregate of an unmodeled union"));
    };
    if !field_ty.structural_eq(val_ty) || !check_val(val, field_ty, true) {
        return Err(unsupported("union field value disagrees with the field type"));
    }
    let mut bytes: Vec<AllocByte> = encode_val(endian, field_ty, val, true)?;
    if bytes.len() as u64 > lay.size || has_provenance(&bytes) {
        return Err(unsupported("union field holds a pointer or does not fit"));
    }
    bytes.resize(lay.size as usize, AllocByte::Uninit);
    Ok(Val::Bytes(bytes))
}
