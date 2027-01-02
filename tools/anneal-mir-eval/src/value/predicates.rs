// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Enum discriminant helpers and MIR type predicates.

use alloc::collections::BTreeSet;

use super::{
    AllocByte, PtrVal, ScalarVal, Val, is_borrowed_bound, is_borrowed_key, is_borrowed_range_enum,
    is_byte_cow, is_key_enum_receiver, is_opaque_handle_admitted, is_opaque_storage_ok,
    is_opaque_val, is_rec_ty_well_formed, is_ref_data_ty_v2, is_ref_holder_ty_v2,
};
use crate::{
    ir::{EnumTagRepr, EnumTy, IntTy, IntWidth, Mutability, SimdElemTy, StructTy, Ty},
    memory::{int_layout, offset_is_aligned},
    target::TargetLayout,
};

/// Recover discriminant bits from raw tag bits following `rustc`'s
/// `TagEncoding::Direct` sign/zero-extension rule.
pub fn tag_bits_to_discr_bits(tag: IntTy, discr_width: IntWidth, raw_tag: u128) -> u128 {
    let masked_tag = raw_tag & tag.width.mask();
    let extended = if tag.signed {
        let shift = 128 - tag.width.bits();
        (((masked_tag << shift) as i128) >> shift) as u128
    } else {
        masked_tag
    };
    extended & discr_width.mask()
}

/// Check `Trusted.MirSemantics.enumAdmitted` invariants on a fieldless enum
/// descriptor.
pub fn enum_admitted(ety: &EnumTy) -> bool {
    if ety.discriminants.is_empty() {
        return false;
    }
    if u64::try_from(ety.discriminants.len()).unwrap_or(u64::MAX) >= (1u64 << 32) {
        return false;
    }
    let discr_mask = ety.discr_width.mask();
    let mut seen = BTreeSet::new();
    for &d in &ety.discriminants {
        if d > discr_mask || !seen.insert(d) {
            return false;
        }
    }
    match ety.tag_repr {
        EnumTagRepr::ZeroSized => ety.discriminants.len() == 1,
        EnumTagRepr::Scalar(tag) => ety
            .discriminants
            .iter()
            .all(|&d| tag_bits_to_discr_bits(tag, ety.discr_width, d & tag.width.mask()) == d),
    }
}

/// Whether `ety` is an admitted 1-variant 0-byte ZST enum.
pub fn is_zst_enum_ty(ety: &EnumTy) -> bool {
    matches!(ety.tag_repr, EnumTagRepr::ZeroSized) && enum_admitted(ety)
}

/// Resolve a discriminant bit pattern to its 0-based declaration variant index.
pub fn find_discr_variant(discr_bits: u128, discriminants: &[u128]) -> Option<usize> {
    discriminants.iter().position(|&d| d == discr_bits)
}

/// Whether `bits` is a valid Unicode scalar value (`0x0000..=0xD7FF` or
/// `0xE000..=0x10FFFF`).
pub const fn is_unicode_scalar(bits: u128) -> bool {
    bits <= 0x10_FFFF && !(0xD800 <= bits && bits <= 0xDFFF)
}

/// Intrinsic well-formed Profile v1 type of a runtime [`Val`] (`Val.ty?`).
pub fn val_ty(val: &Val) -> Option<Ty> {
    match val {
        Val::Scalar(sv) => sv.wf().then_some(Ty::Int(IntTy { width: sv.width, signed: sv.signed })),
        Val::Bool(_) => Some(Ty::Bool),
        Val::Char(_) => Some(Ty::Char),
        Val::Ordering(_) => Some(Ty::Ordering),
        Val::Unit => Some(Ty::Unit),
        Val::EnumVal { ty, variant } => {
            (enum_admitted(ty) && *variant < ty.discriminants.len()).then(|| Ty::Enum(ty.clone()))
        }
        Val::Tuple(fields) if fields.len() == 2 => match (&fields[0], &fields[1]) {
            (Val::Scalar(sv), Val::Bool(_)) if sv.wf() => {
                Some(Ty::OverflowPair(IntTy { width: sv.width, signed: sv.signed }))
            }
            _ => None,
        },
        _ => None,
    }
}

fn check_int(sv: ScalarVal, ity: IntTy) -> bool {
    sv.wf() && sv.width == ity.width && sv.signed == ity.signed
}

/// Whether any of `bytes` belongs to a stored pointer.
pub fn has_provenance(bytes: &[AllocByte]) -> bool {
    bytes.iter().any(|b| matches!(b, AllocByte::Init { prov: Some(_), .. }))
}

/// Check that runtime value `val` is a well-formed instance of `ty`,
/// matching `Trusted.MirSemantics.checkVal` (Profile v1) and `checkValV2`
/// (Profile v2).
pub fn check_val(val: &Val, ty: &Ty, enable_profile_v2: bool) -> bool {
    if !enable_profile_v2 {
        return val_ty(val).is_some_and(|inferred| inferred.structural_eq(ty));
    }
    match (val, ty) {
        (Val::Scalar(sv), Ty::Int(ity)) => check_int(*sv, *ity),
        (Val::Bool(_), Ty::Bool)
        | (Val::Char(_), Ty::Char)
        | (Val::Ordering(_), Ty::Ordering)
        | (Val::Unit, Ty::Unit) => true,
        (Val::Scalar(sv), Ty::NonZero(ity)) => check_int(*sv, *ity) && sv.bits != 0,
        (Val::Scalar(sv), Ty::Float { width }) => {
            check_int(*sv, IntTy { width: width.bits_width(), signed: false })
        }
        (Val::Unit, Ty::FnDef { .. }) => true,
        // A function pointer is a nonzero address or a pointer into the
        // program's functions, which have allocation id 0.
        (Val::Scalar(sv), Ty::FnPtr { .. }) => check_int(*sv, IntTy::USIZE) && sv.bits != 0,
        (Val::Ptr(p), Ty::FnPtr { .. }) => {
            p.width == IntWidth::Isize
                && p.alloc_id.is_some_and(|id| id != 0 || p.offset_bytes != 0)
        }
        (Val::EnumVal { ty: v_ety, variant }, Ty::Enum(t_ety)) => {
            v_ety == t_ety && enum_admitted(v_ety) && *variant < v_ety.discriminants.len()
        }
        (Val::Ptr(p), Ty::RawPtr { pointee, .. } | Ty::Ref { pointee, .. }) => {
            // Only `&mut Formatter` is a pointer to a formatter.
            let formatter_ok = !matches!(pointee.as_ref(), Ty::FmtFormatter)
                || matches!(ty, Ty::Ref { mutability: Mutability::Mut, .. });
            formatter_ok && !pointee.is_unsized() && p.width == IntWidth::Isize
        }
        (Val::SlicePtr { ptr, .. }, Ty::RawPtr { pointee, .. } | Ty::Ref { pointee, .. }) => {
            matches!(pointee.as_ref(), Ty::Slice { .. } | Ty::Str) && ptr.width == IntWidth::Isize
        }
        (Val::DynPtr { ptr, vtable }, Ty::RawPtr { pointee, .. } | Ty::Ref { pointee, .. }) => {
            matches!(pointee.as_ref(), Ty::DynTrait { .. })
                && ptr.width == IntWidth::Isize
                && *vtable <= TargetLayout::current().usize_max()
        }
        (Val::DynMeta(vtable), Ty::DynMetadata { .. }) => {
            *vtable <= TargetLayout::current().usize_max()
        }
        (Val::Vec { ptr, cap, .. }, Ty::Vec { .. }) => {
            ptr.width == IntWidth::Isize && *cap < TargetLayout::current().isize_max_bytes()
        }
        (Val::BoxPtr { ptr, len: None }, Ty::Box { pointee }) => {
            !pointee.is_unsized() && ptr.width == IntWidth::Isize
        }
        (Val::BoxPtr { ptr, len: Some(_) }, Ty::Box { pointee }) => {
            matches!(pointee.as_ref(), Ty::Slice { .. }) && ptr.width == IntWidth::Isize
        }
        (Val::Range { .. }, Ty::Range { elem })
        | (Val::RangeTo(_), Ty::RangeTo { elem })
        | (Val::RangeFrom(_), Ty::RangeFrom { elem }) => elem.is_usize(),
        (Val::Array(vals), Ty::Array { elem, len }) => {
            (vals.len() as u64) == *len && vals.iter().all(|v| check_val(v, elem, true))
        }
        (Val::Array(vals), Ty::Simd { lanes, .. }) => simd_elem(ty).is_some_and(|elem| {
            vals.len() == *lanes && vals.iter().all(|v| check_val(v, &elem, true))
        }),
        (Val::Tuple(vals), Ty::Tuple { fields } | Ty::Struct(StructTy { fields, .. }))
            if vals.len() == fields.len() =>
        {
            vals.iter().zip(fields.iter()).all(|(v, elem_ty)| check_val(v, elem_ty, true))
        }
        (Val::Tuple(vals), Ty::OverflowPair(ity)) if vals.len() == 2 => {
            check_val(&vals[0], &Ty::Int(*ity), true) && check_val(&vals[1], &Ty::Bool, true)
        }
        (Val::OptionVal(None), Ty::Option { .. }) => true,
        (Val::OptionVal(Some(inner)), Ty::Option { elem }) => check_val(inner, elem, true),
        (v, Ty::RecAdt { defn, .. }) => check_val(v, defn, true),
        (v, Ty::UnsafeCell { inner } | Ty::Atomic { inner }) => check_val(v, inner, true),
        (Val::Bytes(data), Ty::Union(uty)) => {
            is_data_ty_v2(ty) && data.len() == uty.layout.size && !has_provenance(data)
        }
        (Val::AdtVal { variant, payload }, Ty::AdtEnum(aty)) => {
            aty.variants.get(*variant).is_some_and(|vty| check_val(payload, vty, true))
        }
        _ => is_opaque_val(val, ty),
    }
}

/// Check whether `args` matches `param_tys` pairwise under [`check_val`].
pub fn check_args_match(args: &[Val], param_tys: &[Ty], enable_profile_v2: bool) -> bool {
    args.len() == param_tys.len()
        && args.iter().zip(param_tys.iter()).all(|(v, ty)| check_val(v, ty, enable_profile_v2))
}

/// Whether the target's pointers can hold every address, length, capacity, and
/// range bound in `val`, matching `Trusted.MirSemantics.valWordsBelowV2` at the
/// target's pointer width. [`check_val`] compares the index of a vtable.
pub fn val_words_fit_target(val: &Val) -> bool {
    let fits = |word: u64| word <= TargetLayout::current().usize_max();
    let ptr_fits = |ptr: &PtrVal| fits(ptr.offset_bytes);
    match val {
        Val::Ptr(ptr) | Val::DynPtr { ptr, .. } => ptr_fits(ptr),
        Val::SlicePtr { ptr, len } => ptr_fits(ptr) && fits(*len),
        Val::Vec { ptr, cap, len } => ptr_fits(ptr) && fits(*cap) && fits(*len),
        Val::BoxPtr { ptr, len } => ptr_fits(ptr) && len.is_none_or(fits),
        Val::RangeTo(bound) | Val::RangeFrom(bound) => fits(*bound),
        Val::Range { start, end } => fits(*start) && fits(*end),
        Val::OptionVal(opt) => opt.as_deref().is_none_or(val_words_fit_target),
        Val::AdtVal { payload, .. } => val_words_fit_target(payload),
        Val::Tuple(vs) | Val::Array(vs) => vs.iter().all(val_words_fit_target),
        Val::Scalar(_)
        | Val::DynMeta(_)
        | Val::Bool(_)
        | Val::Char(_)
        | Val::Ordering(_)
        | Val::Unit
        | Val::EnumVal { .. }
        | Val::Bytes(_) => true,
    }
}

/// Whether `ty` belongs to the Profile v1 local type fragment, matching
/// `Trusted.MirSemantics.isSupportedScalarOrUnitTy`.
pub fn is_supported_v1_local_ty(ty: &Ty) -> bool {
    match ty {
        Ty::Bool | Ty::Int(_) | Ty::Char | Ty::Ordering | Ty::Unit | Ty::Never => true,
        Ty::Enum(ety) => enum_admitted(ety),
        Ty::OverflowPair(_) => true,
        Ty::Tuple { .. } => ty.as_overflow_pair().is_some(),
        _ => false,
    }
}

/// Element type of an admitted packed vector, matching
/// `Trusted.MirSemantics.simdAdmitted`.
pub fn simd_elem(ty: &Ty) -> Option<Ty> {
    let Ty::Simd { elem, lanes, align_log2 } = ty else {
        return None;
    };
    let (elem_ty, elem_width) = match elem {
        SimdElemTy::Int(ity) => (Ty::Int(*ity), ity.width),
        SimdElemTy::Float { width } => (Ty::Float { width: *width }, width.bits_width()),
    };
    let elem = int_layout(elem_width);
    let lanes = *lanes as u64;
    let admitted = (1..=32_768).contains(&lanes)
        && lanes * elem.size < TargetLayout::current().obj_size_bound()
        && elem.align_log2 <= *align_log2
        && *align_log2 <= 29
        && offset_is_aligned(lanes * elem.size, *align_log2);
    admitted.then_some(elem_ty)
}

/// Integer element type of an admitted packed vector, or `None` for a vector
/// of floats, on which no operation is modeled.
pub fn simd_int_elem(ty: &Ty) -> Option<IntTy> {
    match simd_elem(ty)? {
        Ty::Int(ity) => Some(ity),
        _ => None,
    }
}

/// Whether a value of `ty` holds a function pointer
/// (`Trusted.MirSemantics.tyHasFnPtrV2`).
pub fn has_fn_ptr_v2(ty: &Ty) -> bool {
    match ty {
        Ty::FnPtr { .. } => true,
        Ty::Array { elem: inner, .. }
        | Ty::Option { elem: inner }
        | Ty::RecAdt { defn: inner, .. }
        | Ty::UnsafeCell { inner } => has_fn_ptr_v2(inner),
        Ty::Tuple { fields } => fields.iter().any(has_fn_ptr_v2),
        Ty::Struct(sty) => sty.fields.iter().any(has_fn_ptr_v2),
        Ty::Union(uty) => uty.fields.iter().any(has_fn_ptr_v2),
        Ty::AdtEnum(aty) => aty.variants.iter().any(has_fn_ptr_v2),
        _ => false,
    }
}

/// Whether `ty` is pointer-free plain data, matching
/// `Trusted.MirSemantics.isSupportedV2DataTy`.
pub fn is_data_ty_v2(ty: &Ty) -> bool {
    match ty {
        Ty::NonZero(_) | Ty::Float { .. } | Ty::FnDef { .. } | Ty::FnPtr { .. } => true,
        Ty::Simd { .. } => simd_elem(ty).is_some(),
        Ty::Array { elem, .. } => is_data_ty_v2(elem),
        Ty::Struct(sty) => sty.fields.iter().all(is_data_ty_v2),
        Ty::Union(uty) => {
            !uty.fields.is_empty()
                && uty.fields.iter().all(|f| is_data_ty_v2(f) && !has_fn_ptr_v2(f))
        }
        Ty::AdtEnum(aty) => aty.variants.iter().all(is_data_ty_v2),
        Ty::UnsafeCell { inner } => is_data_ty_v2(inner),
        Ty::Atomic { inner } => matches!(inner.as_ref(), Ty::Bool | Ty::Int(_)),
        _ => ty.as_overflow_pair().is_none() && is_supported_v1_local_ty(ty),
    }
}

/// Whether `ty` is a sized type without references or raw pointers that a
/// slice may hold, matching `Trusted.MirSemantics.isSizedNoRefV2Ty`.
pub fn is_sized_no_ref_v2(ty: &Ty) -> bool {
    match ty {
        Ty::Bool
        | Ty::Int(_)
        | Ty::NonZero(_)
        | Ty::Float { .. }
        | Ty::FnDef { .. }
        | Ty::FnPtr { .. }
        | Ty::Char
        | Ty::Ordering
        | Ty::Unit
        | Ty::Never => true,
        Ty::Simd { .. } => simd_elem(ty).is_some(),
        Ty::Enum(ety) => enum_admitted(ety),
        Ty::Option { elem } => is_sized_no_ref_v2(elem) && is_option_payload_supported_v2(elem),
        _ => false,
    }
}

/// Whether an `Atomic` may hold `ty`, matching
/// `Trusted.MirSemantics.isAtomicElemTyV2`.
pub fn is_atomic_elem_ty_v2(ty: &Ty) -> bool {
    match ty {
        Ty::Bool | Ty::Int(_) => true,
        Ty::RawPtr { pointee, .. } => is_sized_no_ref_v2(pointee) || is_data_ty_v2(pointee),
        _ => false,
    }
}

/// Whether raw pointers and references may point to `ty`, matching
/// `Trusted.MirSemantics.isSupportedV2PointeeTy`.
pub fn is_supported_pointee_v2(ty: &Ty) -> bool {
    match ty {
        Ty::Atomic { inner } => is_atomic_elem_ty_v2(inner),
        _ => is_sized_no_ref_v2(ty) || is_data_ty_v2(ty),
    }
}

/// Whether `ty` contains a raw pointer to a slice whose elements own heap
/// buffers, matching `Trusted.MirSemantics.tyHasHandleSlicePtrV2`.
pub fn has_handle_slice_ptr_v2(ty: &Ty) -> bool {
    match ty {
        Ty::RawPtr { pointee, .. } => {
            matches!(pointee.as_ref(), Ty::Slice { elem } if has_heap_handle_v2(elem))
        }
        Ty::Tuple { fields } => fields.iter().any(has_handle_slice_ptr_v2),
        Ty::Option { elem } | Ty::UnsafeCell { inner: elem } => has_handle_slice_ptr_v2(elem),
        _ => false,
    }
}

/// Whether `ty` is owned data: plain data and the `Vec`s and `Box`es of owned
/// data, matching `Trusted.MirSemantics.isOwnedDataTyV2`.
pub fn is_owned_data_ty_v2(ty: &Ty) -> bool {
    match ty {
        Ty::OpaqueBoxedError | Ty::OpaquePanicLocation => true,
        Ty::OpaqueHandle(layout) => is_opaque_handle_admitted(layout),
        Ty::Range { elem } => elem.is_usize(),
        Ty::Vec { elem } => {
            matches!(elem.as_ref(), Ty::RecSelf { .. }) || is_owned_data_ty_v2(elem)
        }
        Ty::Box { pointee } => match pointee.as_ref() {
            Ty::RecSelf { .. } => true,
            Ty::Slice { elem } => is_owned_data_ty_v2(elem),
            other => is_owned_data_ty_v2(other),
        },
        Ty::Struct(sty) => sty.fields.iter().all(is_owned_data_ty_v2),
        Ty::Array { elem, .. } => is_owned_data_ty_v2(elem),
        Ty::Option { elem } => {
            matches!(elem.as_ref(), Ty::Vec { .. } | Ty::Box { .. }) && is_owned_data_ty_v2(elem)
                || is_sized_no_ref_v2(ty)
        }
        Ty::RecAdt { defn, .. } => is_owned_data_ty_v2(defn),
        Ty::AdtEnum(aty) => aty.variants.iter().all(is_owned_data_ty_v2),
        Ty::UnsafeCell { inner } => is_owned_data_ty_v2(inner),
        _ => is_data_ty_v2(ty),
    }
}

/// Whether `ty` is owned data that owns no heap buffer, so that its bytes can
/// be copied, matching `Trusted.MirSemantics.isCopiedDataTyV2`.
pub fn is_copied_data_ty_v2(ty: &Ty) -> bool {
    is_owned_data_ty_v2(ty) && !has_heap_handle_v2(ty)
}

/// Whether a value of `ty` owns a heap buffer directly, not through a
/// reference (`Trusted.MirSemantics.tyHasHeapHandleV2`).
pub fn has_heap_handle_v2(ty: &Ty) -> bool {
    match ty {
        Ty::Vec { .. } | Ty::Box { .. } | Ty::OpaqueBoxedError | Ty::OpaqueHandle(_) => true,
        Ty::Array { elem: inner, .. }
        | Ty::Option { elem: inner }
        | Ty::UnsafeCell { inner }
        | Ty::RecAdt { defn: inner, .. } => has_heap_handle_v2(inner),
        Ty::Tuple { fields } => fields.iter().any(has_heap_handle_v2),
        Ty::Struct(sty) => super::is_stored_pair(ty) || sty.fields.iter().any(has_heap_handle_v2),
        Ty::Union(uty) => uty.fields.iter().any(has_heap_handle_v2),
        Ty::AdtEnum(aty) => aty.variants.iter().any(has_heap_handle_v2),
        _ => false,
    }
}

/// Whether a value of `ty` leads to a heap handle that is itself behind a
/// buffer or a reference, or to a reference behind a reference
/// (`Trusted.MirSemantics.tyHasNestedHeapHandleV2`).
pub fn has_nested_heap_handle_v2(ty: &Ty) -> bool {
    match ty {
        Ty::Ref { pointee, .. } if is_borrowed_key(pointee) || is_borrowed_bound(pointee) => true,
        Ty::Vec { elem } => has_heap_handle_v2(elem),
        Ty::Box { pointee } | Ty::Ref { pointee, .. } => match pointee.as_ref() {
            Ty::Slice { elem } => has_heap_handle_v2(elem),
            other => {
                has_heap_handle_v2(other)
                    || matches!(ty, Ty::Ref { .. }) && is_ref_holder_ty_v2(other)
            }
        },
        Ty::Array { elem: inner, .. } | Ty::Option { elem: inner } | Ty::UnsafeCell { inner } => {
            has_nested_heap_handle_v2(inner)
        }
        Ty::Tuple { fields } => fields.iter().any(has_nested_heap_handle_v2),
        Ty::Struct(sty) => sty.fields.iter().any(has_nested_heap_handle_v2),
        Ty::Union(uty) => uty.fields.iter().any(has_nested_heap_handle_v2),
        Ty::AdtEnum(aty) => aty.variants.iter().any(has_nested_heap_handle_v2),
        Ty::RecAdt { defn, .. } => has_heap_handle_v2(defn),
        _ => false,
    }
}

/// Whether `ty` mentions a trait object (`Trusted.MirSemantics.tyHasDynV2`).
pub fn mentions_dyn_v2(ty: &Ty) -> bool {
    match ty {
        Ty::DynTrait { .. } | Ty::DynMetadata { .. } => true,
        Ty::Tuple { fields } => fields.iter().any(mentions_dyn_v2),
        Ty::Struct(sty) => sty.fields.iter().any(mentions_dyn_v2),
        Ty::Union(uty) => uty.fields.iter().any(mentions_dyn_v2),
        Ty::AdtEnum(aty) => aty.variants.iter().any(mentions_dyn_v2),
        Ty::Ref { pointee: inner, .. }
        | Ty::RawPtr { pointee: inner, .. }
        | Ty::Slice { elem: inner }
        | Ty::Array { elem: inner, .. }
        | Ty::Vec { elem: inner }
        | Ty::Box { pointee: inner }
        | Ty::RangeTo { elem: inner }
        | Ty::RangeFrom { elem: inner }
        | Ty::Range { elem: inner }
        | Ty::Option { elem: inner }
        | Ty::UnsafeCell { inner }
        | Ty::Atomic { inner }
        | Ty::RecAdt { defn: inner, .. } => mentions_dyn_v2(inner),
        _ => false,
    }
}

/// Whether a trait object may hide a value of `ty`
/// (`Trusted.MirSemantics.isDynV2ConcreteTyCore`).
pub fn is_dyn_concrete_ty_v2(ty: &Ty) -> bool {
    (is_supported_pointee_v2(ty) || is_owned_data_ty_v2(ty))
        && !mentions_dyn_v2(ty)
        && !ty.is_unsized()
        && !is_uninhabited_v2(ty)
        && is_rec_ty_well_formed(ty)
}

/// Whether dropping a value of `ty` does something
/// (`Trusted.MirSemantics.tyNeedsDropV2`).
pub fn needs_drop_v2(ty: &Ty) -> bool {
    match ty {
        Ty::Vec { .. }
        | Ty::Box { .. }
        | Ty::RecAdt { .. }
        | Ty::RecSelf { .. }
        | Ty::OpaqueBoxedError
        | Ty::OpaqueHandle(_)
        | Ty::Unsupported => true,
        Ty::Array { elem, len } => *len != 0 && needs_drop_v2(elem),
        Ty::Slice { elem: inner } | Ty::Option { elem: inner } | Ty::UnsafeCell { inner } => {
            needs_drop_v2(inner)
        }
        Ty::Tuple { fields } => fields.iter().any(needs_drop_v2),
        Ty::Struct(sty) => drain_item(ty).is_some() || sty.fields.iter().any(needs_drop_v2),
        Ty::AdtEnum(aty) => aty.variants.iter().any(needs_drop_v2),
        _ => false,
    }
}

/// Whether `ty` holds an `UnsafeCell` or `Atomic`
/// (`Trusted.MirSemantics.tyContainsUnsafeCellOrAtomic`).
pub fn has_interior_mutability_v2(ty: &Ty) -> bool {
    match ty {
        Ty::UnsafeCell { .. } | Ty::Atomic { .. } => true,
        Ty::Tuple { fields } => fields.iter().any(has_interior_mutability_v2),
        Ty::Struct(sty) => sty.fields.iter().any(has_interior_mutability_v2),
        Ty::Union(uty) => uty.fields.iter().any(has_interior_mutability_v2),
        Ty::AdtEnum(aty) => aty.variants.iter().any(has_interior_mutability_v2),
        Ty::Array { elem: inner, .. }
        | Ty::Slice { elem: inner }
        | Ty::Option { elem: inner }
        | Ty::Box { pointee: inner }
        | Ty::Vec { elem: inner }
        | Ty::RecAdt { defn: inner, .. } => has_interior_mutability_v2(inner),
        _ => false,
    }
}

/// Whether no value of `ty` exists, the negation of
/// `Trusted.MirSemantics.isInhabitedV2Ty`.
pub fn is_uninhabited_v2(ty: &Ty) -> bool {
    match ty {
        Ty::Never
        | Ty::Slice { .. }
        | Ty::Str
        | Ty::FmtFormatter
        | Ty::DynTrait { .. }
        | Ty::Unsupported => true,
        Ty::Bool
        | Ty::Char
        | Ty::Ordering
        | Ty::Unit
        | Ty::Int(_)
        | Ty::NonZero(_)
        | Ty::Float { .. }
        | Ty::FnDef { .. }
        | Ty::FnPtr { .. }
        | Ty::DynMetadata { .. }
        | Ty::OverflowPair(_)
        | Ty::RawPtr { .. }
        | Ty::Option { .. }
        | Ty::Vec { .. }
        | Ty::OpaqueBoxedError
        | Ty::OpaquePanicLocation
        | Ty::RecSelf { .. } => false,
        Ty::OpaqueHandle(layout) => !is_opaque_handle_admitted(layout),
        Ty::Enum(ety) => !enum_admitted(ety),
        Ty::Simd { .. } => simd_elem(ty).is_none(),
        Ty::Array { elem, len } => *len != 0 && is_uninhabited_v2(elem),
        Ty::Tuple { fields } => fields.iter().any(is_uninhabited_v2),
        Ty::Struct(sty) => sty.fields.iter().any(is_uninhabited_v2),
        Ty::Union(uty) => uty.fields.iter().all(is_uninhabited_v2),
        Ty::AdtEnum(aty) => aty.variants.iter().all(is_uninhabited_v2),
        Ty::RecAdt { defn, .. } => is_uninhabited_v2(defn),
        Ty::UnsafeCell { inner } | Ty::Atomic { inner } => is_uninhabited_v2(inner),
        // A wide reference may be to an empty slice.
        Ty::Ref { mutability, pointee } => match pointee.as_ref() {
            Ty::Slice { .. } | Ty::Str | Ty::DynTrait { .. } => false,
            Ty::FmtFormatter => *mutability == Mutability::Shared,
            pt => is_uninhabited_v2(pt),
        },
        Ty::Box { pointee } => match pointee.as_ref() {
            Ty::Slice { .. } => false,
            pt => is_uninhabited_v2(pt),
        },
        Ty::RangeTo { elem } | Ty::RangeFrom { elem } | Ty::Range { elem } => !elem.is_usize(),
    }
}

/// Element types of the arrays that a contract compares with `==`, matching
/// `Trusted.MirSemantics.isArrayEqElemSupported`.
pub fn is_array_eq_elem_v2(ty: &Ty) -> bool {
    match ty {
        Ty::Bool | Ty::Int(_) | Ty::Char | Ty::Unit | Ty::Ordering => true,
        Ty::Array { elem, .. } => is_array_eq_elem_v2(elem),
        _ => false,
    }
}

/// Element type of `&[T]` or `&mut [T]`.
fn slice_ref_elem(ty: &Ty) -> Option<(Mutability, &Ty)> {
    match ty {
        Ty::Ref { mutability, pointee } => match pointee.as_ref() {
            Ty::Slice { elem } => Some((*mutability, elem)),
            _ => None,
        },
        _ => None,
    }
}

/// Whether `ty` is a `core::slice` iterator state
/// (`Trusted.MirSemantics.isSliceIteratorState`): one to three slice cursors,
/// one cursor with an `enumerate` count, a `chunks_exact` cursor with its width
/// and either `()` or an `enumerate` count, or the cursor of `windows`, which
/// only Tree Borrows captures have.
pub fn is_slice_iterator_state(ty: &Ty) -> bool {
    let cursor = |f: &Ty| slice_ref_elem(f).is_some();
    let shared = |f: &Ty, is_elem: fn(&Ty) -> bool| {
        slice_ref_elem(f).is_some_and(|(m, elem)| m == Mutability::Shared && is_elem(elem))
    };
    match private_fields(ty) {
        Some([s]) => cursor(s),
        Some([s, Ty::NonZero(IntTy::USIZE)]) => shared(s, Ty::is_usize),
        Some([s, second]) => cursor(s) && (second.is_usize() || cursor(second)),
        Some([s, width, last]) if width.is_usize() && (*last == Ty::Unit || last.is_usize()) => {
            shared(s, |_| true)
        }
        Some([_, _, _, _]) => super::is_path_zip(ty),
        Some([a, b, c]) => cursor(a) && cursor(b) && cursor(c),
        _ => false,
    }
}

/// Whether every model of Profile v2 has the iterator `ty`: a `Range<usize>`,
/// or a `Rev` of one, or a slice iterator over scalars, arrays of them, or
/// `Range<usize>` (`Trusted.MirSemantics.isIteratorReceiverV2`).
pub fn is_iterator_receiver_v2(ty: &Ty) -> bool {
    let is_range = |ty: &Ty| matches!(ty, Ty::Range { elem } if elem.is_usize());
    let elem = |field| slice_ref_elem(field).map(|(_, elem)| elem);
    match ty {
        Ty::Struct(sty) if is_slice_iterator_state(ty) => match sty.fields.as_slice() {
            [only @ Ty::Ref { mutability: Mutability::Shared, .. }]
                if elem(only).is_some_and(is_range) =>
            {
                true
            }
            fields => fields.iter().filter_map(elem).all(is_array_eq_elem_v2),
        },
        Ty::Struct(sty) => matches!(sty.fields.as_slice(), [field] if is_range(field)),
        _ => is_range(ty),
    }
}

/// The fields of `ty` if it is the private state of an iterator. Its id tells
/// it from a crate's own struct with the same fields.
fn private_fields(ty: &Ty) -> Option<&[Ty]> {
    match ty {
        Ty::Struct(sty) if sty.has_id_in(&StructTy::ITERATOR_IDS) => Some(&sty.fields),
        _ => None,
    }
}

/// Whether a reference that is itself behind a reference, in a struct or in
/// an enum may point to sized `pointee`, matching
/// `Trusted.MirSemantics.isNestedRefInnerPointeeV2`.
fn is_nested_ref_pointee_v2(pointee: &Ty) -> bool {
    !matches!(pointee, Ty::Slice { .. } | Ty::Ref { .. } | Ty::RawPtr { .. } | Ty::Range { .. })
        && (is_supported_pointee_v2(pointee) || is_owned_data_ty_v2(pointee))
}

/// Whether an inner reference to `inner_pt` is admitted beneath an outer shared
/// reference in Profile v2 (`&&T`, `& &mut T`, `&&[T]`, `& &mut [T]`, `&&str`),
/// mirroring `Trusted.MirSemantics.Enum` and `refValidInMem`.
pub fn is_supported_nested_ref_v2(inner_pt: &Ty) -> bool {
    match inner_pt {
        Ty::Str => true,
        Ty::Slice { elem } => is_sized_no_ref_v2(elem) || is_owned_data_ty_v2(elem),
        other => is_nested_ref_pointee_v2(other),
    }
}

/// Whether `ty` is a payload enum with reference fields, matching
/// `Trusted.MirSemantics.isRefEnumTyV2`.
pub fn is_ref_enum_ty_v2(ty: &Ty) -> bool {
    let Ty::AdtEnum(aty) = ty else { return false };
    // A checked subslice can return a borrowed Continue or Break(None).
    // Only the residual with a never payload has this shape.
    if is_borrowed_range_enum(ty)
        || matches!(super::variant_fields(ty).as_deref(),
        Some([[slice], [residual]]) if super::is_shared_bytes(slice)
            && matches!(super::variant_fields(residual).as_deref(), Some([[], [Ty::Never]])))
    {
        return true;
    }
    let field_ok = |f: &Ty| match f {
        Ty::Ref { mutability: Mutability::Shared, pointee } => is_nested_ref_pointee_v2(pointee),
        other => is_owned_data_ty_v2(other) && !has_heap_handle_v2(other),
    };
    let mut has_ref = false;
    aty.variants.iter().all(|v| {
        let Ty::Struct(sty) = v else { return false };
        has_ref |= sty.fields.iter().any(|f| matches!(f, Ty::Ref { .. }));
        sty.fields.iter().all(field_ok)
    }) && has_ref
}

/// The item type and the length of the array if `ty` is the state of an
/// `array::IntoIter` (`Trusted.MirSemantics.arrayIterItemsV2`).
pub fn array_iter_items(ty: &Ty) -> Option<(&Ty, u64)> {
    match private_fields(ty)? {
        [next, stop, Ty::Array { elem, len }] => {
            (next.is_usize() && stop.is_usize() && is_data_ty_v2(elem)).then_some((elem, *len))
        }
        _ => None,
    }
}

/// The item type if `ty` is the state of a `vec::IntoIter`
/// (`Trusted.MirSemantics.vecIterItemV2`).
pub fn vec_iter_item(ty: &Ty) -> Option<&Ty> {
    match private_fields(ty)? {
        [Ty::Vec { elem: slot }, next, Ty::Array { elem, len: 0 }] => (next.is_usize()
            && matches!(slot.as_ref(), Ty::Struct(padding) if padding.fields.is_empty()))
        .then_some(elem),
        _ => None,
    }
}

/// The item type if `ty` is the state of a `vec::Drain`
/// (`Trusted.MirSemantics.drainItemV2`).
pub fn drain_item(ty: &Ty) -> Option<&Ty> {
    match private_fields(ty)? {
        [Ty::Ref { mutability: Mutability::Mut, pointee }, next, stop, tail] => {
            match pointee.as_ref() {
                Ty::Vec { elem } => {
                    [next, stop, tail].into_iter().all(Ty::is_usize).then_some(elem)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// Whether `ty` is the state of an iterator that owns its items: an
/// `array::IntoIter` of any items, `vec::IntoIter`, or `vec::Drain`
/// (`Trusted.MirSemantics.isOwningIteratorV2`).
pub fn is_owning_iterator(ty: &Ty) -> bool {
    let of_array = matches!(private_fields(ty), Some([next, stop, Ty::Array { .. }])
        if next.is_usize() && stop.is_usize());
    of_array
        || vec_iter_item(ty).is_some()
        || drain_item(ty).is_some()
        || super::is_frame_cursor(ty)
}

/// Whether `ty` is the private state of an iterator
/// (`Trusted.MirSemantics.isIteratorStateV2`).
pub fn is_iterator_state(ty: &Ty) -> bool {
    is_slice_iterator_state(ty) || is_owning_iterator(ty)
}

/// Whether `ty` is an `Enumerate` that the library's own methods run on
/// (`Trusted.MirSemantics.isEnumerateV2`).
pub fn is_enumerate(ty: &Ty) -> bool {
    matches!(ty, Ty::Struct(sty)
        if sty.has_id_in(&StructTy::ENUMERATE_IDS)
        && matches!(sty.fields.as_slice(), [_, count] if count.is_usize()))
}

/// Whether `ty` is an iterator that a local may refer to: a `Range<usize>`, or
/// the state of a slice iterator (`Trusted.MirSemantics.isIteratorTyV2`).
pub fn is_iterator_ty_v2(ty: &Ty) -> bool {
    matches!(ty, Ty::Range { elem } if elem.is_usize())
        || is_slice_iterator_state(ty) && is_ptr_or_ref_struct_ty_v2(ty)
}

/// Whether a value of `ty` holds a reference, raw pointer or trait-object part
/// without following a `Vec` or `Box`
/// (`Trusted.MirSemantics.tyHasPtrOrRefLeafV2`).
pub(crate) fn has_ptr_or_ref_leaf_v2(ty: &Ty) -> bool {
    match ty {
        Ty::Ref { .. } | Ty::RawPtr { .. } | Ty::DynTrait { .. } | Ty::DynMetadata { .. } => true,
        Ty::Array { elem: inner, .. }
        | Ty::Option { elem: inner }
        | Ty::RangeTo { elem: inner }
        | Ty::RangeFrom { elem: inner }
        | Ty::Range { elem: inner }
        | Ty::RecAdt { defn: inner, .. }
        | Ty::UnsafeCell { inner }
        | Ty::Atomic { inner } => has_ptr_or_ref_leaf_v2(inner),
        Ty::Tuple { fields } => fields.iter().any(has_ptr_or_ref_leaf_v2),
        Ty::Struct(sty) => sty.fields.iter().any(has_ptr_or_ref_leaf_v2),
        Ty::Union(uty) => uty.fields.iter().any(has_ptr_or_ref_leaf_v2),
        Ty::AdtEnum(aty) => aty.variants.iter().any(has_ptr_or_ref_leaf_v2),
        _ => false,
    }
}

/// Whether a place of type `ty` holds a reference, or owns a buffer that does
/// (`Trusted.MirSemantics.tyHasRefLeafV2`).
pub(crate) fn has_ref_leaf_v2(ty: &Ty) -> bool {
    match ty {
        Ty::Ref { .. } => true,
        Ty::Slice { elem: inner }
        | Ty::Array { elem: inner, .. }
        | Ty::Vec { elem: inner }
        | Ty::Box { pointee: inner }
        | Ty::Option { elem: inner }
        | Ty::RangeTo { elem: inner }
        | Ty::RangeFrom { elem: inner }
        | Ty::Range { elem: inner }
        | Ty::RecAdt { defn: inner, .. }
        | Ty::UnsafeCell { inner }
        | Ty::Atomic { inner } => has_ref_leaf_v2(inner),
        Ty::Tuple { fields } => fields.iter().any(has_ref_leaf_v2),
        Ty::Struct(sty) => sty.fields.iter().any(has_ref_leaf_v2),
        Ty::Union(uty) => uty.fields.iter().any(has_ref_leaf_v2),
        Ty::AdtEnum(aty) => aty.variants.iter().any(has_ref_leaf_v2),
        _ => false,
    }
}

/// Whether a struct with pointers may have a field of type `ty`, matching
/// `Trusted.MirSemantics.isPtrOrRefStructFieldTyV2`.
pub fn is_ptr_or_ref_struct_field_v2(ty: &Ty) -> bool {
    match ty {
        Ty::Ref { pointee, .. } => match pointee.as_ref() {
            Ty::FmtFormatter => false,
            other => is_supported_nested_ref_v2(other),
        },
        Ty::RawPtr { pointee, .. } => match pointee.as_ref() {
            Ty::Str => true,
            Ty::Slice { elem } => is_sized_no_ref_v2(elem),
            other => is_supported_pointee_v2(other),
        },
        Ty::Struct(sty) => sty.fields.iter().all(is_ptr_or_ref_struct_field_v2),
        Ty::Array { elem, .. } if matches!(elem.as_ref(), Ty::Struct(_)) => {
            is_ptr_or_ref_struct_field_v2(elem)
        }
        Ty::UnsafeCell { inner } => is_ptr_or_ref_struct_field_v2(inner),
        Ty::Atomic { inner } => is_atomic_elem_ty_v2(inner),
        other => is_owned_data_ty_v2(other) && !has_heap_handle_v2(other),
    }
}

/// Whether `ty` is a struct with reference or raw-pointer fields, matching
/// `Trusted.MirSemantics.isPtrOrRefStructTyV2`.
pub fn is_ptr_or_ref_struct_ty_v2(ty: &Ty) -> bool {
    let Ty::Struct(sty) = ty else { return false };
    (is_ptr_or_ref_struct_field_v2(ty) || sty.fields.iter().all(is_ref_data_ty_v2))
        && has_ptr_or_ref_leaf_v2(ty)
}

/// Whether `ty` belongs to the Profile v2 local type fragment, matching
/// `Trusted.MirSemantics.isSupportedV2LocalTy`. A type outside the fragment is
/// unsupported, never approximated.
pub fn is_supported_v2_local_ty(ty: &Ty) -> bool {
    if !is_opaque_storage_ok(false, ty) {
        return false;
    }
    match ty {
        Ty::OpaqueBoxedError | Ty::OpaquePanicLocation => true,
        Ty::OpaqueHandle(layout) => is_opaque_handle_admitted(layout),
        Ty::Bool
        | Ty::Int(_)
        | Ty::NonZero(_)
        | Ty::Float { .. }
        | Ty::FnDef { .. }
        | Ty::FnPtr { .. }
        | Ty::Char
        | Ty::Ordering
        | Ty::Unit
        | Ty::Never
        | Ty::DynMetadata { .. }
        | Ty::OverflowPair(_) => true,
        Ty::Enum(ety) => enum_admitted(ety),
        Ty::Simd { .. } => simd_elem(ty).is_some(),
        Ty::Tuple { fields } => fields.iter().all(is_supported_v2_local_ty),
        Ty::Array { elem, .. } => is_owned_data_ty_v2(elem) || is_ptr_or_ref_struct_ty_v2(elem),
        Ty::Vec { .. } | Ty::Box { .. } => match ty {
            // `RecSelf` is a type only inside the definition that it names.
            Ty::Vec { elem: inner } | Ty::Box { pointee: inner }
                if matches!(inner.as_ref(), Ty::RecSelf { .. }) =>
            {
                false
            }
            _ => is_owned_data_ty_v2(ty),
        },
        Ty::Struct(_) => {
            is_owned_data_ty_v2(ty)
                || is_ptr_or_ref_struct_ty_v2(ty)
                || is_iterator_receiver_v2(ty)
                || super::is_seek_env(ty)
        }
        Ty::Union(_) => is_data_ty_v2(ty),
        Ty::RecAdt { .. } => is_owned_data_ty_v2(ty),
        Ty::AdtEnum(_) => {
            is_owned_data_ty_v2(ty)
                || is_ref_enum_ty_v2(ty)
                || is_byte_cow(ty)
                || is_ref_holder_ty_v2(ty)
        }
        Ty::Ref { mutability, pointee } => match pointee.as_ref() {
            Ty::Str | Ty::DynTrait { .. } => true,
            Ty::FmtFormatter => *mutability == Mutability::Mut,
            Ty::Slice { elem } => is_sized_no_ref_v2(elem) || is_owned_data_ty_v2(elem),
            other => {
                super::is_fetch_env(other)
                    || *mutability == Mutability::Mut && super::is_seek_env(other)
                    || is_supported_pointee_v2(other)
                    || is_owned_data_ty_v2(other)
                    || is_ref_holder_ty_v2(other)
                    || is_iterator_ty_v2(other)
                    || *mutability == Mutability::Shared
                        && (is_key_enum_receiver(other) || super::is_cursor_option(other))
            }
        },
        Ty::RawPtr { pointee, .. } => match pointee.as_ref() {
            Ty::Str | Ty::DynTrait { .. } => true,
            Ty::Slice { elem } => {
                is_supported_pointee_v2(elem)
                    || is_owned_data_ty_v2(elem) && has_heap_handle_v2(elem)
            }
            other => is_supported_pointee_v2(other),
        },
        Ty::Range { elem } | Ty::RangeTo { elem } | Ty::RangeFrom { elem } => elem.is_usize(),
        Ty::Option { elem } => {
            is_supported_v2_local_ty(elem)
                && (is_option_payload_supported_v2(elem) || is_immediate_option_payload_v2(elem))
                || is_owned_data_ty_v2(ty)
        }
        Ty::UnsafeCell { inner } => is_supported_v2_local_ty(inner),
        Ty::Atomic { inner } => is_atomic_elem_ty_v2(inner),
        Ty::Slice { .. }
        | Ty::Str
        | Ty::DynTrait { .. }
        | Ty::FmtFormatter
        | Ty::RecSelf { .. }
        | Ty::Unsupported => false,
    }
}

/// Whether `inner` has a verified `rustc` layout inside `Option<inner>`,
/// matching `Trusted.MirSemantics.isOptionPayloadSupportedV2` (the `()`,
/// `bool`, and 1-level reference niche cases, niche-free integer and raw
/// pointer payloads, and the tuples that `Iterator::next` yields). An `Option`
/// of another payload can only be an immediate value
/// ([`is_immediate_option_payload_v2`]).
pub fn is_option_payload_supported_v2(inner: &Ty) -> bool {
    let elem_ref = |t: &Ty| matches!(t, Ty::Ref { pointee, .. } if is_array_eq_elem_v2(pointee));
    // An enumerated `chunks_exact` yields `(usize, &[T])`.
    let chunk = |t: &Ty| {
        slice_ref_elem(t)
            .is_some_and(|(m, elem)| m == Mutability::Shared && is_array_eq_elem_v2(elem))
    };
    match inner {
        Ty::Unit | Ty::Bool | Ty::Int(_) | Ty::RawPtr { .. } => true,
        Ty::Ref { pointee, .. } => !matches!(pointee.as_ref(), Ty::Ref { .. } | Ty::FmtFormatter),
        Ty::Tuple { fields } => match fields.as_slice() {
            [Ty::Tuple { fields: pair }, z] => {
                matches!(pair.as_slice(), [x, y] if elem_ref(x) && elem_ref(y)) && elem_ref(z)
            }
            [x, y] => (x.is_usize() || elem_ref(x)) && elem_ref(y) || x.is_usize() && chunk(y),
            _ => false,
        },
        _ => false,
    }
}

/// Whether an `Option<inner>` may be a local although it has no layout,
/// matching `Trusted.MirSemantics.isImmediateOptionPayloadV2`.
fn is_immediate_option_payload_v2(inner: &Ty) -> bool {
    match inner {
        Ty::OverflowPair(_) | Ty::RangeTo { .. } | Ty::RangeFrom { .. } => true,
        Ty::Ref { mutability, pointee } => match pointee.as_ref() {
            Ty::Ref { pointee, .. } => {
                *mutability == Mutability::Shared && !is_ref_holder_ty_v2(pointee)
            }
            Ty::FmtFormatter => *mutability == Mutability::Mut,
            _ => false,
        },
        Ty::Tuple { fields } => {
            inner.as_overflow_pair().is_some() || !fields.iter().all(is_owned_data_ty_v2)
        }
        Ty::Struct(_) | Ty::AdtEnum(_) | Ty::Array { .. } | Ty::Option { .. } => {
            !is_owned_data_ty_v2(inner)
        }
        _ => false,
    }
}

/// Whether `ty` is executable in locals under the selected profile.
pub fn is_supported_local_ty(ty: &Ty, enable_profile_v2: bool) -> bool {
    if enable_profile_v2 { is_supported_v2_local_ty(ty) } else { is_supported_v1_local_ty(ty) }
}

/// Whether `ty` is primitive-readable (`bool`, `int`, `char`, overflow pair).
/// Notice `Enum` and `Ordering` are NOT primitive-readable.
pub fn is_primitive_readable_ty(ty: &Ty) -> bool {
    matches!(ty, Ty::Bool | Ty::Int(_) | Ty::Char) || ty.as_overflow_pair().is_some()
}

/// Whether `ty` is an integer-like source for `CastKind::IntToInt`.
pub fn is_int_like_ty(ty: &Ty) -> bool {
    matches!(ty, Ty::Bool | Ty::Int(_) | Ty::Char)
}
