// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Enum discriminant helpers and MIR type predicates.

use alloc::collections::BTreeSet;

use super::{PtrVal, Val};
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

/// Check that runtime value `val` is a well-formed instance of `ty`,
/// matching `Trusted.MirSemantics.checkVal` (Profile v1) and `checkValV2`
/// (Profile v2).
pub fn check_val(val: &Val, ty: &Ty, enable_profile_v2: bool) -> bool {
    if !enable_profile_v2 {
        return val_ty(val).is_some_and(|inferred| inferred.structural_eq(ty));
    }
    match (val, ty) {
        (Val::Scalar(sv), Ty::Int(ity)) => {
            sv.wf() && sv.width == ity.width && sv.signed == ity.signed
        }
        (Val::Bool(_), Ty::Bool)
        | (Val::Char(_), Ty::Char)
        | (Val::Ordering(_), Ty::Ordering)
        | (Val::Unit, Ty::Unit) => true,
        (Val::EnumVal { ty: v_ety, variant }, Ty::Enum(t_ety)) => {
            v_ety == t_ety && enum_admitted(v_ety) && *variant < v_ety.discriminants.len()
        }
        (Val::Ptr(p), Ty::RawPtr { pointee, .. } | Ty::Ref { pointee, .. }) => {
            !pointee.is_unsized() && p.width == IntWidth::Isize
        }
        (Val::SlicePtr { ptr, .. }, Ty::Ref { mutability: Mutability::Shared, pointee })
            if **pointee == Ty::Str =>
        {
            ptr.width == IntWidth::Isize
        }
        (Val::SlicePtr { ptr, .. }, Ty::RawPtr { pointee, .. } | Ty::Ref { pointee, .. }) => {
            matches!(pointee.as_ref(), Ty::Slice { .. }) && ptr.width == IntWidth::Isize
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
        (Val::Array(vals), Ty::Simd { lanes, .. }) => simd_int_elem(ty).is_some_and(|ity| {
            vals.len() == *lanes && vals.iter().all(|v| check_val(v, &Ty::Int(ity), true))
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
        (Val::AdtVal { variant, payload }, Ty::AdtEnum(aty)) => {
            aty.variants.get(*variant).is_some_and(|vty| check_val(payload, vty, true))
        }
        _ => false,
    }
}

/// Check whether `args` matches `param_tys` pairwise under [`check_val`].
pub fn check_args_match(args: &[Val], param_tys: &[Ty], enable_profile_v2: bool) -> bool {
    args.len() == param_tys.len()
        && args.iter().zip(param_tys.iter()).all(|(v, ty)| check_val(v, ty, enable_profile_v2))
}

/// Whether the target's pointers can hold every address, length, capacity, and
/// range bound in `val`, matching `Trusted.MirSemantics.valWordsBelowV2` at the
/// target's pointer width.
pub fn val_words_fit_target(val: &Val) -> bool {
    let fits = |word: u64| word <= TargetLayout::current().usize_max();
    let ptr_fits = |ptr: &PtrVal| fits(ptr.offset_bytes);
    match val {
        Val::Ptr(ptr) => ptr_fits(ptr),
        Val::SlicePtr { ptr, len } => ptr_fits(ptr) && fits(*len),
        Val::Vec { ptr, cap, len } => ptr_fits(ptr) && fits(*cap) && fits(*len),
        Val::BoxPtr { ptr, len } => ptr_fits(ptr) && len.is_none_or(fits),
        Val::RangeTo(bound) | Val::RangeFrom(bound) => fits(*bound),
        Val::Range { start, end } => fits(*start) && fits(*end),
        Val::OptionVal(opt) => opt.as_deref().is_none_or(val_words_fit_target),
        Val::AdtVal { payload, .. } => val_words_fit_target(payload),
        Val::Tuple(vs) | Val::Array(vs) => vs.iter().all(val_words_fit_target),
        Val::Scalar(_)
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

/// Integer element type of an admitted packed vector, matching
/// `Trusted.MirSemantics.simdAdmitted` for integer lanes. Float lanes are
/// outside the evaluator's fragment.
pub fn simd_int_elem(ty: &Ty) -> Option<IntTy> {
    let Ty::Simd { elem: SimdElemTy::Int(ity), lanes, align_log2 } = ty else {
        return None;
    };
    let elem = int_layout(ity.width);
    let lanes = *lanes as u64;
    let admitted = (1..=32_768).contains(&lanes)
        && elem.align_log2 <= *align_log2
        && *align_log2 <= 29
        && offset_is_aligned(lanes * elem.size, *align_log2);
    admitted.then_some(*ity)
}

/// Whether `ty` is pointer-free plain data, matching
/// `Trusted.MirSemantics.isSupportedV2DataTy` without its `NonZero`, float,
/// function, union, and interior-mutability cases, which the evaluator does
/// not model.
pub fn is_data_ty_v2(ty: &Ty) -> bool {
    match ty {
        Ty::Simd { .. } => simd_int_elem(ty).is_some(),
        Ty::Array { elem, .. } => is_data_ty_v2(elem),
        Ty::Struct(sty) => sty.fields.iter().all(is_data_ty_v2),
        Ty::AdtEnum(aty) => aty.variants.iter().all(is_data_ty_v2),
        _ => ty.as_overflow_pair().is_none() && is_supported_v1_local_ty(ty),
    }
}

/// Whether `ty` is a sized type without references or raw pointers that a
/// slice may hold, matching `Trusted.MirSemantics.isSizedNoRefV2Ty` for the
/// types that the evaluator models.
pub fn is_sized_no_ref_v2(ty: &Ty) -> bool {
    match ty {
        Ty::Bool | Ty::Int(_) | Ty::Char | Ty::Ordering | Ty::Unit | Ty::Never => true,
        Ty::Simd { .. } => simd_int_elem(ty).is_some(),
        Ty::Enum(ety) => enum_admitted(ety),
        Ty::Option { elem } => is_sized_no_ref_v2(elem) && is_option_payload_supported_v2(elem),
        _ => false,
    }
}

/// Whether raw pointers and references may point to `ty`, matching
/// `Trusted.MirSemantics.isSupportedV2PointeeTy`.
pub fn is_supported_pointee_v2(ty: &Ty) -> bool {
    is_sized_no_ref_v2(ty) || is_data_ty_v2(ty)
}

/// Whether `ty` is owned data without a `Vec` or `Box`: the heap-free part of
/// `Trusted.MirSemantics.isOwnedDataTyV2`. The evaluator models no heap.
pub fn is_owned_data_ty_v2(ty: &Ty) -> bool {
    match ty {
        Ty::Struct(sty) => sty.fields.iter().all(is_owned_data_ty_v2),
        Ty::Array { elem, .. } => is_owned_data_ty_v2(elem),
        Ty::Option { .. } => is_sized_no_ref_v2(ty),
        Ty::AdtEnum(aty) => aty.variants.iter().all(is_owned_data_ty_v2),
        _ => is_data_ty_v2(ty),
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
        | Ty::RecSelf { .. } => false,
        Ty::Enum(ety) => !enum_admitted(ety),
        // Whether a vector of floats is admitted makes no difference: the
        // evaluator gives it no layout.
        Ty::Simd { elem, .. } => matches!(elem, SimdElemTy::Int(_)) && simd_int_elem(ty).is_none(),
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

/// Element types of the slice iterators and tuples of references that Profile
/// v2 admits, matching `Trusted.MirSemantics.isArrayEqElemSupported`.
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

/// Whether `ty` has the fields of a `core::slice` iterator state
/// (`Trusted.MirSemantics.isSliceIteratorState`): one to three slice cursors,
/// one cursor with an `enumerate` count, or a `chunks_exact` cursor with its
/// width and either `()` or an `enumerate` count.
///
/// Lean tells an iterator from a crate's own struct with the same fields by a
/// layout id above `u32::MAX`, which the capture JSON does not carry. This
/// check goes by the fields alone; the static admission of a body refuses a
/// `&mut` to such a struct that no iterator operation uses.
pub fn is_slice_iterator_state(ty: &Ty) -> bool {
    let Ty::Struct(sty) = ty else { return false };
    let cursor = |f: &Ty| slice_ref_elem(f).is_some_and(|(_, e)| is_array_eq_elem_v2(e));
    match sty.fields.as_slice() {
        [s] => cursor(s),
        [s, second] => cursor(s) && (second.is_usize() || cursor(second)),
        [s, width, last] if width.is_usize() && (*last == Ty::Unit || last.is_usize()) => {
            cursor(s) && slice_ref_elem(s).is_some_and(|(m, _)| m == Mutability::Shared)
        }
        [a, b, c] => cursor(a) && cursor(b) && cursor(c),
        _ => false,
    }
}

/// Whether `&mut ty` is the receiver of a modeled `Iterator::next` that is
/// not otherwise an admitted pointee, matching
/// `Trusted.MirSemantics.isIteratorReceiverV2`.
pub fn is_iterator_receiver_v2(ty: &Ty) -> bool {
    let range_usize = |t: &Ty| matches!(t, Ty::Range { elem } if elem.is_usize());
    range_usize(ty)
        || matches!(ty, Ty::Struct(s) if matches!(s.fields.as_slice(), [f] if range_usize(f)))
        || is_slice_iterator_state(ty)
}

/// Whether an inner reference `&inner_pt` or `&mut inner_pt` is admitted
/// beneath an outer shared reference in Profile v2 (`&&T`, `& &mut T`,
/// `&&[T]`, `& &mut [T]`, `&&str`), mirroring `Trusted.MirSemantics.Enum` and
/// `refValidInMem`.
pub fn is_supported_nested_ref_v2(inner_mut: Mutability, inner_pt: &Ty) -> bool {
    match inner_pt {
        Ty::Str => inner_mut == Mutability::Shared,
        Ty::Slice { elem } => is_sized_no_ref_v2(elem) || is_owned_data_ty_v2(elem),
        other => is_supported_pointee_v2(other) || is_owned_data_ty_v2(other),
    }
}

/// Whether `ty` is a payload enum with reference fields, matching
/// `Trusted.MirSemantics.isRefEnumTyV2`.
pub fn is_ref_enum_ty_v2(ty: &Ty) -> bool {
    let Ty::AdtEnum(aty) = ty else { return false };
    let field_ok = |f: &Ty| match f {
        Ty::Ref { mutability: Mutability::Shared, pointee } => {
            is_supported_pointee_v2(pointee) || is_owned_data_ty_v2(pointee)
        }
        other => is_owned_data_ty_v2(other),
    };
    let mut has_ref = false;
    aty.variants.iter().all(|v| {
        let Ty::Struct(sty) = v else { return false };
        has_ref |= sty.fields.iter().any(|f| matches!(f, Ty::Ref { .. }));
        sty.fields.iter().all(field_ok)
    }) && has_ref
}

/// Whether `ty` is a struct with reference or raw-pointer fields, matching
/// `Trusted.MirSemantics.isPtrOrRefStructTyV2` except that it refuses fields of
/// type `&mut str` and raw `str` pointers.
pub fn is_ptr_or_ref_struct_ty_v2(ty: &Ty) -> bool {
    fn field_ok(ty: &Ty) -> bool {
        match ty {
            Ty::Ref { mutability, pointee } => match pointee.as_ref() {
                Ty::Str => *mutability == Mutability::Shared,
                Ty::Slice { elem } => is_sized_no_ref_v2(elem) || is_owned_data_ty_v2(elem),
                other => is_supported_pointee_v2(other) || is_owned_data_ty_v2(other),
            },
            Ty::RawPtr { pointee, .. } => match pointee.as_ref() {
                Ty::Slice { elem } => is_sized_no_ref_v2(elem),
                other => is_supported_pointee_v2(other),
            },
            Ty::Struct(sty) => sty.fields.iter().all(field_ok),
            Ty::Array { elem, .. } if matches!(elem.as_ref(), Ty::Struct(_)) => field_ok(elem),
            other => is_owned_data_ty_v2(other),
        }
    }
    matches!(ty, Ty::Struct(_)) && field_ok(ty) && (ty.has_ref_v2() || ty.has_raw_ptr_v2())
}

/// Whether `ty` belongs to the evaluator's Profile v2 local type fragment:
/// `Trusted.MirSemantics.isSupportedV2LocalTy` without heap handles,
/// recursive ADTs, `NonZero`, floats, functions, unions, trait objects,
/// interior mutability, `&mut str`, `&&mut str`, raw `str` pointers, and
/// `&mut Formatter`. A type outside the fragment is unsupported, never
/// approximated.
pub fn is_supported_v2_local_ty(ty: &Ty) -> bool {
    match ty {
        Ty::Bool | Ty::Int(_) | Ty::Char | Ty::Ordering | Ty::Unit | Ty::Never => true,
        Ty::Enum(ety) => enum_admitted(ety),
        Ty::Simd { .. } => simd_int_elem(ty).is_some(),
        Ty::OverflowPair(_) => true,
        Ty::Tuple { fields } => fields.iter().all(is_supported_v2_local_ty),
        Ty::Array { elem, .. } => is_owned_data_ty_v2(elem) || is_ptr_or_ref_struct_ty_v2(elem),
        Ty::Struct(_) => {
            is_owned_data_ty_v2(ty) || is_ptr_or_ref_struct_ty_v2(ty) || is_iterator_receiver_v2(ty)
        }
        Ty::AdtEnum(_) => is_owned_data_ty_v2(ty) || is_ref_enum_ty_v2(ty),
        Ty::Ref { mutability, pointee } => match pointee.as_ref() {
            Ty::Str => *mutability == Mutability::Shared,
            Ty::Slice { elem } => is_sized_no_ref_v2(elem) || is_owned_data_ty_v2(elem),
            Ty::Ref { mutability: inner_mut, pointee: inner_pt } => {
                *mutability == Mutability::Shared
                    && is_supported_nested_ref_v2(*inner_mut, inner_pt)
            }
            other => {
                is_supported_pointee_v2(other)
                    || is_owned_data_ty_v2(other)
                    || *mutability == Mutability::Mut && is_iterator_receiver_v2(other)
            }
        },
        Ty::RawPtr { pointee, .. } => match pointee.as_ref() {
            Ty::Slice { elem } => is_supported_pointee_v2(elem),
            other => is_supported_pointee_v2(other),
        },
        Ty::Range { elem } | Ty::RangeTo { elem } | Ty::RangeFrom { elem } => elem.is_usize(),
        Ty::Option { elem } => {
            is_supported_v2_local_ty(elem) && is_option_payload_supported_v2(elem)
        }
        _ => false,
    }
}

/// Whether `inner` has a verified `rustc` layout inside `Option<inner>`,
/// matching `Trusted.MirSemantics.isOptionPayloadSupportedV2` (the `()`,
/// `bool`, and 1-level reference niche cases, niche-free integer and raw
/// pointer payloads, and the tuples that `Iterator::next` yields). Nested
/// options and nested references fail closed.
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
