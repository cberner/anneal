// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Types of places that hold references, which the checks of a reference to
//! such a place follow. Each predicate mirrors the definition in
//! `Trusted.MirSemantics.Enum` that it names.

use super::{
    has_heap_handle_v2, has_ptr_or_ref_leaf_v2, has_ref_leaf_v2, is_borrowed_bound,
    is_borrowed_key, is_iterator_receiver_v2, is_iterator_ty_v2, is_key_enum_receiver,
    is_owned_data_ty_v2, is_ptr_or_ref_struct_field_v2, is_ref_enum_ty_v2, is_slice_iterator_state,
    is_supported_nested_ref_v2,
};
use crate::ir::{Mutability, Ty};

/// Whether an `Option<&pointee>` may be stored in memory, with `None` in the
/// reference's null niche (`Trusted.MirSemantics.isOptionRefPointeeV2`).
pub const fn is_option_ref_pointee_v2(pointee: &Ty) -> bool {
    !matches!(pointee, Ty::Ref { .. } | Ty::FmtFormatter | Ty::DynTrait { .. })
}

/// Whether every component of `ty` is a reference, an `Option` of one, or owned
/// data without a heap buffer (`Trusted.MirSemantics.isRefDataTyV2`).
pub fn is_ref_data_ty_v2(ty: &Ty) -> bool {
    match ty {
        Ty::Ref { pointee, .. } => match pointee.as_ref() {
            Ty::FmtFormatter => false,
            pt => is_supported_nested_ref_v2(pt) || is_ref_data_ty_v2(pt) && !is_borrowed_bound(pt),
        },
        Ty::Option { elem } if matches!(elem.as_ref(), Ty::Ref { .. }) => {
            matches!(elem.as_ref(), Ty::Ref { pointee, .. } if is_option_ref_pointee_v2(pointee))
                && is_ref_data_ty_v2(elem)
        }
        Ty::Struct(sty) => sty.fields.iter().all(is_ref_data_ty_v2),
        Ty::AdtEnum(aty) => aty.variants.iter().all(is_ref_data_ty_v2),
        _ => is_owned_data_ty_v2(ty) && !has_heap_handle_v2(ty),
    }
}

/// Whether a place of type `ty` holds references that the checks of a reference
/// to the place follow (`Trusted.MirSemantics.isRefHolderTyV2`).
pub fn is_ref_holder_ty_v2(ty: &Ty) -> bool {
    let may_hold = match ty {
        Ty::Ref { .. } => true,
        Ty::Option { elem } => matches!(elem.as_ref(), Ty::Ref { .. }),
        Ty::Struct(sty) => {
            sty.fields.iter().any(has_ptr_or_ref_leaf_v2) && !is_slice_iterator_state(ty)
        }
        Ty::AdtEnum(_) => !is_owned_data_ty_v2(ty) && !is_borrowed_bound(ty),
        _ => false,
    };
    may_hold && is_ref_data_ty_v2(ty)
}

/// Whether a place of type `ty` holds references: [`is_ref_holder_ty_v2`], or
/// the state of a slice iterator (`Trusted.MirSemantics.isRefPlaceTyV2`).
pub fn is_ref_place_ty_v2(ty: &Ty) -> bool {
    is_ref_holder_ty_v2(ty) || is_slice_iterator_state(ty)
}

/// Whether `ty` holds, by value, a reference to a place that holds references
/// (`Trusted.MirSemantics.tyHasRefToHolderV2`).
pub fn has_ref_to_holder_v2(ty: &Ty) -> bool {
    match ty {
        Ty::Ref { mutability, pointee } => {
            has_ref_leaf_v2(pointee)
                && !(*mutability == Mutability::Shared && is_key_enum_receiver(pointee))
        }
        Ty::Option { elem } | Ty::Array { elem, .. } | Ty::UnsafeCell { inner: elem } => {
            has_ref_to_holder_v2(elem)
        }
        Ty::Tuple { fields } => fields.iter().any(has_ref_to_holder_v2),
        Ty::Struct(sty) => sty.fields.iter().any(has_ref_to_holder_v2),
        Ty::AdtEnum(aty) => !is_ref_enum_ty_v2(ty) && aty.variants.iter().any(has_ref_to_holder_v2),
        _ => false,
    }
}

/// Whether only the sequential model follows the references in `ty`
/// (`Trusted.MirSemantics.tyNeedsRefHolderV2`).
pub fn needs_ref_holder_v2(ty: &Ty) -> bool {
    match ty {
        Ty::Ref { mutability, pointee } => match pointee.as_ref() {
            Ty::Ref { pointee, .. } if *mutability == Mutability::Shared => {
                is_ref_holder_ty_v2(pointee) || is_iterator_ty_v2(pointee)
            }
            pt => {
                is_ref_holder_ty_v2(pt)
                    || is_iterator_ty_v2(pt)
                        && (*mutability == Mutability::Shared || !is_iterator_receiver_v2(pt))
            }
        },
        Ty::Option { elem } | Ty::Array { elem, .. } | Ty::UnsafeCell { inner: elem } => {
            needs_ref_holder_v2(elem)
        }
        Ty::Struct(sty) => {
            sty.fields.iter().any(has_ptr_or_ref_leaf_v2)
                && !sty.fields.iter().all(is_ptr_or_ref_struct_field_v2)
        }
        Ty::Tuple { fields } => fields.iter().any(needs_ref_holder_v2),
        Ty::AdtEnum(_) => is_ref_holder_ty_v2(ty) && !is_ref_enum_ty_v2(ty),
        _ => false,
    }
}

/// `ty` without the places that stored references lead to: a reference that is
/// stored behind another one is a raw pointer. `behind` says whether `ty`
/// itself is stored there (`Trusted.MirSemantics.storedRefsAsRawV2`).
pub fn stored_refs_as_raw(ty: &Ty, behind: bool) -> Ty {
    let mut out = ty.clone();
    match &mut out {
        Ty::Ref { mutability, pointee } if behind => {
            return Ty::RawPtr { mutability: *mutability, pointee: pointee.clone() };
        }
        Ty::Ref { pointee, .. } => {
            if is_ref_holder_ty_v2(pointee) && !is_borrowed_key(pointee) {
                **pointee = stored_refs_as_raw(pointee, true);
            }
        }
        Ty::Option { elem } | Ty::Array { elem, .. } | Ty::UnsafeCell { inner: elem } => {
            **elem = stored_refs_as_raw(elem, behind);
        }
        Ty::Tuple { fields } => hide_all(fields, behind),
        Ty::Struct(sty) => hide_all(&mut sty.fields, behind),
        Ty::Union(uty) => hide_all(&mut uty.fields, behind),
        Ty::AdtEnum(aty) => hide_all(&mut aty.variants, behind),
        _ => {}
    }
    out
}

fn hide_all(tys: &mut [Ty], behind: bool) {
    for ty in tys {
        *ty = stored_refs_as_raw(ty, behind);
    }
}

/// Whether a value of type `ty` holds an `UnsafeCell` or an atomic with a
/// reference or an owned heap buffer in it
/// (`Trusted.MirSemantics.tyHasPtrInCellV2`).
pub fn has_ptr_in_cell_v2(ty: &Ty) -> bool {
    match ty {
        Ty::UnsafeCell { inner } | Ty::Atomic { inner } => {
            has_ref_leaf_v2(inner) || has_heap_handle_v2(inner)
        }
        Ty::Option { elem } | Ty::Array { elem, .. } | Ty::RecAdt { defn: elem, .. } => {
            has_ptr_in_cell_v2(elem)
        }
        Ty::Tuple { fields } => fields.iter().any(has_ptr_in_cell_v2),
        Ty::Struct(sty) => sty.fields.iter().any(has_ptr_in_cell_v2),
        Ty::Union(uty) => uty.fields.iter().any(has_ptr_in_cell_v2),
        Ty::AdtEnum(aty) => aty.variants.iter().any(has_ptr_in_cell_v2),
        _ => false,
    }
}

/// Whether a function with a parameter of type `ty` can store a reference in
/// caller memory (`Trusted.MirSemantics.tyStoresRefsV2`).
pub fn stores_refs_v2(ty: &Ty) -> bool {
    match ty {
        Ty::Ref { mutability: Mutability::Mut, pointee } => has_ref_leaf_v2(pointee),
        Ty::Ref { mutability: Mutability::Shared, pointee } => stores_refs_v2(pointee),
        Ty::Option { elem } | Ty::Array { elem, .. } | Ty::UnsafeCell { inner: elem } => {
            stores_refs_v2(elem)
        }
        Ty::Tuple { fields } => fields.iter().any(stores_refs_v2),
        Ty::Struct(sty) => sty.fields.iter().any(stores_refs_v2),
        Ty::AdtEnum(aty) => aty.variants.iter().any(stores_refs_v2),
        _ => false,
    }
}
