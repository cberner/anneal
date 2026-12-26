// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The tag of an enum in memory: reading a discriminant without the payload,
//! and `SetDiscriminant`. Matches `readMemDiscriminantV2` and
//! `evalSetDiscriminantV2` in `Trusted.MirSemantics.Step`.

use super::{
    LocalSlot, MoveTracker, PlaceDestV2, discriminant_of_val_v2, place_static_ty_v2,
    project_place_v2, projected_local_addr_v2, resolve_place_dest_v2,
};
use crate::{
    ir::{IntTy, IntWidth, Place, ProjectionElem, Ty},
    memory::{
        MemPlace, MemoryState, TargetEndian, VariantTag, decode_variant, layout_of_ty,
        load_indirect, variant_tag,
    },
    value::{FaultDetail, OrderingVal, ScalarVal, UbClass, Val, enum_admitted, unfolded},
};

/// Discriminant of variant `variant` of a payload enum or `Option` of type
/// `ty`, as a value of type `dst_ty`.
pub(super) fn variant_discriminant_v2(
    ty: &Ty,
    dst_ty: &Ty,
    variant: usize,
) -> Result<Val, FaultDetail> {
    let (discr, bits) = match unfolded(ty).as_ref() {
        Ty::Option { .. } => (
            IntTy { width: IntWidth::Isize, signed: true },
            (variant < 2).then_some(variant as u128),
        ),
        Ty::AdtEnum(aty) => (aty.layout.discr, aty.layout.discriminants.get(variant).copied()),
        _ => return Err(FaultDetail::unsupported("Discriminant of a value that is not an enum")),
    };
    if !dst_ty.structural_eq(&Ty::Int(discr)) {
        return Err(FaultDetail::unsupported("Discriminant destination type mismatch"));
    }
    let bits =
        bits.ok_or_else(|| FaultDetail::unsupported("variant without a recorded discriminant"))?;
    Ok(Val::Scalar(ScalarVal::new(discr.width, discr.signed, bits)))
}

/// Discriminant of the enum of type `ty` at `place`. Its payload is not read,
/// so it may be uninitialized or invalid.
pub(super) fn mem_discriminant_v2(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    dst_ty: &Ty,
    place: MemPlace,
    uninit_class: UbClass,
) -> Result<Val, FaultDetail> {
    if matches!(ty, Ty::Enum(_) | Ty::Ordering) {
        let val = load_indirect(mem, endian, ty, place, true)?;
        return discriminant_of_val_v2(ty, dst_ty, val.as_ref(), Some(uninit_class));
    }
    let variant = mem_variant_v2(mem, endian, ty, place)?.ok_or_else(|| {
        FaultDetail::undefined_classified(uninit_class, "Discriminant of an enum without a tag")
    })?;
    variant_discriminant_v2(ty, dst_ty, variant)
}

/// The variant that the enum of type `ty` at `place` holds by its tag, or
/// `None` if the tag is not valid. The payload is not read.
pub(super) fn mem_variant_v2(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    place: MemPlace,
) -> Result<Option<usize>, FaultDetail> {
    let lay = layout_of_ty(ty, true)
        .ok_or_else(|| FaultDetail::unsupported("enum has no Profile v2 layout"))?;
    decode_variant(endian, ty, &mem.read_bytes(place, lay.size, lay.align_log2)?)
}

/// The memory behind the pointer of a destination. The pointer must be valid
/// for its whole pointee, as for a store.
pub(super) fn deref_dest_place_v2(
    mem: &MemoryState,
    dest: &PlaceDestV2,
) -> Result<MemPlace, FaultDetail> {
    let (lay, ptr, sub_off) = match dest {
        PlaceDestV2::DerefSlice { alloc_id, offset, .. } => {
            return Ok(MemPlace { alloc_id: *alloc_id, offset: *offset });
        }
        PlaceDestV2::Deref { lay, pv, .. } => (lay, pv, 0),
        PlaceDestV2::DerefProjected { pt_lay, sub_off, pv, .. } => (pt_lay, pv, *sub_off),
        _ => return Err(FaultDetail::unsupported("destination is not behind a pointer")),
    };
    let alloc_id = ptr.alloc_id.ok_or_else(|| {
        FaultDetail::undefined_classified(
            UbClass::NullOrNoProvPtrAccess,
            "access through a provenance-free pointer",
        )
    })?;
    let base = MemPlace { alloc_id, offset: ptr.offset_bytes };
    mem.read_bytes(base, lay.size, lay.align_log2)?;
    project_place_v2(base, sub_off)
}

/// The value of an enum local that is not in memory and of which
/// `SetDiscriminant` sets the whole value, if it is one of those.
fn payload_free_variant(ty: &Ty, variant: usize) -> Option<Val> {
    match (ty, variant) {
        (Ty::Option { elem }, 0) if matches!(elem.as_ref(), Ty::Ref { .. }) => {
            Some(Val::OptionVal(None))
        }
        (Ty::Enum(ety), _) if enum_admitted(ety) && variant < ety.discriminants.len() => {
            Some(Val::EnumVal { ty: ety.clone(), variant })
        }
        (Ty::Ordering, 0) => Some(Val::Ordering(OrderingVal::Less)),
        (Ty::Ordering, 1) => Some(Val::Ordering(OrderingVal::Equal)),
        (Ty::Ordering, 2) => Some(Val::Ordering(OrderingVal::Greater)),
        _ => None,
    }
}

/// Make the enum in `place` hold variant `variant`, whose payload the program
/// has written or writes next.
pub(super) fn set_discriminant_v2(
    body_locals: &[Ty],
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    place: &Place,
    variant: usize,
    endian: TargetEndian,
) -> Result<(), FaultDetail> {
    let ty = place_static_ty_v2(body_locals, place.local, &place.projection)
        .ok_or_else(|| FaultDetail::unsupported("SetDiscriminant place has no static type"))?;
    if place.projection.is_empty() {
        match locals.get_mut(place.local as usize) {
            Some(LocalSlot::Immediate { val }) => {
                if let Some(new) = payload_free_variant(&ty, variant) {
                    *val = Some(new);
                    moved.clear_local(place.local);
                    return Ok(());
                }
                // A reference in an `Option` holds the tag itself.
                if matches!(&ty, Ty::Option { elem } if matches!(**elem, Ty::Ref { .. })) {
                    return match val {
                        Some(Val::OptionVal(Some(_))) if variant == 1 => Ok(()),
                        _ => Err(FaultDetail::undefined("SetDiscriminant to an absent payload")),
                    };
                }
            }
            Some(LocalSlot::Indirect { .. }) => {}
            Some(LocalSlot::Dead) => {
                return Err(FaultDetail::undefined_classified(
                    UbClass::DeadLocalAccess,
                    "SetDiscriminant of a dead local",
                ));
            }
            _ => return Err(FaultDetail::unsupported("SetDiscriminant of a partly moved local")),
        }
    }
    let tag = variant_tag(endian, &ty, variant)?;
    if matches!(tag, VariantTag::Implied) {
        return Ok(());
    }
    let leaf = if let [ProjectionElem::Deref, ..] = place.projection.as_slice() {
        let view = moved.as_view();
        let dest = resolve_place_dest_v2(
            body_locals,
            locals,
            view,
            mem,
            place.local,
            &place.projection,
            &ty,
            endian,
        )?;
        deref_dest_place_v2(mem, &dest)?
    } else {
        let (_, ptr) = projected_local_addr_v2(
            body_locals,
            locals,
            moved,
            mem,
            place.local,
            &place.projection,
            endian,
        )?;
        let alloc_id = ptr.alloc_id.expect("a local's stack place has provenance");
        MemPlace { alloc_id, offset: ptr.offset_bytes }
    };
    let lay = layout_of_ty(&ty, true)
        .ok_or_else(|| FaultDetail::unsupported("enum has no Profile v2 layout"))?;
    let old = mem.read_bytes(leaf, lay.size, lay.align_log2)?;
    match tag {
        VariantTag::Implied => Ok(()),
        VariantTag::Stored { offset, bytes } => {
            let tag_place = project_place_v2(leaf, offset as u64)?;
            mem.write_bytes(tag_place, 0, &bytes)?;
            moved.clear_bytes_span(tag_place, bytes.len() as u64);
            Ok(())
        }
        VariantTag::Untagged if decode_variant(endian, &ty, &old)? == Some(variant) => Ok(()),
        VariantTag::Untagged => Err(FaultDetail::undefined(
            "SetDiscriminant to an untagged variant that the payload does not encode",
        )),
    }
}
