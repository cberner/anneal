// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The `Drop` terminator of Profile v2, matching `evalTerminatorV2`'s `.drop`
//! arm and `dropProjectedV2` in `Trusted.MirSemantics.Step.CallsTermV2`.

use super::{
    LocalSlot, MoveTracker, ReadSlotVal, deinit_indirect_tracked, downcast_v2::projs_have_downcast,
    enums_v2::deref_dest_place_v2, place_static_ty_v2, projected_local_addr_v2, read_place_v2,
    resolve_place_dest_v2,
};
use crate::{
    ir::{Mutability, Place, ProjectionElem, Ty},
    memory::{MemPlace, MemoryState, TargetEndian, drop_value, load_indirect},
    value::{FaultDetail, UbClass, is_supported_v2_local_ty, needs_drop_v2},
};

/// Check that a `Drop` of part of a local has work to do. Drop elaboration
/// leaves no other.
fn check_leaf_ty(ty: &Ty) -> Result<(), FaultDetail> {
    if is_supported_v2_local_ty(ty) && needs_drop_v2(ty) {
        Ok(())
    } else {
        Err(FaultDetail::unsupported("drop of a field that has no modeled drop glue"))
    }
}

fn uninit_drop() -> FaultDetail {
    FaultDetail::unsupported("drop of an uninitialized value")
}

/// Drop the value in `place` and leave the place uninitialized.
pub(super) fn drop_place_v2(
    body_locals: &[Ty],
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    place: &Place,
    endian: TargetEndian,
) -> Result<(), FaultDetail> {
    let slot = locals.get(place.local as usize);
    let in_slots = match (body_locals.get(place.local as usize), slot, &*place.projection) {
        (Some(ty), Some(LocalSlot::Immediate { .. } | LocalSlot::Indirect { .. }), []) => {
            if !is_supported_v2_local_ty(ty)
                && !crate::value::is_vec_cursor(ty)
                && !crate::value::is_borrowing_vec(ty)
                && !crate::value::is_service_buffer(ty)
            {
                return Err(FaultDetail::unsupported("drop of a local of an unmodeled type"));
            }
            true
        }
        (_, _, []) => {
            return Err(FaultDetail::unsupported("drop of a dead or partly moved local"));
        }
        (
            Some(Ty::Tuple { .. }),
            Some(LocalSlot::Immediate { .. } | LocalSlot::PartialTuple { .. }),
            [ProjectionElem::Field { .. }, ..],
        ) => true,
        _ => false,
    };
    if in_slots {
        let (ty, val) = read_place_v2(
            body_locals,
            locals,
            moved,
            mem,
            true,
            place.local,
            &place.projection,
            endian,
        )?;
        if !place.projection.is_empty() {
            check_leaf_ty(&ty)?;
        }
        return match val {
            _ if !needs_drop_v2(&ty) => Ok(()),
            ReadSlotVal::Init(val) => drop_value(mem, endian, &ty, &val),
            ReadSlotVal::Uninit(_) => Err(uninit_drop()),
        };
    }
    let (leaf_ty, leaf) = if let [ProjectionElem::Deref, ..] = place.projection.as_slice() {
        if !matches!(
            body_locals.get(place.local as usize),
            Some(Ty::Ref { mutability: Mutability::Mut, pointee }) if !pointee.is_unsized()
        ) {
            return Err(FaultDetail::unsupported("drop of a place that is not behind `&mut`"));
        }
        let leaf_ty = place_static_ty_v2(body_locals, place.local, &place.projection)
            .ok_or_else(|| FaultDetail::unsupported("dropped place has no static type"))?;
        let dest = resolve_place_dest_v2(
            body_locals,
            locals,
            moved.as_view(),
            mem,
            place.local,
            &place.projection,
            &leaf_ty,
            endian,
        )?;
        let leaf = deref_dest_place_v2(mem, &dest)?;
        if mem.find(leaf.alloc_id).is_none_or(|alloc| alloc.mutability != Mutability::Mut) {
            return Err(FaultDetail::undefined_classified(
                UbClass::WriteToReadOnlyMemory,
                "drop of a value in read-only memory",
            ));
        }
        (leaf_ty, leaf)
    } else {
        let (leaf_ty, ptr) = projected_local_addr_v2(
            body_locals,
            locals,
            moved,
            mem,
            place.local,
            &place.projection,
            endian,
        )?;
        let alloc_id = ptr.alloc_id.expect("a local's stack place has provenance");
        (leaf_ty, MemPlace { alloc_id, offset: ptr.offset_bytes })
    };
    check_leaf_ty(&leaf_ty)?;
    let val = load_indirect(mem, endian, &leaf_ty, leaf, true)?.ok_or_else(uninit_drop)?;
    drop_value(mem, endian, &leaf_ty, &val)?;
    // The field of a variant may hold the tag of the enum, which a later
    // downcast to drop another field reads.
    if projs_have_downcast(&place.projection) {
        Ok(())
    } else {
        deinit_indirect_tracked(mem, moved, &leaf_ty, leaf, true)
    }
}
