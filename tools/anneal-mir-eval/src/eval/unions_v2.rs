// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Places that go into a union in a local that is not in memory, mirroring
//! `splitAtUnionV2`, `unionPlaceV2`, and `readUnionPartV2` in
//! `Trusted.MirSemantics.Step.PlacesV2`, and `readUnionDiscriminantV2` in
//! `Trusted.MirSemantics.Step.RvaluesV2`.
//!
//! A union field without a valid value does not make a place inside it
//! undefined, because Rust reads only the bytes of the place. So these
//! functions read the place as it is in memory.

use alloc::{collections::BTreeSet, vec};

use super::{
    MoveView, ReadSlotVal, downcast_v2::project_memory_place_v2, enums_v2::mem_discriminant_v2,
    project_val_field_v2,
};
use crate::{
    ir::{Mutability, ProjectionElem, Ty},
    memory::{Allocation, MemPlace, MemoryState, TargetEndian, layout_of_ty, load_indirect},
    value::{FaultDetail, FaultKind, UbClass, Val, has_provenance},
};

/// A place in memory that holds only the union the place goes into.
struct UnionPlace {
    mem: MemoryState,
    ty: Ty,
    place: MemPlace,
}

/// Split the place `projs` of a value of type `ty` at the first union that it
/// goes into, or return `None` if it goes into no union. Only the types decide.
fn split_at_union_v2<'a>(
    mut ty: &'a Ty,
    projs: &'a [ProjectionElem],
) -> Option<(&'a [ProjectionElem], &'a [ProjectionElem])> {
    for (at, proj) in projs.iter().enumerate() {
        ty = match (proj, ty) {
            (_, Ty::Union(_)) => return Some(projs.split_at(at)),
            (ProjectionElem::Field { ty, .. }, _) => ty,
            (ProjectionElem::ConstantIndex { .. }, Ty::Array { elem, .. }) => elem,
            // A subslice, or a downcast, which a field follows.
            _ => ty,
        };
    }
    None
}

/// The place `projs` of the value `val` of type `ty` as a place in memory that
/// holds only the first union it goes into. It is `None` if it goes into no
/// union, or if the projections to the union fault.
fn union_place_v2(
    ty: &Ty,
    val: &Val,
    projs: &[ProjectionElem],
    endian: TargetEndian,
) -> Result<Option<UnionPlace>, FaultDetail> {
    let Some((pre, rest)) = split_at_union_v2(ty, projs) else { return Ok(None) };
    let Ok((union_ty, Val::Bytes(bytes))) = project_val_field_v2(ty, val, pre, endian) else {
        return Ok(None);
    };
    let lay = layout_of_ty(&union_ty, true)
        .filter(|lay| lay.size == bytes.len() as u64 && !has_provenance(&bytes))
        .ok_or_else(|| FaultDetail::unsupported("unmodeled read of a union field"))?;
    let align_log2 = lay.align_log2;
    let mutability = Mutability::Shared;
    let alloc = Allocation { alloc_id: 1, align_log2, mutability, live: true, bytes };
    let mem = MemoryState::new(2, vec![alloc]);
    let (ty, place) = project_memory_place_v2(
        &mem,
        MoveView { locals: &BTreeSet::new(), bytes: &BTreeSet::new() },
        endian,
        &union_ty,
        MemPlace { alloc_id: 1, offset: 0 },
        rest,
    )?;
    Ok(Some(UnionPlace { mem, ty, place }))
}

/// Read the place `projs` of the value `val` of type `ty` if projecting the
/// value faults with `err`.
pub(super) fn read_union_part_v2(
    ty: &Ty,
    val: &Val,
    projs: &[ProjectionElem],
    err: FaultDetail,
    endian: TargetEndian,
) -> Result<(Ty, ReadSlotVal), FaultDetail> {
    if err.kind != FaultKind::Undefined {
        return Err(err);
    }
    let UnionPlace { mem, ty, place } = union_place_v2(ty, val, projs, endian)?.ok_or(err)?;
    let part = match load_indirect(&mem, endian, &ty, place, true) {
        Ok(Some(part)) => ReadSlotVal::Init(part),
        Ok(None) => ReadSlotVal::Uninit(UbClass::UninitMemoryRead),
        Err(FaultDetail { kind: FaultKind::Undefined, .. }) => {
            ReadSlotVal::Uninit(UbClass::InvalidMemoryValue)
        }
        Err(err) => return Err(err),
    };
    Ok((ty, part))
}

/// Read the discriminant of the enum at the place `projs` of the value `val` of
/// type `ty`, or return `None` if the place goes into no union. Only the tag is
/// read, because the payload may have no value.
pub(super) fn union_discriminant_v2(
    ty: &Ty,
    val: &Val,
    projs: &[ProjectionElem],
    dst_ty: &Ty,
    endian: TargetEndian,
) -> Result<Option<Val>, FaultDetail> {
    let Some(UnionPlace { mem, ty, place }) = union_place_v2(ty, val, projs, endian)? else {
        return Ok(None);
    };
    let class = UbClass::UninitMemoryRead;
    mem_discriminant_v2(&mem, endian, &ty, dst_ty, place, class).map(Some)
}
