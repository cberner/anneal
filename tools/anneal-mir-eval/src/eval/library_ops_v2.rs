// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `StructuralOp`, matching `Trusted.MirSemantics.StructuralContracts`.

use super::{
    MoveTracker,
    slices_v2::{OpResult, returned, signature_mismatch},
    vec_ops_v2::clone_val,
};
use crate::{
    ir::{Mutability, StructuralOp, Ty},
    memory::{
        MAX_HOST_DECODE_NODES, MemPlace, MemoryState, TargetEndian, decode_val_with_budget,
        load_indirect_with_budget, ref_valid_in_mem,
    },
    value::{FaultDetail, PtrVal, UbClass, Val, is_owned_data_ty_v2},
};

/// The value of type `ty` at the pointer `ptr`, which the caller has checked
/// to be valid. `budget` bounds the size of the values that one operation
/// decodes.
fn load(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    ptr: PtrVal,
    budget: &mut u64,
) -> Result<Val, FaultDetail> {
    match ptr.alloc_id {
        None => decode_val_with_budget(endian, ty, &[], true, budget)?,
        Some(alloc_id) => {
            let place = MemPlace { alloc_id, offset: ptr.offset_bytes };
            load_indirect_with_budget(mem, endian, ty, place, true, budget)?
        }
    }
    .ok_or_else(|| {
        FaultDetail::undefined_classified(
            UbClass::UninitMemoryRead,
            "library call reads uninitialized bytes",
        )
    })
}

/// `execStructuralOpOutcome`.
pub(super) fn exec_structural(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    op: &StructuralOp,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
    endian: TargetEndian,
) -> OpResult {
    let StructuralOp::Clone { ty, copies } = op;
    let [(Ty::Ref { mutability: Mutability::Shared, pointee }, Val::Ptr(p))] = args else {
        return Err(signature_mismatch());
    };
    if !pointee.structural_eq(ty) || !dst_ty.structural_eq(ty) {
        return Err(signature_mismatch());
    }
    let val = read_owned_ref(mem, endian, ty, *p, &mut { MAX_HOST_DECODE_NODES })?;
    returned(clone_val(mem, moved, endian, *copies, ty, &val)?)
}

/// `readOwnedRefV2`.
fn read_owned_ref(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    ptr: PtrVal,
    budget: &mut u64,
) -> Result<Val, FaultDetail> {
    if ty.is_unsized() || !is_owned_data_ty_v2(ty) {
        return Err(signature_mismatch());
    }
    ref_valid_in_mem(mem, endian, Mutability::Shared, ty, &Val::Ptr(ptr))?;
    load(mem, endian, ty, ptr, budget)
}
