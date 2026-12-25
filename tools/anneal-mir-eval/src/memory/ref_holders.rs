// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Checks that follow the references stored in a place
//! ([`is_ref_place_ty_v2`]) when a reference to the place is checked, aligned
//! with `Trusted.MirSemantics.Bytes` and, for the end of a call,
//! `Trusted.MirSemantics.Boundary`.

use alloc::vec::Vec;

use super::{
    CallerMemory, MemoryState, NO_POINTEE_LAYOUT_MSG, RefCheck, TargetEndian, decode_val,
    heap::Owned, is_evaluator_limit, layout_of_ty, slice_from_raw_parts_check,
};
use crate::{
    eval::TerminalOut,
    ir::{Mutability, StructTy, Ty},
    value::{
        AllocByte, FaultDetail, FaultKind, PtrVal, Val, has_ptr_or_ref_leaf_v2,
        has_ref_to_holder_v2, is_iterator_ty_v2, is_ref_place_ty_v2, is_slice_iterator_state,
        needs_ref_holder_v2, stores_refs_v2,
    },
};

impl RefCheck<'_> {
    /// Check a reference to a place of type `pointee` that holds references:
    /// the place itself, and every reference stored there at its own mutability
    /// (`refHolderValidV2`). Only a reference that is not valid as a place is
    /// undefined behavior.
    pub(super) fn holder(&mut self, pointee: &Ty, ptr: PtrVal) -> Result<(), FaultDetail> {
        let held = self.held(pointee, ptr)?;
        self.outer.extend(ptr.alloc_id.map(Owned::Alloc));
        self.data(pointee, &held).map_err(|err| FaultDetail::unsupported(err.reason))
    }

    /// The value in the place of type `ty` that `ptr` points to
    /// (`loadRefHolderV2`).
    fn held(&self, ty: &Ty, ptr: PtrVal) -> Result<Val, FaultDetail> {
        let lay = layout_of_ty(ty, true)
            .ok_or_else(|| FaultDetail::unsupported(NO_POINTEE_LAYOUT_MSG))?;
        decode_val(self.endian, ty, self.place_bytes(lay, ptr)?, true)?.ok_or_else(|| {
            FaultDetail::unsupported(
                "reference points to a place whose references are uninitialized or invalid",
            )
        })
    }

    /// Check every reference in a value of reference data (`refDataValidV2`).
    fn data(&self, ty: &Ty, val: &Val) -> Result<(), FaultDetail> {
        match (ty, val) {
            (Ty::Ref { mutability, pointee }, val) => {
                let mut inner = RefCheck::new(self.mem, self.endian, *mutability);
                inner.outer.clone_from(&self.outer);
                match (pointee.as_ref(), val) {
                    (Ty::Slice { elem }, Val::SlicePtr { ptr, len }) => {
                        inner.slice(elem, *ptr, *len)
                    }
                    (Ty::Str, Val::SlicePtr { ptr, len }) => {
                        slice_from_raw_parts_check(inner.mem, inner.is_mut, 1, 0, *ptr, *len)
                            .map(|_| ())
                    }
                    (pt, Val::Ptr(ptr)) if is_ref_place_ty_v2(pt) || is_iterator_ty_v2(pt) => {
                        inner.holder(pt, *ptr)
                    }
                    (pt, Val::Ptr(ptr)) => inner.thin(pt, *ptr),
                    _ => Err(FaultDetail::unsupported("malformed reference behind a reference")),
                }
            }
            (Ty::Option { .. }, Val::OptionVal(None)) => Ok(()),
            (Ty::Option { elem }, Val::OptionVal(Some(inner))) => self.data(elem, inner),
            (Ty::Struct(StructTy { fields, .. }), Val::Tuple(vals)) => {
                fields.iter().zip(vals).try_for_each(|(t, v)| self.data(t, v))
            }
            (Ty::AdtEnum(aty), Val::AdtVal { variant, payload }) => {
                let vty = aty.variants.get(*variant).ok_or_else(|| {
                    FaultDetail::unsupported("payload enum value without a variant")
                })?;
                self.data(vty, payload)
            }
            _ if has_ptr_or_ref_leaf_v2(ty) => {
                Err(FaultDetail::unsupported("unsupported value behind a reference"))
            }
            _ => Ok(()),
        }
    }
}

/// `err`, which says why values of the types `tys` are not valid or overlap,
/// with the kind of fault that a step has then (`refsFaultV2`).
pub(crate) fn refs_fault(tys: &[Ty], err: FaultDetail) -> FaultDetail {
    if is_evaluator_limit(&err) {
        err
    } else if tys.iter().any(|ty| has_ref_to_holder_v2(ty) && needs_ref_holder_v2(ty)) {
        FaultDetail::unsupported(err.reason)
    } else if err.kind == FaultKind::Undefined {
        err
    } else {
        FaultDetail::undefined(err.reason)
    }
}

/// Check the slices of the slice iterator behind the reference `val`, whose
/// place [`super::ref_valid_in_mem`] has checked. A reference to anything else
/// passes.
pub(super) fn iterator_slices_valid(
    mem: &MemoryState,
    endian: TargetEndian,
    ref_ty: &Ty,
    val: &Val,
) -> Result<(), FaultDetail> {
    match ref_ty {
        Ty::Ref { mutability, pointee } if is_slice_iterator_state(pointee) => {
            RefCheck::new(mem, endian, *mutability).data(ref_ty, val)
        }
        _ => Ok(()),
    }
}

/// The value in the place of type `ty` that a valid reference `ptr` points to.
pub(super) fn load_ref_holder(
    mem: &MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    ptr: PtrVal,
) -> Result<Val, FaultDetail> {
    RefCheck::new(mem, endian, Mutability::Shared).held(ty, ptr)
}

/// Whether the caller of a function with parameters of types `param_tys` can go
/// on safely after a call that ended with `out`: it can use every pointer that
/// the call wrote in its memory, which was `before` on entry. This is
/// `Trusted.MirSemantics.leavesCallerSafeV2`, which `LeavesCallersSafeV2` asks
/// of every function with a parameter through which it can store a reference.
pub(crate) fn leaves_caller_safe(
    param_tys: &[Ty],
    before: &CallerMemory,
    out: &TerminalOut,
) -> bool {
    if !param_tys.iter().any(stores_refs_v2) {
        return true;
    }
    let (TerminalOut::Returned { caller_mem: after, .. }
    | TerminalOut::Unwound { caller_mem: after }) = out;
    let find =
        |mem: &CallerMemory, aid| mem.allocations.iter().find(|a| a.alloc_id == aid).cloned();
    // No allocation has the id 0, which marks function pointers and vtables.
    let is_usable = |aid| aid == 0 || find(after, aid).is_some_and(|a| a.live);
    after.allocations.iter().filter(|a| a.live).all(|a| {
        let old = find(before, a.alloc_id).map_or_else(Vec::new, |old| old.bytes);
        a.bytes.iter().enumerate().all(|(i, byte)| match byte {
            AllocByte::Init { prov: Some(aid), .. } => is_usable(*aid) || old.get(i) == Some(byte),
            _ => true,
        })
    })
}
