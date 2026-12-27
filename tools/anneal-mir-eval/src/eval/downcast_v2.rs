// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Places in memory that go through a variant of an enum (`Downcast`),
//! mirroring `projectMemoryPlaceV2` in `Trusted.MirSemantics.Step.PlacesV2`
//! and the borrow rules in `Trusted.MirSemantics.Step.RvaluesV2`.

use alloc::{vec, vec::Vec};

use super::{
    enums_v2::mem_variant_v2, project_memory_layout_v2, project_place_v2, step_projected_ty_v2,
};
use crate::{
    ir::{AdtEnumLayout, AdtTagEncoding, IntWidth, ProjectionElem, StructTy, Ty},
    memory::{MemPlace, MemoryState, TargetEndian, VEC_CAP_OFFSET_V2, layout_of_ty, load_indirect},
    target::TargetLayout,
    value::{FaultDetail, FaultKind, Val, is_data_ty_v2, is_option_payload_supported_v2, unfolded},
};

pub(super) fn projs_have_downcast(projs: &[ProjectionElem]) -> bool {
    projs.iter().any(|elem| matches!(elem, ProjectionElem::Downcast { .. }))
}

/// Resolve the projections `projs` of the place of type `base_ty` at `base`,
/// returning the type and the place of the leaf
/// (`Trusted.MirSemantics.projectMemoryPlaceV2`).
///
/// [`project_memory_layout_v2`] has no `Downcast`, because whether the payload
/// exists depends on the value: the whole enum is read first. If an enum of
/// plain data has no valid value as a whole, its tag decides
/// (`Trusted.MirSemantics.loadVariantV2`), because one field of the payload can
/// be read when another has no value. Rust itself reads no tag when it projects
/// a place. So it may define a place in a variant that the enum does not hold,
/// and such a place is unsupported.
pub(super) fn project_memory_place_v2(
    mem: &MemoryState,
    endian: TargetEndian,
    base_ty: &Ty,
    base: MemPlace,
    projs: &[ProjectionElem],
) -> Result<(Ty, MemPlace), FaultDetail> {
    let (mut ty, mut place, mut rest) = (base_ty.clone(), base, projs);
    while let Some(at) = rest.iter().position(|e| matches!(e, ProjectionElem::Downcast { .. })) {
        let (before, downcast) = rest.split_at(at);
        let [
            ProjectionElem::Downcast { variant_idx },
            ProjectionElem::Field { field_idx, ty: f_ty },
            tail @ ..,
        ] = downcast
        else {
            return Err(FaultDetail::unsupported(
                "Downcast must be followed by a field of the variant",
            ));
        };
        let (enum_ty, off) = project_memory_layout_v2(&ty, before)?;
        let enum_place = project_place_v2(place, off)?;
        let load = || load_indirect(mem, endian, &enum_ty, enum_place, true);
        let other_variant =
            || FaultDetail::unsupported("Downcast of an enum that does not hold the variant");
        match unfolded(&enum_ty).as_ref() {
            Ty::Option { elem } => {
                if *variant_idx != 1 || *field_idx != 0 || !elem.structural_eq(f_ty) {
                    return Err(FaultDetail::unsupported(
                        "Option payload projection type mismatch",
                    ));
                }
                let Some(some_off) = option_some_offset_v2(elem) else {
                    return Err(FaultDetail::unsupported(
                        "Option payload has no place in Profile v2 memory",
                    ));
                };
                match load()? {
                    Some(Val::OptionVal(Some(_))) => {}
                    Some(Val::OptionVal(None)) | None => return Err(other_variant()),
                    Some(_) => {
                        return Err(FaultDetail::unsupported("Downcast of an unmodeled value"));
                    }
                }
                let payload_ty = elem.as_ref().clone();
                (ty, place, rest) = (payload_ty, project_place_v2(enum_place, some_off)?, tail);
            }
            Ty::AdtEnum(aty) => {
                let Some(payload_ty) = aty.variants.get(*variant_idx as usize).cloned() else {
                    return Err(FaultDetail::unsupported("Downcast variant out of bounds"));
                };
                let is_active = |variant: usize| variant as u64 == *variant_idx;
                match load() {
                    Ok(Some(Val::AdtVal { variant, .. })) if is_active(variant) => {}
                    Ok(Some(Val::AdtVal { .. })) => return Err(other_variant()),
                    Ok(Some(_)) => {
                        return Err(FaultDetail::unsupported("Downcast of an unmodeled value"));
                    }
                    Ok(None) | Err(FaultDetail { kind: FaultKind::Undefined, .. })
                        if is_data_ty_v2(&enum_ty) =>
                    {
                        let tag = mem_variant_v2(mem, endian, &enum_ty, enum_place);
                        if !matches!(tag, Ok(Some(variant)) if is_active(variant)) {
                            return Err(other_variant());
                        }
                    }
                    Ok(None) => return Err(other_variant()),
                    Err(err) => return Err(err),
                }
                // The payload struct starts where the enum does, and its
                // fields are at their offsets in the enum.
                (ty, place, rest) = (payload_ty, enum_place, &downcast[1..]);
            }
            _ => {
                return Err(FaultDetail::unsupported("Downcast of a place that is not an enum"));
            }
        }
    }
    let (leaf_ty, off) = project_memory_layout_v2(&ty, rest)?;
    Ok((leaf_ty, project_place_v2(place, off)?))
}

/// Byte offset of the `Some` payload of an `Option<inner>` in memory
/// (`Trusted.MirSemantics.optionPayloadOffsetV2`). A pointer that is never
/// null, a `Vec`, and a `bool` hold the tag themselves. Any other payload
/// follows the tag.
fn option_some_offset_v2(inner: &Ty) -> Option<u64> {
    match inner {
        Ty::Ref { .. } | Ty::Box { .. } | Ty::Bool => Some(0),
        Ty::Vec { elem } => (layout_of_ty(elem, true)?.size != 0).then_some(0),
        _ if is_option_payload_supported_v2(inner) => {
            Some(1 << layout_of_ty(inner, true)?.align_log2)
        }
        _ => None,
    }
}

/// Whether `projs` downcasts anything but an `Option`, or a type that this
/// static walk loses track of. `&raw mut` refuses such a place
/// (`Trusted.MirSemantics.projsDowncastNonOptionV2`).
pub(super) fn projs_downcast_non_option_v2(ty: &Ty, projs: &[ProjectionElem]) -> bool {
    match projs {
        [] => false,
        [ProjectionElem::Downcast { .. }, rest @ ..] => match ty {
            Ty::Option { .. } => projs_downcast_non_option_v2(ty, rest),
            _ => true,
        },
        [elem, rest @ ..] => match step_ty(ty, elem) {
            Some(next) => projs_downcast_non_option_v2(&next, rest),
            None => projs_have_downcast(rest),
        },
    }
}

/// Whether a store through a mutable reference to the place `projs` of a `ty`
/// could change which variant some payload enum on the way holds, or this
/// static walk loses track of the type. `&mut` refuses such a place
/// (`Trusted.MirSemantics.projsDowncastMutUnsafeV2`).
pub(super) fn projs_downcast_mut_unsafe_v2(ty: &Ty, projs: &[ProjectionElem]) -> bool {
    match projs {
        [] => false,
        [
            ProjectionElem::Downcast { variant_idx },
            ProjectionElem::Field { field_idx, ty: f_ty },
            rest @ ..,
        ] => {
            let keeps_variant = match ty {
                Ty::Option { .. } => true,
                Ty::AdtEnum(aty) => match aty.variants.get(*variant_idx as usize) {
                    Some(Ty::Struct(payload)) => {
                        field_keeps_variant(&aty.layout, *variant_idx, payload, *field_idx, f_ty)
                    }
                    _ => false,
                },
                _ => false,
            };
            !keeps_variant || projs_downcast_mut_unsafe_v2(f_ty, rest)
        }
        [ProjectionElem::Downcast { .. }, rest @ ..] => match ty {
            Ty::Option { .. } => projs_downcast_mut_unsafe_v2(ty, rest),
            _ => true,
        },
        [elem, rest @ ..] => match step_ty(ty, elem) {
            Some(next) => projs_downcast_mut_unsafe_v2(&next, rest),
            None => projs_have_downcast(rest),
        },
    }
}

/// Static type of the place that `elem`, which is not a `Downcast`, selects in
/// a `ty`.
fn step_ty(ty: &Ty, elem: &ProjectionElem) -> Option<Ty> {
    match (elem, ty) {
        (ProjectionElem::Field { ty: f_ty, .. }, _) => Some(f_ty.clone()),
        (
            ProjectionElem::Deref,
            Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. } | Ty::Box { pointee },
        ) => Some(pointee.as_ref().clone()),
        (
            ProjectionElem::Index { .. } | ProjectionElem::ConstantIndex { .. },
            Ty::Array { elem, .. } | Ty::Slice { elem },
        ) => Some(elem.as_ref().clone()),
        (ProjectionElem::Subslice { .. }, Ty::Slice { .. }) => Some(ty.clone()),
        (ProjectionElem::Subslice { .. }, Ty::Array { .. }) => {
            step_projected_ty_v2(ty, core::slice::from_ref(elem))
        }
        _ => None,
    }
}

/// Whether no store of a valid `f_ty` to field `field_idx` of `payload`, the
/// payload of variant `variant` of an enum with layout `l`, changes which
/// variant the enum holds.
///
/// The field of a tagged variant must lie outside the tag
/// (`Trusted.MirSemantics.adtDirectFieldOffTagV2`). The untagged variant of a
/// niche enum has no tag of its own, so its field may also contain the whole
/// tag, provided that every value that the field can hold there still decodes
/// as the untagged variant (`Trusted.MirSemantics.adtNicheFieldUntaggedV2`).
fn field_keeps_variant(
    l: &AdtEnumLayout,
    variant: u64,
    payload: &StructTy,
    field_idx: u32,
    f_ty: &Ty,
) -> bool {
    let idx = field_idx as usize;
    let (Some(&off), Some(field)) =
        (payload.layout.field_offsets.get(idx), payload.fields.get(idx))
    else {
        return false;
    };
    let Some(lay) = layout_of_ty(f_ty, true).filter(|_| field.structural_eq(f_ty)) else {
        return false;
    };
    let (tag_off, tag_size) = (l.tag_offset as u64, l.tag.width.byte_size() as u64);
    let off = off as u64;
    let Some(end) = off.checked_add(lay.size) else { return false };
    let tag_end = tag_off + tag_size;
    let off_tag = lay.size == 0 || end <= tag_off || tag_end <= off;
    match l.encoding {
        AdtTagEncoding::Direct => off_tag,
        AdtTagEncoding::Niche { untagged, first, last, start } => {
            if variant != u64::from(untagged) || last < first {
                return false;
            }
            // A valid reference is never null, and null is the one niche.
            let word = TargetLayout::current().words(1).size;
            let null_niche_ref = matches!(f_ty, Ty::Ref { pointee, .. } if !pointee.is_unsized())
                && (off, lay.size, tag_size) == (tag_off, word, word)
                && l.tag.width == IntWidth::Isize
                && start == 0
                && first == last;
            off_tag
                || null_niche_ref
                || off <= tag_off
                    && tag_end <= end
                    && scalar_ranges(f_ty, tag_off - off, tag_size).is_some_and(|ranges| {
                        ranges.iter().all(|r| range_is_untagged(l, last - first, start, *r))
                    })
        }
        AdtTagEncoding::Empty | AdtTagEncoding::Single => false,
    }
}

/// The values, as closed ranges of unsigned integers, that the `width` bytes at
/// `off` hold in the encodings of the valid values of `ty`, or `None` when they
/// are not one whole scalar of a modeled kind
/// (`Trusted.MirSemantics.nicheScalarRangesV2`).
fn scalar_ranges(ty: &Ty, off: u64, width: u64) -> Option<Vec<(u128, u128)>> {
    match ty {
        Ty::Bool => (off == 0 && width == 1).then(|| vec![(0, 1)]),
        // The data pointer, which comes first, is not null.
        Ty::Ref { .. } => (off == 0 && width == TargetLayout::current().words(1).size)
            .then(|| vec![(1, IntWidth::Isize.mask())]),
        // The tag of a directly tagged `Option`.
        Ty::Option { elem } if matches!(**elem, Ty::Int(_)) => {
            let tag_size = 1u64 << layout_of_ty(elem, true)?.align_log2;
            (off == 0 && width == tag_size).then(|| vec![(0, 1)])
        }
        Ty::Vec { .. } => {
            let target = TargetLayout::current();
            (off == VEC_CAP_OFFSET_V2 as u64 && width == target.words(1).size)
                .then(|| vec![(0, u128::from(target.isize_max_bytes() - 1))])
        }
        Ty::AdtEnum(ty) => {
            let [Ty::Struct(empty), payload] = ty.variants.as_slice() else { return None };
            let AdtTagEncoding::Niche { untagged: 1, first: 0, last: 0, start } =
                ty.layout.encoding
            else {
                return None;
            };
            if !empty.fields.is_empty()
                || off != ty.layout.tag_offset as u64
                || width != ty.layout.tag.width.byte_size() as u64
            {
                return None;
            }
            let mut ranges = scalar_ranges(payload, off, width)?;
            ranges.push((start, start));
            Some(ranges)
        }
        Ty::Struct(sty) => {
            for (&start, field) in sty.layout.field_offsets.iter().zip(&sty.fields) {
                let (start, end) =
                    (start as u64, (start as u64).checked_add(layout_of_ty(field, true)?.size)?);
                if start <= off && off + width <= end {
                    return scalar_ranges(field, off - start, width);
                }
                if off + width > start && end > off {
                    return None;
                }
            }
            None
        }
        _ => None,
    }
}

/// Whether every tag in the closed range `(lo, hi)` decodes as the untagged
/// variant of an enum with layout `l`, whose niche values are the `niches + 1`
/// ones from `start`: it is none of those, but inside the valid range of the
/// tag (`Trusted.MirSemantics.nicheRangesUntaggedV2`).
fn range_is_untagged(l: &AdtEnumLayout, niches: u32, start: u128, (lo, hi): (u128, u128)) -> bool {
    let mask = l.tag.width.mask();
    let (valid_start, valid_end) = (l.tag_valid_start, l.tag_valid_end);
    // Distance from `from` up to `tag`, wrapping at the width of the tag.
    let rel = |from: u128, tag: u128| tag.wrapping_sub(from) & mask;
    let Some(len) = hi.checked_sub(lo) else { return false };
    [hi, start, valid_start, valid_end].iter().all(|&x| x <= mask)
        && u128::from(niches) < rel(start, lo)
        && rel(start, lo).checked_add(len).is_some_and(|last| last <= mask)
        && rel(valid_start, lo)
            .checked_add(len)
            .is_some_and(|last| last <= rel(valid_start, valid_end))
}
