// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Overlap check between an assignment's destination and the places that its
//! rvalue copies from, mirroring `checkAssignCopyHazardV2` in
//! `Trusted.MirSemantics.Step.AssignV2`.

use alloc::{collections::BTreeSet, vec, vec::Vec};

use super::{
    LocalSlot, MoveView, PlaceDestV2, constant_index_offset, layout_of_array_elem_v2,
    project_memory_layout_v2, project_memory_place_v2, resolve_index_projs_v2, slice_elem_addr_v2,
    subslice_range, tuple_field_tys,
};
use crate::{
    ir::{AggregateKind, EnumTagRepr, IntWidth, Operand, ProjectionElem, Rvalue, Ty},
    memory::{MemPlace, MemoryState, TargetEndian, int_layout, layout_of_ty, load_indirect},
    target::TargetLayout,
    value::{FaultDetail, UbClass, Val, enum_admitted},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CopyReprV2 {
    Zst { align_log2: u32 },
    Scalar { align_log2: u32 },
    ScalarPair { elem_align_log2: u32 },
    MemoryCopy,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TupleCopyPayloadV2 {
    None,
    OneScalar(u32),
    TwoScalars(u32),
    Memory,
}

/// How the interpreter copies a value of type `ty`, matching
/// `Trusted.MirSemantics.copyReprOfTyV2`.
fn copy_repr_of_ty_v2(ty: &Ty) -> CopyReprV2 {
    let word = TargetLayout::current().pointer_align_log2;
    if let Some(ity) = ty.as_overflow_pair() {
        let a = int_layout(ity.width).align_log2;
        return if a == 0 {
            CopyReprV2::ScalarPair { elem_align_log2: 0 }
        } else {
            CopyReprV2::MemoryCopy
        };
    }
    match ty {
        Ty::Unit | Ty::Never | Ty::FnDef { .. } => CopyReprV2::Zst { align_log2: 0 },
        Ty::Bool | Ty::Ordering => CopyReprV2::Scalar { align_log2: 0 },
        Ty::Int(ity) | Ty::NonZero(ity) => {
            CopyReprV2::Scalar { align_log2: int_layout(ity.width).align_log2 }
        }
        Ty::Char => CopyReprV2::Scalar { align_log2: int_layout(IntWidth::I32).align_log2 },
        Ty::FnPtr { .. } | Ty::DynMetadata { .. } => CopyReprV2::Scalar { align_log2: word },
        Ty::UnsafeCell { inner } | Ty::Atomic { inner } => copy_repr_of_ty_v2(inner),
        Ty::Enum(ety) => {
            if !enum_admitted(ety) {
                CopyReprV2::MemoryCopy
            } else {
                match ety.tag_repr {
                    EnumTagRepr::ZeroSized => CopyReprV2::Zst { align_log2: 0 },
                    EnumTagRepr::Scalar(tag) => {
                        CopyReprV2::Scalar { align_log2: int_layout(tag.width).align_log2 }
                    }
                }
            }
        }
        Ty::RangeTo { elem } | Ty::RangeFrom { elem } if elem.is_usize() => {
            CopyReprV2::Scalar { align_log2: word }
        }
        Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. } | Ty::Box { pointee } => {
            if pointee.is_unsized() {
                CopyReprV2::ScalarPair { elem_align_log2: word }
            } else {
                CopyReprV2::Scalar { align_log2: word }
            }
        }
        Ty::Array { elem, len } => match copy_repr_of_ty_v2(elem) {
            CopyReprV2::Zst { align_log2 } => CopyReprV2::Zst { align_log2 },
            CopyReprV2::Scalar { align_log2 }
            | CopyReprV2::ScalarPair { elem_align_log2: align_log2 } => {
                if *len == 0 {
                    CopyReprV2::Zst { align_log2 }
                } else {
                    CopyReprV2::MemoryCopy
                }
            }
            CopyReprV2::MemoryCopy => {
                if *len == 0 {
                    match layout_of_array_elem_v2(elem) {
                        Some(lay) => CopyReprV2::Zst { align_log2: lay.align_log2 },
                        None => CopyReprV2::MemoryCopy,
                    }
                } else {
                    CopyReprV2::MemoryCopy
                }
            }
        },
        Ty::Tuple { fields } => {
            let mut max_align = 0u32;
            let mut payload = TupleCopyPayloadV2::None;
            for f in fields {
                match copy_repr_of_ty_v2(f) {
                    CopyReprV2::Zst { align_log2 } => {
                        max_align = max_align.max(align_log2);
                    }
                    CopyReprV2::Scalar { align_log2 } => {
                        max_align = max_align.max(align_log2);
                        payload = match payload {
                            TupleCopyPayloadV2::None => TupleCopyPayloadV2::OneScalar(align_log2),
                            TupleCopyPayloadV2::OneScalar(a0) if a0 == align_log2 => {
                                TupleCopyPayloadV2::TwoScalars(a0)
                            }
                            _ => TupleCopyPayloadV2::Memory,
                        };
                    }
                    CopyReprV2::ScalarPair { elem_align_log2 } => {
                        max_align = max_align.max(elem_align_log2);
                        payload = match payload {
                            TupleCopyPayloadV2::None => {
                                TupleCopyPayloadV2::TwoScalars(elem_align_log2)
                            }
                            _ => TupleCopyPayloadV2::Memory,
                        };
                    }
                    CopyReprV2::MemoryCopy => {
                        payload = TupleCopyPayloadV2::Memory;
                    }
                }
            }
            match payload {
                TupleCopyPayloadV2::None => CopyReprV2::Zst { align_log2: max_align },
                TupleCopyPayloadV2::OneScalar(a) => {
                    if max_align <= a {
                        CopyReprV2::Scalar { align_log2: a }
                    } else {
                        CopyReprV2::MemoryCopy
                    }
                }
                TupleCopyPayloadV2::TwoScalars(a) => {
                    if max_align <= a {
                        CopyReprV2::ScalarPair { elem_align_log2: a }
                    } else {
                        CopyReprV2::MemoryCopy
                    }
                }
                TupleCopyPayloadV2::Memory => CopyReprV2::MemoryCopy,
            }
        }
        Ty::Range { elem } if elem.is_usize() => CopyReprV2::ScalarPair { elem_align_log2: word },
        Ty::Struct(_) | Ty::Union(_) | Ty::AdtEnum(_) => match layout_of_array_elem_v2(ty) {
            Some(lay) if lay.size == 0 => CopyReprV2::Zst { align_log2: lay.align_log2 },
            _ => CopyReprV2::MemoryCopy,
        },
        // `Option<T>` stays `MemoryCopy` (the strictest class), matching
        // `copyReprOfTyV2`: a `None` payload is uninit. `Float` is never
        // evaluated, so its scalar class does not matter.
        Ty::OverflowPair(_)
        | Ty::Float { .. }
        | Ty::Simd { .. }
        | Ty::Vec { .. }
        | Ty::RecAdt { .. }
        | Ty::RecSelf { .. }
        | Ty::Option { .. }
        | Ty::Slice { .. }
        | Ty::Str
        | Ty::RangeTo { .. }
        | Ty::RangeFrom { .. }
        | Ty::Range { .. }
        | Ty::FmtFormatter
        | Ty::OpaqueBoxedError
        | Ty::OpaquePanicLocation
        | Ty::OpaqueHandle(_)
        | Ty::DynTrait { .. }
        | Ty::Unsupported => CopyReprV2::MemoryCopy,
    }
}

fn is_memory_copy_repr_ty_v2(ty: &Ty) -> bool {
    matches!(copy_repr_of_ty_v2(ty), CopyReprV2::MemoryCopy)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OverlapReplayKindV2 {
    /// True `BackendRepr::Memory` (always copied via `copy_nonoverlapping` in
    /// Miri).
    AlwaysBackendMemory,
    /// Padded `ScalarPair` (triggers `copy_nonoverlapping` UB in Miri only when
    /// the source place is in memory / indirect, not an immediate local).
    PaddedScalarPair,
    /// Conservative model-only over-approximation (e.g. unmodeled/unknown
    /// types).
    ConservativeModelOnly,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OverlapAbiReprV2 {
    Zst { align_log2: u32 },
    Scalar { align_log2: u32 },
    ScalarPair { a0: u32, a1: u32 },
    Memory { align_log2: u32 },
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TupleOverlapPayloadV2 {
    None,
    OneScalar(u32),
    TwoScalars(u32, u32),
    Memory,
}

fn overlap_abi_repr_v2(ty: &Ty) -> OverlapAbiReprV2 {
    let word = TargetLayout::current().pointer_align_log2;
    match ty {
        Ty::Unit | Ty::Never => OverlapAbiReprV2::Zst { align_log2: 0 },
        Ty::Bool | Ty::Ordering => OverlapAbiReprV2::Scalar { align_log2: 0 },
        Ty::Int(ity) => OverlapAbiReprV2::Scalar { align_log2: int_layout(ity.width).align_log2 },
        Ty::Char => OverlapAbiReprV2::Scalar { align_log2: int_layout(IntWidth::I32).align_log2 },
        Ty::Enum(ety) => {
            if !enum_admitted(ety) {
                OverlapAbiReprV2::Unknown
            } else {
                match ety.tag_repr {
                    EnumTagRepr::ZeroSized => OverlapAbiReprV2::Zst { align_log2: 0 },
                    EnumTagRepr::Scalar(tag) => {
                        OverlapAbiReprV2::Scalar { align_log2: int_layout(tag.width).align_log2 }
                    }
                }
            }
        }
        Ty::RangeTo { elem } | Ty::RangeFrom { elem } if elem.is_usize() => {
            OverlapAbiReprV2::Scalar { align_log2: word }
        }
        Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. } => {
            if pointee.is_unsized() {
                OverlapAbiReprV2::ScalarPair { a0: word, a1: word }
            } else {
                OverlapAbiReprV2::Scalar { align_log2: word }
            }
        }
        Ty::OverflowPair(ity) => {
            OverlapAbiReprV2::ScalarPair { a0: int_layout(ity.width).align_log2, a1: 0 }
        }
        Ty::Array { elem, len } => match overlap_abi_repr_v2(elem) {
            OverlapAbiReprV2::Zst { align_log2 } => OverlapAbiReprV2::Zst { align_log2 },
            OverlapAbiReprV2::Scalar { align_log2 } | OverlapAbiReprV2::Memory { align_log2 } => {
                if *len == 0 {
                    OverlapAbiReprV2::Zst { align_log2 }
                } else {
                    OverlapAbiReprV2::Memory { align_log2 }
                }
            }
            OverlapAbiReprV2::ScalarPair { a0, a1 } => {
                let align_log2 = a0.max(a1);
                if *len == 0 {
                    OverlapAbiReprV2::Zst { align_log2 }
                } else {
                    OverlapAbiReprV2::Memory { align_log2 }
                }
            }
            OverlapAbiReprV2::Unknown => OverlapAbiReprV2::Unknown,
        },
        Ty::Tuple { fields } => {
            let mut max_align = 0u32;
            let mut payload = TupleOverlapPayloadV2::None;
            for f in fields {
                match overlap_abi_repr_v2(f) {
                    OverlapAbiReprV2::Zst { align_log2 } => {
                        max_align = max_align.max(align_log2);
                    }
                    OverlapAbiReprV2::Scalar { align_log2 } => {
                        max_align = max_align.max(align_log2);
                        payload = match payload {
                            TupleOverlapPayloadV2::None => {
                                TupleOverlapPayloadV2::OneScalar(align_log2)
                            }
                            TupleOverlapPayloadV2::OneScalar(a0) => {
                                TupleOverlapPayloadV2::TwoScalars(a0, align_log2)
                            }
                            TupleOverlapPayloadV2::TwoScalars(..)
                            | TupleOverlapPayloadV2::Memory => TupleOverlapPayloadV2::Memory,
                        };
                    }
                    OverlapAbiReprV2::ScalarPair { a0, a1 } => {
                        max_align = max_align.max(a0).max(a1);
                        payload = match payload {
                            TupleOverlapPayloadV2::None => {
                                TupleOverlapPayloadV2::TwoScalars(a0, a1)
                            }
                            TupleOverlapPayloadV2::OneScalar(..)
                            | TupleOverlapPayloadV2::TwoScalars(..)
                            | TupleOverlapPayloadV2::Memory => TupleOverlapPayloadV2::Memory,
                        };
                    }
                    OverlapAbiReprV2::Memory { align_log2 } => {
                        max_align = max_align.max(align_log2);
                        payload = TupleOverlapPayloadV2::Memory;
                    }
                    OverlapAbiReprV2::Unknown => return OverlapAbiReprV2::Unknown,
                }
            }
            match payload {
                TupleOverlapPayloadV2::None => OverlapAbiReprV2::Zst { align_log2: max_align },
                TupleOverlapPayloadV2::OneScalar(a) => {
                    if max_align > a {
                        OverlapAbiReprV2::Memory { align_log2: max_align }
                    } else {
                        OverlapAbiReprV2::Scalar { align_log2: a }
                    }
                }
                TupleOverlapPayloadV2::TwoScalars(a0, a1) => {
                    if max_align > a0.max(a1) {
                        OverlapAbiReprV2::Memory { align_log2: max_align }
                    } else {
                        OverlapAbiReprV2::ScalarPair { a0, a1 }
                    }
                }
                TupleOverlapPayloadV2::Memory => OverlapAbiReprV2::Memory { align_log2: max_align },
            }
        }
        Ty::Struct(_)
        | Ty::NonZero(_)
        | Ty::Float { .. }
        | Ty::Simd { .. }
        | Ty::Vec { .. }
        | Ty::Box { .. }
        | Ty::RecAdt { .. }
        | Ty::RecSelf { .. }
        | Ty::AdtEnum(_)
        | Ty::Slice { .. }
        | Ty::Str
        | Ty::RangeTo { .. }
        | Ty::RangeFrom { .. }
        | Ty::Range { .. }
        | Ty::Option { .. }
        | Ty::OpaqueBoxedError
        | Ty::OpaquePanicLocation
        | Ty::OpaqueHandle(_)
        | Ty::Union(_)
        | Ty::FmtFormatter
        | Ty::FnDef { .. }
        | Ty::FnPtr { .. }
        | Ty::DynTrait { .. }
        | Ty::DynMetadata { .. }
        | Ty::UnsafeCell { .. }
        | Ty::Atomic { .. }
        | Ty::Unsupported => OverlapAbiReprV2::Unknown,
    }
}

fn overlap_replay_kind_v2(ty: &Ty) -> OverlapReplayKindV2 {
    match overlap_abi_repr_v2(ty) {
        OverlapAbiReprV2::Memory { .. } => OverlapReplayKindV2::AlwaysBackendMemory,
        OverlapAbiReprV2::ScalarPair { a0, a1 } if a0 != a1 => {
            OverlapReplayKindV2::PaddedScalarPair
        }
        _ => OverlapReplayKindV2::ConservativeModelOnly,
    }
}

fn overlapping_copy_ub_class_v2(ty: &Ty, src_span: &CopyPlaceSpanV2) -> UbClass {
    match overlap_replay_kind_v2(ty) {
        OverlapReplayKindV2::AlwaysBackendMemory => UbClass::OverlappingMemoryCopy,
        OverlapReplayKindV2::PaddedScalarPair => {
            if matches!(src_span, CopyPlaceSpanV2::MemRange { .. }) {
                UbClass::OverlappingMemoryCopy
            } else {
                UbClass::ConservativeOverlappingAssignCopy
            }
        }
        OverlapReplayKindV2::ConservativeModelOnly => UbClass::ConservativeOverlappingAssignCopy,
    }
}

/// One step into an immediate value (`Trusted.MirSemantics.ImmProjStepV2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ImmStepV2 {
    Field(u32),
    Index(u64),
    Subslice { start: u64, len: u64 },
}

/// Storage read or written by a copy (`Trusted.MirSemantics.CopyPlaceSpanV2`).
#[derive(Clone, Debug, PartialEq, Eq)]
enum CopyPlaceSpanV2 {
    MemRange { alloc_id: u64, offset: u64, size: u64 },
    ImmPath { local_id: u32, steps: Vec<ImmStepV2> },
}

/// Whether one of two paths into the same value may contain the other
/// (`immProjPrefixSymV2`).
fn imm_proj_prefix_sym_v2(a: &[ImmStepV2], b: &[ImmStepV2]) -> bool {
    let within = |start: u64, len: u64, i: u64| len > 0 && start <= i && i - start < len;
    for (x, y) in a.iter().zip(b) {
        match (*x, *y) {
            (ImmStepV2::Field(i), ImmStepV2::Field(j)) if i == j => {}
            (ImmStepV2::Index(i), ImmStepV2::Index(j)) if i == j => {}
            // `immProjPrefixSymV2` does not look past a subslice.
            (
                ImmStepV2::Subslice { start: s1, len: l1 },
                ImmStepV2::Subslice { start: s2, len: l2 },
            ) => {
                return l1 > 0
                    && l2 > 0
                    && s1 < s2.saturating_add(l2)
                    && s2 < s1.saturating_add(l1);
            }
            (ImmStepV2::Subslice { start, len }, ImmStepV2::Index(i))
            | (ImmStepV2::Index(i), ImmStepV2::Subslice { start, len }) => {
                return within(start, len, i);
            }
            _ => return false,
        }
    }
    true
}

fn copy_spans_overlap_v2(a: &CopyPlaceSpanV2, b: &CopyPlaceSpanV2) -> bool {
    match (a, b) {
        (
            CopyPlaceSpanV2::MemRange { alloc_id: a1, offset: o1, size: s1 },
            CopyPlaceSpanV2::MemRange { alloc_id: a2, offset: o2, size: s2 },
        ) => {
            a1 == a2
                && *s1 > 0
                && *s2 > 0
                && u128::from(*o1) < u128::from(*o2) + u128::from(*s2)
                && u128::from(*o2) < u128::from(*o1) + u128::from(*s1)
        }
        (
            CopyPlaceSpanV2::ImmPath { local_id: l1, steps: p1 },
            CopyPlaceSpanV2::ImmPath { local_id: l2, steps: p2 },
        ) => l1 == l2 && imm_proj_prefix_sym_v2(p1, p2),
        _ => false,
    }
}

/// Path of `projs` into an immediate value of type `ty`, matching
/// `Trusted.MirSemantics.normalizeImmProjPathV2`. A path into the payload of an
/// enum stands for the whole enum (`[]`), and one into a union for the whole
/// union, because its fields overlap.
fn normalize_imm_proj_path_v2(ty: &Ty, projs: &[ProjectionElem]) -> Option<Vec<ImmStepV2>> {
    let after = |step: ImmStepV2, ty: &Ty, rest: &[ProjectionElem]| {
        let mut steps = vec![step];
        steps.extend(normalize_imm_proj_path_v2(ty, rest)?);
        Some(steps)
    };
    match projs {
        [] => Some(Vec::new()),
        [ProjectionElem::Field { field_idx, ty: f_ty }, rest @ ..] => {
            let field_ty = match ty {
                Ty::Struct(sty) => sty.fields.get(*field_idx as usize).cloned(),
                Ty::Union(uty) => uty.fields.get(*field_idx as usize).cloned(),
                Ty::RangeTo { elem } | Ty::RangeFrom { elem }
                    if elem.is_usize() && *field_idx == 0 =>
                {
                    Some(elem.as_ref().clone())
                }
                Ty::Range { elem } if elem.is_usize() && *field_idx < 2 => {
                    Some(elem.as_ref().clone())
                }
                other => tuple_field_tys(other)?.get(*field_idx as usize).cloned(),
            }?;
            if !field_ty.structural_eq(f_ty) {
                return None;
            }
            if matches!(ty, Ty::Union(_)) {
                return normalize_imm_proj_path_v2(&field_ty, rest).map(|_| Vec::new());
            }
            after(ImmStepV2::Field(*field_idx), &field_ty, rest)
        }
        [ProjectionElem::Downcast { variant_idx }, rest @ ..] => {
            let [ProjectionElem::Field { field_idx, ty: f_ty }, tail @ ..] = rest else {
                return None;
            };
            match ty {
                Ty::Option { elem } if *variant_idx == 1 && *field_idx == 0 => {
                    if !elem.structural_eq(f_ty) {
                        return None;
                    }
                    after(ImmStepV2::Field(0), elem, tail)
                }
                Ty::AdtEnum(aty) => {
                    let payload = aty.variants.get(*variant_idx as usize)?;
                    normalize_imm_proj_path_v2(payload, rest).map(|_| Vec::new())
                }
                _ => None,
            }
        }
        [ProjectionElem::ConstantIndex { offset, min_length, from_end }, rest @ ..] => {
            let Ty::Array { elem, len } = ty else { return None };
            let idx = constant_index_offset(*len, *offset, *min_length, *from_end).ok()?;
            after(ImmStepV2::Index(idx), elem, rest)
        }
        [ProjectionElem::Subslice { from, to, from_end }, rest @ ..] => {
            let Ty::Array { elem, len } = ty else { return None };
            let (start, sub_len) = subslice_range(*len, *from, *to, *from_end).ok()?;
            let sub_ty = Ty::Array { elem: elem.clone(), len: sub_len };
            let mut steps = normalize_imm_proj_path_v2(&sub_ty, rest)?;
            match steps.first_mut() {
                None => steps.push(ImmStepV2::Subslice { start, len: sub_len }),
                Some(ImmStepV2::Index(i)) => *i = i.checked_add(start)?,
                Some(ImmStepV2::Subslice { start: s, .. }) => *s = s.checked_add(start)?,
                Some(ImmStepV2::Field(_)) => return None,
            }
            Some(steps)
        }
        _ => None,
    }
}

fn mem_range(alloc_id: u64, offset: Option<u64>, ty: &Ty) -> Option<CopyPlaceSpanV2> {
    let size = layout_of_ty(ty, true)?.size;
    Some(CopyPlaceSpanV2::MemRange { alloc_id, offset: offset?, size })
}

/// Storage of an assignment destination (`destCopySpanV2`).
fn dest_copy_span_v2(
    locals: &[LocalSlot],
    dest: &PlaceDestV2,
    dst_ty: &Ty,
) -> Option<CopyPlaceSpanV2> {
    match dest {
        PlaceDestV2::Local(lid) => match locals.get(*lid as usize)? {
            LocalSlot::Indirect { place } => mem_range(place.alloc_id, Some(place.offset), dst_ty),
            LocalSlot::Immediate { .. }
            | LocalSlot::PartialTuple { .. }
            | LocalSlot::MovedEnum { .. } => {
                Some(CopyPlaceSpanV2::ImmPath { local_id: *lid, steps: Vec::new() })
            }
            LocalSlot::Dead => None,
        },
        PlaceDestV2::LocalProj { local_id, base_ty, projs } => {
            match locals.get(*local_id as usize)? {
                LocalSlot::Indirect { place } => {
                    let (_, sub_off) = project_memory_layout_v2(base_ty, projs).ok()?;
                    mem_range(place.alloc_id, place.offset.checked_add(sub_off), dst_ty)
                }
                LocalSlot::Immediate { .. }
                | LocalSlot::PartialTuple { .. }
                | LocalSlot::MovedEnum { .. } => {
                    let steps = normalize_imm_proj_path_v2(base_ty, projs)?;
                    Some(CopyPlaceSpanV2::ImmPath { local_id: *local_id, steps })
                }
                LocalSlot::Dead => None,
            }
        }
        PlaceDestV2::IndirectProj { leaf_ty, place } => {
            mem_range(place.alloc_id, Some(place.offset), leaf_ty)
        }
        PlaceDestV2::Deref { lay, pv, .. } => pv.alloc_id.map(|alloc_id| {
            CopyPlaceSpanV2::MemRange { alloc_id, offset: pv.offset_bytes, size: lay.size }
        }),
        PlaceDestV2::DerefProjected { leaf_ty, sub_off, pv, .. } => {
            mem_range(pv.alloc_id?, pv.offset_bytes.checked_add(*sub_off), leaf_ty)
        }
        PlaceDestV2::DerefSlice { leaf_ty, alloc_id, offset } => {
            mem_range(*alloc_id, Some(*offset), leaf_ty)
        }
    }
}

/// Storage of field or element `idx` of an aggregate destination
/// (`destAggregateSubSpanV2`).
fn dest_aggregate_sub_span_v2(
    base: &CopyPlaceSpanV2,
    agg_ty: &Ty,
    elem_ty: &Ty,
    is_array: bool,
    idx: usize,
) -> Option<CopyPlaceSpanV2> {
    match base {
        CopyPlaceSpanV2::ImmPath { local_id, steps } => {
            let mut steps = steps.clone();
            match steps.last_mut() {
                // Element `idx` of `x[start..]` is `x[start + idx]`.
                Some(last @ ImmStepV2::Subslice { .. }) if is_array => {
                    let ImmStepV2::Subslice { start, .. } = *last else { return None };
                    *last = ImmStepV2::Index(start.checked_add(idx as u64)?);
                }
                _ if is_array => steps.push(ImmStepV2::Index(idx as u64)),
                _ => steps.push(ImmStepV2::Field(u32::try_from(idx).ok()?)),
            }
            Some(CopyPlaceSpanV2::ImmPath { local_id: *local_id, steps })
        }
        CopyPlaceSpanV2::MemRange { alloc_id, offset, .. } => {
            let (sub_off, size) = if is_array {
                let size = layout_of_ty(elem_ty, true)?.size;
                (size.checked_mul(idx as u64)?, size)
            } else {
                let int_size = int_layout(agg_ty.as_overflow_pair()?.width).size;
                match idx {
                    0 => (0, int_size),
                    1 => (int_size, 1),
                    _ => return None,
                }
            };
            Some(CopyPlaceSpanV2::MemRange {
                alloc_id: *alloc_id,
                offset: offset.checked_add(sub_off)?,
                size,
            })
        }
    }
}

/// Pre-step state against which copy spans are resolved.
#[derive(Clone, Copy)]
struct CopyCtx<'a> {
    body_locals: &'a [Ty],
    locals: &'a [LocalSlot],
    mem: &'a MemoryState,
    endian: TargetEndian,
}

impl CopyCtx<'_> {
    fn resolve_index_projs(&self, projs: &[ProjectionElem]) -> Option<Vec<ProjectionElem>> {
        // The move sets only classify faults, which are dropped here.
        let (locals, bytes) = (BTreeSet::new(), BTreeSet::new());
        let moved = MoveView { locals: &locals, bytes: &bytes };
        resolve_index_projs_v2(self.body_locals, self.locals, moved, self.mem, projs, self.endian)
            .ok()
    }

    /// Storage of the leaf that `projs` selects in the place of type `ty` at
    /// `base`.
    fn projected_mem_range(
        &self,
        ty: &Ty,
        base: MemPlace,
        projs: &[ProjectionElem],
    ) -> Option<CopyPlaceSpanV2> {
        let (locals, bytes) = (BTreeSet::new(), BTreeSet::new());
        let moved = MoveView { locals: &locals, bytes: &bytes };
        let (leaf_ty, leaf) =
            project_memory_place_v2(self.mem, moved, self.endian, ty, base, projs).ok()?;
        mem_range(leaf.alloc_id, Some(leaf.offset), &leaf_ty)
    }

    /// Storage of a source place, or `None` when it cannot be resolved
    /// (`srcPlaceCopySpanV2`).
    fn src_place_span(&self, local: u32, projection: &[ProjectionElem]) -> Option<CopyPlaceSpanV2> {
        let base_ty = self.body_locals.get(local as usize)?;
        let slot = self.locals.get(local as usize)?;
        match projection {
            [] => match slot {
                LocalSlot::Indirect { place } => {
                    mem_range(place.alloc_id, Some(place.offset), base_ty)
                }
                LocalSlot::Immediate { .. }
                | LocalSlot::PartialTuple { .. }
                | LocalSlot::MovedEnum { .. } => {
                    Some(CopyPlaceSpanV2::ImmPath { local_id: local, steps: Vec::new() })
                }
                LocalSlot::Dead => None,
            },
            [ProjectionElem::Deref, rest @ ..] => {
                let (Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. }) = base_ty else {
                    return None;
                };
                let ptr_val = match slot {
                    LocalSlot::Immediate { val } => val.clone()?,
                    LocalSlot::Indirect { place } => {
                        load_indirect(self.mem, self.endian, base_ty, *place, true).ok()??
                    }
                    LocalSlot::Dead
                    | LocalSlot::PartialTuple { .. }
                    | LocalSlot::MovedEnum { .. } => return None,
                };
                match (ptr_val, pointee.as_ref()) {
                    (Val::Ptr(pv), pointee) => {
                        let rest = self.resolve_index_projs(rest)?;
                        let base = MemPlace { alloc_id: pv.alloc_id?, offset: pv.offset_bytes };
                        self.projected_mem_range(pointee, base, &rest)
                    }
                    (Val::SlicePtr { ptr, len }, Ty::Slice { elem }) => {
                        let rest = self.resolve_index_projs(rest)?;
                        let (leaf_ty, alloc_id, offset) =
                            slice_elem_addr_v2(self.mem, elem, ptr, len, &rest).ok()?;
                        mem_range(alloc_id, Some(offset), &leaf_ty)
                    }
                    _ => None,
                }
            }
            projs => {
                let projs = self.resolve_index_projs(projs)?;
                match slot {
                    LocalSlot::Indirect { place } => {
                        self.projected_mem_range(base_ty, *place, &projs)
                    }
                    LocalSlot::Immediate { .. }
                    | LocalSlot::PartialTuple { .. }
                    | LocalSlot::MovedEnum { .. } => {
                        let steps = normalize_imm_proj_path_v2(base_ty, &projs)?;
                        Some(CopyPlaceSpanV2::ImmPath { local_id: local, steps })
                    }
                    LocalSlot::Dead => None,
                }
            }
        }
    }

    fn operand_span(&self, opnd: &Operand) -> Option<CopyPlaceSpanV2> {
        let (local, projection, _) = opnd.as_place()?;
        self.src_place_span(local, projection)
    }

    /// Whether an earlier field write overwrote a pointer or index local that
    /// `opnd` reads through (`operandDerefBaseSpanV2`,
    /// `operandIndexClobberedByV2`).
    fn operand_base_clobbered(&self, opnd: &Operand, written: &[CopyPlaceSpanV2]) -> bool {
        let Some((local, projection, _)) = opnd.as_place() else { return false };
        let clobbered = |local: u32| match self.src_place_span(local, &[]) {
            None => !written.is_empty(),
            Some(span) => written.iter().any(|w| copy_spans_overlap_v2(w, &span)),
        };
        projection.iter().any(|elem| match elem {
            ProjectionElem::Deref => clobbered(local),
            ProjectionElem::Index { local } => clobbered(*local),
            _ => false,
        })
    }

    /// `Trusted.MirSemantics.checkAggregateCopyHazardLoopV2`.
    fn check_aggregate(
        &self,
        base: &CopyPlaceSpanV2,
        agg_ty: &Ty,
        is_array: bool,
        field_tys: &[Ty],
        operands: &[&Operand],
    ) -> Result<(), FaultDetail> {
        if field_tys.len() != operands.len() {
            return Err(FaultDetail::unsupported("aggregate operand count mismatch"));
        }
        let mut written: Vec<CopyPlaceSpanV2> = Vec::with_capacity(operands.len());
        for (idx, (field_ty, opnd)) in field_tys.iter().zip(operands).enumerate() {
            let op_span = self.operand_span(opnd);
            let overlaps = |span: &CopyPlaceSpanV2| {
                op_span.as_ref().is_some_and(|os| copy_spans_overlap_v2(span, os))
            };
            if written.iter().any(overlaps) {
                return Err(FaultDetail::unsupported(
                    "in-place Aggregate field write aliases a subsequent operand",
                ));
            }
            if op_span.is_none()
                && opnd.as_place().is_some()
                && (!written.is_empty() || is_memory_copy_repr_ty_v2(field_ty))
            {
                return Err(FaultDetail::unsupported(
                    "unresolved Aggregate operand span in Profile v2 hazard check",
                ));
            }
            if self.operand_base_clobbered(opnd, &written) {
                return Err(FaultDetail::unsupported(
                    "in-place Aggregate field write aliases a subsequent deref pointer or index \
                     local",
                ));
            }
            match dest_aggregate_sub_span_v2(base, agg_ty, field_ty, is_array, idx) {
                Some(sub_span) => {
                    if let Some(os) = &op_span
                        && copy_spans_overlap_v2(&sub_span, os)
                        && is_memory_copy_repr_ty_v2(field_ty)
                    {
                        return Err(FaultDetail::undefined_classified(
                            overlapping_copy_ub_class_v2(field_ty, os),
                            "overlapping memory copy in Aggregate field write",
                        ));
                    }
                    written.push(sub_span);
                }
                None => {
                    if overlaps(base) {
                        return Err(FaultDetail::unsupported(
                            "in-place Aggregate destination aliases operand",
                        ));
                    }
                    written.push(base.clone());
                }
            }
        }
        Ok(())
    }

    /// Check one memory copy from `src` into `first`, or into an unknown part
    /// of `base` when `first` is `None`.
    fn check_copy(
        &self,
        base: Option<&CopyPlaceSpanV2>,
        first: Option<&CopyPlaceSpanV2>,
        src: &Operand,
        copied_ty: &Ty,
        context: &str,
    ) -> Result<(), FaultDetail> {
        let (Some(base), Some(src)) = (base, self.operand_span(src)) else {
            return Err(FaultDetail::unsupported(
                "unresolved copy span in Profile v2 hazard check",
            ));
        };
        if copy_spans_overlap_v2(first.unwrap_or(base), &src) {
            return Err(if first.is_some() {
                FaultDetail::undefined_classified(
                    overlapping_copy_ub_class_v2(copied_ty, &src),
                    context,
                )
            } else {
                FaultDetail::unsupported("destination may alias a copied operand")
            });
        }
        Ok(())
    }
}

/// `Trusted.MirSemantics.checkAssignCopyHazardV2`, evaluated on the state from
/// before the assignment.
pub(super) fn check_assign_copy_hazard_v2(
    body_locals: &[Ty],
    locals: &[LocalSlot],
    mem: &MemoryState,
    dest: &PlaceDestV2,
    dst_ty: &Ty,
    rvalue: &Rvalue,
    endian: TargetEndian,
) -> Result<(), FaultDetail> {
    let ctx = CopyCtx { body_locals, locals, mem, endian };
    let is_zst = || matches!(copy_repr_of_ty_v2(dst_ty), CopyReprV2::Zst { .. });
    let base_span = || {
        dest_copy_span_v2(locals, dest, dst_ty).ok_or_else(|| {
            FaultDetail::unsupported(
                "unresolved destination span in Profile v2 Aggregate hazard check",
            )
        })
    };
    match rvalue {
        Rvalue::Use { operand, .. } | Rvalue::UseRetag { operand } => {
            if operand.as_place().is_none() || !is_memory_copy_repr_ty_v2(dst_ty) {
                return Ok(());
            }
            let base = dest_copy_span_v2(locals, dest, dst_ty);
            ctx.check_copy(
                base.as_ref(),
                base.as_ref(),
                operand,
                dst_ty,
                "overlapping memory copy in Assign Use",
            )
        }
        Rvalue::AggregateTuple { fields }
        | Rvalue::Aggregate { aggregate_kind: AggregateKind::Tuple, fields } => {
            if is_zst() {
                return Ok(());
            }
            let field_tys = tuple_field_tys(dst_ty).ok_or_else(|| {
                FaultDetail::unsupported("tuple aggregate destination is not a tuple")
            })?;
            let operands: Vec<&Operand> = fields.iter().collect();
            ctx.check_aggregate(&base_span()?, dst_ty, false, &field_tys, &operands)
        }
        Rvalue::AggregateStruct { fields, .. } => {
            if is_zst() {
                return Ok(());
            }
            let Ty::Struct(sty) = dst_ty else {
                return Err(FaultDetail::unsupported(
                    "struct aggregate destination is not a struct",
                ));
            };
            let operands: Vec<&Operand> = fields.iter().collect();
            ctx.check_aggregate(&base_span()?, dst_ty, false, &sty.fields, &operands)
        }
        Rvalue::AggregateAdtEnum { variant_idx, fields, .. } => {
            if fields.is_empty() || is_zst() {
                return Ok(());
            }
            let Ty::AdtEnum(aty) = dst_ty else {
                return Err(FaultDetail::unsupported("enum aggregate destination is not an enum"));
            };
            let Some(Ty::Struct(sty)) = aty.variants.get(*variant_idx) else {
                return Err(FaultDetail::unsupported("enum aggregate variant is out of bounds"));
            };
            let base = base_span()?;
            let operands: Vec<&Operand> = fields.iter().collect();
            if operands.iter().any(|op| {
                ctx.operand_span(op).is_some_and(|span| copy_spans_overlap_v2(&base, &span))
            }) {
                return Err(FaultDetail::unsupported("enum aggregate destination aliases operand"));
            }
            ctx.check_aggregate(&base, dst_ty, false, &sty.fields, &operands)
        }
        Rvalue::AggregateArray { elem_ty, elems } => {
            if is_zst() {
                return Ok(());
            }
            let operands: Vec<&Operand> = elems.iter().collect();
            let elem_tys = vec![elem_ty.clone(); elems.len()];
            ctx.check_aggregate(&base_span()?, dst_ty, true, &elem_tys, &operands)
        }
        Rvalue::AggregateRange { elem_ty, start, end } => {
            if is_zst() {
                return Ok(());
            }
            let elem_tys = [elem_ty.clone(), elem_ty.clone()];
            ctx.check_aggregate(&base_span()?, dst_ty, false, &elem_tys, &[start, end])
        }
        Rvalue::Repeat { operand, elem_ty, count } => {
            if *count == 0 || !is_memory_copy_repr_ty_v2(elem_ty) || operand.as_place().is_none() {
                return Ok(());
            }
            let base = dest_copy_span_v2(locals, dest, dst_ty);
            let first = base
                .as_ref()
                .and_then(|base| dest_aggregate_sub_span_v2(base, dst_ty, elem_ty, true, 0));
            ctx.check_copy(
                base.as_ref(),
                first.as_ref(),
                operand,
                elem_ty,
                "overlapping memory copy in Repeat",
            )
        }
        Rvalue::AggregateOption { inner_ty, payload, .. } => {
            let Some(operand) = payload.as_ref().filter(|op| op.as_place().is_some()) else {
                return Ok(());
            };
            if !is_memory_copy_repr_ty_v2(inner_ty) {
                return Ok(());
            }
            // An `Option` local is never in memory here, so its payload is
            // always field 0 of an immediate (`destOptionSomeSpanV2`).
            let base = dest_copy_span_v2(locals, dest, dst_ty);
            let some = match &base {
                Some(CopyPlaceSpanV2::ImmPath { local_id, steps }) => {
                    let mut steps = steps.clone();
                    steps.push(ImmStepV2::Field(0));
                    Some(CopyPlaceSpanV2::ImmPath { local_id: *local_id, steps })
                }
                _ => None,
            };
            ctx.check_copy(
                base.as_ref(),
                some.as_ref(),
                operand,
                inner_ty,
                "overlapping memory copy in AggregateOption",
            )
        }
        Rvalue::Binary { .. }
        | Rvalue::Unary { .. }
        | Rvalue::Cast { .. }
        | Rvalue::Discriminant { .. }
        | Rvalue::Ref { .. }
        | Rvalue::AddressOf { .. }
        | Rvalue::FakeAddressOf { .. }
        | Rvalue::ReifyFnPtr { .. }
        | Rvalue::AggregateRangeTo { .. }
        | Rvalue::AggregateRangeFrom { .. }
        | Rvalue::AggregateOrdering { .. }
        | Rvalue::AggregateRawPtr { .. }
        | Rvalue::AggregateUnion { .. }
        | Rvalue::Aggregate { .. }
        | Rvalue::Unsupported => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use alloc::{boxed::Box, vec, vec::Vec};

    use super::*;
    use crate::{
        ir::{IntTy, IntWidth, Mutability},
        value::WitnessClass,
    };

    #[test]
    fn classifies_replayable_vs_conservative_overlapping_assign_copies() {
        let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
        let u32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
        let u64_ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
        let imm = CopyPlaceSpanV2::ImmPath { local_id: 1, steps: Vec::new() };
        let mem = CopyPlaceSpanV2::MemRange { alloc_id: 1, offset: 0, size: 8 };

        let tup3 = Ty::Tuple { fields: vec![u32_ty.clone(), u32_ty.clone(), u32_ty.clone()] };
        assert_eq!(overlapping_copy_ub_class_v2(&tup3, &imm), UbClass::OverlappingMemoryCopy);
        assert_eq!(overlapping_copy_ub_class_v2(&tup3, &mem), UbClass::OverlappingMemoryCopy);

        let padded_pair = Ty::OverflowPair(IntTy { width: IntWidth::I32, signed: false });
        let imm_cls = overlapping_copy_ub_class_v2(&padded_pair, &imm);
        assert_eq!(imm_cls, UbClass::ConservativeOverlappingAssignCopy);
        assert_eq!(imm_cls.witness_class(), WitnessClass::ModelOnlyUnreplayed);
        let mem_cls = overlapping_copy_ub_class_v2(&padded_pair, &mem);
        assert_eq!(mem_cls, UbClass::OverlappingMemoryCopy);
        assert_eq!(mem_cls.witness_class(), WitnessClass::ReplayableMiriUb);

        let u16_ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
        let u128_ty = Ty::Int(IntTy { width: IntWidth::I128, signed: false });
        let byte_slice_ref = Ty::Ref {
            mutability: Mutability::Shared,
            pointee: Box::new(Ty::Slice { elem: Box::new(u8_ty.clone()) }),
        };

        // Alignment-inflated tuples have `BackendRepr::Memory` in rustc
        // whenever a ZST field raises aggregate alignment above the scalar
        // alignment, so both immediate and in-memory overlaps are replayable.
        let align_inflated_cases = [
            Ty::Tuple {
                fields: vec![
                    Ty::Array { elem: Box::new(u64_ty.clone()), len: 0 },
                    u32_ty.clone(),
                    u32_ty.clone(),
                ],
            },
            Ty::Tuple {
                fields: vec![Ty::Array { elem: Box::new(u32_ty.clone()), len: 0 }, u8_ty.clone()],
            },
            Ty::Tuple {
                fields: vec![
                    Ty::Array { elem: Box::new(u16_ty), len: 0 },
                    u8_ty.clone(),
                    u8_ty.clone(),
                ],
            },
            Ty::Tuple {
                fields: vec![Ty::Array { elem: Box::new(u128_ty), len: 0 }, byte_slice_ref],
            },
            Ty::Tuple {
                fields: vec![
                    Ty::Array { elem: Box::new(u64_ty), len: 0 },
                    u32_ty.clone(),
                    Ty::Bool,
                ],
            },
            Ty::Tuple {
                fields: vec![
                    Ty::Tuple {
                        fields: vec![Ty::Array { elem: Box::new(u32_ty.clone()), len: 0 }, u8_ty],
                    },
                    u32_ty.clone(),
                ],
            },
        ];
        for ty in &align_inflated_cases {
            assert!(is_memory_copy_repr_ty_v2(ty), "expected MemoryCopy for {ty:?}");
            assert_eq!(
                overlapping_copy_ub_class_v2(ty, &imm),
                UbClass::OverlappingMemoryCopy,
                "expected ReplayableMiriUb (imm) for {ty:?}"
            );
            assert_eq!(
                overlapping_copy_ub_class_v2(ty, &mem),
                UbClass::OverlappingMemoryCopy,
                "expected ReplayableMiriUb (mem) for {ty:?}"
            );
        }

        // Negative controls: ZST alignment <= scalar alignment does not force
        // `BackendRepr::Memory`.
        let non_inflated_pair = Ty::Tuple {
            fields: vec![
                Ty::Array { elem: Box::new(u32_ty.clone()), len: 0 },
                u32_ty.clone(),
                u32_ty.clone(),
            ],
        };
        assert!(!is_memory_copy_repr_ty_v2(&non_inflated_pair));

        let non_inflated_padded = Ty::Tuple {
            fields: vec![Ty::Array { elem: Box::new(u32_ty.clone()), len: 0 }, u32_ty, Ty::Bool],
        };
        assert!(is_memory_copy_repr_ty_v2(&non_inflated_padded));
        assert_eq!(
            overlapping_copy_ub_class_v2(&non_inflated_padded, &imm),
            UbClass::ConservativeOverlappingAssignCopy
        );
        assert_eq!(
            overlapping_copy_ub_class_v2(&non_inflated_padded, &mem),
            UbClass::OverlappingMemoryCopy
        );
    }
}
