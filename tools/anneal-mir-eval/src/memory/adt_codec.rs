// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Schema v5 Profile v2 layout and byte codecs for structs, unions, payload
//! enums, recursive ADTs, arrays, vectors, floats, `NonZero`, function
//! pointers, `Vec`, `Box`, cells, and addressable `Option` payloads, aligned
//! with `Trusted.MirSemantics.{Layout,Bytes,Enum}` up to the host
//! bounds `MAX_HOST_ALLOC_BYTES`, `MAX_HOST_ZST_ARRAY_ELEMS`, and
//! `MAX_HOST_DECODE_NODES`.

use alloc::{boxed::Box, collections::BTreeSet, vec, vec::Vec};

use super::{
    HOST_ZST_ARRAY_LIMIT_MSG, LayoutData, MAX_HOST_ALLOC_BYTES, MAX_HOST_ZST_ARRAY_ELEMS,
    TargetEndian, charge_decode_nodes, decode_uint, decode_val_with_budget, encode_uint,
    encode_val, init_alloc_bytes, init_bytes, int_layout, layout_of_ty, offset_is_aligned,
    read_ptr_prov,
};
use crate::{
    ir::{AdtEnumLayout, AdtTagEncoding, EnumTagRepr, IntWidth, StructTy, Ty, UnionTy},
    target::TargetLayout,
    value::{
        AllocByte, FaultDetail, PtrVal, ScalarVal, UbClass, Val, find_discr_variant,
        has_provenance, is_data_ty_v2, is_opaque_handle_admitted, is_opaque_token,
        is_option_ref_pointee_v2, is_uninhabited_v2, simd_elem, tag_bits_to_discr_bits, unfolded,
    },
};

/// Byte offset of the capacity word of a Profile v2 `Vec` handle. The pointer
/// and the length are the next two words.
pub const VEC_CAP_OFFSET_V2: usize = 0;

/// Provenance of a stored vtable or function address, which belongs to no
/// allocation of the program.
pub(super) const VTABLE_PROV: Option<u64> = Some(0);

const NO_BYTES_MSG: &str = "a boxed error or panic location cannot be in memory";

/// Size of a pointer on the target.
fn word() -> usize {
    TargetLayout::current().pointer_bytes()
}

fn unsup(m: &'static str) -> FaultDetail {
    FaultDetail::unsupported(m)
}
fn req(ok: bool, m: &'static str) -> Result<(), FaultDetail> {
    ok.then_some(()).ok_or_else(|| unsup(m))
}
fn invalid_value(m: &'static str) -> FaultDetail {
    FaultDetail::undefined_classified(UbClass::InvalidMemoryValue, m)
}
fn opt_some(v: Option<Val>) -> Option<Val> {
    v.map(|x| Val::OptionVal(Some(Box::new(x))))
}
fn enc_word(e: TargetEndian, v: u64, prov: Option<u64>) -> Vec<AllocByte> {
    init_alloc_bytes(encode_uint(e, word(), u128::from(v)), prov)
}
/// The address of vtable `id`, which the target's pointers must hold
/// (`Trusted.MirSemantics.encodeValV2`).
pub(super) fn enc_vtable(e: TargetEndian, id: u64) -> Result<Vec<AllocByte>, FaultDetail> {
    req(id <= TargetLayout::current().usize_max(), "vtable address exceeds the target's pointers")?;
    Ok(enc_word(e, id, VTABLE_PROV))
}
/// `v` in the first of `words` words, with the others uninitialized.
fn enc_pad(e: TargetEndian, v: u64, words: usize) -> Vec<AllocByte> {
    let mut b = enc_word(e, v, None);
    b.resize(words * word(), AllocByte::Uninit);
    b
}
fn dec_word(e: TargetEndian, bs: &[AllocByte]) -> Option<u64> {
    init_bytes(bs).map(|r| decode_uint(e, &r) as u64)
}
fn dec_ptr(e: TargetEndian, bs: &[AllocByte]) -> Option<PtrVal> {
    let (alloc_id, offset_bytes) = (read_ptr_prov(bs)?, dec_word(e, bs)?);
    Some(PtrVal { alloc_id, offset_bytes, width: IntWidth::Isize })
}
fn is_null(p: &PtrVal) -> bool {
    p.alloc_id.is_none() && p.offset_bytes == 0
}

fn span_disj(a: (u64, u64), rest: &[(u64, u64)]) -> bool {
    rest.iter().all(|&b| a.1 == 0 || b.1 == 0 || a.0 + a.1 <= b.0 || b.0 + b.1 <= a.0)
}
fn spans_disj(sp: &[(u64, u64)]) -> bool {
    sp.iter().enumerate().all(|(i, &a)| span_disj(a, &sp[i + 1..]))
}
const fn adt_tagged(enc: AdtTagEncoding, i: usize) -> bool {
    !matches!(enc, AdtTagEncoding::Empty | AdtTagEncoding::Single)
        && !matches!(enc, AdtTagEncoding::Niche { untagged, .. } if i == untagged as usize)
}

fn adt_head_wf(l: &AdtEnumLayout, n: usize) -> bool {
    let (sz, mut seen, tm) = (l.size as u64, BTreeSet::new(), l.tag.width.mask());
    let base = (n > 0 || matches!(l.encoding, AdtTagEncoding::Empty))
        && l.discriminants.len() == n
        && sz < TargetLayout::current().obj_size_bound()
        && l.align_log2 <= 29
        && offset_is_aligned(sz, l.align_log2)
        && l.discriminants.iter().all(|&d| d <= l.discr.width.mask() && seen.insert(d));
    let te = (l.tag_offset as u64).checked_add(l.tag.width.byte_size() as u64);
    let tf = te.is_some_and(|e| e <= sz) && l.tag_valid_start <= tm && l.tag_valid_end <= tm;
    let ds = &l.discriminants;
    base && match l.encoding {
        AdtTagEncoding::Empty => true,
        AdtTagEncoding::Single => {
            l.tag_valid_start < n as u128 && l.tag_valid_start == l.tag_valid_end
        }
        AdtTagEncoding::Direct => {
            tf && ds.iter().all(|&d| tag_bits_to_discr_bits(l.tag, l.discr.width, d & tm) == d)
        }
        AdtTagEncoding::Niche { untagged, first, last, start } => {
            tf && (untagged as usize) < n
                && first <= last
                && (last as usize) < n
                && start <= tm
                && u128::from(last - first) <= tm
                && ds.iter().enumerate().all(|(i, &d)| d == i as u128)
        }
    }
}

/// Byte spans of the fields of `s`, or `None` when one has no layout, is
/// misaligned, or ends outside the struct, matching
/// `Trusted.MirSemantics.structFieldSpansV2`. The alignment that an offset
/// needs is capped at the struct's own, which for `repr(packed)` is below the
/// field's.
fn struct_spans(s: &StructTy) -> Option<Vec<(u64, u64)>> {
    let (sz, al) = (s.layout.size as u64, s.layout.align_log2);
    (s.layout.field_offsets.len() == s.fields.len()).then_some(())?;
    s.layout
        .field_offsets
        .iter()
        .zip(&s.fields)
        .map(|(&off, f)| {
            let (fl, o) = (layout_of_ty(f, true)?, off as u64);
            let ok = o.checked_add(fl.size)? <= sz && offset_is_aligned(o, fl.align_log2.min(al));
            ok.then_some((o, fl.size))
        })
        .collect()
}

/// Whether variant `i` of an enum with layout `l` is well formed, matching
/// `Trusted.MirSemantics.adtVariantWfV2`.
///
/// `rustc` puts every field of an uninhabited variant at offset 0
/// (`FieldsShape::Union`), so only their number and layouts are checked, but
/// no value can have such a variant, so it is neither the one variant of a
/// `Single` enum nor the untagged variant of a `Niche` one.
fn adt_variant_wf(l: &AdtEnumLayout, i: usize, v: &Ty) -> bool {
    let Ty::Struct(s) = v else { return false };
    if s.layout.size != l.size || s.layout.align_log2 != l.align_log2 {
        return false;
    }
    if is_uninhabited_v2(v) {
        let holds_untagged_value = match l.encoding {
            AdtTagEncoding::Single => i as u128 == l.tag_valid_start,
            AdtTagEncoding::Niche { untagged, .. } => i == untagged as usize,
            _ => false,
        };
        return !holds_untagged_value
            && s.layout.field_offsets.len() == s.fields.len()
            && s.fields.iter().all(|f| layout_of_ty(f, true).is_some());
    }
    let selectable = match l.encoding {
        AdtTagEncoding::Empty => false,
        AdtTagEncoding::Single => i as u128 == l.tag_valid_start,
        _ => true,
    };
    let tag = (l.tag_offset as u64, l.tag.width.byte_size() as u64);
    selectable
        && struct_spans(s).is_some_and(|sp| {
            spans_disj(&sp) && (!adt_tagged(l.encoding, i) || span_disj(tag, &sp))
        })
}

/// Layout of a union: every field at offset 0 and within the union's own size
/// and alignment (`Trusted.MirSemantics.unionFieldSpansOkV2`).
fn union_layout(u: &UnionTy) -> Option<LayoutData> {
    let (size, align_log2) = (u.layout.size as u64, u.layout.align_log2);
    let ok = !u.fields.is_empty()
        && size < TargetLayout::current().obj_size_bound()
        && align_log2 <= 29
        && offset_is_aligned(size, align_log2)
        && u.layout.field_offsets.len() == u.fields.len()
        && u.layout.field_offsets.iter().zip(&u.fields).all(|(&off, f)| {
            off == 0
                && layout_of_ty(f, true)
                    .is_some_and(|l| l.align_log2 <= align_log2 && l.size <= size)
        });
    ok.then_some(LayoutData { size, align_log2 })
}

/// Whether `ty` contains an enum that has bytes but no value. The capture does
/// not record where the fields of its variants are
/// (`Trusted.MirSemantics.hasUnknownPaddingV2`).
fn has_unknown_padding(ty: &Ty) -> bool {
    match ty {
        Ty::Array { elem, .. } => has_unknown_padding(elem),
        Ty::UnsafeCell { inner } => has_unknown_padding(inner),
        Ty::Struct(s) => s.fields.iter().any(has_unknown_padding),
        Ty::Union(u) => u.fields.iter().any(has_unknown_padding),
        Ty::AdtEnum(a) => {
            (a.layout.encoding == AdtTagEncoding::Empty && a.layout.size > 0)
                || a.variants.iter().any(has_unknown_padding)
        }
        _ => false,
    }
}

/// Mark in `data` the bytes that a value of type `ty` at offset `base` can have
/// data in. The other bytes are padding (`Trusted.MirSemantics.isDataByteV2`,
/// which quotes `rustc`'s `union_data_range`).
fn mark_data(ty: &Ty, base: usize, data: &mut [bool]) {
    let mut mark = |offset: usize, size: usize| {
        data.iter_mut().skip(base.saturating_add(offset)).take(size).for_each(|byte| *byte = true);
    };
    let size_of = |ty: &Ty| layout_of_ty(ty, true).map_or(0, |lay| lay.size as usize);
    match ty {
        Ty::Bool
        | Ty::Int(_)
        | Ty::Char
        | Ty::Ordering
        | Ty::Enum(_)
        | Ty::NonZero(_)
        | Ty::Float { .. }
        | Ty::Simd { .. } => mark(0, size_of(ty)),
        Ty::Array { elem, len } => {
            // An array of zero-sized elements can be too long to walk.
            let size = size_of(elem);
            if size > 0 {
                (0..*len as usize).for_each(|i| mark_data(elem, base + i * size, data));
            }
        }
        Ty::Struct(s) => {
            for (&offset, field) in s.layout.field_offsets.iter().zip(&s.fields) {
                mark_data(field, base.saturating_add(offset), data);
            }
        }
        Ty::Union(u) => u.fields.iter().for_each(|field| mark_data(field, base, data)),
        Ty::AdtEnum(a) => match a.layout.encoding {
            AdtTagEncoding::Empty => {}
            AdtTagEncoding::Single => {
                if let Some(variant) = a.variants.get(a.layout.tag_valid_start as usize) {
                    mark_data(variant, base, data);
                }
            }
            AdtTagEncoding::Direct | AdtTagEncoding::Niche { .. } => {
                mark(a.layout.tag_offset, a.layout.tag.width.byte_size());
                a.variants.iter().for_each(|variant| mark_data(variant, base, data));
            }
        },
        Ty::UnsafeCell { inner } | Ty::Atomic { inner } => mark_data(inner, base, data),
        _ => {}
    }
}

/// The bytes of a union after a typed copy: those that no field has data in are
/// uninitialized (`Trusted.MirSemantics.copyUnionBytesV2`).
fn copy_union_bytes(union: &UnionTy, bytes: &[AllocByte]) -> Vec<AllocByte> {
    let mut data = vec![false; bytes.len()];
    union.fields.iter().for_each(|field| mark_data(field, 0, &mut data));
    let kept = |(&byte, is_data)| if is_data { byte } else { AllocByte::Uninit };
    bytes.iter().zip(data).map(kept).collect()
}

pub(super) fn layout_of_ty_v2(ty: &Ty) -> Option<LayoutData> {
    let target = TargetLayout::current();
    let pl = |pt: &Ty| target.words(if pt.is_unsized() { 2 } else { 1 });
    match ty {
        Ty::NonZero(ity) => Some(int_layout(ity.width)),
        Ty::Float { width } => Some(int_layout(width.bits_width())),
        Ty::FnDef { .. } => Some(LayoutData { size: 0, align_log2: 0 }),
        Ty::FnPtr { .. } | Ty::DynMetadata { .. } | Ty::OpaquePanicLocation => {
            Some(target.words(1))
        }
        Ty::OpaqueBoxedError => Some(target.words(2)),
        Ty::OpaqueHandle(l) => is_opaque_handle_admitted(l)
            .then_some(LayoutData { size: l.size as u64, align_log2: l.align_log2 }),
        Ty::Union(u) => union_layout(u),
        Ty::UnsafeCell { inner } | Ty::Atomic { inner } => layout_of_ty(inner, true),
        Ty::Array { elem, len } => {
            let el = layout_of_ty(elem, true)?;
            Some(LayoutData { size: len.checked_mul(el.size)?, align_log2: el.align_log2 })
        }
        Ty::Struct(s) => {
            let (sz, al) = (s.layout.size as u64, s.layout.align_log2);
            let ok = sz < target.obj_size_bound() && al <= 29 && offset_is_aligned(sz, al);
            (ok && spans_disj(&struct_spans(s)?)).then_some(LayoutData { size: sz, align_log2: al })
        }
        Ty::Range { elem } if elem.is_usize() => Some(target.words(2)),
        Ty::Simd { lanes, align_log2, .. } => {
            let elem = layout_of_ty(&simd_elem(ty)?, true)?;
            Some(LayoutData { size: *lanes as u64 * elem.size, align_log2: *align_log2 })
        }
        Ty::Box { pointee } => Some(pl(pointee)),
        Ty::Vec { .. } => Some(target.words(3)),
        Ty::Option { elem } => match &**elem {
            Ty::Box { pointee } => Some(pl(pointee)),
            Ty::Ref { pointee, .. } if is_option_ref_pointee_v2(pointee) => Some(pl(pointee)),
            Ty::Vec { .. } => Some(target.words(3)),
            Ty::Bool | Ty::Unit => Some(LayoutData { size: 1, align_log2: 0 }),
            Ty::Int(ity) => {
                let l = int_layout(ity.width);
                Some(LayoutData { size: (1u64 << l.align_log2) + l.size, align_log2: l.align_log2 })
            }
            _ => None,
        },
        Ty::RecAdt { defn, .. } => layout_of_ty(defn, true),
        Ty::AdtEnum(a) => {
            let l = &a.layout;
            let ok = adt_head_wf(l, a.variants.len())
                && a.variants.iter().enumerate().all(|(i, v)| adt_variant_wf(l, i, v));
            ok.then_some(LayoutData { size: l.size as u64, align_log2: l.align_log2 })
        }
        _ => None,
    }
}

/// Tag that variant `v` of an enum with layout `l` stores, or `None` if it
/// stores none (`Trusted.MirSemantics.adtTagValueV2`).
fn adt_tag_value(l: &AdtEnumLayout, v: usize) -> Option<u128> {
    let mask = l.tag.width.mask();
    match l.encoding {
        AdtTagEncoding::Direct => l.discriminants.get(v).map(|&d| d & mask),
        AdtTagEncoding::Niche { untagged, first, last, start }
            if v != untagged as usize && (first as usize..=last as usize).contains(&v) =>
        {
            Some(u128::from((v - first as usize) as u32).wrapping_add(start) & mask)
        }
        _ => None,
    }
}

/// How an enum in memory records that it holds some variant.
pub(crate) enum VariantTag {
    /// It does not: the enum has no other inhabited variant.
    Implied,
    /// It holds these bytes at this offset.
    Stored { offset: usize, bytes: Vec<AllocByte> },
    /// Its bytes encode no other variant.
    Untagged,
}

/// How an enum of type `ty` records that it holds variant `idx`
/// (`Trusted.MirSemantics.planSetDiscriminantV2`).
pub(crate) fn variant_tag(e: TargetEndian, ty: &Ty, idx: usize) -> Result<VariantTag, FaultDetail> {
    let no_variant = || unsup("enum has no such variant");
    let uninhabited =
        || FaultDetail::undefined("SetDiscriminant to an uninhabited variant of an enum");
    let stored = |offset, size, tag: u128| VariantTag::Stored {
        offset,
        bytes: init_alloc_bytes(encode_uint(e, size, tag), None),
    };
    req(layout_of_ty(ty, true).is_some(), "enum has no Profile v2 layout")?;
    Ok(match unfolded(ty).as_ref() {
        Ty::Enum(ety) => {
            let discr = *ety.discriminants.get(idx).ok_or_else(no_variant)?;
            match ety.tag_repr {
                EnumTagRepr::ZeroSized => VariantTag::Implied,
                EnumTagRepr::Scalar(tag) => {
                    stored(0, tag.width.byte_size(), discr & tag.width.mask())
                }
            }
        }
        Ty::Ordering => stored(0, 1, u128::from(*[255u8, 0, 1].get(idx).ok_or_else(no_variant)?)),
        Ty::Option { elem } => {
            req(idx < 2, "enum has no such variant")?;
            if idx == 1 && is_uninhabited_v2(elem) {
                return Err(uninhabited());
            }
            match (elem.as_ref(), idx) {
                (Ty::Bool, 0) => stored(0, 1, 2),
                (Ty::Box { .. }, 0) => stored(0, word(), 0),
                (Ty::Vec { .. }, 0) => {
                    let niche = TargetLayout::current().usize_max();
                    stored(VEC_CAP_OFFSET_V2, word(), u128::from(niche))
                }
                (Ty::Bool | Ty::Box { .. } | Ty::Vec { .. }, _) => VariantTag::Untagged,
                // Lean sets it only in a local that is not in memory.
                (Ty::Ref { .. }, _) => return Err(unsup("SetDiscriminant of an Option<&T>")),
                (inner, _) => stored(0, option_tag_size(inner)?, idx as u128),
            }
        }
        Ty::AdtEnum(a) => {
            if is_uninhabited_v2(a.variants.get(idx).ok_or_else(no_variant)?) {
                return Err(uninhabited());
            }
            let l = &a.layout;
            match (l.encoding, adt_tag_value(l, idx)) {
                (AdtTagEncoding::Single, _) if idx as u128 == l.tag_valid_start => {
                    VariantTag::Implied
                }
                (AdtTagEncoding::Single | AdtTagEncoding::Empty, _) => return Err(uninhabited()),
                (AdtTagEncoding::Niche { untagged, .. }, _) if idx == untagged as usize => {
                    VariantTag::Untagged
                }
                (_, tag) => {
                    stored(l.tag_offset, l.tag.width.byte_size(), tag.ok_or_else(no_variant)?)
                }
            }
        }
        _ => return Err(unsup("place does not hold an enum")),
    })
}

/// Size of the tag in front of the payload of an `Option<inner>` without a
/// niche.
fn option_tag_size(inner: &Ty) -> Result<usize, FaultDetail> {
    layout_of_ty(inner, true)
        .map(|lay| 1 << lay.align_log2)
        .ok_or_else(|| unsup("Option payload has no Profile v2 layout"))
}

/// The variant that the bytes `bs` of an `Option` or payload enum of type `ty`
/// hold, or `None` if their tag is not valid. Only the tag is read
/// (`Trusted.MirSemantics.readMemDiscriminantV2`), so the bytes of a payload
/// may be anything.
pub(crate) fn decode_variant(
    e: TargetEndian,
    ty: &Ty,
    bs: &[AllocByte],
) -> Result<Option<usize>, FaultDetail> {
    let tag = |size: usize| {
        let raw = init_bytes(bs.get(..size)?)?;
        Some(decode_uint(e, &raw))
    };
    let target = TargetLayout::current();
    Ok(match unfolded(ty).as_ref() {
        Ty::AdtEnum(a) => adt_decode_var(e, &a.layout, bs)?
            .filter(|&v| a.variants.get(v).is_some_and(|variant| !is_uninhabited_v2(variant))),
        Ty::Option { elem } => match elem.as_ref() {
            Ty::Box { .. } | Ty::Ref { .. } => {
                dec_ptr(e, &bs[..word()]).map(|ptr| usize::from(!is_null(&ptr)))
            }
            Ty::Vec { .. } => match tag(word()).map(|cap| cap as u64) {
                Some(cap) if cap == target.usize_max() => Some(0),
                Some(cap) if cap < target.isize_max_bytes() => Some(1),
                _ => None,
            },
            Ty::Bool => match tag(1) {
                Some(0 | 1) => Some(1),
                Some(2) => Some(0),
                _ => None,
            },
            inner => tag(option_tag_size(inner)?).filter(|&tag| tag < 2).map(|tag| tag as usize),
        },
        _ => return Err(unsup("place does not hold an enum with a payload")),
    })
}

fn adt_decode_var(
    e: TargetEndian,
    l: &AdtEnumLayout,
    bs: &[AllocByte],
) -> Result<Option<usize>, FaultDetail> {
    match l.encoding {
        AdtTagEncoding::Empty => return Ok(None),
        AdtTagEncoding::Single => return Ok(usize::try_from(l.tag_valid_start).ok()),
        _ => {}
    }
    let tb = &bs[l.tag_offset..l.tag_offset + l.tag.width.byte_size()];
    let Some(raw) = init_bytes(tb) else { return Ok(None) };
    if tb.iter().any(|b| matches!(b, AllocByte::Init { prov: Some(_), .. })) {
        return match (read_ptr_prov(tb), l.encoding) {
            (Some(Some(_)), AdtTagEncoding::Niche { untagged, first, last, start })
                if l.tag.width == IntWidth::Isize && start == 0 && first == last =>
            {
                Ok(Some(untagged as usize))
            }
            _ => Err(unsup("unsupported provenance in AdtEnum tag")),
        };
    }
    let tag = decode_uint(e, &raw);
    let in_r = if l.tag_valid_start <= l.tag_valid_end {
        l.tag_valid_start <= tag && tag <= l.tag_valid_end
    } else {
        l.tag_valid_start <= tag || tag <= l.tag_valid_end
    };
    match l.encoding {
        AdtTagEncoding::Niche { untagged, first, last, start } => {
            let rel = tag.wrapping_sub(start) & l.tag.width.mask();
            if rel <= u128::from(last - first) {
                let v = first as usize + rel as usize;
                Ok((v != untagged as usize).then_some(v))
            } else {
                Ok(in_r.then_some(untagged as usize))
            }
        }
        _ => {
            let d = tag_bits_to_discr_bits(l.tag, l.discr.width, tag);
            Ok(in_r.then(|| find_discr_variant(d, &l.discriminants)).flatten())
        }
    }
}

pub(super) fn encode_val_v2(
    e: TargetEndian,
    ty: &Ty,
    val: &Val,
) -> Result<Option<Vec<AllocByte>>, FaultDetail> {
    let out = match (ty, val) {
        (Ty::Range { .. }, Val::Range { start, end }) => {
            [enc_word(e, *start, None), enc_word(e, *end, None)].concat()
        }
        // Lanes occupy increasing addresses in every byte order, each stored
        // as its own type (`Trusted.MirSemantics.encodeValV2`).
        (Ty::Simd { .. }, Val::Array(lanes)) => {
            let elem = simd_elem(ty).ok_or_else(|| unsup("vector codec"))?;
            let mut b = Vec::new();
            for lane in lanes {
                b.extend(encode_val(e, &elem, lane, true)?);
            }
            b
        }
        (Ty::NonZero(ity), Val::Scalar(sv)) => {
            init_alloc_bytes(encode_uint(e, ity.width.byte_size(), sv.bits), None)
        }
        (Ty::Float { width }, Val::Scalar(sv)) => {
            init_alloc_bytes(encode_uint(e, width.bits_width().byte_size(), sv.bits), None)
        }
        (Ty::FnDef { .. }, Val::Unit) => Vec::new(),
        (Ty::FnPtr { .. }, Val::Scalar(sv)) => enc_word(e, sv.bits as u64, None),
        (Ty::FnPtr { .. }, Val::Ptr(p)) => enc_word(e, p.offset_bytes, p.alloc_id),
        (Ty::DynMetadata { .. }, Val::DynMeta(vtable)) => enc_vtable(e, *vtable)?,
        // `check_val` has compared the length with the layout and refused
        // bytes with provenance.
        (Ty::Union(_), Val::Bytes(data)) => {
            req(layout_of_ty(ty, true).is_some(), "union layout")?;
            data.clone()
        }
        (Ty::OpaqueHandle(_), Val::Bytes(data)) => data.clone(),
        (Ty::OpaqueBoxedError | Ty::OpaquePanicLocation, _) => return Err(unsup(NO_BYTES_MSG)),
        (Ty::UnsafeCell { inner } | Ty::Atomic { inner }, v) => encode_val(e, inner, v, true)?,
        (Ty::Box { pointee }, Val::BoxPtr { ptr, len: None }) => {
            req(!pointee.is_unsized(), "thin Box for unsized pointee")?;
            enc_word(e, ptr.offset_bytes, ptr.alloc_id)
        }
        (Ty::Box { pointee }, Val::BoxPtr { ptr, len: Some(len) })
            if matches!(**pointee, Ty::Slice { .. }) =>
        {
            [enc_word(e, ptr.offset_bytes, ptr.alloc_id), enc_word(e, *len, None)].concat()
        }
        (Ty::Vec { .. }, Val::Vec { ptr, cap, len }) => {
            req(*cap < TargetLayout::current().isize_max_bytes(), "Vec cap exceeds isize::MAX")?;
            let (c, p) = (enc_word(e, *cap, None), enc_word(e, ptr.offset_bytes, ptr.alloc_id));
            [c, p, enc_word(e, *len, None)].concat()
        }
        (Ty::Array { elem, len }, Val::Array(vs)) => {
            let el = layout_of_ty(elem, true).ok_or_else(|| unsup("array codec"))?;
            req(vs.len() as u64 == *len, "array codec")?;
            let total = len.checked_mul(el.size).ok_or_else(|| unsup("array byte len overflow"))?;
            if total > MAX_HOST_ALLOC_BYTES {
                return Err(unsup("allocation exceeds evaluator host byte limit"));
            }
            if el.size == 0 && *len > MAX_HOST_ZST_ARRAY_ELEMS {
                return Err(unsup(HOST_ZST_ARRAY_LIMIT_MSG));
            }
            let mut b = Vec::new();
            for v in vs {
                b.extend(encode_val(e, elem, v, true)?);
            }
            b
        }
        (Ty::Option { elem }, Val::OptionVal(opt)) => match (&**elem, opt.as_deref()) {
            (Ty::Box { pointee }, None) => enc_pad(e, 0, if pointee.is_unsized() { 2 } else { 1 }),
            (Ty::Box { .. }, Some(Val::BoxPtr { ptr, .. })) if is_null(ptr) => {
                return Err(unsup("Option<Box>::Some null"));
            }
            (Ty::Box { .. }, Some(v @ Val::BoxPtr { .. }))
            | (Ty::Vec { .. }, Some(v @ Val::Vec { .. })) => encode_val(e, elem, v, true)?,
            (Ty::Vec { .. }, None) => enc_pad(e, TargetLayout::current().usize_max(), 3),
            (Ty::Ref { pointee, .. }, ov) if is_option_ref_pointee_v2(pointee) => match ov {
                None => {
                    let lay = layout_of_ty(elem, true).ok_or_else(|| unsup("Option<&T> layout"))?;
                    enc_pad(e, 0, lay.size as usize / word())
                }
                Some(Val::Ptr(ptr) | Val::SlicePtr { ptr, .. }) if is_null(ptr) => {
                    return Err(unsup("Option<&T>::Some null"));
                }
                Some(v) => encode_val(e, elem, v, true)?,
            },
            (Ty::Bool, ov) => {
                let byte = ov.map_or(2, |v| u8::from(matches!(v, Val::Bool(true))));
                vec![AllocByte::Init { byte, prov: None }]
            }
            (Ty::Unit, ov) => vec![AllocByte::Init { byte: u8::from(ov.is_some()), prov: None }],
            (Ty::Int(ity), ov) => {
                let (l, tb) = (int_layout(ity.width), 1usize << int_layout(ity.width).align_log2);
                let mut b = init_alloc_bytes(encode_uint(e, tb, u128::from(ov.is_some())), None);
                match ov {
                    None => b.resize(tb + l.size as usize, AllocByte::Uninit),
                    Some(iv) => b.extend(encode_val(e, elem, iv, true)?),
                }
                b
            }
            _ => return Err(unsup("unsupported Option encoding")),
        },
        (Ty::Struct(s), Val::Tuple(vs)) => {
            req(layout_of_ty(ty, true).is_some() && vs.len() == s.fields.len(), "invalid struct")?;
            if s.layout.size as u64 > MAX_HOST_ALLOC_BYTES {
                return Err(unsup("allocation exceeds evaluator host byte limit"));
            }
            let mut buf = vec![AllocByte::Uninit; s.layout.size];
            for ((&off, f), v) in s.layout.field_offsets.iter().zip(&s.fields).zip(vs) {
                let bs = encode_val(e, f, v, true)?;
                let end = off.checked_add(bs.len()).filter(|&n| n <= buf.len());
                buf[off..end.ok_or_else(|| unsup("field oob"))?].copy_from_slice(&bs);
            }
            buf
        }
        (Ty::RecAdt { defn, .. }, v) => encode_val(e, defn, v, true)?,
        (Ty::AdtEnum(a), Val::AdtVal { variant: v, payload }) => {
            req(layout_of_ty(ty, true).is_some(), "AdtEnum layout")?;
            let vty = a.variants.get(*v).ok_or_else(|| unsup("AdtEnum variant oob"))?;
            let (mut buf, l) = (encode_val(e, vty, payload, true)?, &a.layout);
            if adt_tagged(l.encoding, *v) {
                let t = adt_tag_value(l, *v).ok_or_else(|| unsup("tag"))?;
                let tb = init_alloc_bytes(encode_uint(e, l.tag.width.byte_size(), t), None);
                let end = l.tag_offset.checked_add(tb.len()).filter(|&n| n <= buf.len());
                buf[l.tag_offset..end.ok_or_else(|| unsup("tag oob"))?].copy_from_slice(&tb);
            }
            req(adt_decode_var(e, l, &buf)? == Some(*v), "AdtEnum tag mismatch")?;
            buf
        }
        _ => return Ok(None),
    };
    Ok(Some(out))
}

fn dec_all<'a>(
    e: TargetEndian,
    items: impl Iterator<Item = (&'a Ty, &'a [AllocByte])>,
    budget: &mut u64,
) -> Result<Option<Vec<Val>>, FaultDetail> {
    let (mut out, mut none) = (Vec::new(), false);
    for (ty, sl) in items {
        match decode_val_with_budget(e, ty, sl, true, budget)? {
            Some(v) if !none => out.push(v),
            Some(_) => {}
            None => none = true,
        }
    }
    Ok((!none).then_some(out))
}

pub(super) fn decode_val_v2(
    e: TargetEndian,
    ty: &Ty,
    bs: &[AllocByte],
    budget: &mut u64,
) -> Result<Option<Option<Val>>, FaultDetail> {
    let w = word();
    let dec = match ty {
        Ty::Range { elem } if elem.is_usize() => {
            req(bs.len() == 2 * w, "Range byte len")?;
            let (start, end) = (dec_word(e, &bs[..w]), dec_word(e, &bs[w..]));
            start.zip(end).map(|(start, end)| Val::Range { start, end })
        }
        Ty::NonZero(ity) => {
            req(bs.len() == ity.width.byte_size(), "NonZero byte len")?;
            match init_bytes(bs).map(|raw| decode_uint(e, &raw)) {
                Some(0) => return Err(invalid_value("zero in a NonZero integer")),
                bits => bits.map(|b| Val::Scalar(ScalarVal::new(ity.width, ity.signed, b))),
            }
        }
        Ty::Float { width } => {
            let bits = width.bits_width();
            req(bs.len() == bits.byte_size(), "float byte len")?;
            init_bytes(bs).map(|raw| Val::Scalar(ScalarVal::new(bits, false, decode_uint(e, &raw))))
        }
        Ty::FnDef { .. } => {
            req(bs.is_empty(), "function item byte len")?;
            Some(Val::Unit)
        }
        Ty::OpaqueHandle(l) => {
            req(is_opaque_handle_admitted(l) && bs.len() == l.size, "opaque struct byte len")?;
            is_opaque_token(bs).then(|| Val::Bytes(bs.to_vec()))
        }
        Ty::OpaqueBoxedError | Ty::OpaquePanicLocation => return Err(unsup(NO_BYTES_MSG)),
        Ty::FnPtr { .. } => {
            req(bs.len() == w, "function pointer byte len")?;
            match (dec_word(e, bs), read_ptr_prov(bs)) {
                (Some(0), Some(None | Some(0))) => {
                    return Err(invalid_value("null function pointer"));
                }
                (Some(addr), Some(None)) => Some(Val::usize_val(addr)),
                (Some(offset_bytes), Some(alloc_id)) => {
                    Some(Val::Ptr(PtrVal { alloc_id, offset_bytes, width: IntWidth::Isize }))
                }
                _ => None,
            }
        }
        Ty::DynMetadata { .. } => {
            req(bs.len() == w, "vtable pointer byte len")?;
            dec_word(e, bs).filter(|_| read_ptr_prov(bs) == Some(VTABLE_PROV)).map(Val::DynMeta)
        }
        Ty::Union(u) => {
            let lay = layout_of_ty(ty, true).ok_or_else(|| unsup("union layout"))?;
            let ok = is_data_ty_v2(ty) && bs.len() as u64 == lay.size && !has_provenance(bs);
            req(ok && !has_unknown_padding(ty), "union bytes")?;
            Some(Val::Bytes(copy_union_bytes(u, bs)))
        }
        Ty::UnsafeCell { inner } | Ty::Atomic { inner } => {
            decode_val_with_budget(e, inner, bs, true, budget)?
        }
        Ty::Simd { .. } => {
            let elem = simd_elem(ty).ok_or_else(|| unsup("vector codec"))?;
            let lay = layout_of_ty(ty, true).ok_or_else(|| unsup("vector layout"))?;
            let size = layout_of_ty(&elem, true).map_or(1, |l| l.size as usize);
            req(bs.len() as u64 == lay.size, "vector byte len")?;
            dec_all(e, bs.chunks(size).map(|lane| (&elem, lane)), budget)?.map(Val::Array)
        }
        Ty::Box { pointee } if pointee.is_unsized() => {
            req(matches!(**pointee, Ty::Slice { .. }) && bs.len() == 2 * w, "wide Box codec")?;
            let (p, l) = (dec_ptr(e, &bs[..w]), dec_word(e, &bs[w..]));
            p.zip(l).map(|(ptr, len)| Val::BoxPtr { ptr, len: Some(len) })
        }
        Ty::Box { .. } => {
            req(bs.len() == w, "thin Box codec")?;
            dec_ptr(e, bs).map(|ptr| Val::BoxPtr { ptr, len: None })
        }
        Ty::Vec { .. } => {
            req(bs.len() == 3 * w, "Vec byte len")?;
            let (c, p) = (dec_word(e, &bs[..w]), dec_ptr(e, &bs[w..2 * w]));
            let l = dec_word(e, &bs[2 * w..]);
            c.filter(|&cap| cap < TargetLayout::current().isize_max_bytes())
                .and_then(|cap| Some(Val::Vec { ptr: p?, cap, len: l? }))
        }
        Ty::Option { elem } => match &**elem {
            Ty::Box { pointee } => {
                req(bs.len() == if pointee.is_unsized() { 2 * w } else { w }, "Option<Box> len")?;
                if bs[..w].iter().all(|b| matches!(b, AllocByte::Init { byte: 0, prov: None })) {
                    return Ok(Some(Some(Val::OptionVal(None))));
                }
                match decode_val_with_budget(e, elem, bs, true, budget)? {
                    Some(Val::BoxPtr { ptr, .. }) if is_null(&ptr) => None,
                    other => opt_some(other),
                }
            }
            Ty::Ref { pointee, .. } if is_option_ref_pointee_v2(pointee) => {
                let lay = layout_of_ty(elem, true).ok_or_else(|| unsup("Option<&T> layout"))?;
                req(bs.len() as u64 == lay.size, "Option<&T> len")?;
                if bs[..w].iter().all(|b| matches!(b, AllocByte::Init { byte: 0, prov: None })) {
                    return Ok(Some(Some(Val::OptionVal(None))));
                }
                match decode_val_with_budget(e, elem, bs, true, budget)? {
                    Some(Val::Ptr(ptr) | Val::SlicePtr { ptr, .. }) if is_null(&ptr) => None,
                    other => opt_some(other),
                }
            }
            Ty::Vec { .. } => {
                req(bs.len() == 3 * w, "Option<Vec> len")?;
                match dec_word(e, &bs[..w]) {
                    None => None,
                    Some(cap) if cap == TargetLayout::current().usize_max() => {
                        Some(Val::OptionVal(None))
                    }
                    Some(_) => opt_some(decode_val_with_budget(e, elem, bs, true, budget)?),
                }
            }
            Ty::Bool | Ty::Unit => {
                req(bs.len() == 1, "Option tag len")?;
                match (&**elem, init_bytes(bs).as_deref()) {
                    (Ty::Bool, Some([b @ (0 | 1)])) => {
                        charge_decode_nodes(budget, 1)?;
                        opt_some(Some(Val::Bool(*b == 1)))
                    }
                    (Ty::Bool, Some([2])) | (Ty::Unit, Some([0])) => Some(Val::OptionVal(None)),
                    (Ty::Unit, Some([1])) => {
                        charge_decode_nodes(budget, 1)?;
                        opt_some(Some(Val::Unit))
                    }
                    _ => None,
                }
            }
            Ty::Int(ity) => {
                let (l, tb) = (int_layout(ity.width), 1usize << int_layout(ity.width).align_log2);
                req(bs.len() == tb + l.size as usize, "Option<int> len")?;
                match init_bytes(&bs[..tb]).map(|r| decode_uint(e, &r)) {
                    Some(0) => Some(Val::OptionVal(None)),
                    Some(1) => opt_some(decode_val_with_budget(e, elem, &bs[tb..], true, budget)?),
                    _ => None,
                }
            }
            _ => return Err(unsup("Option inner not addressable")),
        },
        Ty::Array { elem, len } => {
            let el = layout_of_ty(elem, true).ok_or_else(|| unsup("array elem layout"))?;
            req(len.checked_mul(el.size) == Some(bs.len() as u64), "array byte len")?;
            if el.size == 0 {
                if *len == 0 {
                    return Ok(Some(Some(Val::Array(Vec::new()))));
                }
                let before = *budget;
                let Some(v0) = decode_val_with_budget(e, elem, &[], true, budget)? else {
                    return Ok(Some(None));
                };
                let elem_nodes = before.saturating_sub(*budget).max(1);
                if *len > MAX_HOST_ZST_ARRAY_ELEMS {
                    return Err(unsup(HOST_ZST_ARRAY_LIMIT_MSG));
                }
                charge_decode_nodes(budget, (*len - 1).saturating_mul(elem_nodes))?;
                let n = usize::try_from(*len).map_err(|_| unsup("array len"))?;
                return Ok(Some(Some(Val::Array(vec![v0; n]))));
            }
            let (n, st) =
                (usize::try_from(*len).map_err(|_| unsup("array len"))?, el.size as usize);
            dec_all(e, (0..n).map(|i| (&**elem, &bs[i * st..(i + 1) * st])), budget)?
                .map(Val::Array)
        }
        Ty::Struct(s) => {
            let lay = layout_of_ty(ty, true).ok_or_else(|| unsup("struct layout"))?;
            req(bs.len() as u64 == lay.size, "struct byte len")?;
            let it = s.layout.field_offsets.iter().zip(&s.fields).map(|(&off, f)| {
                let fl = layout_of_ty(f, true).expect("validated struct field layout");
                (f, &bs[off..off + fl.size as usize])
            });
            dec_all(e, it, budget)?.map(Val::Tuple)
        }
        Ty::RecAdt { defn, .. } => decode_val_with_budget(e, defn, bs, true, budget)?,
        Ty::RecSelf { .. } => return Err(unsup("inline RecSelf")),
        Ty::AdtEnum(a) => {
            let lay = layout_of_ty(ty, true).ok_or_else(|| unsup("AdtEnum layout"))?;
            req(bs.len() as u64 == lay.size, "AdtEnum byte len")?;
            let Some(i) = adt_decode_var(e, &a.layout, bs)? else { return Ok(Some(None)) };
            let vty = a.variants.get(i).ok_or_else(|| unsup("variant oob"))?;
            // The fields of an uninhabited variant have no place in the enum
            // (`Trusted.MirSemantics.decodeValNthV2`).
            if is_uninhabited_v2(vty) {
                return Ok(Some(None));
            }
            decode_val_with_budget(e, vty, bs, true, budget)?
                .map(|p| Val::AdtVal { variant: i, payload: Box::new(p) })
        }
        _ => return Ok(None),
    };
    Ok(Some(dec))
}
