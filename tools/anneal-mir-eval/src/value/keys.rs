// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Byte strings of the standard library: `String`, `Cow<[u8]>`, and the
//! `Bound`s of a range of borrowed keys.
//!
//! Capture checks that an enum is the one of the standard library, so its
//! fields are enough to recognize it here, as in
//! `Trusted.MirSemantics.{Enum, Bytes}`.

use alloc::vec::Vec;

use crate::{
    ir::{IntTy, Mutability, StructTy, Ty},
    target::TargetLayout,
};

fn shared_pointee(ty: &Ty) -> Option<&Ty> {
    match ty {
        Ty::Ref { mutability: Mutability::Shared, pointee } => Some(pointee),
        _ => None,
    }
}

/// Whether `ty` is `&[u8]`.
pub fn is_shared_bytes(ty: &Ty) -> bool {
    matches!(shared_pointee(ty), Some(Ty::Slice { elem }) if **elem == Ty::Int(IntTy::U8))
}

/// Whether `ty` is `Vec<u8>`.
pub fn is_byte_vec(ty: &Ty) -> bool {
    matches!(ty, Ty::Vec { elem } if **elem == Ty::Int(IntTy::U8))
}

/// The field types of each variant of an enum whose variants are structs.
pub fn variant_fields(ty: &Ty) -> Option<Vec<&[Ty]>> {
    let Ty::AdtEnum(aty) = ty else { return None };
    aty.variants
        .iter()
        .map(|v| match v {
            Ty::Struct(sty) => Some(sty.fields.as_slice()),
            _ => None,
        })
        .collect()
}

/// Whether `ty` is `Cow<[u8]>` (`Trusted.MirSemantics.isByteCow`).
pub fn is_byte_cow(ty: &Ty) -> bool {
    matches!(variant_fields(ty).as_deref(), Some([[borrowed], [owned]])
        if is_shared_bytes(borrowed) && is_byte_vec(owned))
}

/// `T` if `ty` is `Bound<T>` (`Trusted.MirSemantics.boundPayload`).
pub fn bound_payload(ty: &Ty) -> Option<&Ty> {
    let Ty::AdtEnum(aty) = ty else { return None };
    match variant_fields(ty)?.as_slice() {
        [[included], [excluded], []]
            if included.structural_eq(excluded) && aty.layout.discriminants == [0, 1, 2] =>
        {
            Some(included)
        }
        _ => None,
    }
}

/// Whether `ty` borrows a byte string: `&[u8]` or `&Vec<u8>`
/// (`Trusted.MirSemantics.isBorrowedKey`).
pub fn is_borrowed_key(ty: &Ty) -> bool {
    is_shared_bytes(ty) || shared_pointee(ty).is_some_and(is_byte_vec)
}

/// Whether the model has `Bound::<ty>::as_ref`
/// (`Trusted.MirSemantics.isBoundInput`).
pub fn is_bound_input(ty: &Ty) -> bool {
    ty.is_usize() || is_byte_vec(ty) || is_borrowed_key(ty)
}

/// Whether `ty` is a `Bound` of a borrowed key
/// (`Trusted.MirSemantics.isBorrowedBound`).
pub fn is_borrowed_bound(ty: &Ty) -> bool {
    bound_payload(ty).is_some_and(is_borrowed_key)
}

/// Whether `ty` is the borrow of a `Bound` of a borrowed key, such a `Bound`
/// itself, or the position of a cursor over keys: the start, the end, before a
/// key, or after one (`Trusted.MirSemantics.isBorrowedRangeEnum`).
pub fn is_borrowed_range_enum(ty: &Ty) -> bool {
    let is_position = matches!(variant_fields(ty).as_deref(), Some([[], [], [before], [after]])
        if is_shared_bytes(before) && is_shared_bytes(after));
    is_position
        || bound_payload(ty).is_some_and(|payload| {
            is_borrowed_key(payload) || shared_pointee(payload).is_some_and(is_borrowed_key)
        })
}

/// Whether a body may take `&ty` although `ty` holds a reference: its active
/// key is all that the reference gives access to
/// (`Trusted.MirSemantics.isKeyEnumReceiverV2`).
pub fn is_key_enum_receiver(ty: &Ty) -> bool {
    is_byte_cow(ty) || is_borrowed_bound(ty)
}

/// Whether `ty` is `String` (`Trusted.MirSemantics.isOwnedStringV2`).
pub fn is_string(ty: &Ty) -> bool {
    let words = TargetLayout::current().words(3);
    matches!(ty, Ty::Struct(sty) if sty.lean_id == Some(StructTy::STRING_ID)
        && sty.layout.size as u64 == words.size
        && sty.layout.align_log2 == words.align_log2
        && sty.layout.field_offsets == [0]
        && matches!(sty.fields.as_slice(), [bytes] if is_byte_vec(bytes)))
}
