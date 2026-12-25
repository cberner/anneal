// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! References to places that hold references, such as `&StructWithRef`,
//! `&mut Option<&T>`, and `&mut &T`.
//!
//! The model follows the references stored in such a place wherever it checks a
//! reference to the place (`Trusted.MirSemantics.refHolderValidV2`), so a type
//! is admitted only when that walk covers all of it. Each predicate here
//! mirrors the Lean definition that it names.

use super::{
    rvalues::AliasingMode,
    types::{Mutability, Ty},
};

impl Ty {
    /// Whether an `Option<&Self>` may be stored in memory, with `None` in the
    /// reference's null niche (`Trusted.MirSemantics.isOptionRefPointeeV2`):
    /// "Rust guarantees to optimize the following types `T` such that
    /// [`Option<T>`] has the same size, alignment, and [function call ABI] as
    /// `T`", with `&U` and `&mut U` in the list. The same table guarantees that
    /// `None` is all zeros only for `U: Sized`, so capture compares every such
    /// layout with `rustc`'s
    /// ([`super::types::check_niche_option_handle_layout`]).
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L118-L141
    fn is_option_ref_pointee_v2(&self) -> bool {
        !matches!(self, Self::Ref { .. } | Self::FmtFormatter | Self::DynTrait { .. })
    }

    /// Whether this is a reference whose `Option` has a layout. Only the
    /// sequential model has such an `Option` in memory
    /// (`Trusted.MirSemantics.isOptionOfRefV2`). Tree Borrows capture lowers it
    /// to a payload enum, and concurrent programs keep it in a local.
    pub(crate) fn is_option_ref_payload_v2(&self) -> bool {
        AliasingMode::current() == AliasingMode::NoAliasingV2
            && matches!(self, Self::Ref { pointee, .. } if pointee.is_option_ref_pointee_v2())
    }

    /// Whether every component of this type is a reference, an `Option` of one,
    /// or owned data that owns no heap buffer
    /// (`Trusted.MirSemantics.isRefDataTyV2`).
    pub(crate) fn is_ref_data_v2(&self) -> bool {
        match self {
            Self::Ref { pointee, .. } => match &**pointee {
                Self::Slice { elem } => elem.is_sized_no_ref() || elem.is_owned_data(),
                Self::Str => true,
                Self::FmtFormatter => false,
                pointee => {
                    pointee.is_nested_ref_inner_pointee_v2()
                        || pointee.is_ref_data_v2() && !pointee.is_borrowed_bound()
                }
            },
            Self::Option { elem } if matches!(&**elem, Self::Ref { .. }) => {
                matches!(&**elem, Self::Ref { pointee, .. } if pointee.is_option_ref_pointee_v2())
                    && elem.is_ref_data_v2()
            }
            Self::Struct(sty) => sty.fields().iter().all(Self::is_ref_data_v2),
            Self::AdtEnum(aty) => aty.variants().iter().all(Self::is_ref_data_v2),
            _ => self.is_owned_data() && !self.has_heap_handle_v2(),
        }
    }

    /// Whether this type may be a field of a payload enum: owned data, a field
    /// that every mode admits ([`Self::is_ref_enum_field_v2`]), or, in the
    /// default mode, any reference data.
    pub(super) fn is_enum_field_v2(&self) -> bool {
        self.is_owned_data()
            || self.is_ref_enum_field_v2()
            || AliasingMode::current() == AliasingMode::NoAliasingV2 && self.is_ref_data_v2()
    }

    /// Whether a place of this type holds references that the checks of a
    /// reference to the place follow
    /// (`Trusted.MirSemantics.isRefHolderTyV2`).
    pub fn is_ref_holder_v2(&self) -> bool {
        match self {
            Self::Ref { .. } => self.is_ref_data_v2(),
            Self::Option { elem } => matches!(&**elem, Self::Ref { .. }) && self.is_ref_data_v2(),
            Self::Struct(_) => {
                self.has_ptr_or_ref_leaf_v2()
                    && self.slice_cursor_fields().is_none()
                    && self.is_ref_data_v2()
            }
            Self::AdtEnum(_) => {
                !self.is_owned_data() && !self.is_borrowed_bound() && self.is_ref_data_v2()
            }
            _ => false,
        }
    }

    /// Whether a value of this type holds a reference or a raw pointer
    /// (`Trusted.MirSemantics.tyHasPtrOrRefLeafV2`). Unlike
    /// [`Self::has_ref_v2`], this does not count a `Vec` or `Box`.
    fn has_ptr_or_ref_leaf_v2(&self) -> bool {
        let any = |tys: &[Self]| tys.iter().any(Self::has_ptr_or_ref_leaf_v2);
        match self {
            Self::Ref { .. }
            | Self::RawPtr { .. }
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. } => true,
            Self::Array { elem, .. }
            | Self::Option { elem }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem }
            | Self::RecAdt { defn: elem, .. }
            | Self::UnsafeCell { inner: elem }
            | Self::Atomic { inner: elem } => elem.has_ptr_or_ref_leaf_v2(),
            Self::Tuple { fields } => any(fields),
            Self::Struct(sty) => any(sty.fields()),
            Self::Union(uty) => any(uty.fields()),
            Self::AdtEnum(aty) => any(aty.variants()),
            _ => false,
        }
    }

    /// Whether this type is an iterator that a local may refer to although it
    /// is neither owned data nor a place that holds references: a
    /// `Range<usize>`, or the state of a slice iterator
    /// (`Trusted.MirSemantics.isIteratorTyV2`).
    pub(crate) fn is_iterator_v2(&self) -> bool {
        self.is_half_open_usize_range()
            || self.slice_cursor_fields().is_some() && self.is_ptr_or_ref_struct_v2()
    }

    /// Whether this type is a `Bound` of a byte key
    /// (`Trusted.MirSemantics.isBorrowedBound`). Every model has rules of its
    /// own for a reference to one.
    fn is_borrowed_bound(&self) -> bool {
        self.bound_payload().is_some_and(Self::is_borrowed_key)
    }

    /// Whether every model of Profile v2 has this type as the receiver of
    /// `Iterator::next` (`Trusted.MirSemantics.isIteratorReceiverV2`): a
    /// `Range<usize>`, `Rev` of one, or a slice iterator over scalars, arrays
    /// of them, or `Range<usize>`.
    fn is_iterator_in_every_mode_v2(&self) -> bool {
        let scalars = |field: &Self| match field {
            Self::Ref { pointee, .. } => matches!(&**pointee, Self::Slice { elem }
                if elem.is_array_eq_elem_supported() || elem.is_half_open_usize_range()),
            _ => true,
        };
        match (self.slice_cursor_fields(), self) {
            (Some(fields), _) => fields.iter().all(scalars),
            (None, Self::Struct(sty)) => {
                matches!(sty.fields(), [range] if range.is_half_open_usize_range())
            }
            (None, _) => self.is_half_open_usize_range(),
        }
    }

    /// Whether a place of this type holds a reference, or owns a buffer that
    /// does (`Trusted.MirSemantics.tyHasRefLeafV2`).
    pub(super) fn has_ref_leaf_v2(&self) -> bool {
        let any = |tys: &[Self]| tys.iter().any(Self::has_ref_leaf_v2);
        match self {
            Self::Ref { .. } => true,
            Self::Slice { elem }
            | Self::Array { elem, .. }
            | Self::Vec { elem }
            | Self::Box { pointee: elem }
            | Self::Option { elem }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem }
            | Self::RecAdt { defn: elem, .. }
            | Self::UnsafeCell { inner: elem }
            | Self::Atomic { inner: elem } => elem.has_ref_leaf_v2(),
            Self::Tuple { fields } => any(fields),
            Self::Struct(sty) => any(sty.fields()),
            Self::Union(uty) => any(uty.fields()),
            Self::AdtEnum(aty) => any(aty.variants()),
            _ => false,
        }
    }

    /// Whether every model checks a shared reference to this type itself, by
    /// reading the key that the type borrows or owns
    /// (`Trusted.MirSemantics.isKeyEnumReceiverV2`).
    fn is_key_enum_receiver_v2(&self) -> bool {
        self.is_byte_cow() || self.bound_payload().is_some_and(Self::is_borrowed_key)
    }

    /// Whether this type holds, by value, a reference to a place that holds
    /// references (`Trusted.MirSemantics.tyHasRefToHolderV2`).
    pub fn has_ref_to_holder_v2(&self) -> bool {
        match self {
            Self::Ref { mutability, pointee } => {
                pointee.has_ref_leaf_v2()
                    && !(*mutability == Mutability::Shared && pointee.is_key_enum_receiver_v2())
            }
            Self::Option { elem } | Self::Array { elem, .. } | Self::UnsafeCell { inner: elem } => {
                elem.has_ref_to_holder_v2()
            }
            Self::Tuple { fields } => fields.iter().any(Self::has_ref_to_holder_v2),
            Self::Struct(sty) => sty.fields().iter().any(Self::has_ref_to_holder_v2),
            Self::AdtEnum(aty) => {
                !self.is_ref_enum_v2() && aty.variants().iter().any(Self::has_ref_to_holder_v2)
            }
            _ => false,
        }
    }

    /// Whether a value of this type holds an `UnsafeCell` or an atomic with a
    /// reference or an owned heap buffer in it
    /// (`Trusted.MirSemantics.tyHasPtrInCellV2`). This does not look behind a
    /// reference, so it misses `&UnsafeCell<Option<&u8>>`. Capture has no such
    /// type in the default profile, which refuses every type with a cell
    /// (`extract::types`).
    pub fn has_ptr_in_cell_v2(&self) -> bool {
        let any = |tys: &[Self]| tys.iter().any(Self::has_ptr_in_cell_v2);
        match self {
            Self::UnsafeCell { inner } | Self::Atomic { inner } => {
                inner.has_ref_leaf_v2() || inner.has_heap_handle_v2()
            }
            Self::Option { elem } | Self::Array { elem, .. } | Self::RecAdt { defn: elem, .. } => {
                elem.has_ptr_in_cell_v2()
            }
            Self::Tuple { fields } => any(fields),
            Self::Struct(sty) => any(sty.fields()),
            Self::Union(uty) => any(uty.fields()),
            Self::AdtEnum(aty) => any(aty.variants()),
            _ => false,
        }
    }

    /// The references in this type that a signature may not hold, for a
    /// refusal.
    pub(super) fn refs_refused_in_signatures(&self) -> &'static str {
        if self.has_nested_ref_v2() {
            "a nested `&&T` reference"
        } else if self.has_ref_to_holder_v2() {
            "a reference to a place that holds references"
        } else {
            "a struct with an `Option` of a reference"
        }
    }

    /// Whether only the sequential Profile v2 model follows the references in
    /// this type (`Trusted.MirSemantics.tyNeedsRefHolderV2`):
    ///
    /// - It holds a reference to a place that holds references, other than an
    ///   `&&T` to a flat `T`.
    /// - A struct in it has references and a field that
    ///   [`Self::is_ptr_or_ref_struct_field_v2`] refuses, such as an
    ///   `Option<&T>` or a `&&T`.
    /// - A payload enum in it holds other references than
    ///   [`Self::is_ref_enum_v2`] admits.
    /// - It holds a reference to an iterator ([`Self::is_iterator_v2`]) other
    ///   than the `&mut` that `Iterator::next` of every model takes.
    pub fn needs_ref_holder_v2(&self) -> bool {
        match self {
            Self::Ref { mutability: Mutability::Shared, pointee } => match &**pointee {
                Self::Ref { pointee, .. } => pointee.is_ref_holder_v2() || pointee.is_iterator_v2(),
                pointee => pointee.is_ref_holder_v2() || pointee.is_iterator_v2(),
            },
            Self::Ref { mutability: Mutability::Mut, pointee } => {
                pointee.is_ref_holder_v2()
                    || pointee.is_iterator_v2() && !pointee.is_iterator_in_every_mode_v2()
            }
            Self::Option { elem } | Self::Array { elem, .. } | Self::UnsafeCell { inner: elem } => {
                elem.needs_ref_holder_v2()
            }
            Self::Struct(sty) => {
                self.has_ptr_or_ref_leaf_v2()
                    && !sty.fields().iter().all(Self::is_ptr_or_ref_struct_field_v2)
            }
            Self::Tuple { fields } => fields.iter().any(Self::needs_ref_holder_v2),
            Self::AdtEnum(_) => self.is_ref_holder_v2() && !self.is_ref_enum_v2(),
            _ => false,
        }
    }
}
