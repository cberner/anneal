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

use super::types::{Mutability, Ty};

impl Ty {
    /// Whether this type may be the pointee of an admitted reference that holds
    /// no reference itself
    /// (`Trusted.MirSemantics.isNestedRefInnerPointeeV2`).
    pub(super) fn is_nested_ref_inner_pointee_v2(&self) -> bool {
        match self {
            Self::Slice { .. } | Self::Ref { .. } | Self::RawPtr { .. } => false,
            Self::Vec { .. } | Self::Box { .. } => self.handle_payload_is_owned_data(),
            _ => self.is_supported_v2_pointee() || self.is_owned_data(),
        }
    }

    /// Whether an `Option<&Self>` may be stored in memory, with `None` in the
    /// reference's null niche (`Trusted.MirSemantics.isOptionRefPointeeV2`):
    /// "Rust guarantees to optimize the following types `T` such that
    /// [`Option<T>`] has the same size, alignment, and [function call ABI] as
    /// `T`", with `&U` and `&mut U` in the list for `U: Sized`. For a slice or
    /// `str`, capture compares the layout with `rustc`'s
    /// ([`super::types::check_niche_option_handle_layout`]).
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L118-L141
    pub(crate) fn is_option_ref_pointee_v2(&self) -> bool {
        !matches!(self, Self::Ref { .. } | Self::FmtFormatter | Self::DynTrait { .. })
    }

    /// Whether every component of this type is a reference, an `Option` of one,
    /// a `Range<usize>`, or owned data that owns no heap buffer
    /// (`Trusted.MirSemantics.isRefDataTyV2`).
    pub(crate) fn is_ref_data_v2(&self) -> bool {
        match self {
            Self::Ref { pointee, .. } => match &**pointee {
                Self::Slice { elem } => elem.is_sized_no_ref() || elem.is_owned_data(),
                Self::Str => true,
                Self::FmtFormatter => false,
                pointee => pointee.is_nested_ref_inner_pointee_v2() || pointee.is_ref_data_v2(),
            },
            Self::Option { elem } if matches!(&**elem, Self::Ref { .. }) => {
                matches!(&**elem, Self::Ref { pointee, .. } if pointee.is_option_ref_pointee_v2())
                    && elem.is_ref_data_v2()
            }
            Self::Range { .. } => true,
            Self::Struct(sty) => sty.fields().iter().all(Self::is_ref_data_v2),
            Self::AdtEnum(aty) => aty.variants().iter().all(Self::is_ref_data_v2),
            _ => self.is_owned_data() && !self.has_heap_handle_v2(),
        }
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
                    && self.slice_iterator_fields().is_none()
                    && self.is_ref_data_v2()
            }
            Self::AdtEnum(_) => !self.is_owned_data() && self.is_ref_data_v2(),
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

    /// Whether this type consists of `Range<usize>`s and plain data
    /// (`Trusted.MirSemantics.isRangeDataTyV2`).
    fn is_range_data_v2(&self) -> bool {
        match self {
            Self::Range { .. } => true,
            Self::Struct(sty) => sty.fields().iter().all(Self::is_range_data_v2),
            Self::AdtEnum(aty) => aty.variants().iter().all(Self::is_range_data_v2),
            _ => self.is_supported_v2_data(),
        }
    }

    /// Whether this type is an iterator that a local may refer to: the state of
    /// a slice iterator, or `Range<usize>`s with nothing but plain data around
    /// them (`Trusted.MirSemantics.isIteratorTyV2`).
    pub(crate) fn is_iterator_v2(&self) -> bool {
        self.slice_iterator_fields().is_some() && self.is_ptr_or_ref_struct_v2()
            || self.is_range_data_v2() && !self.is_supported_v2_data()
    }

    /// Whether every reference in this type, a field of the state of a slice
    /// iterator or the item of one, is to elements that every model of Profile
    /// v2 iterates over (`Trusted.MirSemantics.itemsAreScalarV2`).
    fn items_are_scalar_v2(&self) -> bool {
        match self {
            Self::Ref { pointee, .. } => match &**pointee {
                Self::Slice { elem } => elem.is_array_eq_elem_supported(),
                elem => elem.is_array_eq_elem_supported(),
            },
            Self::Tuple { fields } if fields.len() == 2 => {
                fields.iter().all(Self::items_are_scalar_v2)
            }
            _ => true,
        }
    }

    /// Whether this type is an iterator that only the sequential Profile v2
    /// model has (`Trusted.MirSemantics.isSequentialIteratorV2`). Every model
    /// has slice iterators over scalars, `Range<usize>`, and `Rev` of one.
    fn is_sequential_iterator_v2(&self) -> bool {
        let in_every_model = match self {
            Self::Range { .. } => true,
            Self::Struct(sty) => match (self.slice_iterator_fields(), sty.fields()) {
                (Some(_), fields) => fields.iter().all(Self::items_are_scalar_v2),
                (None, fields) => matches!(fields, [Self::Range { .. }]),
            },
            _ => false,
        };
        self.is_iterator_v2() && !in_every_model
    }

    /// Whether a place of this type holds a reference, or owns a buffer that
    /// does (`Trusted.MirSemantics.tyHasRefLeafV2`).
    fn has_ref_leaf_v2(&self) -> bool {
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

    /// Whether this type holds, by value, a reference to a place that holds
    /// references (`Trusted.MirSemantics.tyHasRefToHolderV2`).
    pub fn has_ref_to_holder_v2(&self) -> bool {
        match self {
            Self::Ref { pointee, .. } => pointee.has_ref_leaf_v2(),
            Self::Option { elem } | Self::Array { elem, .. } | Self::UnsafeCell { inner: elem } => {
                elem.has_ref_to_holder_v2()
            }
            Self::Tuple { fields } => fields.iter().any(Self::has_ref_to_holder_v2),
            Self::Struct(sty) => sty.fields().iter().any(Self::has_ref_to_holder_v2),
            Self::AdtEnum(aty) => aty.variants().iter().any(Self::has_ref_to_holder_v2),
            _ => false,
        }
    }

    /// Whether only the sequential Profile v2 model follows the references in
    /// this type (`Trusted.MirSemantics.tyNeedsRefHolderV2`):
    ///
    /// - It holds a reference to a place that holds references, other than an
    ///   `&&T` to a flat `T`.
    /// - A struct in it has references and a field that
    ///   [`Self::is_ptr_or_ref_struct_field_v2`] refuses, such as an
    ///   `Option<&T>`, a `&&T`, or a `Range<usize>`.
    /// - A payload enum in it holds other references than
    ///   [`Self::is_ref_enum_v2`] admits.
    /// - It holds a range that the other models lack
    ///   ([`Self::is_sequential_iterator_v2`]), a reference to an iterator
    ///   other than the `&mut` that `Iterator::next` takes, or the `Option` of
    ///   an item that is not scalar. To the other models the state of a slice
    ///   iterator is a struct with a slice.
    pub fn needs_ref_holder_v2(&self) -> bool {
        match self {
            Self::Ref { mutability: Mutability::Shared, pointee } => {
                let pointee = match &**pointee {
                    Self::Ref { pointee, .. } => pointee,
                    _ => pointee,
                };
                pointee.is_ref_holder_v2() || pointee.is_iterator_v2()
            }
            Self::Ref { mutability: Mutability::Mut, pointee } => {
                pointee.is_ref_holder_v2() || pointee.is_sequential_iterator_v2()
            }
            Self::Option { elem } if matches!(&**elem, Self::Tuple { .. }) => {
                !elem.items_are_scalar_v2()
            }
            Self::Option { elem } | Self::Array { elem, .. } | Self::UnsafeCell { inner: elem } => {
                elem.needs_ref_holder_v2()
            }
            Self::Struct(sty) => {
                self.has_ptr_or_ref_leaf_v2()
                    && !sty.fields().iter().all(Self::is_ptr_or_ref_struct_field_v2)
                    || self.is_sequential_iterator_v2() && self.slice_iterator_fields().is_none()
            }
            Self::Tuple { fields } => fields.iter().any(Self::needs_ref_holder_v2),
            Self::AdtEnum(aty) => {
                aty.variants().iter().any(Self::needs_ref_holder_v2)
                    || self.is_ref_holder_v2() && !self.is_ref_enum_v2()
            }
            _ => false,
        }
    }

    /// Whether this is an `Option` of a reference, as it is or in an
    /// `UnsafeCell` (`Trusted.MirSemantics.isOptionOfRefV2`).
    fn is_option_of_ref_v2(&self) -> bool {
        match self {
            Self::Option { elem } => matches!(&**elem, Self::Ref { .. }),
            Self::UnsafeCell { inner } => inner.is_option_of_ref_v2(),
            _ => false,
        }
    }

    /// Whether only the sequential Profile v2 model gives values of this type a
    /// size (`Trusted.MirSemantics.sizeOnlySequentialV2`).
    pub(crate) fn size_only_sequential_v2(&self) -> bool {
        self.is_option_of_ref_v2() || self.needs_ref_holder_v2()
    }
}
