// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Families of [`super::CoreCallOp`]: library calls that share one of its
//! constructors. Each family matches the inductive type of the same name in
//! `Trusted.MirAst` 1:1, which says what every operation is.
//!
//! The types that an operation takes and returns are those in the signature of
//! the library function, such as
//! "`pub fn insert(&mut self, index: usize, element: T)`".
//! https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/mod.rs#L2306

use serde::Serialize;

use super::{IntTy, IntWidth, Mutability, Ty};

/// `Trusted.MirAst.StructuralOp`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum StructuralOp {
    Clone { ty: Ty, copies: bool },
    Eq { ty: Ty, is_ne: bool },
    Cmp { ty: Ty },
}

impl StructuralOp {
    /// The types that the operation names (`StructuralOp.types`).
    pub fn types(&self) -> Vec<&Ty> {
        match self {
            Self::Clone { ty, .. } | Self::Eq { ty, .. } | Self::Cmp { ty } => vec![ty],
        }
    }

    /// Whether a call with arguments of types `args` and a destination of type
    /// `dst` has the types to which `Trusted.MirSemantics` gives a meaning
    /// (`execStructuralOpOutcome`).
    pub(super) fn types_match(&self, args: &[Ty], dst: &Ty) -> bool {
        match (self, args) {
            (Self::Clone { ty, .. }, [arg]) => {
                ty.is_owned_data() && is_ref_to(arg, Mutability::Shared, ty) && dst == ty
            }
            (Self::Eq { ty, .. }, [a, b]) => {
                is_compare_arg(a, ty) && is_compare_arg(b, ty) && *dst == Ty::Bool
            }
            (Self::Cmp { ty }, [a, b]) => {
                is_compare_arg(a, ty) && is_compare_arg(b, ty) && *dst == Ty::Ordering
            }
            _ => false,
        }
    }
}

/// `Trusted.MirAst.SliceOp`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum SliceOp {
    Swap { elem: Ty },
    Reverse { elem: Ty },
    BinarySearch(IntTy),
}

impl SliceOp {
    /// The types that the operation names (`SliceOp.types`).
    pub fn types(&self) -> Vec<&Ty> {
        match self {
            Self::Swap { elem } | Self::Reverse { elem } => vec![elem],
            Self::BinarySearch(_) => Vec::new(),
        }
    }

    /// Whether a call with arguments of types `args` and a destination of type
    /// `dst` has the types to which `Trusted.MirSemantics` gives a meaning
    /// (`execSliceOpOutcome`).
    pub(super) fn types_match(&self, args: &[Ty], dst: &Ty) -> bool {
        match (self, args) {
            (Self::Swap { elem }, [Ty::Ref { mutability: Mutability::Mut, pointee }, a, b]) => {
                (elem.is_sized_no_ref() || elem.is_owned_data())
                    && is_slice_of(pointee, elem)
                    && is_usize(a)
                    && is_usize(b)
                    && *dst == Ty::Unit
            }
            (Self::Reverse { elem }, [Ty::Ref { mutability: Mutability::Mut, pointee }]) => {
                (elem.is_sized_no_ref() || elem.is_owned_data())
                    && is_slice_of(pointee, elem)
                    && *dst == Ty::Unit
            }
            (Self::BinarySearch(int), [Ty::Ref { mutability: Mutability::Shared, pointee }, x]) => {
                let elem = Ty::Int(*int);
                is_slice_of(pointee, &elem)
                    && is_ref_to(x, Mutability::Shared, &elem)
                    && dst
                        .adt_result_payloads()
                        .is_some_and(|(ok, err)| is_usize(ok) && is_usize(err))
            }
            _ => false,
        }
    }
}

/// `Trusted.MirAst.VecOp`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum VecOp {
    IsEmpty,
    Clear,
    Truncate,
    Pop,
    Insert,
    Remove,
    SwapRemove,
    ExtendVec,
    IndexRange { mutability: Mutability },
    FromElem { elem: Ty, copies: bool, zeroes: bool },
    FromSlice { elem: Ty, copies: bool },
    MemTake { ty: Ty },
}

impl VecOp {
    /// The types that the operation names (`VecOp.types`).
    pub fn types(&self) -> Vec<&Ty> {
        match self {
            Self::FromElem { elem: ty, .. }
            | Self::FromSlice { elem: ty, .. }
            | Self::MemTake { ty } => vec![ty],
            Self::IsEmpty
            | Self::Clear
            | Self::Truncate
            | Self::Pop
            | Self::Insert
            | Self::Remove
            | Self::SwapRemove
            | Self::ExtendVec
            | Self::IndexRange { .. } => Vec::new(),
        }
    }

    /// Whether a call with arguments of types `args` and a destination of type
    /// `dst` has the types to which `Trusted.MirSemantics` gives a meaning
    /// (`execVecOpOutcome`).
    pub(super) fn types_match(&self, args: &[Ty], dst: &Ty) -> bool {
        match (self, args) {
            (Self::FromElem { elem, .. }, [value, count]) => {
                elem.is_owned_data() && value == elem && is_usize(count) && is_vec_of(dst, elem)
            }
            (
                Self::FromSlice { elem, .. },
                [Ty::Ref { mutability: Mutability::Shared, pointee }],
            ) => elem.is_owned_data() && is_slice_of(pointee, elem) && is_vec_of(dst, elem),
            (Self::MemTake { ty }, [arg]) => {
                let has_modeled_default =
                    matches!(ty, Ty::Int(_) | Ty::Bool | Ty::Vec { .. } | Ty::Option { .. })
                        || ty.adt_option_payload().is_some();
                has_modeled_default
                    && (ty.is_sized_no_ref() || ty.is_owned_data())
                    && is_ref_to(arg, Mutability::Mut, ty)
                    && dst == ty
            }
            (op, [Ty::Ref { mutability, pointee }, rest @ ..]) => {
                let Ty::Vec { elem } = &**pointee else {
                    return false;
                };
                let is_mut = *mutability == Mutability::Mut;
                match (op, rest) {
                    (Self::IsEmpty, []) => !is_mut && *dst == Ty::Bool,
                    (Self::Clear, []) => is_mut && *dst == Ty::Unit,
                    (Self::Truncate, [len]) => is_mut && is_usize(len) && *dst == Ty::Unit,
                    (Self::Pop, []) => {
                        is_mut
                            && (matches!(dst, Ty::Option { elem: payload } if payload == elem)
                                || dst.adt_option_payload() == Some(elem))
                    }
                    (Self::Insert, [index, value]) => {
                        is_mut && is_usize(index) && *value == **elem && *dst == Ty::Unit
                    }
                    (Self::Remove | Self::SwapRemove, [index]) => {
                        is_mut && is_usize(index) && *dst == **elem
                    }
                    (Self::ExtendVec, [other]) => {
                        is_mut && is_ref_to(other, Mutability::Shared, pointee) && *dst == Ty::Unit
                    }
                    (Self::IndexRange { mutability: out }, [range]) => {
                        mutability == out
                            && is_usize_slice_range(range)
                            && matches!(dst, Ty::Ref { mutability, pointee }
                                if mutability == out && is_slice_of(pointee, elem))
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }
}

impl Ty {
    /// Whether this is a scalar or an array of scalars, which are
    /// `TrivialClone` in every program (`Trusted.MirSemantics.isBytewiseTyV2`).
    pub(crate) fn is_bytewise_v2(&self) -> bool {
        match self {
            Self::Int(_) | Self::Float { .. } | Self::Bool | Self::Char => true,
            Self::Array { elem, .. } => elem.is_bytewise_v2(),
            _ => false,
        }
    }
}

/// The size of an operation that names `types`, for
/// `Terminator::ast_nodes`.
pub(super) fn ast_nodes(types: &[&Ty]) -> usize {
    2 + types.iter().map(|ty| ty.ast_nodes()).sum::<usize>()
}

fn is_usize(ty: &Ty) -> bool {
    *ty == Ty::Int(IntTy { width: IntWidth::Isize, signed: false })
}

fn is_ref_to(ty: &Ty, wanted: Mutability, to: &Ty) -> bool {
    matches!(ty, Ty::Ref { mutability, pointee } if *mutability == wanted && **pointee == *to)
}

/// Whether `arg` is `&ty` or `&&ty`, for owned data `ty` or a slice of it
/// (`Trusted.MirSemantics.readCmpArgV2`).
fn is_compare_arg(arg: &Ty, ty: &Ty) -> bool {
    let is_data = match ty {
        Ty::Slice { elem } => elem.is_owned_data(),
        _ => ty.is_owned_data(),
    };
    is_data
        && match arg {
            Ty::Ref { mutability: Mutability::Shared, pointee } => {
                **pointee == *ty || is_ref_to(pointee, Mutability::Shared, ty)
            }
            _ => false,
        }
}

fn is_vec_of(ty: &Ty, wanted: &Ty) -> bool {
    matches!(ty, Ty::Vec { elem } if **elem == *wanted)
}

fn is_slice_of(ty: &Ty, wanted: &Ty) -> bool {
    matches!(ty, Ty::Slice { elem } if **elem == *wanted)
}

/// Whether `ty` has the representation of a `core::ops` range over `usize`
/// (`Trusted.MirSemantics.sliceRangeBoundsV2`). Capture lowers the ranges
/// without a `Ty::Range*` form to structs, and accepts no other type as an
/// index (`extract::vec_index_range_op`).
fn is_usize_slice_range(ty: &Ty) -> bool {
    match ty {
        Ty::Range { elem } | Ty::RangeFrom { elem } | Ty::RangeTo { elem } => is_usize(elem),
        Ty::Struct(sty) if sty.is_synthetic() => match sty.fields() {
            [] => true,
            [end] => is_usize(end),
            [start, end, Ty::Bool] => is_usize(start) && is_usize(end),
            _ => false,
        },
        _ => false,
    }
}
