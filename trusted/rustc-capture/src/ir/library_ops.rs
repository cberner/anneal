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

use std::collections::BTreeSet;

use serde::Serialize;

use super::{Body, IntTy, IntWidth, Mutability, StructTy, Ty};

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
    PushDrop,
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
            | Self::PushDrop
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
                    (Self::PushDrop, [value]) => is_mut && *value == **elem && *dst == Ty::Unit,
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

/// `Trusted.MirAst.BTreeSetOp`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum BTreeSetOp {
    New { elem: Ty },
    Len { elem: Ty },
    Contains { elem: Ty },
    Insert { elem: Ty },
}

impl BTreeSetOp {
    /// The types that the operation names (`BTreeSetOp.types`).
    pub fn types(&self) -> Vec<&Ty> {
        match self {
            Self::New { elem }
            | Self::Len { elem }
            | Self::Contains { elem }
            | Self::Insert { elem } => vec![elem],
        }
    }

    /// Whether a call with arguments of types `args` and a destination of type
    /// `dst` has the types to which `Trusted.MirSemantics` gives a meaning
    /// (`execBTreeSetOpOutcome`).
    pub(super) fn types_match(&self, args: &[Ty], dst: &Ty) -> bool {
        let is_set_ref = |arg: &Ty, wanted: Mutability, elem: &Ty| {
            matches!(arg, Ty::Ref { mutability, pointee }
                if *mutability == wanted && is_btree_set_of(pointee, elem))
        };
        match (self, args) {
            (Self::New { elem }, []) => is_btree_set_of(dst, elem),
            (Self::Len { elem }, [set]) => {
                is_set_ref(set, Mutability::Shared, elem) && is_usize(dst)
            }
            (Self::Contains { elem }, [set, value]) => {
                is_set_ref(set, Mutability::Shared, elem)
                    && is_ref_to(value, Mutability::Shared, elem)
                    && *dst == Ty::Bool
            }
            (Self::Insert { elem }, [set, value]) => {
                is_set_ref(set, Mutability::Mut, elem) && value == elem && *dst == Ty::Bool
            }
            _ => false,
        }
    }
}

/// Whether `ty` is the translation of `BTreeSet<elem>`
/// (`Trusted.MirSemantics.isBTreeSetTyV2`).
fn is_btree_set_of(ty: &Ty, elem: &Ty) -> bool {
    matches!(ty, Ty::Struct(sty)
        if sty.modeled_library_type() == Some(BTREE_SET)
            && matches!(sty.fields(), [elems] if is_vec_of(elems, elem)))
}

const BTREE_SET: &str = "alloc::collections::BTreeSet";

/// The library types that capture translates to a stand-in for their
/// representation (`Trusted.MirSemantics.CollectionContracts`): the start of
/// the key of such a struct (`extract::types::std_adt_key`), and the public
/// path of the type.
const MODELED_LIBRARY_TYPES: &[(&str, &str)] =
    &[("anneal:adt:v1:alloc::collections::btree::set::BTreeSet<", BTREE_SET)];

impl StructTy {
    /// The public path of the library type that this struct is a stand-in for.
    fn modeled_library_type(&self) -> Option<&'static str> {
        let key = self.synthetic.as_deref()?;
        MODELED_LIBRARY_TYPES
            .iter()
            .find_map(|(prefix, path)| key.starts_with(prefix).then_some(*path))
    }
}

/// The public paths, in ascending order, of the library types that `bodies`
/// mention and that capture translates to a stand-in for their representation.
pub(crate) fn modeled_library_types(bodies: &[Body]) -> Vec<&'static str> {
    let mut structs = Vec::new();
    for body in bodies {
        body.collect_synthetic_structs(&mut structs);
    }
    let paths: BTreeSet<_> = structs.iter().filter_map(StructTy::modeled_library_type).collect();
    paths.into_iter().collect()
}

/// Check the signatures of the assumed foreign functions among `bodies`, if
/// these mention a library type that has a stand-in. Foreign code finds the
/// real type in memory, about which a contract over the stand-in says nothing.
/// So the signature must not contain the type, nor anything behind which
/// [`Ty`] does not tell the types: a function pointer or a trait object, also
/// the one in a `Formatter`.
///
/// This does not cover everything that foreign code could reach: a pointer to
/// another type may lead to a set next to it. Nor does it cover functions
/// written in Rust, of which sound ones do not look at the private fields of a
/// library type. A receipt tells the author of a contract to describe the
/// elements of a set and not its bytes.
pub(super) fn check_foreign_signatures(bodies: &[Body]) -> Result<(), String> {
    let modeled = modeled_library_types(bodies);
    if modeled.is_empty() {
        return Ok(());
    }
    for body in bodies.iter().filter(|body| body.is_external && !body.abi.is_rust()) {
        let mut found = None;
        for ty in &body.local_tys {
            ty.for_each_nested(&mut |part| {
                found = found.or(match part {
                    Ty::Struct(sty) => sty.modeled_library_type(),
                    Ty::FnPtr { .. } => Some("a function pointer"),
                    Ty::DynTrait { .. } | Ty::DynMetadata { .. } | Ty::OpaqueBoxedError => {
                        Some("a trait object")
                    }
                    Ty::FmtFormatter => Some("a `Formatter`"),
                    Ty::OpaqueHandle(_) => Some("a struct with hidden fields"),
                    Ty::Bool
                    | Ty::Char
                    | Ty::Ordering
                    | Ty::Unit
                    | Ty::Never
                    | Ty::OpaquePanicLocation
                    | Ty::Int(_)
                    | Ty::NonZero(_)
                    | Ty::Float { .. }
                    | Ty::Simd { .. }
                    | Ty::OverflowPair(_)
                    | Ty::Enum(_)
                    | Ty::FnDef { .. }
                    | Ty::Str
                    | Ty::RecSelf { .. }
                    | Ty::RecAdt { .. }
                    | Ty::Union(_)
                    | Ty::Tuple { .. }
                    | Ty::AdtEnum(_)
                    | Ty::Ref { .. }
                    | Ty::RawPtr { .. }
                    | Ty::Slice { .. }
                    | Ty::Array { .. }
                    | Ty::Vec { .. }
                    | Ty::Box { .. }
                    | Ty::RangeTo { .. }
                    | Ty::RangeFrom { .. }
                    | Ty::Range { .. }
                    | Ty::Option { .. }
                    | Ty::UnsafeCell { .. }
                    | Ty::Atomic { .. } => None,
                });
            });
        }
        if let Some(part) = found {
            return Err(format!(
                "assumed foreign function {} is unsupported: {part} in its signature may lead to \
                 `{}`, and the model does not represent it as it is in memory",
                body.identity,
                modeled.join("` or `")
            ));
        }
    }
    Ok(())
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
