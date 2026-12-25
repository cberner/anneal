// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Recursive data types.
//!
//! A capture writes `struct List(Option<Box<List>>)` as a `Ty::RecAdt` whose
//! definition names itself with `Ty::RecSelf`. Only a `Box` or `Vec` may hold
//! the self reference, so a value always has a finite layout. These functions
//! match `Trusted.MirSemantics.{substRecSelfV2, recTyWfV2, recResolveV2}`.

use alloc::{borrow::Cow, boxed::Box, vec::Vec};

use crate::ir::{AdtEnumTy, StructTy, Ty, UnionTy};

/// The recursive type that is being unfolded: its id and definition.
pub type RecScope<'a> = Option<(u32, &'a Ty)>;

/// Replace each `RecSelf` of recursive type `id` in `ty` by `with`. The
/// definition of another recursive type is left alone, because it may only
/// name itself.
pub fn subst_rec_self(id: u32, with: &Ty, ty: &Ty) -> Ty {
    let go = |t: &Ty| Box::new(subst_rec_self(id, with, t));
    let go_all = |tys: &[Ty]| tys.iter().map(|t| subst_rec_self(id, with, t)).collect::<Vec<_>>();
    match ty {
        Ty::RecSelf { id: named } if *named == id => with.clone(),
        Ty::Tuple { fields } => Ty::Tuple { fields: go_all(fields) },
        Ty::Ref { mutability, pointee } => {
            Ty::Ref { mutability: *mutability, pointee: go(pointee) }
        }
        Ty::RawPtr { mutability, pointee } => {
            Ty::RawPtr { mutability: *mutability, pointee: go(pointee) }
        }
        Ty::Slice { elem } => Ty::Slice { elem: go(elem) },
        Ty::Array { elem, len } => Ty::Array { elem: go(elem), len: *len },
        Ty::Vec { elem } => Ty::Vec { elem: go(elem) },
        Ty::Box { pointee } => Ty::Box { pointee: go(pointee) },
        Ty::RangeTo { elem } => Ty::RangeTo { elem: go(elem) },
        Ty::RangeFrom { elem } => Ty::RangeFrom { elem: go(elem) },
        Ty::Range { elem } => Ty::Range { elem: go(elem) },
        Ty::Option { elem } => Ty::Option { elem: go(elem) },
        Ty::UnsafeCell { inner } => Ty::UnsafeCell { inner: go(inner) },
        Ty::Atomic { inner } => Ty::Atomic { inner: go(inner) },
        Ty::Struct(sty) => Ty::Struct(StructTy { fields: go_all(&sty.fields), ..sty.clone() }),
        Ty::Union(uty) => {
            Ty::Union(UnionTy { layout: uty.layout.clone(), fields: go_all(&uty.fields) })
        }
        Ty::AdtEnum(aty) => Ty::AdtEnum(Box::new(AdtEnumTy {
            layout: aty.layout.clone(),
            local: aty.local,
            variants: go_all(&aty.variants),
        })),
        other => other.clone(),
    }
}

/// The definition of recursive type `id` with each self reference unfolded
/// once.
pub fn unfold_rec(id: u32, defn: &Ty) -> Ty {
    subst_rec_self(id, &Ty::RecAdt { id, defn: Box::new(defn.clone()) }, defn)
}

/// The type to look through for the fields and variants of `ty`: the unfolded
/// definition of a recursive type, or `ty` itself.
pub fn unfolded(ty: &Ty) -> Cow<'_, Ty> {
    match ty {
        Ty::RecAdt { id, defn } => Cow::Owned(unfold_rec(*id, defn)),
        other => Cow::Borrowed(other),
    }
}

/// `ty` with the self references of `scope` closed, or `None` if it is not
/// well formed.
pub fn resolve_rec(scope: RecScope<'_>, ty: &Ty) -> Option<Ty> {
    let closed = match scope {
        Some((id, defn)) => {
            subst_rec_self(id, &Ty::RecAdt { id, defn: Box::new(defn.clone()) }, ty)
        }
        None => ty.clone(),
    };
    is_rec_ty_well_formed(&closed).then_some(closed)
}

/// Whether each `RecSelf` in `ty` is directly under a `Box` or `Vec` of the
/// definition that it names, and each `RecAdt` carries its own struct or enum
/// (`recTyWfV2 none`).
pub fn is_rec_ty_well_formed(ty: &Ty) -> bool {
    rec_ty_well_formed_in(None, ty)
}

fn rec_ty_well_formed_in(scope: Option<u32>, ty: &Ty) -> bool {
    let all = |tys: &[Ty]| tys.iter().all(|t| rec_ty_well_formed_in(scope, t));
    match ty {
        Ty::RecSelf { .. } => false,
        Ty::Box { pointee: inner } | Ty::Vec { elem: inner } => match inner.as_ref() {
            Ty::RecSelf { id } => scope == Some(*id),
            other => rec_ty_well_formed_in(scope, other),
        },
        Ty::RecAdt { id, defn } => {
            let named = match defn.as_ref() {
                Ty::Struct(sty) => sty.layout.id == *id,
                Ty::AdtEnum(aty) => aty.layout.id == *id,
                _ => false,
            };
            scope != Some(*id) && named && rec_ty_well_formed_in(Some(*id), defn)
        }
        Ty::Tuple { fields } => all(fields),
        Ty::Struct(sty) => all(&sty.fields),
        Ty::Union(uty) => all(&uty.fields),
        Ty::AdtEnum(aty) => all(&aty.variants),
        Ty::Ref { pointee: inner, .. }
        | Ty::RawPtr { pointee: inner, .. }
        | Ty::Slice { elem: inner }
        | Ty::Array { elem: inner, .. }
        | Ty::RangeTo { elem: inner }
        | Ty::RangeFrom { elem: inner }
        | Ty::Range { elem: inner }
        | Ty::Option { elem: inner }
        | Ty::UnsafeCell { inner }
        | Ty::Atomic { inner } => rec_ty_well_formed_in(scope, inner),
        Ty::Bool
        | Ty::Char
        | Ty::Ordering
        | Ty::Unit
        | Ty::Never
        | Ty::Int(_)
        | Ty::Enum(_)
        | Ty::OverflowPair(_)
        | Ty::Str
        | Ty::NonZero(_)
        | Ty::Float { .. }
        | Ty::Simd { .. }
        | Ty::FmtFormatter
        | Ty::OpaqueBoxedError
        | Ty::OpaquePanicLocation
        | Ty::OpaqueHandle(_)
        | Ty::FnDef { .. }
        | Ty::FnPtr { .. }
        | Ty::DynTrait { .. }
        | Ty::DynMetadata { .. }
        | Ty::Unsupported => true,
    }
}
