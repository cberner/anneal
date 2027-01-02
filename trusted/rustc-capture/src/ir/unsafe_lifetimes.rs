// Copyright 2027 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Which bodies can give a reference a lifetime that nothing checks.
//!
//! A reference that a function returns, or stores where its caller finds it,
//! has a lifetime in the signature, and a safe caller relies on it: it uses
//! the reference for that long, and the borrow that the lifetime comes from
//! ends with it. Captured MIR has no lifetimes, so the model checks none, and a
//! claim says nothing of them. For most functions the borrow checker has
//! checked them. It has not if `unsafe` code makes up the lifetime, which then
//! has to keep this rule itself (`src/behavior-considered-undefined.md:42-44`,
//! `rust-lang/reference` `ad35aca481751a06afeb23820a672b0f3b11a476`):
//!
//! > "For references, the liveness duration is upper-bounded by the syntactic
//! > lifetime assigned by the borrow checker; it cannot be live any *longer*
//! > than that lifetime."
//!
//! [`Body::makes_up_lifetimes`] finds the bodies that can do this, and
//! `cargo anneal verify` names them in the receipt.

use super::{
    Ty,
    body::Body,
    iterators::{operand_ty, place_ty},
    rvalues::{CastKind, Place, PlaceElem, Rvalue, Statement},
    terminators::Terminator,
};

/// Whether a value of type `ty` leads to a reference, also through pointers,
/// or to something whose type hides whether it does. A function pointer counts,
/// because a call through it can return one.
fn leads_to_reference(ty: &Ty) -> bool {
    let mut found = false;
    ty.for_each_nested(&mut |part| {
        found |= matches!(
            part,
            Ty::Ref { .. }
                | Ty::FnPtr { .. }
                | Ty::DynTrait { .. }
                | Ty::FmtFormatter
                | Ty::OpaqueHandle(_)
        );
    });
    found
}

/// Whether `ty` contains a raw pointer that leads to a reference.
fn has_raw_ptr_to_reference(ty: &Ty) -> bool {
    let mut found = false;
    ty.for_each_nested(&mut |part| {
        found |= matches!(part, Ty::RawPtr { pointee, .. } if leads_to_reference(pointee));
    });
    found
}

impl Body {
    /// Whether the body can give a reference a lifetime that the borrow checker
    /// has not checked. Each way to do so needs `unsafe` code:
    ///
    /// - a `transmute` of something that leads to references, or to it;
    /// - a borrow of what a raw pointer leads to, also by a library operation,
    ///   such as `slice::from_raw_parts`;
    /// - a raw pointer that leads to references, which a cast gives another
    ///   lifetime, or through which the body copies them. This also finds a
    ///   body that only passes such a pointer on.
    ///
    /// No union is among them, because capture admits none with a pointer
    /// inside (`UnionTy::try_new`). A place or operand without a known type
    /// counts as the worst one.
    ///
    /// The types have to show it. `unsafe` code can also get at a reference
    /// through a raw pointer to something else, such as a number that is stored
    /// next to it, and this does not find that.
    pub(super) fn makes_up_lifetimes(&self) -> bool {
        // A stub has no code. Its contract describes what it returns.
        if self.is_external {
            return false;
        }
        let mut found = false;
        self.for_each_body_ty(&mut |ty| found |= has_raw_ptr_to_reference(ty));
        found
            || self.blocks.iter().any(|block| {
                block.statements.iter().any(|stmt| self.statement_makes_up_lifetime(stmt))
                    || self.call_borrows_raw(&block.terminator)
            })
    }

    fn statement_makes_up_lifetime(&self, stmt: &Statement) -> bool {
        let (Statement::Assign { value, .. } | Statement::AssignPlace { value, .. }) = stmt else {
            return false;
        };
        match value {
            Rvalue::Ref { place, .. } => self.is_behind_raw_ptr(place),
            Rvalue::Cast { cast_kind: CastKind::Transmute, operand, ty } => {
                leads_to_reference(ty)
                    || operand_ty(&self.local_tys, operand)
                        .map_or(true, |ty| leads_to_reference(&ty))
            }
            _ => false,
        }
    }

    /// Whether `place` is behind a raw pointer.
    fn is_behind_raw_ptr(&self, place: &Place) -> bool {
        let Place { local, projection } = place;
        (0..projection.len()).filter(|&i| projection[i] == PlaceElem::Deref).any(|i| {
            let pointer = Place { local: *local, projection: projection[..i].to_vec() };
            matches!(place_ty(&self.local_tys, &pointer), Ok(Ty::RawPtr { .. }) | Err(_))
        })
    }

    /// Whether `terminator` is a library operation that takes a raw pointer and
    /// returns something that leads to references.
    fn call_borrows_raw(&self, terminator: &Terminator) -> bool {
        let Terminator::CoreCall { args, dst, .. } = terminator else {
            return false;
        };
        place_ty(&self.local_tys, dst).map_or(true, |ty| leads_to_reference(&ty))
            && args.iter().any(|arg| {
                matches!(operand_ty(&self.local_tys, arg), Ok(Ty::RawPtr { .. }) | Err(_))
            })
    }
}
