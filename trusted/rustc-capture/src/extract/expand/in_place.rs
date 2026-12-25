// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The places that a call passes to its callee.
//!
//! A moved argument is special in a call:
//!
//! > for `Call` it allows the argument to be passed to the callee "in-place",
//! > i.e. the callee might just get a reference to this place instead of a full
//! > copy. Miri implements this with a combination of aliasing model
//! > "protectors" and putting `uninit` into the place.
//!
//! The place of the result is treated in the same way, for this reason:
//!
//! > These places need to be protected to make sure the program cannot tell
//! > whether the argument/return value was actually copied or passed in-place.
//!
//! So any use of such a place during the call is undefined behavior. The model
//! has no protectors and refuses a call that passes a local in memory
//! (`callInPlaceArgsV2` and `localIsIndirectV2` in
//! `Trusted.MirSemantics.Step.CallsTermV2`). A library body that replaces the
//! call copies the values, so a use of the places during the call would have
//! defined behavior. Only code with a pointer to such a place can use it, since
//! the body has locals of its own. So capture replaces a call only if no such
//! pointer can exist ([`check`]).
//!
//! https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1316-L1320
//! https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/machine.rs#L523-L534

use rustc_middle::{mir, ty::TyCtxt};

use super::Result;

/// Refuse the call that ends block `call` of `body` if a pointer to a place
/// that it passes may exist when it starts, or if two of the places overlap.
/// The place of the result must also mean the same after the call. `rustc`
/// borrows one that an index selects before it runs the body, but the model
/// cannot borrow a place that holds no value yet.
pub(super) fn check<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    call: mir::BasicBlock,
) -> Result<()> {
    let term = body.basic_blocks[call].terminator.as_ref();
    let Some(mir::TerminatorKind::Call { args, destination, .. }) = term.map(|term| &term.kind)
    else {
        return Err("not a call".into());
    };
    let moved = args.iter().filter_map(|arg| match arg.node {
        mir::Operand::Move(place) => Some(place),
        mir::Operand::Copy(_) | mir::Operand::Constant(_) | mir::Operand::RuntimeChecks(_) => None,
    });
    let mut passed: Vec<mir::Place<'_>> = Vec::new();
    for place in moved.chain([*destination]) {
        if place.is_indirect() {
            return Err("the call passes a place behind a pointer".into());
        }
        if passed.iter().any(|&other| may_overlap(tcx, body, other, place)) {
            return Err(format!("the call passes parts of {:?} twice", place.local));
        }
        if may_be_borrowed(body, place.local, call) {
            return Err(format!(
                "a pointer to {:?}, which the call passes, may exist",
                place.local
            ));
        }
        passed.push(place);
    }
    if destination.projection.iter().any(|elem| matches!(elem, mir::ProjectionElem::Index(_))) {
        return Err("the call stores its result at an index".into());
    }
    Ok(())
}

/// Whether two places may share memory, if no pointer leads from one local into
/// another. Two fields of a place are disjoint, except those of a union.
pub(super) fn may_overlap<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    a: mir::Place<'tcx>,
    b: mir::Place<'tcx>,
) -> bool {
    use mir::ProjectionElem::{Deref, Downcast, Field};
    if a.local != b.local {
        return false;
    }
    for (i, pair) in a.projection.iter().zip(b.projection).enumerate() {
        match pair {
            (Deref, Deref) => {}
            (Downcast(_, x), Downcast(_, y)) if x == y => {}
            (Field(x, _), Field(y, _)) if x == y => {}
            (Field(..), Field(..)) => {
                let owner = mir::Place::ty_from(a.local, &a.projection[..i], body, tcx);
                return owner.ty.is_union();
            }
            _ => return true,
        }
    }
    true
}

/// Whether a pointer to `local` that this body made may be left at the end of
/// block `end`. A pointer is made by borrowing the local or a part of it, and
/// the `drop` of its type gets one, too. None is left once the storage of the
/// local ends or starts anew.
fn may_be_borrowed(body: &mir::Body<'_>, local: mir::Local, end: mir::BasicBlock) -> bool {
    let is_part = |place: &mir::Place<'_>| place.local == local && !place.is_indirect();
    let after = |bb: mir::BasicBlock, mut borrowed: bool| {
        for stmt in &body.basic_blocks[bb].statements {
            match &stmt.kind {
                mir::StatementKind::StorageLive(l) | mir::StatementKind::StorageDead(l)
                    if *l == local =>
                {
                    borrowed = false;
                }
                mir::StatementKind::Assign(assign) => {
                    if let mir::Rvalue::Ref(_, _, place)
                    | mir::Rvalue::RawPtr(_, place)
                    | mir::Rvalue::Reborrow(_, _, place) = &assign.1
                        && is_part(place)
                    {
                        borrowed = true;
                    }
                }
                _ => {}
            }
        }
        borrowed
    };
    let mut at_start = vec![false; body.basic_blocks.len()];
    let mut pending: Vec<_> = body.basic_blocks.indices().collect();
    while let Some(bb) = pending.pop() {
        let Some(term) = &body.basic_blocks[bb].terminator else { continue };
        let dropped =
            matches!(&term.kind, mir::TerminatorKind::Drop { place, .. } if is_part(place));
        if dropped || after(bb, at_start[bb.as_usize()]) {
            for next in term.successors() {
                if !std::mem::replace(&mut at_start[next.as_usize()], true) {
                    pending.push(next);
                }
            }
        }
    }
    after(end, at_start[end.as_usize()])
}
