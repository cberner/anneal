// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! MIR blocks that no fault-free run enters, because capture replaces them with
//! a faulting block, and what they refer to.

use rustc_middle::mir::{self, visit::Visitor};
use rustc_middle::ty::TyCtxt;
use rustc_middle::ty::adjustment::PointerCoercion;

/// For each block of `body`, whether no fault-free run of the program enters
/// it.
///
/// `faults` holds for the blocks that capture replaced with one that faults at
/// once, and `panics` for those that it replaced with one that panics. The
/// program enters the same blocks as the captured body, with one exception: it
/// can build a panic message in several blocks, where the captured body panics
/// in the first one. The program then runs the others too, so this leaves them
/// out.
pub(super) fn blocks(
    body: &mir::Body<'_>,
    faults: impl Fn(usize) -> bool,
    panics: impl Fn(usize) -> bool,
) -> Vec<bool> {
    let (mut panicked, others): (Vec<_>, Vec<_>) =
        body.basic_blocks.indices().partition(|block| panics(block.as_usize()));
    let mut faulting = vec![false; body.basic_blocks.len()];
    for block in others {
        faulting[block.as_usize()] = faults(block.as_usize());
    }
    while let Some(block) = panicked.pop() {
        let data = &body.basic_blocks[block];
        for target in data.terminator.iter().flat_map(mir::Terminator::successors) {
            // The captured panic unwinds to the same block as the program.
            let unwinds = body.basic_blocks[target].is_cleanup && !data.is_cleanup;
            if !unwinds && std::mem::take(&mut faulting[target.as_usize()]) {
                panicked.push(target);
            }
        }
    }
    faulting
}

/// The mentioned items of the blocks of `body` for which `faulting` holds.
///
/// `rustc` records the mentioned items of a whole body, but not the block of
/// each one. This collects them in the same places as its
/// `MentionedItemsVisitor`, for some of the blocks. An item that it misses is
/// checked like the items of every other block.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/mentioned_items.rs#L37-L120
pub(super) fn mentioned_items<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    faulting: &[bool],
) -> Vec<mir::MentionedItem<'tcx>> {
    let mut visitor = MentionedItems { tcx, body, items: Vec::new() };
    for (block, data) in body.basic_blocks.iter_enumerated() {
        if faulting[block.as_usize()] {
            visitor.visit_basic_block_data(block, data);
        }
    }
    visitor.items
}

struct MentionedItems<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a mir::Body<'tcx>,
    items: Vec<mir::MentionedItem<'tcx>>,
}

impl<'tcx> Visitor<'tcx> for MentionedItems<'_, 'tcx> {
    fn visit_terminator(&mut self, terminator: &mir::Terminator<'tcx>, location: mir::Location) {
        self.super_terminator(terminator, location);
        match &terminator.kind {
            mir::TerminatorKind::Call { func, .. } | mir::TerminatorKind::TailCall { func, .. } => {
                self.items.push(mir::MentionedItem::Fn(func.ty(self.body, self.tcx)));
            }
            mir::TerminatorKind::Drop { place, .. } => {
                self.items.push(mir::MentionedItem::Drop(place.ty(self.body, self.tcx).ty));
            }
            _ => {}
        }
    }

    fn visit_rvalue(&mut self, rvalue: &mir::Rvalue<'tcx>, location: mir::Location) {
        self.super_rvalue(rvalue, location);
        let mir::Rvalue::Cast(mir::CastKind::PointerCoercion(coercion, _), operand, target_ty) =
            rvalue
        else {
            return;
        };
        let source_ty = operand.ty(self.body, self.tcx);
        self.items.push(match coercion {
            PointerCoercion::Unsize => {
                mir::MentionedItem::UnsizeCast { source_ty, target_ty: *target_ty }
            }
            PointerCoercion::ClosureFnPointer(_) => mir::MentionedItem::Closure(source_ty),
            PointerCoercion::ReifyFnPointer(_) => mir::MentionedItem::Fn(source_ty),
            _ => return,
        });
    }
}
