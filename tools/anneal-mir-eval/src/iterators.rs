// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Which structs of the running program are iterators.
//!
//! A struct of the captured crate can have the same fields as the private state
//! of an iterator. Lean tells the iterator by a layout id above `u32::MAX`
//! (`Trusted.MirSemantics.isIteratorStateV2`), which the capture JSON does not
//! carry. But only an iterator is made or taken by an iterator operation, so
//! the operations of a program tell the two apart. An iterator that no
//! operation of the program uses counts as an ordinary struct, and no captured
//! body can look at its private fields.

extern crate std;

use alloc::{collections::BTreeSet, rc::Rc};
use core::{cell::RefCell, ptr};

use crate::{
    ir::{CoreCallOp, Program, ProjectionElem, Terminator, Ty},
    target::with_target_layout,
};

const fn is_iterator_op(op: &CoreCallOp) -> bool {
    matches!(
        op,
        CoreCallOp::SliceIter
            | CoreCallOp::SliceChunksExact
            | CoreCallOp::SliceEnumerate
            | CoreCallOp::SliceZip
            | CoreCallOp::SliceIntoIter
            | CoreCallOp::SliceNext
            | CoreCallOp::Iterator { .. }
    )
}

/// The type of the place that `projection` selects in a place of type `ty`.
fn place_ty<'a>(mut ty: &'a Ty, projection: &'a [ProjectionElem]) -> Option<&'a Ty> {
    for elem in projection {
        ty = match (elem, ty) {
            (ProjectionElem::Field { ty, .. }, _) => ty,
            (ProjectionElem::Downcast { .. }, _) => ty,
            (ProjectionElem::Deref, Ty::Ref { pointee, .. } | Ty::Box { pointee }) => pointee,
            (
                ProjectionElem::Index { .. } | ProjectionElem::ConstantIndex { .. },
                Ty::Array { elem, .. } | Ty::Slice { elem },
            ) => elem,
            _ => return None,
        };
    }
    Some(ty)
}

/// Layout ids of the structs that the iterator operations of `program` take, by
/// value or behind a reference, or return. An id identifies a struct within a
/// program.
fn iterator_layout_ids(program: &Program) -> BTreeSet<u32> {
    let mut ids = BTreeSet::new();
    for body in &program.bodies {
        for bb in &body.blocks {
            let Terminator::CoreCall { op, args, dst, .. } = &bb.terminator else { continue };
            if !is_iterator_op(op) {
                continue;
            }
            let args = args.iter().filter_map(|arg| arg.as_place());
            let places = args.map(|(local, projection, _)| (local, projection));
            for (local, projection) in places.chain([(dst.local, dst.projection.as_slice())]) {
                let Some(ty) = body.local_tys.get(local as usize) else { continue };
                let ty = match place_ty(ty, projection) {
                    Some(Ty::Ref { pointee, .. }) => Some(pointee.as_ref()),
                    ty => ty,
                };
                if let Some(Ty::Struct(sty)) = ty {
                    ids.insert(sty.layout.id);
                }
            }
        }
    }
    ids
}

struct Running {
    program: *const Program,
    iterators: BTreeSet<u32>,
}

std::thread_local! {
    static RUNNING: RefCell<Option<Rc<Running>>> = const { RefCell::new(None) };
}

/// Run `f` for `program`: with the data layout of its target in effect
/// ([`with_target_layout`]) and with its iterators known to the predicates on
/// types.
pub fn with_program<R>(program: &Program, f: impl FnOnce() -> R) -> R {
    struct ResetGuard(Option<Rc<Running>>);
    impl Drop for ResetGuard {
        fn drop(&mut self) {
            RUNNING.with(|running| running.replace(self.0.take()));
        }
    }
    let known = RUNNING.with(|running| {
        running.borrow().as_ref().is_some_and(|running| ptr::eq(running.program, program))
    });
    // The enclosing call borrows the program, so the address identifies it.
    let _guard = (!known).then(|| {
        let running = Rc::new(Running { program, iterators: iterator_layout_ids(program) });
        ResetGuard(RUNNING.with(|cell| cell.replace(Some(running))))
    });
    with_target_layout(program.target.layout(), f)
}

/// Whether the struct with layout id `id` is an iterator of the running
/// program, if it has the fields of one.
///
/// # Panics
///
/// If no program is set ([`with_program`]). The fields alone cannot tell an
/// iterator from a struct of the crate, and to guess wrong skips a check.
pub(crate) fn may_be_iterator(id: u32) -> bool {
    RUNNING.with(|running| {
        let running = running.borrow();
        let running = running.as_ref().expect("a struct type needs `with_program`");
        running.iterators.contains(&id)
    })
}
