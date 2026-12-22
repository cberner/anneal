// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use super::*;
use crate::ir::NeonOp;

// Match the closed fragment of singleArrayAccessV2. A second access, an
// extra pointer use, a different span or a branch must keep mixed reference
// and raw-pointer bodies unsupported.
pub(super) fn single_access(body: &Body) -> bool {
    let [ret, array @ Ty::Ref { mutability, pointee }, rest @ ..] = body.local_tys.as_slice()
    else {
        return false;
    };
    let Ty::Array { elem, len } = pointee.as_ref() else { return false };
    let Ty::Int(int) = elem.as_ref() else { return false };
    let m = *mutability;
    let (value, temps) = match (m, body.arg_count, rest) {
        (Mutability::Shared, 1, temps) => (ret, temps),
        (Mutability::Mut, 2, [v, temps @ .., last]) if *ret == Ty::Unit && v == last => (v, temps),
        _ => return false,
    };
    let slice = Ty::Ref { mutability: m, pointee: Box::new(Ty::Slice { elem: elem.clone() }) };
    let p = body.arg_count as u32 + 1;
    let (borrow, access, done, raw, next, op) = match body.blocks.as_slice() {
        [borrow, access, done] if !int.signed => {
            if crate::value::vector_lane(value) != Some(*int)
                || temps
                    != [
                        Ty::RawPtr { mutability: m, pointee: elem.clone() },
                        slice.clone(),
                        array.clone(),
                    ]
            {
                return false;
            }
            let op = match (m, int.width, *len) {
                (Mutability::Shared, IntWidth::I8, 16) => NeonOp::LoadBytes,
                (Mutability::Shared, IntWidth::I64, 2) => NeonOp::LoadWords,
                (Mutability::Mut, IntWidth::I64, 2) => NeonOp::StoreWords,
                _ => return false,
            };
            (borrow, access, done, p, 2, CoreCallOp::Neon { op })
        }
        [borrow, cast, access, done] => {
            if !matches!(value, Ty::Int(_)) && !crate::value::is_x86_vector(value) {
                return false;
            }
            let Some(layout) = layout_of_ty(value, true) else { return false };
            if len.checked_mul(int_layout(int.width).size) != Some(layout.size)
                || temps
                    != [
                        Ty::RawPtr { mutability: m, pointee: Box::new(value.clone()) },
                        Ty::RawPtr { mutability: m, pointee: elem.clone() },
                        slice.clone(),
                        array.clone(),
                    ]
                || operations(cast).next().is_some()
                || !call(cast, CoreCallOp::PtrCast { mutability: m }, &[p + 1], p, 2)
            {
                return false;
            }
            let op = match m {
                Mutability::Shared => {
                    CoreCallOp::PtrReadUnaligned { mutability: m, ty: value.clone() }
                }
                Mutability::Mut => CoreCallOp::PtrWriteUnaligned { ty: value.clone() },
            };
            (borrow, access, done, p + 1, 3, op)
        }
        _ => return false,
    };
    if body.blocks.iter().any(|bb| bb.cleanup)
        || !matches!(done.terminator, Terminator::Ret)
        || operations(done).next().is_some()
    {
        return false;
    }
    let mut stmts = operations(borrow);
    let Some((a, [], Rvalue::Ref { mutability: k, place })) =
        stmts.next().and_then(Statement::as_assign)
    else {
        return false;
    };
    let Some((b, [], Rvalue::Cast { cast_kind: CastKind::Unsize, operand, ty })) =
        stmts.next().and_then(Statement::as_assign)
    else {
        return false;
    };
    if stmts.next().is_some()
        || a != raw + 2
        || b != raw + 1
        || *k != m
        || place.local != 1
        || place.projection != [ProjectionElem::Deref]
        || *ty != slice
        || operand.as_place() != Some((a, &[], true))
    {
        return false;
    }
    let source = match m {
        Mutability::Shared => CoreCallOp::SliceAsPtr { elem: (**elem).clone() },
        Mutability::Mut => CoreCallOp::SliceAsMutPtr { elem: (**elem).clone() },
    };
    if !call(borrow, source, &[raw + 1], raw, 1) {
        return false;
    }
    let mut stmts = operations(access);
    match m {
        Mutability::Shared => stmts.next().is_none() && call(access, op, &[p], 0, next),
        Mutability::Mut => {
            matches!(stmts.next().and_then(Statement::as_assign),
                Some((n, [], Rvalue::Use { operand, .. }))
                if n == raw + 3 && operand.as_place() == Some((2, &[], false)))
                && stmts.next().is_none()
                && call(access, op, &[p, raw + 3], 0, next)
        }
    }
}

fn operations(block: &Block) -> impl Iterator<Item = &Statement> {
    block
        .statements
        .iter()
        .filter(|s| !matches!(s, Statement::StorageLive { .. } | Statement::StorageDead { .. }))
}

fn call(block: &Block, expected: CoreCallOp, inputs: &[u32], output: u32, next: u32) -> bool {
    let Terminator::CoreCall {
        op,
        args,
        dst,
        target: Some(target),
        unwind: UnwindAction::Continue,
    } = &block.terminator
    else {
        return false;
    };
    op == &expected
        && *target == next
        && dst.local == output
        && dst.projection.is_empty()
        && args.len() == inputs.len()
        && args.iter().zip(inputs).all(|(arg, n)| arg.as_place() == Some((*n, &[], true)))
}
