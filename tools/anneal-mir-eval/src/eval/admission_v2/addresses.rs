// Copyright 2027 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `Trusted.MirSemantics.bodyConfinesAddressesV2`: the model knows only one
//! address of each allocation, so a body may cast a pointer to an integer only
//! to cast the integer back to a pointer.

use alloc::vec::Vec;

use crate::{
    eval::{
        operand_mentions_local_v2, place_mentions_local_v2, place_parts_mention_local_v2,
        rvalue_mentions_local_v2, terminator_mentions_local_v2,
    },
    ir::{
        Body, CastKind, ConstLit, IntTy, IntWidth, Operand, Program, ProjectionElem, Rvalue,
        Statement, Ty,
    },
    memory::ALLOC_BASE_ADDR_STRIDE,
};

fn assignments(body: &Body) -> impl Iterator<Item = (u32, &[ProjectionElem], &Rvalue)> {
    body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(Statement::as_assign)
}

/// `Trusted.MirSemantics.bodyMakesAddressV2`.
fn makes_address(body: &Body) -> bool {
    assignments(body)
        .any(|(_, _, value)| matches!(value, Rvalue::Cast { cast_kind: CastKind::PtrToInt, .. }))
}

/// `Trusted.MirSemantics.addressLocalsV2`.
fn address_locals(body: &Body) -> Vec<u32> {
    let mut known = Vec::new();
    for (local, _, value) in assignments(body) {
        let gets = match value {
            Rvalue::Cast { cast_kind: CastKind::PtrToInt, .. } => true,
            Rvalue::Use { operand, .. } => {
                known.iter().any(|&l| operand_mentions_local_v2(operand, l))
            }
            _ => false,
        };
        if gets && !known.contains(&local) {
            known.push(local);
        }
    }
    known
}

/// `Trusted.MirSemantics.isAddressOperandV2`.
fn is_address(addrs: &[u32], op: &Operand) -> bool {
    matches!(op.as_place(), Some((local, [], _)) if addrs.contains(&local))
}

/// `Trusted.MirSemantics.stmtConfinesAddressesV2`.
fn confines(addrs: &[u32], stmt: &Statement) -> bool {
    let operand = |op: &Operand| !addrs.iter().any(|&l| operand_mentions_local_v2(op, l));
    match stmt {
        Statement::StorageLive { .. }
        | Statement::StorageDead { .. }
        | Statement::Nop
        | Statement::Unsupported => true,
        Statement::Assign { .. } | Statement::AssignPlace { .. } => {
            let Some((local, projection, value)) = stmt.as_assign() else { return false };
            let to_address = projection.is_empty() && addrs.contains(&local);
            let to_other =
                !addrs.iter().any(|&l| place_parts_mention_local_v2(local, projection, l));
            match value {
                Rvalue::Cast { cast_kind: CastKind::PtrToInt, operand: op, ty } => {
                    let wide = matches!(
                        ty,
                        Ty::Int(IntTy { width: IntWidth::Isize | IntWidth::I64, .. })
                    );
                    to_address && wide && operand(op)
                }
                Rvalue::Use { operand: op, .. } if is_address(addrs, op) => to_address,
                Rvalue::Cast { cast_kind: CastKind::IntToPtr, operand: op, .. }
                    if is_address(addrs, op) =>
                {
                    to_other
                }
                _ => to_other && !addrs.iter().any(|&l| rvalue_mentions_local_v2(value, l)),
            }
        }
        Statement::PlaceMention { local, projection } => {
            !addrs.iter().any(|&l| place_parts_mention_local_v2(*local, projection, l))
        }
        Statement::PlaceMentionPlace { place } | Statement::SetDiscriminant { place, .. } => {
            !addrs.iter().any(|&l| place_mentions_local_v2(place, l))
        }
        Statement::IntrinsicAssume { cond } => operand(cond),
        Statement::IntrinsicCopyNonoverlapping { src, dst, count, .. } => {
            operand(src) && operand(dst) && operand(count)
        }
    }
}

/// `Trusted.MirSemantics.bodyGuessesAddressV2`.
fn guesses_address(addrs: &[u32], body: &Body) -> bool {
    assignments(body).any(|(_, _, value)| match value {
        Rvalue::Cast { cast_kind: CastKind::IntToPtr, operand, .. } => match operand {
            Operand::Constant { lit: ConstLit::Scalar { bits }, .. } => {
                *bits >= u128::from(ALLOC_BASE_ADDR_STRIDE)
            }
            _ => !is_address(addrs, operand),
        },
        _ => false,
    })
}

/// `Trusted.MirSemantics.bodyConfinesAddressesV2`.
pub(super) fn confined(program: &Program, body: &Body) -> bool {
    let addrs = address_locals(body);
    (addrs.is_empty()
        || addrs.iter().all(|&local| local as usize > body.arg_count)
            && body.blocks.iter().all(|bb| {
                bb.statements.iter().all(|stmt| confines(&addrs, stmt))
                    && !addrs.iter().any(|&l| terminator_mentions_local_v2(&bb.terminator, l))
            }))
        && (!guesses_address(&addrs, body) || !program.bodies.iter().any(makes_address))
}

#[cfg(test)]
mod tests {
    use alloc::{boxed::Box, vec};

    use super::*;
    use crate::ir::{BinOp, Block, Mutability, Place, Terminator};

    const WORD: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });

    fn pointer() -> Ty {
        Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(WORD) }
    }

    fn copy(local: u32) -> Operand {
        Operand::Copy { local, projection: vec![] }
    }

    fn constant(bits: u128) -> Operand {
        Operand::Constant { ty: WORD, lit: ConstLit::Scalar { bits } }
    }

    fn assign(local: u32, value: Rvalue) -> Statement {
        Statement::Assign { local, projection: vec![], value }
    }

    fn expose(local: u32, ty: Ty) -> Statement {
        assign(local, Rvalue::Cast { cast_kind: CastKind::PtrToInt, operand: copy(1), ty })
    }

    fn recover(operand: Operand) -> Statement {
        assign(5, Rvalue::Cast { cast_kind: CastKind::IntToPtr, operand, ty: pointer() })
    }

    fn pass(local: u32, operand: Operand) -> Statement {
        assign(local, Rvalue::Use { operand, with_retag: false })
    }

    /// `fn(*const usize, usize) -> usize` with two integers and a pointer.
    fn body(statements: Vec<Statement>, terminator: Terminator) -> Body {
        Body {
            arg_count: 2,
            local_tys: vec![WORD, pointer(), WORD, WORD, WORD, pointer()],
            blocks: vec![Block { statements, terminator, cleanup: false }],
            ..Body::default()
        }
    }

    /// The answer for the first of `bodies`.
    fn admitted(bodies: Vec<Body>) -> bool {
        let program = Program { bodies, ..Program::default() };
        confined(&program, &program.bodies[0])
    }

    /// An address may move through locals on its way back to a pointer.
    #[test]
    fn a_body_may_cast_an_address_back_to_a_pointer() {
        let good = vec![expose(3, WORD), pass(4, copy(3)), recover(copy(4)), pass(0, copy(2))];
        assert!(admitted(vec![body(good.clone(), Terminator::Ret)]));

        let sum = Rvalue::Binary { op: BinOp::Add, left: copy(3), right: constant(1) };
        let narrow = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
        let at_index = Statement::PlaceMentionPlace {
            place: Place { local: 5, projection: vec![ProjectionElem::Index { local: 3 }] },
        };
        let bad = [
            vec![expose(0, WORD)],
            vec![expose(2, WORD)],
            vec![expose(3, narrow)],
            vec![expose(3, WORD), pass(0, copy(3))],
            vec![expose(3, WORD), assign(4, sum)],
            vec![expose(3, WORD), pass(3, constant(1 << 32)), recover(copy(3))],
            vec![expose(3, WORD), at_index],
            vec![expose(3, WORD), Statement::PlaceMention { local: 3, projection: vec![] }],
            vec![expose(3, WORD), Statement::IntrinsicAssume { cond: copy(3) }],
        ];
        for (i, statements) in bad.into_iter().enumerate() {
            assert!(!admitted(vec![body(statements, Terminator::Ret)]), "case {i}");
        }
        let switch = Terminator::SwitchInt {
            operand: copy(3),
            targets: vec![(0, 0)],
            otherwise: 0,
        };
        assert!(!admitted(vec![body(vec![expose(3, WORD)], switch)]));
    }

    /// Only a program without such casts may make a pointer from any integer.
    #[test]
    fn an_integer_is_no_address_by_chance() {
        let maker = || body(vec![expose(3, WORD)], Terminator::Ret);
        for (operand, beside) in
            [(copy(2), false), (constant(1 << 32), false), (constant((1 << 32) - 1), true)]
        {
            let guess = || body(vec![recover(operand.clone())], Terminator::Ret);
            assert!(admitted(vec![guess()]));
            assert_eq!(admitted(vec![guess(), maker()]), beside, "{operand:?}");
        }
    }
}
