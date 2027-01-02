// Copyright 2027 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! A body may use the address of an allocation only to get the pointer back
//! (`Trusted.MirSemantics.bodyConfinesAddressesV2`).

use std::collections::BTreeSet;

use super::*;

const USE: &str = "uses the integer for more than a cast back to a pointer";
const GUESS: &str = "casts an integer to a pointer that could be the address of an allocation";

fn pointer(pointee: Ty) -> Ty {
    Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(pointee) }
}

fn copy(local: u32) -> Operand {
    Operand::Copy { local }
}

fn constant(bits: u128) -> Operand {
    Operand::Constant { ty: usize_ty(), lit: ConstLit::Scalar { bits } }
}

fn set(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, value }
}

fn same(operand: Operand) -> Rvalue {
    Rvalue::Use { operand, with_retag: false }
}

fn cast(cast_kind: CastKind, operand: Operand, ty: Ty) -> Rvalue {
    Rvalue::Cast { cast_kind, operand, ty }
}

fn expose(ty: Ty) -> Rvalue {
    cast(CastKind::PtrToInt, copy(1), ty)
}

fn recover(operand: Operand) -> Rvalue {
    cast(CastKind::IntToPtr, operand, pointer(u8_ty()))
}

/// `fn(*const u8, usize) -> usize` with the locals `_3: int`, `_4: usize`,
/// `_5: *const u8`, `_6: (usize, usize)`, and `_7: *const usize`.
fn body(name: &str, int: Ty, blocks: Vec<(Vec<Statement>, Terminator)>) -> Body {
    let pair = Ty::Tuple { fields: vec![usize_ty(), usize_ty()] };
    let block = |(statements, terminator)| Block { statements, terminator, cleanup: false };
    let (bytes, words) = (pointer(u8_ty()), pointer(usize_ty()));
    let locals = vec![usize_ty(), bytes.clone(), usize_ty(), int, usize_ty(), bytes, pair, words];
    Body::try_new_with_mode(
        2,
        false,
        locals,
        blocks.into_iter().map(block).collect(),
        format!("rust-path-v1::{name}"),
        BTreeSet::new(),
        AbiKind::Rust,
        AliasingMode::NoAliasingV2,
    )
    .unwrap()
}

fn program(bodies: Vec<Body>) -> Result<(), String> {
    let scope = Scope::Crate { excluded_traits: BTreeSet::new() };
    let mode = AliasingMode::NoAliasingV2;
    Program::try_new_with_aliasing_mode(scope, false, PanicStrategy::Abort, false, mode, bodies)
        .map(drop)
}

/// Checks `_3 = _1 as int` with the other parts of a body after it.
fn after_cast(int: Ty, rest: Vec<Statement>, end: Terminator) -> Result<(), String> {
    let mut statements = vec![set(3, expose(int.clone()))];
    statements.extend(rest);
    let mut blocks = vec![(statements, end)];
    if !matches!(blocks[0].1, Terminator::Ret) {
        blocks.push((vec![set(0, same(constant(0)))], Terminator::Ret));
    }
    program(vec![body("address", int, blocks)])
}

#[test]
fn an_address_may_become_a_pointer_again() {
    let back = vec![
        Statement::StorageLive { local: 4 },
        set(4, same(copy(3))),
        set(5, recover(Operand::Move { local: 4 })),
        Statement::StorageDead { local: 4 },
        set(0, same(copy(2))),
    ];
    let signed = Ty::Int(IntTy { width: IntWidth::Isize, signed: true });
    let wide = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
    after_cast(usize_ty(), back, Terminator::Ret).unwrap();
    for int in [signed, wide] {
        let back = vec![set(5, recover(copy(3))), set(0, same(copy(2)))];
        after_cast(int, back, Terminator::Ret).unwrap();
    }
    after_cast(usize_ty(), vec![set(0, same(copy(2)))], Terminator::Ret).unwrap();
}

#[test]
fn an_address_has_no_other_use() {
    let whole = |local| place(local, vec![]);
    let binary = |op, right| Rvalue::Binary { op, left: copy(3), right };
    let uses = [
        // The result, an argument, and a part of another local.
        set(0, same(copy(3))),
        set(2, same(copy(3))),
        Statement::AssignPlace {
            place: place(6, vec![PlaceElem::Field { index: 1, ty: usize_ty() }]),
            value: same(copy(3)),
        },
        set(6, Rvalue::AggregateTuple { fields: vec![copy(3), copy(2)] }),
        set(4, binary(BinOp::Add, constant(1))),
        set(4, binary(BinOp::BitAnd, constant(1))),
        set(4, cast(CastKind::IntToInt, copy(3), usize_ty())),
        set(7, Rvalue::AddressOf { mutability: Mutability::Shared, place: whole(3) }),
        Statement::PlaceMention { local: 3 },
        // Another value in a local that gets an address.
        set(3, same(constant(8))),
    ];
    for stmt in uses {
        let text = format!("{stmt:?}");
        let err = after_cast(usize_ty(), vec![stmt], Terminator::Ret).expect_err(&text);
        assert!(err.contains(USE), "{text}: {err}");
    }
    let switch = Terminator::SwitchInt { operand: copy(3), targets: vec![(0, 1)], otherwise: 1 };
    let err = after_cast(usize_ty(), vec![], switch).unwrap_err();
    assert!(err.contains(USE), "{err}");
    // A cast to a narrow integer type drops a part of the address.
    let err = after_cast(u32_ty(), vec![], Terminator::Ret).unwrap_err();
    assert!(err.contains(USE), "{err}");
    // A copy that comes first in the list of blocks, but runs later.
    let blocks = vec![
        (vec![set(0, same(constant(0)))], Terminator::Goto { block: 2 }),
        (vec![set(4, same(copy(3)))], Terminator::Ret),
        (vec![set(3, expose(usize_ty()))], Terminator::Goto { block: 1 }),
    ];
    let err = program(vec![body("address", usize_ty(), blocks)]).unwrap_err();
    assert!(err.contains(USE), "{err}");
}

#[test]
fn no_other_integer_becomes_a_pointer_beside_an_address() {
    let maker = || {
        body("maker", usize_ty(), vec![(vec![set(3, expose(usize_ty()))], Terminator::Ret)])
    };
    let user = |operand| {
        body("user", usize_ty(), vec![(vec![set(5, recover(operand))], Terminator::Ret)])
    };
    for (operand, guesses) in [
        (copy(2), true),
        (copy(4), true),
        (constant(1 << 32), true),
        (constant((1 << 32) - 1), false),
        (constant(8), false),
    ] {
        let text = format!("{operand:?}");
        program(vec![user(operand.clone())]).expect("no address can come back");
        let both = program(vec![maker(), user(operand)]);
        if guesses {
            let err = both.expect_err(&text);
            assert!(err.contains(GUESS), "{text}: {err}");
        } else {
            both.expect(&text);
        }
    }
}
