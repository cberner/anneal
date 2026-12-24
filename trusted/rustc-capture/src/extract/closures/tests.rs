// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Closure checks that no source text reaches.
//! `tests/rustc-capture/tests/ops/closures_and_abi.rs` covers the rest.

use rustc_middle::mir::{BorrowKind, Rvalue, Statement, StatementKind, TerminatorKind};

use super::*;
use crate::{extract::with_aliasing_mode, family::lower::tests::run_unit_tcx};

/// A function that calls a closure with a reference upvar in block 0.
const BORROWING: &str = "pub fn f(y: u32) -> u32 { let g = |x: u32| x ^ y; g(3) }";

fn with_body(src: &str, f: impl for<'tcx> FnOnce(TyCtxt<'tcx>, mir::Body<'tcx>) + Send) {
    run_unit_tcx("closures", src, |tcx| {
        let def = tcx
            .hir_crate_items(())
            .definitions()
            .find(|d| tcx.def_path_str(d.to_def_id()) == "f")
            .unwrap();
        let body = tcx.mir_drops_elaborated_and_const_checked(def).borrow().clone();
        f(tcx, body);
    });
}

/// The call takes the fields of its argument tuple out of the tuple, so nothing
/// may point to it.
#[test]
fn an_argument_tuple_is_never_borrowed() {
    with_body(BORROWING, |tcx, mut body| {
        let term = body.basic_blocks[mir::START_BLOCK].terminator();
        let TerminatorKind::Call { args, destination, .. } = &term.kind else { panic!("{term:?}") };
        let (tuple, destination) = (args[1].node.place().unwrap(), *destination);
        check_tuple_temp(&body, destination, tuple).unwrap();
        assert!(check_tuple_temp(&body, tuple, tuple).unwrap_err().contains("not a temporary"));

        let tuple_ty = tuple.ty(&body, tcx).ty;
        let source_info = term.source_info;
        let borrow_ty = ty::Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, tuple_ty);
        let borrow = body.local_decls.push(mir::LocalDecl::new(borrow_ty, source_info.span));
        let value = Rvalue::Ref(tcx.lifetimes.re_erased, BorrowKind::Shared, tuple);
        let assign = StatementKind::Assign(Box::new((borrow.into(), value)));
        let block = &mut body.basic_blocks_mut()[mir::START_BLOCK];
        block.statements.push(Statement::new(source_info, assign));
        let err = check_tuple_temp(&body, destination, tuple).unwrap_err();
        assert!(err.contains("has another use"), "{err}");
    });
}

/// Each instance of a generic function has a closure type of its own, even if
/// the closures hold the same values.
#[test]
fn closures_of_two_instances_have_different_types() {
    with_body("pub fn f<T: Copy>(x: T) -> T { let g = |y: T| y; g(x) }", |tcx, body| {
        let is_closure = |t: &ty::Ty<'_>| matches!(t.kind(), ty::Closure(..));
        let closure = body.local_decls.iter().map(|d| d.ty).find(is_closure).unwrap();
        let lower = |param: ty::Ty<'_>| {
            let args = tcx.mk_args(&[tcx.lift(param).into()]);
            let closure = ty::EarlyBinder::bind(closure).instantiate(tcx, args).skip_norm_wip();
            super::super::types::ty(tcx, closure).unwrap()
        };
        assert_eq!(lower(tcx.types.u8), lower(tcx.types.u8));
        assert_ne!(lower(tcx.types.u8), lower(tcx.types.u16));
    });
}

/// The other models do not follow a reference that is stored behind the one to
/// the environment.
#[test]
fn only_the_sequential_model_borrows_an_environment_with_references() {
    with_body(BORROWING, |tcx, body| {
        let is_closure = |t: &ty::Ty<'_>| matches!(t.kind(), ty::Closure(..));
        let closure = body.local_decls.iter().map(|d| d.ty).find(is_closure).unwrap();
        let lower = |mode| with_aliasing_mode(mode, || super::super::types::ty(tcx, closure));
        assert!(lower(ir::AliasingMode::NoAliasingV2).unwrap().is_ref_holder_v2());
        for mode in [ir::AliasingMode::TreeBorrowsV3, ir::AliasingMode::ConcurrentV2] {
            let err = lower(mode).unwrap_err();
            assert!(err.contains("upvars that hold pointers are unsupported"), "{mode:?}: {err}");
        }
    });
}

/// The other models pass a closure by itself to a captured function, but no
/// value that holds one, and they return none. Their checks of arguments and
/// results do not follow the references inside such a value.
#[test]
fn only_the_sequential_model_passes_values_that_hold_closures() {
    with_body(BORROWING, |tcx, body| {
        let is_closure = |t: &ty::Ty<'_>| matches!(t.kind(), ty::Closure(..));
        let closure = body.local_decls.iter().map(|d| d.ty).find(is_closure).unwrap();
        let pair = ty::Ty::new_tup(tcx, &[closure, tcx.types.u8]);
        let crosses = |mode, t| {
            with_aliasing_mode(mode, || (may_cross_call(tcx, t), may_return_closure(tcx, t)))
        };
        for t in [closure, pair] {
            assert_eq!(crosses(ir::AliasingMode::NoAliasingV2, t), (true, true), "{t:?}");
        }
        for mode in [ir::AliasingMode::TreeBorrowsV3, ir::AliasingMode::ConcurrentV2] {
            assert_eq!(crosses(mode, closure), (true, false), "{mode:?}");
            assert_eq!(crosses(mode, pair), (false, false), "{mode:?}");
        }
    });
}
