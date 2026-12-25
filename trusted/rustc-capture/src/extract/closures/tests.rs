// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Closure checks that no source text reaches.
//! `tests/rustc-capture/tests/ops/closures_and_abi.rs` covers the rest.
//! No source is quoted here. The module under test quotes what it models.

use rustc_middle::mir::{BorrowKind, Rvalue, Statement, StatementKind, TerminatorKind};

use super::*;
use crate::{
    capture::FeaturePolicy::Normal,
    extract::{extract_body_with_aliasing, with_aliasing_mode},
    family::lower::tests::{run_unit_tcx, run_unit_tcx_with},
};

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

/// Outside the default profile, capture refuses these uses of a closure, in the
/// function `f` or in the closure itself. The default profile admits them.
#[test]
fn the_other_modes_keep_their_limits_on_closures() {
    for (src, needle) in [
        (
            "#![feature(fn_traits, unboxed_closures)]
             pub struct S(pub u32);
             pub fn f() -> u32 {
                 let k = S(2);
                 let g = move |x: S| { let k = k; x.0.wrapping_add(k.0) };
                 let mut t = (S(1),);
                 let p = &raw mut t.0;
                 let _ = p;
                 core::ops::FnOnce::call_once(g, t)
             }",
            "is not built in the call's block",
        ),
        (BORROWING, "by-reference or raw-pointer upvars are unsupported for Fn closures"),
        (
            "pub fn f(y: u32) -> u32 { let g = move || y; let h = move || g(); h() }",
            "closures capturing closures are unsupported",
        ),
        (
            "pub fn f(y: u32) -> u32 { let p = (move || y, 1u8); (p.0)() }",
            "holds a closure inside another type",
        ),
        (
            "pub fn f(i: usize) -> u8 {
                 let g = move || { let t: &[u8; 3] = &[1, 2, 3]; t[i] };
                 g()
             }",
            "uninstantiated or erroneous constant",
        ),
    ] {
        let options = |opts: &mut rustc_session::config::Options| {
            opts.unstable_features = rustc_feature::UnstableFeatures::Allow;
            opts.unstable_opts.mir_preserve_ub = true;
        };
        run_unit_tcx_with("closures", src, options, |tcx| {
            let allowed = ["fn_traits", "unboxed_closures"].map(String::from);
            let extract = |mode| {
                let bodies = tcx.hir_body_owners().filter(|d| {
                    tcx.def_kind(*d) == DefKind::Closure || tcx.def_path_str(d.to_def_id()) == "f"
                });
                bodies
                    .map(|def| {
                        let body = tcx.mir_drops_elaborated_and_const_checked(def).borrow();
                        let body = with_closure_args(tcx, def, &body, mode);
                        extract_body_with_aliasing(tcx, def, &body, Normal(&allowed), false, mode)
                    })
                    .collect::<Result<Vec<_>>>()
            };
            for mode in [ir::AliasingMode::TreeBorrowsV3, ir::AliasingMode::ConcurrentV2] {
                let err = extract(mode).map(|_| ()).expect_err(src);
                assert!(err.contains(needle), "{mode:?} of {src}: {err}");
            }
            extract(ir::AliasingMode::NoAliasingV2).unwrap();
        });
    }
    let generic = "pub fn f<T: Copy>(x: T) -> T { let g = |y: T| y; g(x) }";
    run_unit_tcx("closures", generic, |tcx| {
        let mut owners = tcx.hir_body_owners();
        let closure = owners.find(|d| tcx.def_kind(*d) == DefKind::Closure).unwrap();
        let err = check_static_closure_def(tcx, closure.to_def_id()).unwrap_err();
        assert!(err.contains("require a concrete parent instance"), "{err}");
    });
}

/// Tree Borrows captures a closure in a generic function only for a function
/// that `--instantiate` names. So a closure is no instance of its own there.
#[test]
fn a_closure_is_an_instance_only_in_the_default_profile() {
    let src = "pub fn f() -> u8 { g(3) } fn g<T: Copy>(x: T) -> T { let h = |y: T| y; h(x) }";
    run_unit_tcx("closures", src, |tcx| {
        let closure = tcx.hir_body_owners().find(|d| tcx.def_kind(*d) == DefKind::Closure).unwrap();
        let t = tcx.type_of(closure).instantiate(tcx, tcx.mk_args(&[tcx.types.u8.into()]));
        let ty::Closure(def, args) = *t.skip_norm_wip().kind() else { panic!("{t:?}") };
        let instance = ty::Instance::new_raw(def, args);
        for mode in [
            ir::AliasingMode::NoAliasingV2,
            ir::AliasingMode::TreeBorrowsV3,
            ir::AliasingMode::ConcurrentV2,
        ] {
            let _scope = mode.enter();
            let expected = mode == ir::AliasingMode::NoAliasingV2;
            assert_eq!(is_closure_instance(tcx, instance), expected, "{mode:?}");
        }
    });
}

/// A library body that takes any iterator drops it at the end. Dropping a slice
/// iterator does nothing. Tree Borrows runs no library body and has no
/// translation for the drop. The concurrent profile has no slice iterators.
#[test]
fn a_slice_iterator_is_dropped_only_in_the_default_profile() {
    let options = |opts: &mut rustc_session::config::Options| {
        opts.unstable_opts.mir_preserve_ub = true;
    };
    for (iter, mode) in [
        ("iter()", ir::AliasingMode::NoAliasingV2),
        ("windows(2)", ir::AliasingMode::TreeBorrowsV3),
    ] {
        let src = format!("pub fn f(v: &[usize]) {{ let _iter = v.{iter}; }}");
        run_unit_tcx_with("closures", &src, options, |tcx| {
            let def = tcx.hir_body_owners().next().unwrap();
            let mut body = tcx.mir_drops_elaborated_and_const_checked(def).borrow().clone();
            let extract =
                |body: &_| extract_body_with_aliasing(tcx, def, body, Normal(&[]), false, mode);
            extract(&body).unwrap();

            let is_iter = |decl: &mir::LocalDecl<'_>| decl.ty.is_adt();
            let iter = body.local_decls.iter().position(is_iter).unwrap();
            let blocks = body.basic_blocks_mut();
            let returns =
                |b: &mir::BasicBlockData<'_>| b.terminator().kind == TerminatorKind::Return;
            let last = blocks.indices().find(|&b| returns(&blocks[b])).unwrap();
            let end = blocks[last].clone();
            blocks[last].statements.clear();
            let target = blocks.push(end);
            blocks[last].terminator_mut().kind = TerminatorKind::Drop {
                place: mir::Local::from_usize(iter).into(),
                target,
                unwind: mir::UnwindAction::Continue,
                replace: false,
                drop: None,
                async_fut: None,
            };
            let refusal = extract(&body).err();
            if mode == ir::AliasingMode::NoAliasingV2 {
                assert_eq!(refusal, None);
            } else {
                let refusal = refusal.expect("no translation");
                assert!(refusal.contains("unsupported slice iterator use of"), "{refusal}");
            }
        });
    }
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
