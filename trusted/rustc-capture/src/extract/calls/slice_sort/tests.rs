// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Key functions that no source text produces.
//! `tests/rustc-capture/tests/ops/library_closures.rs` covers the rest.
//! No source is quoted here. The module under test quotes what it models.

use super::*;
use crate::family::lower::tests::run_unit_tcx;

/// The parameters and the body are those of the closure `|x| x.1`.
const KEY: &str = "pub fn f(_env: (), x: &(u32, u32)) -> u32 { x.1 }";

fn with_key_body(f: impl for<'tcx> FnOnce(mir::Body<'tcx>) + Send) {
    run_unit_tcx("slice_sort", KEY, |tcx| {
        let mut defs = tcx.hir_crate_items(()).definitions();
        let def = defs.find(|d| tcx.def_path_str(d.to_def_id()) == "f").unwrap();
        f(tcx.mir_drops_elaborated_and_const_checked(def).borrow().clone());
    });
}

/// The key is read off the first block, so a body that goes on after it may
/// still return something else.
#[test]
fn a_key_function_returns_from_its_first_block() {
    with_key_body(|mut body| {
        assert_eq!(copied_field(&body), Some(vec![1]));
        let term = body.basic_blocks_mut()[mir::START_BLOCK].terminator_mut();
        term.kind = mir::TerminatorKind::Goto { target: mir::START_BLOCK };
        assert_eq!(copied_field(&body), None);
    });
}

/// After an assignment to it, the parameter is another element.
#[test]
fn a_key_function_does_not_assign_its_parameter() {
    with_key_body(|mut body| {
        let statements = &mut body.basic_blocks_mut()[mir::START_BLOCK].statements;
        let copies_key = |stmt: &mir::Statement<'_>| {
            matches!(&stmt.kind,
            mir::StatementKind::Assign(assign) if assign.0.as_local() == Some(mir::RETURN_PLACE))
        };
        let index = statements.iter().position(copies_key).unwrap();
        let mut earlier = statements[index].clone();
        let mir::StatementKind::Assign(assign) = &mut earlier.kind else { unreachable!() };
        assign.0 = mir::Local::from_u32(2).into();
        statements.insert(index, earlier);
        assert_eq!(copied_field(&body), None);
    });
}

/// Which of the two bodies `sort_key_path` reads depends on what the compiler
/// has done before.
#[test]
fn the_optimizer_leaves_a_key_function_alone() {
    let keys = [
        ("*x", Some(vec![])),
        ("{ let (a, _) = *x; a.1 }", Some(vec![0, 1])),
        ("x.0.0 + 1", None),
        ("if x.1 == 0 { 1 } else { x.1 }", None),
        ("{ let k = x.1; k }", Some(vec![1])),
    ];
    for (key, path) in keys {
        let param = if key == "*x" { "u32" } else { "((u32, u32), u32)" };
        let src = format!("pub fn f() -> impl Fn(&{param}) -> u32 {{ |x: &{param}| {key} }}");
        run_unit_tcx("slice_sort", &src, |tcx| {
            let is_closure = |d: &_| tcx.def_kind(*d) == rustc_hir::def::DefKind::Closure;
            let closure = tcx.hir_body_owners().find(is_closure).unwrap();
            let captured = tcx.mir_drops_elaborated_and_const_checked(closure).borrow().clone();
            assert_eq!(copied_field(&captured), path, "{key}");
            assert_eq!(copied_field(tcx.optimized_mir(closure)), path, "{key}");
        });
    }
}

/// The other models have no contract that writes through a slice.
#[test]
fn only_the_sequential_model_sorts() {
    use super::super::super::types::with_aliasing_mode;
    let src = "pub fn f(v: &mut [u32]) { v.sort_unstable_by_key(|x| *x) }";
    run_unit_tcx("slice_sort", src, |tcx| {
        let mut defs = tcx.hir_crate_items(()).definitions();
        let def = defs.find(|d| tcx.def_path_str(d.to_def_id()) == "f").unwrap();
        let body = tcx.mir_drops_elaborated_and_const_checked(def).borrow().clone();
        let mut funcs = body.basic_blocks.iter().filter_map(|b| match &b.terminator().kind {
            mir::TerminatorKind::Call { func, .. } => func.const_fn_def(),
            _ => None,
        });
        let (sort, args) = funcs.next().unwrap();
        let path = |mode| with_aliasing_mode(mode, || sort_key_path(tcx, sort, args));
        assert_eq!(path(AliasingMode::NoAliasingV2), Ok(Some(vec![])));
        for mode in [AliasingMode::TreeBorrowsV3, AliasingMode::ConcurrentV2] {
            assert_eq!(path(mode), Ok(None), "{mode:?}");
        }
    });
}
