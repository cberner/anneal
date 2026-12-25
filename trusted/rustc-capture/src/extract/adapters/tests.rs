// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use super::super::{extract_body_with_aliasing, types::ty as lower, with_aliasing_mode};
use crate::{
    capture::FeaturePolicy::Normal,
    family::lower::tests::{run_unit_tcx, run_unit_tcx_with},
    ir::AliasingMode,
};

/// The other models have no contract for the operations of an iterator, and
/// would read the logical fields of its state as `rustc`'s.
#[test]
fn only_the_sequential_model_has_iterators() {
    let src = "pub fn f(v: &[u8]) { let _a = v.iter(); let _b = (0..v.len()).skip(1); }";
    run_unit_tcx("adapters", src, |tcx| {
        let mut defs = tcx.hir_crate_items(()).definitions();
        let def = defs.find(|d| tcx.def_path_str(d.to_def_id()) == "f").unwrap();
        let body = tcx.mir_drops_elaborated_and_const_checked(def).borrow();
        for name in ["std::slice::Iter<", "std::iter::Skip<std::ops::Range<usize>>"] {
            let mut tys = body.local_decls.iter().map(|decl| decl.ty);
            let t = tys.find(|t| t.to_string().starts_with(name));
            let t = t.unwrap_or_else(|| panic!("no local of type `{name}`"));
            let in_mode = |mode| with_aliasing_mode(mode, || lower(tcx, t));
            in_mode(AliasingMode::NoAliasingV2).unwrap();
            for mode in [AliasingMode::TreeBorrowsV3, AliasingMode::ConcurrentV2] {
                let err = in_mode(mode).unwrap_err();
                assert!(err.contains("unsupported type"), "{mode:?}: {name}: {err}");
            }
        }
    });
}

/// The adapters stop a search with a `ControlFlow`. The other modes build none.
#[test]
fn only_the_sequential_model_builds_a_control_flow() {
    let src = "pub fn f() -> core::ops::ControlFlow<u8> { core::ops::ControlFlow::Break(1) }";
    let options = |opts: &mut rustc_session::config::Options| {
        opts.unstable_opts.mir_preserve_ub = true;
    };
    run_unit_tcx_with("control_flow", src, options, |tcx| {
        let def = tcx.hir_body_owners().next().unwrap();
        let body = tcx.mir_drops_elaborated_and_const_checked(def).borrow();
        let extract = |mode| {
            extract_body_with_aliasing(tcx, def, &body, Normal(&[]), false, mode).map(|_| ())
        };
        extract(AliasingMode::NoAliasingV2).unwrap();
        for mode in [AliasingMode::TreeBorrowsV3, AliasingMode::ConcurrentV2] {
            let err = extract(mode).unwrap_err();
            assert!(err.contains("unsupported rvalue aggregate"), "{mode:?}: {err}");
        }
    });
}
