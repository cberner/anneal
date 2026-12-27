// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use rustc_middle::ty::{self, TypingEnv};
use rustc_span::sym;

use super::structural_compare_op;
use crate::{
    extract::types::with_aliasing_mode,
    family::lower::tests::run_unit_tcx,
    ir::{AliasingMode, CoreCallOp, StructuralOp},
};

/// Which calls of `eq`, `ne`, and `cmp` with the argument types of each
/// function become a `StructuralOp`, are refused, or are left to other rules.
#[test]
fn comparisons_that_are_structural() {
    let src = "
        pub fn vecs(_: Vec<u8>, _: Vec<u8>) {}
        pub fn vec_and_array(_: Vec<u8>, _: [u8; 3]) {}
        pub fn floats(_: Option<f32>, _: Option<f32>) {}
        pub fn integers(_: u8, _: u8) {}
        pub fn integer_refs(_: &u8, _: &u8) {}
    ";
    run_unit_tcx("structural_compare", src, |tcx| {
        // This loads the crates that declare the methods.
        let owners = tcx.hir_body_owners();
        let methods = [sym::cmp_partialeq_eq, sym::cmp_partialeq_ne, sym::ord_cmp_method]
            .map(|name| tcx.get_diagnostic_item(name).expect("method"));
        for def in owners.filter(|&def| tcx.def_kind(def).is_fn_like()) {
            let name = tcx.def_path_str(def.to_def_id());
            let sig = tcx.fn_sig(def).instantiate_identity().skip_norm_wip();
            let inputs = tcx.instantiate_bound_regions_with_erased(sig).inputs();
            let sides = [ty::GenericArg::from(inputs[0]), inputs[1].into()];
            let [eq, ne, cmp] = [(0, 2), (1, 2), (2, 1)].map(|(method, count): (usize, usize)| {
                let args = tcx.mk_args(&sides[..count]);
                let env = TypingEnv::fully_monomorphized();
                with_aliasing_mode(AliasingMode::NoAliasingV2, || {
                    structural_compare_op(tcx, env, methods[method], args)
                })
                .map(|op| match op {
                    Some(CoreCallOp::Structural { op: StructuralOp::Eq { is_ne, .. } }) => {
                        if is_ne { "ne" } else { "eq" }
                    }
                    Some(CoreCallOp::Structural { op: StructuralOp::Cmp { .. } }) => "cmp",
                    Some(other) => panic!("{name}: {other:?}"),
                    None => "none",
                })
            });
            match name.as_str() {
                "vecs" => assert_eq!([eq, ne, cmp], [Ok("eq"), Ok("ne"), Ok("cmp")]),
                // The impl for two different types is another one. `cmp` has
                // only one type.
                "vec_and_array" => assert_eq!([eq, ne], [Ok("none"), Ok("none")]),
                "floats" => {
                    for (result, of) in [(eq, "PartialEq"), (ne, "PartialEq"), (cmp, "Ord")] {
                        let err = result.expect_err(&name);
                        assert!(err.contains(&format!("the `{of}` impl of `f32`")), "{err}");
                    }
                }
                // `CoreCallOp` has other operations for `ne` and `cmp`.
                "integers" => assert_eq!([eq, ne, cmp], [Ok("eq"), Ok("none"), Ok("none")]),
                "integer_refs" => assert_eq!([eq, ne, cmp], [Ok("none"), Ok("none"), Ok("none")]),
                _ => panic!("{name}"),
            }
        }
    });
}
