// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Exercise the capture guards with real rustc session features and attributes.
//! These fixtures use no core library and need no cross-target stdlib.

use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_span::def_id::DefId;
use rustc_target::spec::TargetTuple;

use super::{super::asimd_probe, neon_call};
use crate::{
    extract::types::with_aliasing_mode,
    family::lower::tests::run_unit_tcx_with,
    ir::{AliasingMode, CoreCallOp, NeonOp, Operand, Terminator, X86Requirement},
    mir_shared::{neon_baseline, x86_requirement},
};

const ARM: &str = "aarch64-unknown-linux-gnu";
const X86: &str = "x86_64-unknown-linux-gnu";
const ASIMD: &str = "std_detect::detect::arch::aarch64::__is_feature_detected::asimd";
const LOAD: &str = "aarch64::neon::generated::vld1q_u8";

fn session(target: &str, features: &str, items: &str, check: impl FnOnce(TyCtxt<'_>) + Send) {
    run_unit_tcx_with(
        "capture_features",
        &format!("#![feature(no_core)]\n#![no_core]\npub fn plain() {{}}\n{items}"),
        |opts| {
            opts.unstable_features = rustc_feature::UnstableFeatures::Allow;
            opts.target_triple = TargetTuple::TargetTuple(target.into());
            opts.cg.target_feature = features.into();
        },
        check,
    );
}

fn function(tcx: TyCtxt<'_>, name: &str) -> DefId {
    tcx.hir_crate_items(())
        .definitions()
        .map(|def| def.to_def_id())
        .find(|&def| tcx.def_path_str(def) == name)
        .unwrap_or_else(|| panic!("missing fixture function {name}"))
}

#[test]
fn codegen_features_bind_every_entry_and_attributes_can_strengthen_them() {
    use X86Requirement::{Avx2, Avx512f};
    let items = r#"
        #[target_feature(enable="avx2")] pub unsafe fn narrow() {}
        #[target_feature(enable="avx512f")] pub unsafe fn wide() {}
    "#;
    for (features, build) in [("", None), ("+avx2", Some(Avx2)), ("+avx512f", Some(Avx512f))] {
        session(X86, features, items, move |tcx| {
            let requirement = |name| x86_requirement(tcx, function(tcx, name)).unwrap();
            assert_eq!(requirement("plain"), build);
            assert_eq!(requirement("narrow"), build.or(Some(Avx2)));
            assert_eq!(requirement("wide"), Some(Avx512f));
        });
    }
    for features in ["+aes", "+avx2,+aes", "-avx2"] {
        session(X86, features, "", |tcx| {
            assert_eq!(
                x86_requirement(tcx, function(tcx, "plain")).unwrap_err(),
                "unsupported codegen target feature"
            );
        });
    }
}

#[test]
fn only_baseline_neon_discharges_an_aarch64_entry_obligation() {
    let items = r#"
        #[target_feature(enable="neon")] pub unsafe fn baseline() {}
        #[target_feature(enable="neon,aes")] pub unsafe fn mixed() {}
    "#;
    session(ARM, "", items, |tcx| {
        assert!(neon_baseline(tcx));
        assert_eq!(x86_requirement(tcx, function(tcx, "baseline")).unwrap(), None);
        assert!(x86_requirement(tcx, function(tcx, "mixed")).is_err());
    });
}

#[test]
fn asimd_and_neon_require_the_baseline_target_and_profile() {
    for (target, features) in [(X86, ""), (ARM, "+neon"), (ARM, "")] {
        session(target, features, "", move |tcx| {
            let empty = tcx.mk_args(&[]);
            let probe = || asimd_probe(tcx, ASIMD, empty, &[]);
            let load = || neon_call(tcx, TypingEnv::fully_monomorphized(), LOAD, empty);
            let baseline = target == ARM && features.is_empty();
            assert_eq!(neon_baseline(tcx), baseline);
            with_aliasing_mode(AliasingMode::NoAliasingV2, || {
                if baseline {
                    assert!(matches!(probe(), Some(Terminator::Unsupported)));
                    assert!(matches!(load(), Ok(CoreCallOp::Neon { op: NeonOp::LoadBytes })));
                    assert!(asimd_probe(tcx, "other", empty, &[]).is_none());
                    assert!(
                        asimd_probe(tcx, ASIMD, tcx.mk_args(&[tcx.types.u8.into()]), &[]).is_none()
                    );
                    assert!(
                        asimd_probe(tcx, ASIMD, empty, &[Operand::Copy { local: 0 }]).is_none()
                    );
                } else {
                    assert!(probe().is_none());
                    assert!(load().is_err());
                }
            });
            with_aliasing_mode(AliasingMode::TreeBorrowsV3, || {
                assert!(probe().is_none());
                assert!(load().is_err());
            });
        });
    }
}

#[test]
fn neon_immediates_require_one_in_range_scalar_constant() {
    session(ARM, "", "", |tcx| {
        with_aliasing_mode(AliasingMode::NoAliasingV2, || {
            let env = TypingEnv::fully_monomorphized();
            let arg = |n: usize| ty::Const::from_bits(tcx, n as u128, env, tcx.types.i32).into();
            let lower = |path: &str, args: &[_]| neon_call(tcx, env, path, tcx.mk_args(args));
            // Bounds from the four generated stdarch bodies in table order.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/stdarch/crates/core_arch/src/arm_shared/neon/generated.rs#L14554-L14555
            // L14555: `static_assert_uimm_bits!(N, 1);`
            // L55557: `static_assert_uimm_bits!(N, 6);`
            // L56570: `static_assert!(N >= 1 && N <= 64);`
            // L56713: `static_assert!(N >= 1 && N <= 32);`
            let cases: [(&str, usize, usize, fn(usize) -> NeonOp); 4] = [
                ("vextq_u64", 0, 1, |n| NeonOp::Extract { n }),
                ("vshlq_n_u64", 0, 63, |n| NeonOp::ShiftLeft { n }),
                ("vshrq_n_u64", 1, 64, |n| NeonOp::ShiftRight { n }),
                ("vshrn_n_u64", 1, 32, |n| NeonOp::ShiftNarrow { n }),
            ];
            for (name, min, max, op) in cases {
                let path = format!("arm_shared::neon::generated::{name}");
                for n in [min, max] {
                    assert!(
                        matches!(lower(&path, &[arg(n)]), Ok(CoreCallOp::Neon { op: actual }) if actual == op(n))
                    );
                }
                for n in [min.checked_sub(1).unwrap_or(u32::MAX as usize), max + 1] {
                    assert!(lower(&path, &[arg(n)]).is_err(), "{name} accepted {n}");
                }
                let unit =
                    ty::Const::new_value(tcx, ty::ValTree::from_branches(tcx, []), tcx.types.unit);
                assert!(lower(&path, &[]).is_err());
                assert!(lower(&path, &[arg(min), arg(min)]).is_err());
                assert!(lower(&path, &[tcx.types.u8.into()]).is_err());
                assert!(lower(&path, &[unit.into()]).is_err());
            }
            assert!(lower(LOAD, &[arg(0)]).is_err());
        })
    });
}
