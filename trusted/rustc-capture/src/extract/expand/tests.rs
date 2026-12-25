// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Expansion of bodies that no command line and no source text produces.
//! `tests/rustc-capture/tests/ops/library_bodies.rs` covers the rest.

use rustc_middle::mir::{StatementKind, TerminatorKind};

use super::*;
use crate::{extract::with_aliasing_mode, family::lower::tests::run_unit_tcx_with};

/// The body of a function that makes one library call, in block 0.
const ONE_CALL: &str = "pub fn f(_x: &mut bool, o: Option<Vec<u8>>) -> bool { o.is_none() }";

fn with_body(src: &str, f: impl for<'tcx> FnOnce(TyCtxt<'tcx>, mir::Body<'tcx>) + Send) {
    let allow_features = |opts: &mut rustc_session::config::Options| {
        opts.unstable_features = rustc_feature::UnstableFeatures::Allow;
    };
    run_unit_tcx_with("expand", src, allow_features, |tcx| f_body(tcx, f));
}

/// Run `f` on the body of the function `f`.
fn f_body<'tcx>(tcx: TyCtxt<'tcx>, f: impl FnOnce(TyCtxt<'tcx>, mir::Body<'tcx>)) {
    let def = tcx
        .hir_crate_items(())
        .definitions()
        .find(|d| tcx.def_path_str(d.to_def_id()) == "f")
        .unwrap();
    let body = tcx.mir_drops_elaborated_and_const_checked(def).borrow().clone();
    with_aliasing_mode(ir::AliasingMode::NoAliasingV2, || f(tcx, body));
}

/// The paths of the library functions whose bodies `body` takes.
fn expanded<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>) -> Vec<String> {
    let env = TypingEnv::fully_monomorphized();
    expand_library_calls(tcx, env, body).sites.into_iter().map(|site| site.path).collect()
}

#[test]
fn only_the_sequential_model_takes_library_bodies() {
    with_body(ONE_CALL, |tcx, body| {
        assert_eq!(expanded(tcx, &body), ["core::option::Option::<T>::is_none"]);
        for mode in [ir::AliasingMode::TreeBorrowsV3, ir::AliasingMode::ConcurrentV2] {
            with_aliasing_mode(mode, || assert_eq!(expanded(tcx, &body), [""; 0], "{mode:?}"));
        }
    });
}

/// The library function that block 0 of `body` calls, listed or not.
fn called<'tcx>(body: &mir::Body<'tcx>) -> Library<'tcx> {
    let term = body.basic_blocks[mir::START_BLOCK].terminator();
    let TerminatorKind::Call { func, .. } = &term.kind else { panic!("{term:?}") };
    let (def, args) = concrete_callee(func).unwrap();
    let callee = ty::Instance::new_raw(def, args);
    Library { callee, def, path: String::new(), rewrite: None }
}

/// The library body runs before the result is stored, so it must not be able
/// to change where the result goes.
#[test]
fn a_result_goes_to_a_fixed_place() {
    with_body(ONE_CALL, |tcx, mut body| {
        let behind_x = tcx.mk_place_deref(mir::Local::from_usize(1).into());
        let term = body.basic_blocks_mut()[mir::START_BLOCK].terminator_mut();
        let TerminatorKind::Call { destination, .. } = &mut term.kind else { panic!("{term:?}") };
        *destination = behind_x;
        assert_eq!(expanded(tcx, &body), [""; 0]);
    });
}

/// A contract that covers a call takes precedence, so none may claim a call
/// that it does not model.
#[test]
fn some_conversions_and_unwraps_have_no_contract() {
    for (src, callee) in [
        ("pub fn f(x: u64) -> u64 { u64::from(x) }", "<T as core::convert::From<T>>::from"),
        (
            "pub fn f(r: Result<u8, core::array::TryFromSliceError>) -> u8 { r.unwrap() }",
            "core::result::Result::<T, E>::unwrap",
        ),
    ] {
        with_body(src, |tcx, body| {
            let term = body.basic_blocks[mir::START_BLOCK].terminator();
            let TerminatorKind::Call { func, .. } = &term.kind else { panic!("{term:?}") };
            let (def, args) = concrete_callee(func).unwrap();
            let env = TypingEnv::fully_monomorphized();
            let err = core_call_op(tcx, env, def, args).unwrap_err();
            assert!(err.starts_with(&format!("unsupported core/alloc call `{callee}`")), "{err}");
        });
    }
}

/// Capture has its own rules for `==` of a type of the crate, whose impl is a
/// captured body.
#[test]
fn comparisons_run_library_bodies_where_capture_has_no_rule() {
    let refs_eq = "core::cmp::impls::<impl core::cmp::PartialEq<&B> for &A>::eq";
    let option_eq = "<core::option::Option<T> as core::cmp::PartialEq>::eq";
    let refs_cmp = "core::cmp::impls::<impl core::cmp::Ord for &A>::cmp";
    let option_cmp = "<core::option::Option<T> as core::cmp::Ord>::cmp";
    for (ty, call, bodies) in [
        ("S", "a == b", &[][..]),
        ("S", "Ord::cmp(&a, &b).is_eq()", &[refs_cmp]),
        ("Option<S>", "a == b", &[refs_eq, option_eq]),
        ("Option<S>", "Ord::cmp(&a, &b).is_eq()", &[refs_cmp, option_cmp]),
    ] {
        let src = format!(
            "use std::cmp::Ordering;\n\
             pub struct S(pub u8);\n\
             impl PartialEq for S {{ fn eq(&self, _: &S) -> bool {{ true }} }}\n\
             impl Eq for S {{}}\n\
             impl PartialOrd for S {{\n\
                 fn partial_cmp(&self, _: &S) -> Option<Ordering> {{ None }}\n\
             }}\n\
             impl Ord for S {{ fn cmp(&self, _: &S) -> Ordering {{ Ordering::Equal }} }}\n\
             pub fn f(a: &{ty}, b: &{ty}) -> bool {{ {call} }}"
        );
        with_body(&src, |tcx, body| assert_eq!(expanded(tcx, &body), bodies, "{ty}: {call}"));
    }
}

/// The body of `unwrap_unchecked` also makes a call that capture refuses, so
/// check the reason for refusing the function itself.
#[test]
fn an_unsafe_function_runs_no_body() {
    let src = "pub fn f(o: Option<u32>) -> u32 { unsafe { o.unwrap_unchecked() } }";
    with_body(src, |tcx, body| {
        let env = TypingEnv::fully_monomorphized();
        let library = expandable_call(tcx, env, &body, mir::START_BLOCK).unwrap();
        assert_eq!(library_body(tcx, env, &library).unwrap_err(), "it is unsafe to call");
    });
}

/// `to_vec` copies the bytes of `TrivialClone` elements, padding included,
/// which a loop over them does not.
#[test]
fn a_clone_that_copies_bytes_runs_no_loop() {
    with_body("pub fn f<'a>(s: &[&'a u8]) -> Vec<&'a u8> { s.to_vec() }", |tcx, body| {
        let env = TypingEnv::fully_monomorphized();
        let library = expandable_call(tcx, env, &body, mir::START_BLOCK).unwrap();
        let err = library_body(tcx, env, &library).unwrap_err();
        assert!(err.ends_with("values by copying their bytes"), "{err}");
    });
}

/// An intrinsic need not run its own body, and an attribute may make the call
/// run other code.
#[test]
fn an_intrinsic_or_a_function_for_some_processors_runs_no_body() {
    let intrinsic = "#![feature(core_intrinsics)] #![allow(internal_features)]
        pub fn f(x: u32) -> u32 { std::intrinsics::ctpop(x) }";
    let avx = "use std::arch::x86_64::*;
        #[target_feature(enable = \"avx2\")] pub fn f(x: i32) -> __m256i { _mm256_set1_epi32(x) }";
    for (src, reason) in [
        (intrinsic, "it has no MIR body"),
        (avx, "target-feature entry obligations are unsupported"),
    ] {
        with_body(src, |tcx, body| {
            let env = TypingEnv::fully_monomorphized();
            let err = library_body(tcx, env, &called(&body)).unwrap_err();
            assert_eq!(err, reason);
        });
    }
}

#[test]
fn only_the_result_of_the_last_pass_runs() {
    with_body(ONE_CALL, |tcx, body| {
        let optimized = tcx.instance_mir(called(&body).callee.def);
        assert!(is_optimized_function(optimized));
        let changes: [fn(&mut mir::Body<'_>); 2] = [
            |body| body.phase = MirPhase::Runtime(RuntimePhase::PostCleanup),
            |body| body.injection_phase = Some(body.phase),
        ];
        for change in changes {
            let mut body = optimized.clone();
            change(&mut body);
            assert!(!is_optimized_function(&body));
        }
    });
}

/// The blocks of a library body do not all lie on an unwind path.
#[test]
fn a_call_on_an_unwind_path_stays_a_call() {
    with_body(ONE_CALL, |tcx, mut body| {
        body.basic_blocks_mut()[mir::START_BLOCK].is_cleanup = true;
        assert_eq!(expanded(tcx, &body), [""; 0]);
    });
}

/// Only a call with the ABI "rust-call" passes a tuple to be spread.
#[test]
fn a_spread_argument_needs_a_tuple() {
    with_body(ONE_CALL, |tcx, mut body| {
        let env = TypingEnv::fully_monomorphized();
        let library = expandable_call(tcx, env, &body, mir::START_BLOCK).unwrap();
        let mut callee = library_body(tcx, env, &library).unwrap();
        callee.spread_arg = Some(mir::Local::from_usize(1));
        let err = splice(tcx, &mut body, mir::START_BLOCK, library.callee, callee).unwrap_err();
        assert_eq!(err, "it spreads an argument that the call does not pass as a tuple");
    });
}

/// The bodies that fill a `Vec` allocate from the global allocator.
#[test]
fn a_vec_with_another_allocator_is_not_filled() {
    let src = "#![feature(allocator_api)]
        pub fn f(v: &mut Vec<u8, &std::alloc::Global>, w: Vec<u8>) { v.extend(w) }";
    with_body(src, |tcx, body| {
        let env = TypingEnv::fully_monomorphized();
        let library = expandable_call(tcx, env, &body, mir::START_BLOCK).unwrap();
        let err = library_body(tcx, env, &library).unwrap_err();
        assert!(err.ends_with("is not a `Vec` with the global allocator"), "{err}");
    });
}

/// The body that the trait provides for `any` compares with a constant that the
/// compiler promoted out of it, and looks that constant up in the body that
/// `any` resolves to. For a slice iterator that is another one.
#[test]
fn a_promoted_constant_belongs_to_the_method_that_runs() {
    let src = "pub fn f(i: &mut std::slice::Iter<'_, u8>) -> bool { i.any(|x| *x == 0) }";
    with_body(src, |tcx, body| {
        let env = TypingEnv::fully_monomorphized();
        let err = library_body(tcx, env, &called(&body)).unwrap_err();
        assert_eq!(err, "it uses a promoted constant of an overridden method");
    });
}

/// A search passes over items without dropping them.
#[test]
fn a_search_needs_items_without_drop_glue() {
    let any = |item: &str| {
        let src = format!(
            "pub struct I;
             impl Iterator for I {{
                 type Item = {item};
                 fn next(&mut self) -> Option<{item}> {{ None }}
             }}
             pub fn f(i: &mut I) -> bool {{ i.any(|_| true) }}"
        );
        let mut result = None;
        with_body(&src, |tcx, body| {
            let env = TypingEnv::fully_monomorphized();
            let library = expandable_call(tcx, env, &body, mir::START_BLOCK).unwrap();
            result = Some(library_body(tcx, env, &library).map(drop));
        });
        result.unwrap()
    };
    any("u8").unwrap();
    let err = any("Vec<u8>").unwrap_err();
    assert_eq!(err, "it searches with an item or a closure that has drop glue");
}

#[test]
fn a_large_body_takes_no_library_body() {
    with_body(ONE_CALL, |tcx, mut body| {
        let last = mir::BasicBlock::from_usize(body.basic_blocks.len() - 1);
        let filler = body.basic_blocks[last].clone();
        let len = body.basic_blocks.len();
        body.basic_blocks_mut().extend(std::iter::repeat_n(filler, MAX_BLOCKS - len - 1));
        assert_eq!(expanded(tcx, &body).len(), 1);
        let filler = body.basic_blocks[last].clone();
        body.basic_blocks_mut().push(filler);
        assert_eq!(expanded(tcx, &body), [""; 0]);
    });
}

/// The MIR inliner of `rustc`: "If there are any locals without storage
/// markers, give them storage only for the duration of the call."
/// `core::option::Option::is_none` returns through a `_0` without markers and
/// marks the storage of its own temporaries.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/inline.rs#L962-L964
#[test]
fn every_library_local_is_live_only_during_the_call() {
    with_body(ONE_CALL, |tcx, body| {
        let own = body.local_decls.len();
        let expansion = expand_library_calls(tcx, TypingEnv::fully_monomorphized(), &body);
        let added = expansion.body.local_decls.len() - own;
        assert!(added >= 2, "{:?}", expansion.body);
        let (mut live, mut dead) = (vec![0; added], vec![0; added]);
        for block in &*expansion.body.basic_blocks {
            for stmt in &block.statements {
                match stmt.kind {
                    StatementKind::StorageLive(l) if l.as_usize() >= own => {
                        live[l.as_usize() - own] += 1;
                    }
                    StatementKind::StorageDead(l) if l.as_usize() >= own => {
                        dead[l.as_usize() - own] += 1;
                    }
                    _ => {}
                }
            }
        }
        assert_eq!((live, dead), (vec![1; added], vec![1; added]), "{:?}", expansion.body);
    });
}

/// A switch on a constant keeps the block it takes. Its other edges lead to
/// one `unreachable` block, and the blocks behind them are gone.
#[test]
fn blocks_behind_a_constant_switch_are_left_out() {
    let src = "pub fn f(o: Option<Vec<u8>>) -> Result<Vec<u8>, u8> { o.ok_or(1) }";
    with_body(src, |tcx, mut body| {
        let env = TypingEnv::fully_monomorphized();
        let library = expandable_call(tcx, env, &body, mir::START_BLOCK).unwrap();
        let mut callee = library_body(tcx, env, &library).unwrap();
        let (mut switches, before) = (0, callee.basic_blocks.len());
        for block in callee.basic_blocks_mut() {
            if let TerminatorKind::SwitchInt { discr, targets } = &mut block.terminator_mut().kind {
                switches += 1;
                assert_eq!(targets.all_values().len(), 2);
                let is_some = mir::interpret::Scalar::from_i64(1);
                let span = rustc_span::DUMMY_SP;
                *discr = mir::Operand::const_from_scalar(tcx, tcx.types.isize, is_some, span);
            }
        }
        assert_eq!(switches, 1, "{callee:?}");
        let own = body.basic_blocks.len();
        splice(tcx, &mut body, mir::START_BLOCK, library.callee, callee).unwrap();
        let added = &body.basic_blocks.raw[own..];
        // One of the two arms is gone, and the return and `unreachable` blocks
        // are new.
        assert!(added.len() < before + 2, "{body:?}");
        let last = mir::BasicBlock::from_usize(body.basic_blocks.len() - 1);
        assert_eq!(body.basic_blocks[last].terminator().kind, TerminatorKind::Unreachable);
        let targets = added.iter().find_map(|block| match &block.terminator().kind {
            TerminatorKind::SwitchInt { targets, .. } => Some(targets),
            _ => None,
        });
        let targets = targets.unwrap();
        assert_eq!(targets.target_for_value(0), last);
        assert_ne!(targets.target_for_value(1), last);
        assert_eq!(targets.otherwise(), last);
    });
}

/// The library's overflow checks run exactly if the crate is compiled with
/// them.
#[test]
fn library_overflow_checks_follow_the_crate() {
    let src = "pub fn f(v: &[u32]) -> u32 { v.iter().sum() }";
    for checks in [true, false] {
        run_unit_tcx_with(
            "expand",
            src,
            |opts| opts.cg.overflow_checks = Some(checks),
            |tcx| {
                f_body(tcx, |tcx, body| {
                    let expansion =
                        expand_library_calls(tcx, TypingEnv::fully_monomorphized(), &body);
                    let is_check = |block: &mir::BasicBlockData<'_>| {
                        matches!(&block.terminator().kind, TerminatorKind::Assert { msg, .. }
                        if msg.is_optional_overflow_check())
                    };
                    let found = expansion.body.basic_blocks.iter().filter(|b| is_check(b)).count();
                    assert_eq!(found, usize::from(checks));
                });
            },
        );
    }
}
