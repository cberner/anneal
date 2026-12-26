// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use crate::{
    capture::FeaturePolicy::Normal, extract::extract_body_with_aliasing,
    family::lower::tests::run_unit_tcx_with, ir::AliasingMode,
};

/// The other models have no rule for these operations, so the calls stay
/// refused there.
#[test]
fn only_the_sequential_model_has_library_operations() {
    let src = "
        pub fn is_empty(v: &Vec<u8>) -> bool { v.is_empty() }
        pub fn clear(v: &mut Vec<u8>) { v.clear() }
        pub fn truncate(v: &mut Vec<u8>) { v.truncate(1) }
        pub fn pop(v: &mut Vec<u8>) -> Option<u8> { v.pop() }
        pub fn insert(v: &mut Vec<u8>) { v.insert(0, 1) }
        pub fn remove(v: &mut Vec<u8>) -> u8 { v.remove(0) }
        pub fn swap_remove(v: &mut Vec<u8>) -> u8 { v.swap_remove(0) }
        pub fn extend_vec(v: &mut Vec<u8>, w: &Vec<u8>) { v.extend(w) }
        pub fn extend_slice(v: &mut Vec<u8>, w: &[u8]) { v.extend(w) }
        pub fn index_range(v: &Vec<u8>) -> &[u8] { &v[1..] }
        pub fn index_range_mut(v: &mut Vec<u8>) -> &mut [u8] { &mut v[1..] }
        pub fn from_elem(n: usize) -> Vec<u8> { vec![1; n] }
        pub fn to_vec(s: &[u8]) -> Vec<u8> { s.to_vec() }
        pub fn from_slice(s: &[u8]) -> Vec<u8> { Vec::from(s) }
        pub fn take(v: &mut Vec<u8>) -> Vec<u8> { core::mem::take(v) }
        pub fn clone_vec(v: &Vec<u8>) -> Vec<u8> { v.clone() }
        pub fn swap(s: &mut [u8]) { s.swap(0, 1) }
        pub fn reverse(s: &mut [u8]) { s.reverse() }
        pub fn binary_search(s: &[u8]) -> bool { s.binary_search(&1).is_ok() }
        pub fn eq_vec(v: &Vec<u16>, w: &Vec<u16>) -> bool { v == w }
        pub fn eq_bool(a: &bool, b: &bool) -> bool { a == b }
        pub fn cmp_option(a: &Option<u8>, b: &Option<u8>) -> core::cmp::Ordering { a.cmp(b) }
    ";
    let options = |opts: &mut rustc_session::config::Options| {
        opts.unstable_opts.mir_preserve_ub = true;
    };
    run_unit_tcx_with("library_ops", src, options, |tcx| {
        for def in tcx.hir_body_owners() {
            let name = tcx.def_path_str(def.to_def_id());
            let body = tcx.mir_drops_elaborated_and_const_checked(def).borrow();
            let extract = |mode| {
                extract_body_with_aliasing(tcx, def, &body, Normal(&[]), false, mode).map(|_| ())
            };
            extract(AliasingMode::NoAliasingV2).unwrap_or_else(|err| panic!("{name}: {err}"));
            for mode in [AliasingMode::TreeBorrowsV3, AliasingMode::ConcurrentV2] {
                let err = extract(mode).expect_err(&name);
                assert!(err.contains(" terminator: "), "{name}: {mode:?}: {err}");
            }
        }
    });
}
