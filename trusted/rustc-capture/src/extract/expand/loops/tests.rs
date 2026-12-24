// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use rustc_target::spec::PanicStrategy;

use super::*;
use crate::family::lower::tests::run_unit_tcx_with;

/// `Own` has only the provided methods of `Iterator`. `Counts` overrides one of
/// them. So do the impls for `u8` below, which define nothing but `next` or
/// leave that to the impl that they specialize.
const ITERATORS: &str = "
    #![feature(specialization)]
    #![allow(unused, incomplete_features)]
    use std::{iter::*, ops::*};
    pub struct Own;
    impl Iterator for Own { type Item = u8; fn next(&mut self) -> Option<u8> { None } }
    pub struct Counts;
    impl Iterator for Counts {
        type Item = u8;
        fn next(&mut self) -> Option<u8> { None }
        fn count(self) -> usize { 1 }
    }
    pub struct Inherits<T>(T);
    impl<T> Iterator for Inherits<T> {
        type Item = u8;
        default fn next(&mut self) -> Option<u8> { None }
        default fn count(self) -> usize { 1 }
    }
    impl Iterator for Inherits<u8> { fn next(&mut self) -> Option<u8> { None } }
    pub struct Adds<T>(T);
    default impl<T> Iterator for Adds<T> {
        type Item = u8;
        fn next(&mut self) -> Option<u8> { None }
    }
    impl Iterator for Adds<u8> { fn count(self) -> usize { 1 } }
";

/// Whether a loop replaces a method that consumes the iterator, and one that
/// borrows it.
fn both<'tcx>(tcx: TyCtxt<'tcx>, env: TypingEnv<'tcx>, t: ty::Ty<'tcx>) -> (bool, bool) {
    (Pass::FOLD.is_loop(tcx, env, t), Pass::SEARCH.is_loop(tcx, env, t))
}

#[test]
fn a_loop_replaces_only_a_method_that_does_the_same() {
    let (same, consumed, neither) = ((true, true), (true, false), (false, false));
    for panic in [PanicStrategy::Unwind, PanicStrategy::Abort] {
        let cases = [
            ("std::slice::Iter<'a, u8>", same),
            ("std::slice::ChunksExact<'a, u8>", same),
            ("Range<u128>", same),
            ("Rev<RangeInclusive<i8>>", same),
            ("Zip<std::slice::Iter<'a, u8>, std::slice::Iter<'a, u8>>", same),
            // It counts an item after the closure has run.
            ("Enumerate<std::slice::Iter<'a, u8>>", consumed),
            ("&'a mut Enumerate<std::slice::Iter<'a, u8>>", neither),
            // The crate may override any method except `next`.
            ("Own", same),
            ("Counts", neither),
            ("Inherits<u8>", neither),
            ("Adds<u8>", neither),
            ("&'a mut Counts", neither),
            ("Rev<Own>", neither),
            ("Map<Own, fn(u8) -> u8>", neither),
        ];
        let params: Vec<String> = cases.iter().map(|(t, _)| format!("_: {t}")).collect();
        let source = format!("{ITERATORS}pub fn f<'a>({}) {{}}", params.join(", "));
        let options = |opts: &mut rustc_session::config::Options| {
            opts.cg.panic = Some(panic);
            opts.unstable_features = rustc_feature::UnstableFeatures::Allow;
        };
        run_unit_tcx_with("loops", &source, options, |tcx| {
            let mut defs = tcx.hir_crate_items(()).definitions();
            let f = defs.find(|d| tcx.def_path_str(d.to_def_id()) == "f").unwrap();
            let sig = tcx.fn_sig(f).instantiate_identity().skip_norm_wip();
            let sig = tcx.instantiate_bound_regions_with_erased(sig);
            for ((name, expected), t) in cases.iter().zip(sig.inputs()) {
                let found = both(tcx, TypingEnv::fully_monomorphized(), *t);
                assert_eq!(found, *expected, "{name}, {panic:?}");
            }
        });
    }
}
