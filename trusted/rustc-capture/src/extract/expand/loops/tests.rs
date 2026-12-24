// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Which methods of `Iterator` a type overrides.
//! No source is quoted here. The module under test quotes what it models.

use rustc_target::spec::PanicStrategy;

use super::*;
use crate::family::lower::tests::run_unit_tcx_with;

const OWN: &str = "
    #![allow(unused)]
    use std::{iter::*, ops::*};
    pub struct Own;
    impl Iterator for Own { type Item = u8; fn next(&mut self) -> Option<u8> { None } }
    impl DoubleEndedIterator for Own { fn next_back(&mut self) -> Option<u8> { None } }
";

/// Whether a loop replaces a method that consumes the iterator, and one that
/// borrows it.
fn both<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> (bool, bool) {
    (Pass::FOLD.is_loop(tcx, t), Pass::TRY_FOLD.is_loop(tcx, t))
}

#[test]
fn a_loop_replaces_only_a_method_that_does_the_same() {
    let (same, consumed, neither) = ((true, true), (true, false), (false, false));
    for panic in [PanicStrategy::Unwind, PanicStrategy::Abort] {
        let cases = [
            ("std::slice::Iter<'a, u8>", same),
            ("std::slice::IterMut<'a, u8>", same),
            ("std::slice::ChunksExact<'a, u8>", same),
            ("Range<u128>", same),
            ("RangeInclusive<i8>", same),
            ("Rev<RangeInclusive<i8>>", same),
            ("Zip<std::slice::Iter<'a, u8>, std::slice::Iter<'a, u8>>", same),
            (
                "Zip<Zip<std::slice::Iter<'a, u8>, std::slice::Iter<'a, u8>>, \
                 std::slice::Iter<'a, u8>>",
                same,
            ),
            // It counts an item after the closure has run, and not at all from
            // the back.
            ("Enumerate<std::slice::Iter<'a, u8>>", consumed),
            ("Enumerate<std::slice::ChunksExact<'a, u8>>", consumed),
            ("&'a mut Enumerate<std::slice::Iter<'a, u8>>", neither),
            ("Rev<Enumerate<std::slice::Iter<'a, u8>>>", same),
            // The crate can override any method.
            ("Own", neither),
            ("&'a mut Own", neither),
            ("Rev<Own>", neither),
            ("Map<Own, fn(u8) -> u8>", neither),
        ];
        let params: Vec<String> = cases.iter().map(|(t, _)| format!("_: {t}")).collect();
        let source = format!("{OWN}pub fn f<'a>({}) {{}}", params.join(", "));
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
                assert_eq!(both(tcx, *t), *expected, "{name}, {panic:?}");
            }
        });
    }
}
