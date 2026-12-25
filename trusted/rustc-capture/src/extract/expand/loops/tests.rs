// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Which methods of `Iterator` a type overrides.
//! No source is quoted here. The module under test quotes what it models.

use std::fmt::Debug;

use rustc_target::spec::PanicStrategy;

use super::{super::runs_provided_loop, *};
use crate::family::lower::tests::run_unit_tcx_with;

/// `Own` has only the provided methods of `Iterator`, and so has `Indexed`,
/// whose items the library may read by index. `Counts` and `Hints` override one
/// of them. So do the impls for `u8` below, which define nothing but `next` or
/// leave that to the impl that they specialize.
const ITERATORS: &str = "
    #![feature(specialization, trusted_random_access)]
    #![allow(unused, incomplete_features)]
    use std::{iter::*, ops::*};
    pub struct Own;
    impl Iterator for Own { type Item = u8; fn next(&mut self) -> Option<u8> { None } }
    pub struct Indexed;
    impl Iterator for Indexed { type Item = u8; fn next(&mut self) -> Option<u8> { None } }
    unsafe impl TrustedRandomAccess for Indexed {}
    unsafe impl TrustedRandomAccessNoCoerce for Indexed {
        const MAY_HAVE_SIDE_EFFECT: bool = false;
    }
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
    pub struct Hints;
    impl Iterator for Hints {
        type Item = u8;
        fn next(&mut self) -> Option<u8> { None }
        fn size_hint(&self) -> (usize, Option<usize>) { (0, None) }
    }
";

/// Checks that `test` gives the listed result for each type.
fn check<T: Copy + Debug + PartialEq + Sync>(
    panic: PanicStrategy,
    overflow_checks: bool,
    test: impl for<'tcx> Fn(TyCtxt<'tcx>, TypingEnv<'tcx>, ty::Ty<'tcx>) -> T + Sync,
    cases: &[(&str, T)],
) {
    let params: Vec<String> = cases.iter().map(|(t, _)| format!("_: {t}")).collect();
    let source = format!("{ITERATORS}pub fn f<'a>({}) {{}}", params.join(", "));
    let options = |opts: &mut rustc_session::config::Options| {
        opts.cg.panic = Some(panic);
        opts.cg.overflow_checks = Some(overflow_checks);
        opts.unstable_features = rustc_feature::UnstableFeatures::Allow;
    };
    run_unit_tcx_with("loops", &source, options, |tcx| {
        let mut defs = tcx.hir_crate_items(()).definitions();
        let f = defs.find(|d| tcx.def_path_str(d.to_def_id()) == "f").unwrap();
        let sig = tcx.fn_sig(f).instantiate_identity().skip_norm_wip();
        let sig = tcx.instantiate_bound_regions_with_erased(sig);
        for ((name, expected), t) in cases.iter().zip(sig.inputs()) {
            let found = test(tcx, TypingEnv::fully_monomorphized(), *t);
            assert_eq!(found, *expected, "{name}, {panic:?}");
        }
    });
}

/// Whether a loop replaces a method that consumes the iterator, and one that
/// borrows it.
fn both<'tcx>(tcx: TyCtxt<'tcx>, env: TypingEnv<'tcx>, t: ty::Ty<'tcx>) -> (bool, bool) {
    (Pass::FOLD.is_loop(tcx, env, t), Pass::TRY_FOLD.is_loop(tcx, env, t))
}

#[test]
fn a_loop_replaces_only_a_method_that_does_the_same() {
    let (same, consumed, neither) = ((true, true), (true, false), (false, false));
    for panic in [PanicStrategy::Unwind, PanicStrategy::Abort] {
        check(
            panic,
            true,
            both,
            &[
                ("std::slice::Iter<'a, u8>", same),
                ("std::slice::IterMut<'a, u8>", same),
                ("std::slice::ChunksExact<'a, u8>", same),
                ("std::vec::IntoIter<Vec<u8>>", same),
                ("std::vec::Drain<'a, u8>", same),
                ("std::array::IntoIter<u8, 2>", same),
                ("Range<u128>", same),
                ("RangeInclusive<i8>", same),
                ("Chain<std::option::IntoIter<u8>, Once<u8>>", same),
                ("Rev<Skip<Copied<std::slice::Iter<'a, u8>>>>", same),
                ("Fuse<Cloned<std::slice::IterMut<'a, u8>>>", same),
                ("Zip<std::slice::Iter<'a, u8>, std::slice::Iter<'a, u8>>", same),
                (
                    "Zip<Zip<std::slice::Iter<'a, u8>, std::slice::Iter<'a, u8>>, \
                     std::slice::Iter<'a, u8>>",
                    same,
                ),
                // It counts an item after the closure has run, unless it goes
                // backwards. A `u128` has more values than a `usize` can count.
                ("Enumerate<std::slice::Iter<'a, u8>>", consumed),
                ("Enumerate<std::slice::ChunksExact<'a, u8>>", consumed),
                ("&'a mut Enumerate<std::slice::Iter<'a, u8>>", neither),
                ("Skip<&'a mut Enumerate<std::slice::Iter<'a, u8>>>", neither),
                ("Rev<Enumerate<std::slice::Iter<'a, u8>>>", same),
                ("Enumerate<Range<u128>>", neither),
                // It lowers its limit after it has got an item, and does not
                // compute items that nobody asks for.
                ("Take<std::slice::Iter<'a, u8>>", consumed),
                ("Take<&'a mut Own>", consumed),
                ("&'a mut Take<Own>", neither),
                ("Take<Skip<std::slice::Iter<'a, u8>>>", consumed),
                ("Take<Skip<Map<std::slice::Iter<'a, u8>, fn(&u8) -> u8>>>", neither),
                // The crate may override any method except `next`.
                ("Own", same),
                ("Map<Own, fn(u8) -> u8>", same),
                ("Take<Indexed>", neither),
                ("Counts", neither),
                ("Inherits<u8>", neither),
                ("Adds<u8>", neither),
                ("Filter<Counts, fn(&u8) -> bool>", neither),
                ("Chain<Own, Counts>", neither),
                ("&'a mut Hints", neither),
                ("Rev<Own>", neither),
                // The closure of the adapter has drop glue.
                ("Map<Own, Vec<u8>>", neither),
                ("StepBy<Own>", neither),
                ("Zip<Own, Own>", neither),
                // The model drops no items of an array.
                ("std::array::IntoIter<Vec<u8>, 2>", neither),
            ],
        );
    }
    // Without overflow checks, both counts wrap.
    check(PanicStrategy::Unwind, false, both, &[("Enumerate<Range<u128>>", consumed)]);
}

/// Whether every method with a callable runs the provided loop, whether any
/// does, and whether `count` does, which takes none. `t` is a pair of the types
/// of the iterator and of the callable.
fn with_callable<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    t: ty::Ty<'tcx>,
) -> (bool, bool, bool) {
    let ty::Tuple(pair) = t.kind() else { panic!("{t:?}") };
    let next = tcx.require_lang_item(LangItem::IteratorNext, DUMMY_SP);
    let items = tcx.associated_items(tcx.trait_of_assoc(next).unwrap());
    let loops = |name: &str| {
        let method = items.in_definition_order().find(|item| item.name().as_str() == name);
        let method = method.unwrap().def_id;
        let args = ty::GenericArgs::for_item(tcx, method, |param, _| match param.name.as_str() {
            "Self" => pair[0].into(),
            "F" | "P" => pair[1].into(),
            _ => tcx.types.unit.into(),
        });
        runs_provided_loop(tcx, env, method, args)
    };
    let methods = ["fold", "for_each", "try_fold", "find", "find_map", "any", "all", "position"];
    let found = methods.map(loops);
    (found == [true; 8], found != [false; 8], loops("count"))
}

/// `fold` of a `Fuse` or a `Chain` may drop the callable at another time than a
/// loop does, which a program can observe if the callable has drop glue.
#[test]
fn a_loop_drops_no_callable() {
    check(
        PanicStrategy::Unwind,
        true,
        with_callable,
        &[
            ("(Fuse<std::vec::IntoIter<u8>>, fn(u8))", (true, true, true)),
            ("(Fuse<std::vec::IntoIter<u8>>, &'a mut Vec<u8>)", (true, true, true)),
            ("(Fuse<std::vec::IntoIter<u8>>, Vec<u8>)", (false, false, true)),
            ("(std::slice::Iter<'a, u8>, Vec<u8>)", (false, false, true)),
        ],
    );
}

#[test]
fn a_loop_counts_only_items_that_a_usize_counts() {
    check(
        PanicStrategy::Abort,
        false,
        counts_in_usize,
        &[
            ("std::slice::Iter<'a, ()>", true),
            ("Chain<std::slice::Iter<'a, u8>, std::vec::IntoIter<u8>>", true),
            ("Chain<std::array::IntoIter<u8, 2>, std::array::IntoIter<u8, 0>>", true),
            ("Range<usize>", true),
            ("Range<i64>", true),
            ("Range<u128>", false),
            ("RangeInclusive<u32>", true),
            ("RangeInclusive<usize>", false),
            ("Chain<Range<usize>, Once<usize>>", false),
            ("Filter<RangeInclusive<u8>, fn(&u8) -> bool>", true),
            ("Own", false),
        ],
    );
}

#[test]
fn a_size_hint_may_run_code_of_the_crate() {
    check(
        PanicStrategy::Abort,
        false,
        has_library_hint,
        &[
            ("Filter<std::slice::Iter<'a, u8>, fn(&&u8) -> bool>", true),
            ("Filter<Own, fn(&u8) -> bool>", true),
            ("Filter<Hints, fn(&u8) -> bool>", false),
            ("&'a mut Hints", false),
            ("Chain<Own, Hints>", false),
            ("Zip<Hints, Own>", false),
            ("Flatten<std::slice::Iter<'a, Vec<u8>>>", false),
        ],
    );
}
