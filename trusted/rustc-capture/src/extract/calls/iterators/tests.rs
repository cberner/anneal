// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Library types and calls that the contracts for iterators tell apart.
//! No source is quoted here. The module under test quotes what it models.

use std::collections::BTreeSet;

use rustc_span::Symbol;

use super::*;
use crate::{extract::with_aliasing_mode, family::lower::tests::run_unit_tcx};

/// The library steps ranges over more types than the integers.
#[test]
fn only_a_range_over_integers_is_one() {
    run_unit_tcx("int_range", "", |tcx| {
        let items = tcx.lang_items();
        let ranges = [items.range_struct(), items.range_inclusive_struct()];
        let step = tcx.get_diagnostic_item(Symbol::intern("range_step")).unwrap();
        let indices = tcx.all_impls(step).map(|imp| tcx.type_of(imp));
        let indices: Vec<_> = indices.map(|t| t.instantiate_identity().skip_norm_wip()).collect();
        for range in ranges {
            let range = tcx.adt_def(range.unwrap());
            let steps = |mode| {
                let ranges = indices.iter().filter(|&&idx| {
                    let t = ty::Ty::new_adt(tcx, range, tcx.mk_args(&[idx.into()]));
                    with_aliasing_mode(mode, || is_int_range(tcx, t))
                });
                ranges.map(ToString::to_string).collect::<BTreeSet<_>>()
            };
            let integers = ["u8", "u16", "u32", "u64", "u128", "usize"];
            let integers = integers.iter().flat_map(|t| [t.to_string(), t.replace('u', "i")]);
            assert_eq!(steps(AliasingMode::NoAliasingV2), integers.collect());
            for mode in [AliasingMode::TreeBorrowsV3, AliasingMode::ConcurrentV2] {
                assert_eq!(steps(mode), BTreeSet::from(["usize".into()]));
            }
        }
        assert!(indices.len() > 12, "{indices:?}");
    });
}
