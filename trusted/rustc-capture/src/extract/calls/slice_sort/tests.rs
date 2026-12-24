// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Key functions that no source text produces.
//! `tests/rustc-capture/tests/ops/library_closures.rs` covers the rest.

use super::*;
use crate::family::lower::tests::run_unit_tcx;

/// The parameters and the body are those of the closure `|x| x.1`.
const KEY: &str = "pub fn f(_env: (), x: &(u32, u32)) -> u32 { x.1 }";

/// The key is read off the first block, so a body that goes on after it may
/// still return something else.
#[test]
fn a_key_function_returns_from_its_first_block() {
    run_unit_tcx("slice_sort", KEY, |tcx| {
        let def = tcx
            .hir_crate_items(())
            .definitions()
            .find(|d| tcx.def_path_str(d.to_def_id()) == "f")
            .unwrap();
        let mut body = tcx.mir_drops_elaborated_and_const_checked(def).borrow().clone();
        assert_eq!(copied_field(&body), Some(vec![1]));
        let term = body.basic_blocks_mut()[mir::START_BLOCK].terminator_mut();
        term.kind = mir::TerminatorKind::Goto { target: mir::START_BLOCK };
        assert_eq!(copied_field(&body), None);
    });
}
