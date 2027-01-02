// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! References that are stored in memory together with an `UnsafeCell`, and
//! trait objects, under Tree Borrows.

use crate::common::*;

/// In the parameter of each function, a stored reference leads to an
/// `UnsafeCell` or is in one, or a trait object can hide one.
const STORED_CELLS: &str = r#"
use std::cell::Cell;

pub trait Show { fn show(&self) -> u8; }
pub struct Field<'a> { cell: &'a Cell<u8> }

pub fn behind(x: &&Cell<u8>) -> u8 { x.get() }
pub fn field(x: &Field<'_>) -> u8 { x.cell.get() }
pub fn option(x: &Option<&Cell<u8>>) -> bool { x.is_some() }
pub fn elements(x: &[&Cell<u8>]) -> usize { x.len() }
pub fn vec(x: &Vec<&Cell<u8>>) -> usize { x.len() }
pub fn inside(x: &Cell<&mut u8>) { let _ = x; }
pub fn object(x: &dyn Show) -> u8 { x.show() }
pub fn unpin_object(x: &(dyn Show + Unpin)) -> u8 { x.show() }
"#;

/// The end of a run refuses every write behind a stored reference that the
/// caller shares, also to an `UnsafeCell` (`tbReadOnlyKept` in
/// `Trusted.MirSemantics.RunEndTb`). It also refuses every run with raw
/// pointers that gets a trait object (`tbCallerSafe`), because the machine
/// permits every write behind one. Both refuse too much for a type with cells,
/// which does not matter as long as capture refuses these functions. If this
/// test fails because one of them is captured, first let the model know its
/// cells. Capture admits a `&&Vec<Cell<u8>>`, but no run with raw pointers may
/// end if a `Vec` has cells (`TbTypeMeta.cellVecs`).
#[test]
fn stored_references_and_cells_do_not_meet() {
    let outside = "is outside the Profile v3 Tree Borrows type fragment";
    let reasons = [
        ("behind", "has nested reference/Box to `!Freeze` pointee"),
        ("field", outside),
        ("option", outside),
        ("elements", outside),
        ("vec", outside),
        ("inside", "std::cell::UnsafeCell<&'{erased} mut u8> contains a reference"),
        ("object", "!Unpin reference/Box pointee is unsupported under TreeBorrowsV3"),
        ("unpin_object", "expected sized pointee in freeze scan"),
    ];
    each_refused(STORED_CELLS, &["--experimental-tree-borrows"], &reasons);
}
