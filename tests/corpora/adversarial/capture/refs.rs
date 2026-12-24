// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// === case: slice_of_refs_rejected ===
//@ fail(capture): "outside the Profile v2 type fragment"

/// Slice of references as a parameter. Profile v2 follows a reference that is
/// stored behind another one, but not those in a slice.
pub fn slice_of_refs_passthrough(r: &[&usize], x: usize) -> usize {
    let _ = r;
    x
}

// === case: mut_slice_of_strs_rejected ===
//@ fail(capture): "outside the Profile v2 type fragment"

/// `&mut [&str]` stays refused, while `&mut &str` is admitted.
pub fn mut_slice_of_strs_passthrough(s: &mut [&str]) -> usize {
    let _ = s;
    0
}

// === case: ptr_to_ref_rejected ===
//@ fail(capture): "outside the Profile v2 type fragment"

pub fn ptr_to_ref_passthrough(p: *const &usize) -> usize {
    let _ = p;
    0
}
