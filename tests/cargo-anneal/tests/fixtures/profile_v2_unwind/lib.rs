// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Functions that panic for some of their arguments.

/// Panics if `i` is not an index of `v`.
pub fn at(v: &[u8], i: usize) -> u8 {
    v[i]
}

/// Panics by design if `n` is too large.
pub fn checked(n: usize) {
    assert!(n < 8192);
}

/// The unsafe block relies on the assertions, as the one in
/// `SymbolSlab::get_pair_mut` of the crate `raptorq` does.
pub fn pick(v: &[u8], i: usize, other: usize) -> u8 {
    assert_ne!(i, other, "the indices must differ");
    assert!(i < v.len(), "index out of range");
    // SAFETY: `i` is an index of `v`.
    unsafe { *v.get_unchecked(i) }
}
