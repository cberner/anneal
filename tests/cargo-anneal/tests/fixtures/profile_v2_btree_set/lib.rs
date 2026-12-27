// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Functions over a `BTreeSet<u32>`, whose operations have trusted contracts.

use std::collections::BTreeSet;

pub fn new() -> BTreeSet<u32> {
    BTreeSet::new()
}

pub fn insert(s: &mut BTreeSet<u32>, k: u32) -> bool {
    s.insert(k)
}

pub fn contains(s: &BTreeSet<u32>, k: u32) -> bool {
    s.contains(&k)
}

pub fn len(s: &BTreeSet<u32>) -> usize {
    s.len()
}

/// Insert both keys, and say whether the second one was new.
pub fn insert_two(s: &mut BTreeSet<u32>, a: u32, b: u32) -> bool {
    s.insert(a);
    s.insert(b)
}
