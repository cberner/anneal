// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

/// xxh3's avalanche step (`xorshift` inlined): its `wrapping_mul` is captured
/// as a `sysrootCall` and its shift amounts as `i32` constants.
pub fn xxh3_avalanche(mut x: u64) -> u64 {
    x ^= x >> 37;
    x = x.wrapping_mul(0x165667919E3779F9);
    x ^= x >> 32;
    x
}

/// Returns a tuple, which only Profile v2 models, so that capturing it next to
/// the scalar-only `xxh3_avalanche` keeps the program on Profile v2.
pub fn zero_pair() -> (u8, u8) {
    (0, 0)
}
