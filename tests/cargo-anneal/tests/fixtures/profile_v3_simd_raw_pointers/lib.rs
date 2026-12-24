// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! A function that needs a CPU feature and uses references and raw pointers.

use core::arch::x86_64::{__m256i, _mm256_loadu_si256, _mm256_storeu_si256, _mm256_xor_si256};

#[target_feature(enable = "avx2")]
pub fn tf_avx2(x: u64) -> u64 {
    x
}

#[target_feature(enable = "avx2")]
pub fn xor32(a: &[u8; 32], b: &mut [u8; 32]) {
    unsafe {
        let x = _mm256_loadu_si256(a.as_ptr() as *const __m256i);
        let y = _mm256_loadu_si256(b.as_ptr() as *const __m256i);
        _mm256_storeu_si256(b.as_mut_ptr() as *mut __m256i, _mm256_xor_si256(x, y));
    }
}

pub fn det_avx2() -> bool {
    std::arch::is_x86_feature_detected!("avx2")
}
