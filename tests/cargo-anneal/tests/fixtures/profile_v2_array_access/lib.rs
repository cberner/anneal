// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Bodies that derive a raw pointer from an array reference for one unaligned
//! access to the whole array. The vector helpers are copies of the x86-64 load
//! and store helpers of the `xxh3` crate (see `ACKNOWLEDGMENTS.md`), made
//! public and without their `cfg` attributes. The originals are checked by
//! `tests/itree_diff/examples/xxh3.rs`, which needs a checkout of that crate.

use core::arch::x86_64::{
    __m256i, __m512i, _mm256_loadu_si256, _mm256_storeu_si256, _mm512_loadu_si512,
    _mm512_storeu_si512,
};

pub fn load(d: &[u8; 8]) -> u64 {
    unsafe { core::ptr::read_unaligned(d.as_ptr().cast::<u64>()) }
}

pub fn store(d: &mut [u8; 8], v: u64) {
    unsafe { core::ptr::write_unaligned(d.as_mut_ptr().cast::<u64>(), v) }
}

#[target_feature(enable = "avx2")]
pub fn load_bytes_avx2(bytes: &[u8; 32]) -> __m256i {
    unsafe { _mm256_loadu_si256(bytes.as_ptr().cast()) }
}

#[target_feature(enable = "avx2")]
pub fn store_bytes_avx2(bytes: &mut [u8; 32], value: __m256i) {
    unsafe { _mm256_storeu_si256(bytes.as_mut_ptr().cast(), value) }
}

#[target_feature(enable = "avx2")]
pub fn load_u64s_avx2(values: &[u64; 4]) -> __m256i {
    unsafe { _mm256_loadu_si256(values.as_ptr().cast()) }
}

#[target_feature(enable = "avx2")]
pub fn store_u64s_avx2(values: &mut [u64; 4], value: __m256i) {
    unsafe { _mm256_storeu_si256(values.as_mut_ptr().cast(), value) }
}

#[target_feature(enable = "avx512f")]
pub fn load_bytes_avx512(bytes: &[u8; 64]) -> __m512i {
    unsafe { _mm512_loadu_si512(bytes.as_ptr().cast()) }
}

#[target_feature(enable = "avx512f")]
pub fn store_bytes_avx512(bytes: &mut [u8; 64], value: __m512i) {
    unsafe { _mm512_storeu_si512(bytes.as_mut_ptr().cast(), value) }
}

#[target_feature(enable = "avx512f")]
pub fn load_u64s_avx512(values: &[u64; 8]) -> __m512i {
    unsafe { _mm512_loadu_si512(values.as_ptr().cast()) }
}

#[target_feature(enable = "avx512f")]
pub fn store_u64s_avx512(values: &mut [u64; 8], value: __m512i) {
    unsafe { _mm512_storeu_si512(values.as_mut_ptr().cast(), value) }
}
