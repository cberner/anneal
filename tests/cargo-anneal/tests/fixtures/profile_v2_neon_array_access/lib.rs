// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The NEON counterpart of `profile_v2_array_access`: copies of the three
//! AArch64 load and store helpers of the `xxh3` crate (see
//! `ACKNOWLEDGMENTS.md`), made public and without their `cfg` attributes. The
//! intrinsics take a pointer to the array element, so no body casts it.

use core::arch::aarch64::{uint8x16_t, uint64x2_t, vld1q_u8, vld1q_u64, vst1q_u64};

#[target_feature(enable = "neon")]
pub fn load_bytes_neon(bytes: &[u8; 16]) -> uint8x16_t {
    unsafe { vld1q_u8(bytes.as_ptr()) }
}

#[target_feature(enable = "neon")]
pub fn load_u64s_neon(values: &[u64; 2]) -> uint64x2_t {
    unsafe { vld1q_u64(values.as_ptr()) }
}

#[target_feature(enable = "neon")]
pub fn store_u64s_neon(values: &mut [u64; 2], value: uint64x2_t) {
    unsafe { vst1q_u64(values.as_mut_ptr(), value) }
}
