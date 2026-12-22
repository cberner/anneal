// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// Exercise all four layouts in CI without requiring an external checkout.
pub mod xxh3 {
    use core::arch::x86_64::*;

    macro_rules! pair {
        ($load:ident, $store:ident, $array:ty, $word:ty, $feature:literal,
         $read:ident, $write:ident) => {
            #[target_feature(enable = $feature)]
            pub fn $load(src: &$array) -> $word {
                // SAFETY: The array covers one vector. The load is unaligned.
                unsafe { $read(src.as_ptr().cast()) }
            }

            #[target_feature(enable = $feature)]
            pub fn $store(dst: &mut $array, value: $word) {
                // SAFETY: Exclusive access covers one entire unaligned store.
                unsafe { $write(dst.as_mut_ptr().cast(), value) }
            }
        };
    }

    pair!(
        load_bytes_avx2,
        store_bytes_avx2,
        [u8; 32],
        __m256i,
        "avx2",
        _mm256_loadu_si256,
        _mm256_storeu_si256
    );
    pair!(
        load_u64s_avx2,
        store_u64s_avx2,
        [u64; 4],
        __m256i,
        "avx2",
        _mm256_loadu_si256,
        _mm256_storeu_si256
    );
    pair!(
        load_bytes_avx512,
        store_bytes_avx512,
        [u8; 64],
        __m512i,
        "avx512f",
        _mm512_loadu_si512,
        _mm512_storeu_si512
    );
    pair!(
        load_u64s_avx512,
        store_u64s_avx512,
        [u64; 8],
        __m512i,
        "avx512f",
        _mm512_loadu_si512,
        _mm512_storeu_si512
    );
}
