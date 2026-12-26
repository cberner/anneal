// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

// Keep the trait path and body aligned with the pinned redb implementation.
pub mod types {
    use core::cmp::Ordering;

    pub trait Key {
        fn compare(data1: &[u8], data2: &[u8]) -> Ordering;
    }

    impl Key for &[u8] {
        fn compare(data1: &[u8], data2: &[u8]) -> Ordering {
            data1.cmp(data2)
        }
    }
}
