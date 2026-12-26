// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

// Release-mode leaf constructor with the pinned redb path and field order.
pub mod tree_store {
    pub mod btree_base {
        const LEAF: u8 = 1;

        #[allow(dead_code)]
        pub struct LeafAccessor<'a> {
            page: &'a [u8],
            fixed_key_size: Option<usize>,
            fixed_value_size: Option<usize>,
            num_pairs: usize,
        }

        impl<'a> LeafAccessor<'a> {
            pub fn new(
                page: &'a [u8],
                fixed_key_size: Option<usize>,
                fixed_value_size: Option<usize>,
            ) -> Self {
                debug_assert_eq!(page[0], LEAF);
                let num_pairs = u16::from_le_bytes(page[2..4].try_into().unwrap()) as usize;
                LeafAccessor { page, fixed_key_size, fixed_value_size, num_pairs }
            }
        }
    }
}
