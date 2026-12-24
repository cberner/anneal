// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

// Preserve the redb paths and the order in which these four bodies are
// captured. The same specification applies to a selected unit of redb.
pub mod tree_store {
    pub mod btree_base {
        pub fn leaf_split_required(
            entries: usize,
            payload: usize,
            key: Option<usize>,
            value: Option<usize>,
            capacity: usize,
        ) -> bool {
            !leaf_fits_one_page(entries, payload, key, value, capacity) && entries > 1
        }

        pub fn leaf_fits_one_page(
            entries: usize,
            payload: usize,
            key: Option<usize>,
            value: Option<usize>,
            capacity: usize,
        ) -> bool {
            let used = RawLeafBuilder::required_bytes(entries, payload, key, value);
            used <= capacity && u16::try_from(entries).is_ok()
        }

        pub fn leaf_below_merge_threshold(
            entries: usize,
            payload: usize,
            key: Option<usize>,
            value: Option<usize>,
            capacity: usize,
        ) -> bool {
            let used = RawLeafBuilder::required_bytes(entries, payload, key, value);
            used < capacity / 3
        }

        pub struct RawLeafBuilder<'a> {
            pub buffer: &'a mut [u8],
        }

        impl<'a> RawLeafBuilder<'a> {
            pub fn required_bytes(
                entries: usize,
                payload: usize,
                key: Option<usize>,
                value: Option<usize>,
            ) -> usize {
                let mut used = 4;
                if key.is_none() {
                    used += entries * core::mem::size_of::<u32>();
                }
                if value.is_none() {
                    used += entries * core::mem::size_of::<u32>();
                }
                used += payload;
                used
            }
        }
    }
}
