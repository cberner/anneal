// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

// Keep the selected redb paths and evaluation order. Each child contributes
// a serialized page number and a checksum. Variable keys add an offset each.
pub mod tree_store {
    pub mod btree_base {
        use super::page_store::base::PageNumber;

        pub struct RawBranchBuilder<'b>(pub &'b mut [u8]);

        impl<'b> RawBranchBuilder<'b> {
            pub fn required_bytes(entries: usize, payload: usize, width: Option<usize>) -> usize {
                if width.is_none() {
                    let metadata = 8
                        + (PageNumber::serialized_size() + size_of::<u128>()) * (entries + 1)
                        + size_of::<u32>() * entries;
                    payload + metadata
                } else {
                    let metadata =
                        8 + (PageNumber::serialized_size() + size_of::<u128>()) * (entries + 1);
                    payload + metadata
                }
            }
        }
    }

    pub mod page_store {
        pub mod base {
            pub struct PageNumber;

            impl PageNumber {
                pub const fn serialized_size() -> usize {
                    8
                }
            }
        }
    }
}
