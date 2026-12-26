// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]
extern crate alloc;

pub mod tree_store {
    pub mod btree_mutator {
        use alloc::vec::Vec;

        pub enum DeletedPairs {
            One(usize),
            Many(Vec<usize>),
        }

        impl DeletedPairs {
            pub fn len(&self) -> usize {
                match self {
                    Self::One(_) => 1,
                    Self::Many(indices) => indices.len(),
                }
            }
        }
    }
}
