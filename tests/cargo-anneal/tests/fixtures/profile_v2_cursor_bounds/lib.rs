// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

// Exercise all six tag translations in the cursor proof without page
// storage or transactions. Keep paths stable so the same specification
// and proof also check the selected redb functions.
pub mod tree_store {
    pub mod btree_cursor {
        use core::ops::Bound;

        pub enum Position<'a> {
            Start,
            End,
            Before(&'a [u8]),
            After(&'a [u8]),
        }

        impl<'a> Position<'a> {
            pub fn from_lower_bound(lo: Bound<&'a [u8]>) -> Self {
                match lo {
                    Bound::Included(x) => Position::Before(x),
                    Bound::Excluded(x) => Position::After(x),
                    Bound::Unbounded => Position::Start,
                }
            }

            pub fn from_upper_bound(hi: Bound<&'a [u8]>) -> Self {
                match hi {
                    Bound::Included(x) => Position::After(x),
                    Bound::Excluded(x) => Position::Before(x),
                    Bound::Unbounded => Position::End,
                }
            }
        }
    }
}
