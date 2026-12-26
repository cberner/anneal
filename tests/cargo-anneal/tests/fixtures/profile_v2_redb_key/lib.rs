// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

extern crate alloc;

// Use the same trait paths as the selected functions in redb so the proof
// exercises both the standalone example and the pinned library.
pub mod types {
    use alloc::borrow::Cow;

    pub trait Value: Sized {
        fn fixed_width() -> Option<usize>;
        fn from_bytes(bytes: &[u8]) -> Self;
    }

    pub trait Key: Value {
        fn compare(left: &[u8], right: &[u8]) -> core::cmp::Ordering;

        fn separator<'a>(left: &'a [u8], right: &'a [u8]) -> Cow<'a, [u8]> {
            debug_assert!(Self::compare(left, right).is_lt());
            Cow::Borrowed(left)
        }
    }

    impl Key for u64 {
        fn compare(left: &[u8], right: &[u8]) -> core::cmp::Ordering {
            Self::from_bytes(left).cmp(&Self::from_bytes(right))
        }
    }

    impl Value for u64 {
        fn fixed_width() -> Option<usize> {
            Some(core::mem::size_of::<u64>())
        }

        fn from_bytes(bytes: &[u8]) -> Self {
            u64::from_le_bytes(bytes.try_into().unwrap())
        }
    }
}

pub mod tree_store {
    pub mod btree_base {
        use alloc::borrow::Cow;

        use crate::types::Key;

        pub fn branch_separator<'a, K: Key>(left: &'a [u8], right: &'a [u8]) -> Cow<'a, [u8]> {
            debug_assert!(K::compare(left, right).is_lt());
            if K::fixed_width().is_some() {
                return Cow::Borrowed(left);
            }
            let separator = K::separator(left, right);
            debug_assert!(
                K::compare(left, &separator).is_le(),
                "separator sorts below the left child's greatest key"
            );
            debug_assert!(
                K::compare(&separator, right).is_lt(),
                "separator does not sort below the right child's least key"
            );
            separator
        }
    }
}
