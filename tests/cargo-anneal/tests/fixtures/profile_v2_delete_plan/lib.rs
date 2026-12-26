// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// Adapted from cberner/redb at c64caaa under MIT OR Apache-2.0.
// Copyright (c) 2021 Christopher Berner. See THIRD_PARTY_NOTICES.md.

#![no_std]
#![allow(dead_code)]

pub mod types {
    pub trait Value {
        fn fixed_width() -> Option<usize>;
    }
    pub trait Key: Value {}
    impl Key for u64 {}
    impl Key for &[u8] {}
    impl Value for &[u8] {
        fn fixed_width() -> Option<usize> {
            None
        }
    }

    macro_rules! le_value {
        ($t:ty) => {
            impl Value for $t {
                fn fixed_width() -> Option<usize> {
                    Some(core::mem::size_of::<$t>())
                }
            }
        };
    }
    le_value!(u64);
}

pub mod tree_store {
    pub mod btree_base {
        use core::mem::size_of;
        pub(crate) struct RawLeafBuilder<'a>(&'a mut [u8]);

        pub(super) fn leaf_below_merge_threshold(
            num_pairs: usize,
            keys_values_bytes: usize,
            fixed_key_size: Option<usize>,
            fixed_value_size: Option<usize>,
            page_size: usize,
        ) -> bool {
            let required = RawLeafBuilder::required_bytes(
                num_pairs,
                keys_values_bytes,
                fixed_key_size,
                fixed_value_size,
            );
            required < page_size / 3
        }

        impl<'a> RawLeafBuilder<'a> {
            pub(crate) fn required_bytes(
                num_pairs: usize,
                keys_values_bytes: usize,
                key_size: Option<usize>,
                value_size: Option<usize>,
            ) -> usize {
                // Page id & header;
                let mut result = 4;
                // key & value lengths
                if key_size.is_none() {
                    result += num_pairs * size_of::<u32>();
                }
                if value_size.is_none() {
                    result += num_pairs * size_of::<u32>();
                }
                result += keys_values_bytes;

                result
            }
        }

        // Supply the post-removal count and combined payload directly. The
        // iterator that computes them from the page is outside this fixture.
        // Proof.Deletion.returns relates them to ordered index deletions.
        pub(super) type LeafAccessor<'a> = (usize, usize);
        pub(super) fn retained_after_removals(
            accessor: &LeafAccessor<'_>,
            _indexes: &[usize],
        ) -> (usize, usize) {
            *accessor
        }
    }

    pub mod btree_mutator {
        use core::marker::PhantomData;

        use super::btree_base::{
            LeafAccessor, leaf_below_merge_threshold, retained_after_removals,
        };
        use crate::types::{Key, Value};
        // Project the allocator to its page size. This plan never allocates.
        trait PageAllocator {
            fn get_page_size(self) -> usize;
        }
        impl PageAllocator for usize {
            fn get_page_size(self) -> usize {
                self
            }
        }

        #[derive(Copy, Clone, Debug, Eq, PartialEq)]
        enum LeafDeleteDisposition {
            Delete,
            Merge,
            Rebuild,
        }

        struct LeafDeletePlan {
            retained_pairs: usize,
            disposition: LeafDeleteDisposition,
        }

        #[repr(C)]
        pub(crate) struct MutateHelper<'a, 'b, K: Key, V: Value> {
            page_allocator: usize,
            marker: PhantomData<(&'a (), &'b (), K, V)>,
        }

        impl<'a, 'b, K: Key + 'static, V: Value + 'static> MutateHelper<'a, 'b, K, V> {
            fn plan_leaf_delete(
                &self,
                accessor: &LeafAccessor<'_>,
                indexes: &[usize],
            ) -> LeafDeletePlan {
                let (retained_pairs, retained_bytes) = retained_after_removals(accessor, indexes);

                let disposition = if retained_pairs == 0 {
                    LeafDeleteDisposition::Delete
                } else if leaf_below_merge_threshold(
                    retained_pairs,
                    retained_bytes,
                    K::fixed_width(),
                    V::fixed_width(),
                    self.page_allocator.get_page_size(),
                ) {
                    LeafDeleteDisposition::Merge
                } else {
                    LeafDeleteDisposition::Rebuild
                };

                LeafDeletePlan { retained_pairs, disposition }
            }
        }
    }
}
