// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// redb 9203dbccaaf0021baab2898820f32888c4120197. The test inserts
// LeafAccessor from pages.rs and required_bytes from builders.rs.
// See RouteSpec.lean for capture against the complete source tree.
#![no_std]
#![allow(dead_code)]

mod types {
    pub trait Value {
        fn fixed_width() -> Option<usize>;
    }
    impl Value for u64 {
        fn fixed_width() -> Option<usize> {
            Some(8)
        }
    }
    impl Value for u32 {
        fn fixed_width() -> Option<usize> {
            Some(4)
        }
    }
}

pub mod tree_store {
    pub mod page_store {
        pub mod page_manager {
            pub struct PageAllocator {
                extra: usize,
                limit: usize,
                fail_size: usize,
                page_size: usize,
                number: u64,
            }
            impl PageAllocator {
                pub fn get_page_size(&self) -> usize {
                    self.page_size
                }
            }
        }
    }
    pub mod btree_base {
        const LEAF: u8 = 1;
        // LeafAccessor
        impl<'a> LeafAccessor<'a> {
            pub(crate) fn length_of_pairs(&self, start: usize, end: usize) -> usize {
                self.length_of_values(start, end) + self.length_of_keys(start, end)
            }

            fn length_of_values(&self, start: usize, end: usize) -> usize {
                if end == 0 {
                    return 0;
                }
                let end_offset = self.value_end(end - 1).unwrap();
                let start_offset = self.value_start(start).unwrap();
                end_offset - start_offset
            }

            // Returns the length of all keys between [start, end)
            pub(crate) fn length_of_keys(&self, start: usize, end: usize) -> usize {
                if end == 0 {
                    return 0;
                }
                let end_offset = self.key_end(end - 1).unwrap();
                let start_offset = self.key_start(start).unwrap();
                end_offset - start_offset
            }
        }
        struct RawLeafBuilder<'a>(&'a mut [u8]);
        // LeafBudget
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
        pub(super) fn retained_after_removals(
            accessor: &LeafAccessor<'_>,
            removed_indexes: &[usize],
        ) -> (usize, usize) {
            let mut removed_bytes = 0usize;
            for &index in removed_indexes {
                removed_bytes += accessor.length_of_pairs(index, index + 1);
            }
            let retained_pairs = accessor.num_pairs() - removed_indexes.len();
            let retained_bytes = accessor.length_of_pairs(0, accessor.num_pairs()) - removed_bytes;
            (retained_pairs, retained_bytes)
        }
    }
    pub mod btree_mutator {
        use core::marker::PhantomData;

        use super::{
            btree_base::{LeafAccessor, leaf_below_merge_threshold, retained_after_removals},
            page_store::page_manager::PageAllocator,
        };
        use crate::types::Value;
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

        struct MutateHelper<'a, 'b, K: Value, V: Value> {
            root: &'b mut Option<u64>,
            page_allocator: &'b PageAllocator,
            freed: &'b mut [u8],
            allocated: &'b u8,
            key: PhantomData<K>,
            value: PhantomData<V>,
            borrow: PhantomData<&'a ()>,
        }
        impl<'a, 'b, K: Value, V: Value> MutateHelper<'a, 'b, K, V> {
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
