// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]
#![allow(dead_code)]

extern crate alloc;

// redb 9203dbccaaf0021baab2898820f32888c4120197. See AssemblySpec.lean
// for capture on the whole crate. The raw writers come from the same
// sources as the isolated writer checks. This fixture keeps their paths
// and the buffer and error types used by the page-store adapter.
type Result<T> = core::result::Result<T, StorageError>;

enum StorageError {
    Corrupted(alloc::string::String),
    ValueTooLarge(usize),
    Unsupported,
    PreviousIo,
    DatabaseClosed,
}

fn panicking() -> bool {
    false
}

pub mod tree_store {
    pub mod page_store {
        pub mod cached_file {
            use alloc::vec::Vec;

            pub struct WritablePage {
                pub data: Vec<u8>,
            }

            impl WritablePage {
                pub fn mem_mut(&mut self) -> &mut [u8] {
                    &mut self.data
                }
            }
        }
        pub mod base {
            use core::marker::PhantomData;

            use super::cached_file::WritablePage;

            // PageNumber

            pub struct PageTracker {
                pub fill: u8,
            }

            pub struct ScopedBorrow<'a>(pub PhantomData<&'a ()>);
            impl Drop for ScopedBorrow<'_> {
                fn drop(&mut self) {}
            }

            pub struct PageMut<'txn> {
                pub mem: WritablePage,
                pub page_number: PageNumber,
                pub _lifetime: ScopedBorrow<'txn>,
            }

            impl PageMut<'_> {
                pub fn memory_mut(&mut self) -> &mut [u8] {
                    self.mem.mem_mut()
                }
            }

            impl Drop for PageMut<'_> {
                fn drop(&mut self) {}
            }
        }

        pub mod page_manager {
            use alloc::vec::Vec;

            use super::base::{PageMut, PageNumber, PageTracker, ScopedBorrow};
            use crate::{Result, StorageError};

            pub struct PageAllocator {
                extra: usize,
                limit: usize,
                fail_size: usize,
                page_size: usize,
                number: PageNumber,
            }

            impl PageAllocator {
                pub(crate) fn get_page_size(&self) -> usize {
                    self.page_size
                }

                pub(crate) fn allocate<'a>(
                    &self,
                    size: usize,
                    allocated: &PageTracker,
                ) -> Result<PageMut<'a>> {
                    if size == self.fail_size {
                        return Err(StorageError::ValueTooLarge(1));
                    }
                    if size > self.limit || self.extra > self.limit - size {
                        return Err(StorageError::ValueTooLarge(2));
                    }
                    let capacity = size + self.extra;
                    let mut data = Vec::with_capacity(capacity);
                    data.resize(capacity, allocated.fill);
                    let mem = super::cached_file::WritablePage { data };
                    Ok(PageMut {
                        mem,
                        page_number: self.number,
                        _lifetime: ScopedBorrow(core::marker::PhantomData),
                    })
                }
            }
        }
    }

    pub mod btree_base {
        use alloc::{borrow::Cow, vec::Vec};

        use super::page_store::{
            base::{PageMut, PageTracker},
            page_manager::PageAllocator,
        };
        use crate::Result;

        // RawLeaf
        // RawBranch

        pub trait Key {}
        impl Key for u64 {}

        // The split trace ends at the separator call and passes the
        // result through unchanged. Ordering is separate from layout.
        fn branch_separator<'a, K: Key>(left: &'a [u8], _: &'a [u8]) -> Cow<'a, [u8]> {
            Cow::Borrowed(left)
        }

        pub(super) fn leaf_split_required(
            num_pairs: usize,
            keys_values_bytes: usize,
            fixed_key_size: Option<usize>,
            fixed_value_size: Option<usize>,
            page_size: usize,
        ) -> bool {
            !leaf_fits_one_page(
                num_pairs,
                keys_values_bytes,
                fixed_key_size,
                fixed_value_size,
                page_size,
            ) && num_pairs > 1
        }

        pub(super) fn leaf_fits_one_page(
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
            required <= page_size && u16::try_from(num_pairs).is_ok()
        }

        impl<'a> RawLeafBuilder<'a> {
            pub(crate) fn required_bytes(
                num_pairs: usize,
                keys_values_bytes: usize,
                key_size: Option<usize>,
                value_size: Option<usize>,
            ) -> usize {
                let mut result = 4;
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

        impl<'b> RawBranchBuilder<'b> {
            pub(super) fn required_bytes(
                num_keys: usize,
                size_of_keys: usize,
                fixed_key_size: Option<usize>,
            ) -> usize {
                if fixed_key_size.is_none() {
                    let fixed_size = 8
                        + (PageNumber::serialized_size() + size_of::<Checksum>()) * (num_keys + 1)
                        + size_of::<u32>() * num_keys;
                    size_of_keys + fixed_size
                } else {
                    let fixed_size = 8
                        + (PageNumber::serialized_size() + size_of::<Checksum>()) * (num_keys + 1);
                    size_of_keys + fixed_size
                }
            }
        }

        pub(super) struct LeafBuilder<'a, 'b> {
            pairs: Vec<(&'a [u8], &'a [u8])>,
            fixed_key_size: Option<usize>,
            fixed_value_size: Option<usize>,
            total_key_bytes: usize,
            total_value_bytes: usize,
            page_allocator: &'b PageAllocator,
            allocated_pages: &'b PageTracker,
        }
        impl<'a, 'b> LeafBuilder<'a, 'b> {
            pub(super) fn should_split(&self) -> bool {
                leaf_split_required(
                    self.pairs.len(),
                    self.total_key_bytes + self.total_value_bytes,
                    self.fixed_key_size,
                    self.fixed_value_size,
                    self.page_allocator.get_page_size(),
                )
            }

            pub(super) fn required_bytes(
                &self,
                num_pairs: usize,
                keys_values_bytes: usize,
            ) -> usize {
                RawLeafBuilder::required_bytes(
                    num_pairs,
                    keys_values_bytes,
                    self.fixed_key_size,
                    self.fixed_value_size,
                )
            }

            // Replace iterator adapters by indexed loops for this method.
            // Expand clamp, including its lower bound for a full right page.
            pub(super) fn build_split<'txn, K: Key>(
                self,
            ) -> Result<(PageMut<'txn>, Cow<'a, [u8]>, PageMut<'txn>)> {
                let total_size = self.total_key_bytes + self.total_value_bytes;
                let mut division = 0;
                let mut first_split_key_bytes = 0;
                let mut first_split_value_bytes = 0;
                for i in 0..self.pairs.len() - 1 {
                    let (key, value) = self.pairs[i];
                    first_split_key_bytes += key.len();
                    first_split_value_bytes += value.len();
                    division += 1;
                    if first_split_key_bytes + first_split_value_bytes >= total_size / 2 {
                        break;
                    }
                }

                // A half-page by byte count can still contain more than
                // 65535 rows. Both output counts must fit in a u16.
                let max_pairs = usize::from(u16::MAX);
                assert!(self.pairs.len() <= 2 * max_pairs);
                let lo = self.pairs.len().saturating_sub(max_pairs);
                let clamped = if division < lo {
                    lo
                } else if division > max_pairs {
                    max_pairs
                } else {
                    division
                };
                if clamped != division {
                    division = clamped;
                    first_split_key_bytes = 0;
                    first_split_value_bytes = 0;
                    for i in 0..division {
                        first_split_key_bytes += self.pairs[i].0.len();
                        first_split_value_bytes += self.pairs[i].1.len();
                    }
                }

                let required_size =
                    self.required_bytes(division, first_split_key_bytes + first_split_value_bytes);
                let mut page1 =
                    self.page_allocator.allocate(required_size, self.allocated_pages)?;
                let mut builder = RawLeafBuilder::new(
                    page1.memory_mut(),
                    division,
                    self.fixed_key_size,
                    self.fixed_value_size,
                    first_split_key_bytes,
                );
                for i in 0..division {
                    let (key, value) = self.pairs[i];
                    builder.append(key, value);
                }
                drop(builder);

                let required_size = self.required_bytes(
                    self.pairs.len() - division,
                    self.total_key_bytes + self.total_value_bytes
                        - first_split_key_bytes
                        - first_split_value_bytes,
                );
                let mut page2 =
                    self.page_allocator.allocate(required_size, self.allocated_pages)?;
                let mut builder = RawLeafBuilder::new(
                    page2.memory_mut(),
                    self.pairs.len() - division,
                    self.fixed_key_size,
                    self.fixed_value_size,
                    self.total_key_bytes - first_split_key_bytes,
                );
                for i in division..self.pairs.len() {
                    let (key, value) = self.pairs[i];
                    builder.append(key, value);
                }
                drop(builder);

                let separator =
                    branch_separator::<K>(self.pairs[division - 1].0, self.pairs[division].0);
                Ok((page1, separator, page2))
            }
            pub(super) fn build<'txn>(self) -> Result<PageMut<'txn>> {
                let required_size = self.required_bytes(
                    self.pairs.len(),
                    self.total_key_bytes + self.total_value_bytes,
                );
                let mut page = self.page_allocator.allocate(required_size, self.allocated_pages)?;
                let mut builder = RawLeafBuilder::new(
                    page.memory_mut(),
                    self.pairs.len(),
                    self.fixed_key_size,
                    self.fixed_value_size,
                    self.total_key_bytes,
                );
                for (key, value) in self.pairs {
                    builder.append(key, value);
                }
                drop(builder);
                Ok(page)
            }
        }

        pub(super) struct BranchBuilder<'a, 'b> {
            children: Vec<(PageNumber, Checksum)>,
            keys: Vec<Cow<'a, [u8]>>,
            total_key_bytes: usize,
            fixed_key_size: Option<usize>,
            page_allocator: &'b PageAllocator,
            allocated_pages: &'b PageTracker,
        }

        impl<'a, 'b> BranchBuilder<'a, 'b> {
            pub(super) fn to_single_child(&self) -> Option<(PageNumber, Checksum)> {
                if self.children.len() > 1 { None } else { Some(self.children[0]) }
            }

            pub(super) fn required_bytes(&self) -> usize {
                RawBranchBuilder::required_bytes(
                    self.keys.len(),
                    self.total_key_bytes,
                    self.fixed_key_size,
                )
            }

            pub(super) fn should_split(&self) -> bool {
                let size = RawBranchBuilder::required_bytes(
                    self.keys.len(),
                    self.total_key_bytes,
                    self.fixed_key_size,
                );
                // RawBranchBuilder::new stores num_keys as a u16. Split
                // before the count would overflow even if all the keys
                // still fit on the page.
                let too_many_keys = self.keys.len() > usize::from(u16::MAX);
                (size > self.page_allocator.get_page_size() || too_many_keys)
                    && self.keys.len() >= 3
            }

            pub(super) fn build<'txn>(self) -> Result<PageMut<'txn>> {
                assert_eq!(self.children.len(), self.keys.len() + 1);
                let size = RawBranchBuilder::required_bytes(
                    self.keys.len(),
                    self.total_key_bytes,
                    self.fixed_key_size,
                );
                let mut page = self.page_allocator.allocate(size, self.allocated_pages)?;
                let mut builder =
                    RawBranchBuilder::new(page.memory_mut(), self.keys.len(), self.fixed_key_size);
                builder.write_first_page(self.children[0].0, self.children[0].1);
                for i in 1..self.children.len() {
                    let key = &self.keys[i - 1];
                    builder.write_nth_key(
                        key.as_ref(),
                        self.children[i].0,
                        self.children[i].1,
                        i - 1,
                    );
                }
                drop(builder);

                Ok(page)
            }
            pub(super) fn build_split<'txn>(
                self,
            ) -> Result<(PageMut<'txn>, Cow<'a, [u8]>, PageMut<'txn>)> {
                assert_eq!(self.children.len(), self.keys.len() + 1);
                assert!(self.keys.len() >= 3);
                let division = self.keys.len() / 2;
                let first_split_key_len: usize =
                    self.keys.iter().take(division).map(|k| k.len()).sum();
                let division_key = self.keys[division].clone();
                let second_split_key_len =
                    self.total_key_bytes - first_split_key_len - division_key.len();

                let size = RawBranchBuilder::required_bytes(
                    division,
                    first_split_key_len,
                    self.fixed_key_size,
                );
                let mut page1 = self.page_allocator.allocate(size, self.allocated_pages)?;
                let mut builder =
                    RawBranchBuilder::new(page1.memory_mut(), division, self.fixed_key_size);
                builder.write_first_page(self.children[0].0, self.children[0].1);
                for i in 0..division {
                    let key = &self.keys[i];
                    builder.write_nth_key(
                        key.as_ref(),
                        self.children[i + 1].0,
                        self.children[i + 1].1,
                        i,
                    );
                }
                drop(builder);

                let size = RawBranchBuilder::required_bytes(
                    self.keys.len() - division - 1,
                    second_split_key_len,
                    self.fixed_key_size,
                );
                let mut page2 = self.page_allocator.allocate(size, self.allocated_pages)?;
                let mut builder = RawBranchBuilder::new(
                    page2.memory_mut(),
                    self.keys.len() - division - 1,
                    self.fixed_key_size,
                );
                builder
                    .write_first_page(self.children[division + 1].0, self.children[division + 1].1);
                for i in (division + 1)..self.keys.len() {
                    let key = &self.keys[i];
                    builder.write_nth_key(
                        key.as_ref(),
                        self.children[i + 1].0,
                        self.children[i + 1].1,
                        i - division - 1,
                    );
                }
                drop(builder);

                Ok((page1, division_key, page2))
            }
        }
    }
}
