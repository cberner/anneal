// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// redb 9203dbccaaf0021baab2898820f32888c4120197, btree_mutator.rs.
// See RouteSpec.lean for the extraction from that revision. Keep the
// dispatch bodies below the interface so the extraction is checkable.
//
// A borrowed slice models immutable cache storage. Writable pages,
// guards and builders have handles. The external calls on these types
// are the interface to the store and the separately proved operations.
// The fixed_width instances keep two distinct call sites. The caller
// theorems supply the two configured widths, including None for either.
// Each assume_stub marks a call boundary in the controller capture.
// RouteCode checks which callees are external. Route.dispatch links
// the page writes to the separate proofs over the same input bytes.
// Storage, vector, search and guard operations retain contracts. See
// RouteSpec.lean for the coverage and the erased effects.
// No code in the fixture depends on evaluating a stub body.
#![no_std]
#![allow(unused_variables, dead_code)]
#![feature(register_tool)]
#![register_tool(anneal)]

extern crate alloc;

pub mod tree_store {
    pub mod btree_mutator {
        use alloc::{borrow::Cow, vec::Vec};
        use core::{
            cmp::{max, min},
            marker::PhantomData,
            ops::Range,
        };

        use DeletionResult::*;

        type Result<T = ()> = core::result::Result<T, u8>;
        const LEAF: u8 = 1;
        const BRANCH: u8 = 2;
        type Checksum = u128;
        const DEFERRED: Checksum = 999;
        type Width = Option<usize>;
        type Buffer = Vec<u8>;
        trait Owned<T> {
            fn owned(&self) -> Vec<T>;
        }
        impl Owned<u8> for [u8] {
            #[anneal::assume_stub(reason = "owned slice copy")]
            fn owned(&self) -> Vec<u8> {
                panic!()
            }
        }
        impl Owned<usize> for [usize] {
            #[anneal::assume_stub(reason = "owned slice copy")]
            fn owned(&self) -> Vec<usize> {
                panic!()
            }
        }

        pub(crate) trait Value {
            fn fixed_width() -> Width;
        }
        impl Value for u32 {
            fn fixed_width() -> Width {
                Some(4)
            }
        }
        impl Value for u64 {
            fn fixed_width() -> Width {
                Some(8)
            }
        }
        pub(crate) trait Key: Value {}
        impl Key for u64 {}

        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        struct PageNumber {
            region: u32,
            page_index: u32,
            page_order: u8,
        }
        #[derive(Clone, Copy)]
        struct BtreeHeader {
            root: PageNumber,
            checksum: Checksum,
            length: u64,
        }
        impl BtreeHeader {
            fn new(root: PageNumber, checksum: Checksum, length: u64) -> Self {
                Self { root, checksum, length }
            }
        }

        struct PageImpl {
            mem: &'static [u8],
            page_number: PageNumber,
        }
        impl PageImpl {
            fn clone(&self) -> Self {
                Self { mem: self.mem, page_number: self.page_number }
            }
            fn memory(&self) -> &[u8] {
                &self.mem
            }
            fn get_page_number(&self) -> PageNumber {
                self.page_number
            }
            fn to_arc(&self) -> Buffer {
                self.mem.owned()
            }
        }
        struct Split<'a>(PageMut<'a>, Vec<u8>, PageMut<'a>);
        struct PageMut<'a> {
            handle: usize,
            page_number: PageNumber,
            life: PhantomData<&'a mut [u8]>,
        }
        impl PageMut<'_> {
            #[anneal::assume_stub(reason = "read the granted buffer")]
            fn memory(&self) -> &[u8] {
                panic!()
            }
            #[anneal::assume_stub(reason = "write the granted buffer")]
            fn memory_mut(&mut self) -> &mut [u8] {
                panic!()
            }
            fn get_page_number(&self) -> PageNumber {
                self.page_number
            }
        }
        struct ScopedBorrow<'a>(PhantomData<&'a ()>);
        enum PageHint {
            None,
        }
        struct PageTracker(u8);
        #[anneal::assume_stub(reason = "retained entries and bytes")]
        fn retained_after_removals(accessor: &LeafAccessor<'_>, ids: &[usize]) -> (usize, usize) {
            panic!()
        }
        #[anneal::assume_stub(reason = "leaf merge test")]
        fn leaf_below_merge_threshold(
            n: usize,
            bytes: usize,
            kw: Width,
            vw: Width,
            pg: usize,
        ) -> bool {
            panic!()
        }
        struct PageAllocator {
            extra: usize,
            limit: usize,
            fail_size: usize,
            page_size: usize,
            number: PageNumber,
        }
        impl PageAllocator {
            #[anneal::assume_stub(reason = "release an obsolete page")]
            fn conditional_free(&self, p: PageNumber, t: &PageTracker, f: &mut Freed) {
                panic!()
            }
            fn get_page_size(&self) -> usize {
                self.page_size
            }
            #[anneal::assume_stub(reason = "in-place write permission")]
            fn uncommitted(&self, p: PageNumber) -> bool {
                panic!()
            }
            #[anneal::assume_stub(reason = "exclusive grant on a live page")]
            fn get_page_mut<'a>(&self, p: PageNumber) -> Result<PageMut<'a>> {
                panic!()
            }
            #[anneal::assume_stub(reason = "fresh grant of the requested capacity")]
            fn allocate<'a>(&self, n: usize, t: &PageTracker) -> Result<PageMut<'a>> {
                panic!()
            }
            #[anneal::assume_stub(reason = "read a stored page")]
            fn get_page(&self, p: PageNumber, hint: PageHint) -> Result<PageImpl> {
                panic!()
            }
            #[anneal::assume_stub(reason = "retire an uncommitted page")]
            fn free(&self, p: PageNumber, t: &PageTracker) {
                panic!()
            }
        }
        struct Freed(usize);
        impl Freed {
            #[anneal::assume_stub(reason = "record a deferred release")]
            fn push(&mut self, p: PageNumber) {
                panic!()
            }
        }

        struct LeafAccessor<'a> {
            page: &'a [u8],
            kw: Width,
            vw: Width,
            n: usize,
        }
        struct Entry<'a> {
            k: &'a [u8],
            v: &'a [u8],
        }
        impl<'a> Entry<'a> {
            fn key(&self) -> &'a [u8] {
                self.k
            }
            fn value(&self) -> &'a [u8] {
                self.v
            }
        }
        impl<'a> LeafAccessor<'a> {
            #[anneal::assume_stub(reason = "decode the leaf header")]
            fn new(page: &'a [u8], kw: Width, vw: Width) -> Self {
                panic!()
            }
            fn num_pairs(&self) -> usize {
                self.n
            }
            #[anneal::assume_stub(reason = "borrow a leaf entry")]
            fn entry(&self, index: usize) -> Option<Entry<'a>> {
                panic!()
            }
            #[anneal::assume_stub(reason = "borrow the final entry")]
            fn last_entry(&self) -> Entry<'a> {
                panic!()
            }
            #[anneal::assume_stub(reason = "locate both entry slices")]
            fn entry_ranges(&self, index: usize) -> Option<(Range<usize>, Range<usize>)> {
                panic!()
            }
            #[anneal::assume_stub(reason = "locate the value slice")]
            fn value_range(&self, index: usize) -> Option<(usize, usize)> {
                panic!()
            }
            #[anneal::assume_stub(reason = "read a value offset")]
            fn offset_of_value(&self, n: usize) -> Option<usize> {
                panic!()
            }
            #[anneal::assume_stub(reason = "locate the value region")]
            fn offset_of_first_value(&self) -> usize {
                panic!()
            }
            fn position<K: Key>(&self, key: &[u8]) -> (usize, bool) {
                self.search(key)
            }
            #[anneal::assume_stub(reason = "leaf search")]
            fn search(&self, key: &[u8]) -> (usize, bool) {
                panic!()
            }
            #[anneal::assume_stub(reason = "measure a range of pairs")]
            fn length_of_pairs(&self, i: usize, j: usize) -> usize {
                panic!()
            }
        }
        struct LeafMutator<'b> {
            page: &'b mut [u8],
            kw: Width,
            vw: Width,
        }
        impl<'b> LeafMutator<'b> {
            fn new(page: &'b mut [u8], kw: Width, vw: Width) -> Self {
                Self { page, kw, vw }
            }
            #[anneal::assume_stub(reason = "replace a stored value")]
            fn replace(&mut self, i: usize, value: &[u8]) {
                panic!()
            }
            #[anneal::assume_stub(reason = "insert one pair")]
            fn insert(&mut self, i: usize, key: &[u8], value: &[u8]) {
                panic!()
            }
            #[anneal::assume_stub(reason = "compact the surviving pairs")]
            fn remove_indices(&mut self, ids: &[usize]) {
                panic!()
            }
            #[anneal::assume_stub(reason = "replacement space test")]
            fn sufficient_replace_inplace_space(
                p: &PageImpl,
                pos: usize,
                kw: Width,
                vw: Width,
                v: &[u8],
            ) -> bool {
                panic!()
            }
            #[anneal::assume_stub(reason = "insertion space test")]
            fn sufficient_insert_inplace_space(
                p: &PageImpl,
                pos: usize,
                kw: Width,
                vw: Width,
                k: &[u8],
                v: &[u8],
            ) -> bool {
                panic!()
            }
        }
        struct LeafBuilder<'a, 'b>(usize, PhantomData<(&'a [u8], &'b PageAllocator)>);
        impl<'a, 'b> LeafBuilder<'a, 'b> {
            #[anneal::assume_stub(reason = "reserve leaf builder inputs")]
            fn new(
                pa: &'b PageAllocator,
                t: &'b PageTracker,
                n: usize,
                kw: Width,
                vw: Width,
            ) -> Self {
                panic!()
            }
            #[anneal::assume_stub(reason = "copy all surviving pairs")]
            fn push_all_except_indexes(&mut self, a: &LeafAccessor<'a>, indexes: &[usize]) {
                panic!()
            }
            #[anneal::assume_stub(reason = "copy pairs with one optional omission")]
            fn push_all_except(&mut self, a: &LeafAccessor<'a>, index: Option<usize>) {
                panic!()
            }
            #[anneal::assume_stub(reason = "append one builder pair")]
            fn push(&mut self, k: &'a [u8], v: &'a [u8]) {
                panic!()
            }
            #[anneal::assume_stub(reason = "test the leaf size and count")]
            fn should_split(&self) -> bool {
                panic!()
            }
            #[anneal::assume_stub(reason = "write a new leaf")]
            fn build<'t>(self) -> Result<PageMut<'t>> {
                panic!()
            }
            fn build_split<'t, K: Key>(self) -> Result<Split<'t>> {
                self.split()
            }
            #[anneal::assume_stub(reason = "leaf split")]
            fn split<'t>(self) -> Result<Split<'t>> {
                panic!()
            }
        }
        trait Read {
            fn read(&self) -> &[u8];
        }
        impl Read for PageImpl {
            fn read(&self) -> &[u8] {
                self.memory()
            }
        }
        impl Read for PageMut<'_> {
            fn read(&self) -> &[u8] {
                self.memory()
            }
        }
        struct BranchAccessor<'a> {
            page: &'a [u8],
            n: usize,
            kw: Width,
        }
        impl<'a> BranchAccessor<'a> {
            fn new<T: Read>(page: &'a T, kw: Width) -> Self {
                Self::open(page.read(), kw)
            }
            #[anneal::assume_stub(reason = "open a branch page")]
            fn open(page: &'a [u8], kw: Width) -> Self {
                panic!()
            }
            #[anneal::assume_stub(reason = "count branch children")]
            fn count_children(&self) -> usize {
                panic!()
            }
            #[anneal::assume_stub(reason = "read the selected child pointer")]
            fn child_page(&self, i: usize) -> Option<PageNumber> {
                panic!()
            }
            #[anneal::assume_stub(reason = "read the selected checksum")]
            fn child_checksum(&self, i: usize) -> Option<Checksum> {
                panic!()
            }
            #[anneal::assume_stub(reason = "branch search")]
            fn choose(&self, key: &[u8]) -> (usize, PageNumber) {
                panic!()
            }
            fn child_for_key<K: Key>(&self, key: &[u8]) -> (usize, PageNumber) {
                self.choose(key)
            }
            #[anneal::assume_stub(reason = "borrow a separator key")]
            fn key(&self, i: usize) -> Option<&'a [u8]> {
                panic!()
            }
        }
        struct BranchMutator<'b> {
            page: &'b mut [u8],
        }
        impl<'b> BranchMutator<'b> {
            fn new(page: &'b mut [u8]) -> Self {
                Self { page }
            }
            #[anneal::assume_stub(reason = "rewrite one child and checksum")]
            fn write_child_page(&mut self, i: usize, p: PageNumber, sum: Checksum) {
                panic!()
            }
        }
        pub(crate) trait KeyBytes {
            fn bytes(&self) -> &[u8];
        }
        impl KeyBytes for &[u8] {
            fn bytes(&self) -> &[u8] {
                self
            }
        }
        impl KeyBytes for Vec<u8> {
            fn bytes(&self) -> &[u8] {
                self
            }
        }
        impl KeyBytes for &Vec<u8> {
            fn bytes(&self) -> &[u8] {
                self
            }
        }
        struct BranchBuilder<'a, 'b>(usize, PhantomData<(&'a [u8], &'b PageAllocator)>);
        impl<'a, 'b> BranchBuilder<'a, 'b> {
            #[anneal::assume_stub(reason = "reserve branch builder inputs")]
            fn new(pa: &'b PageAllocator, t: &'b PageTracker, n: usize, kw: Width) -> Self {
                panic!()
            }
            #[anneal::assume_stub(reason = "copy every branch slot")]
            fn push_all(&mut self, a: &BranchAccessor<'a>) {
                panic!()
            }
            #[anneal::assume_stub(reason = "append a child and checksum")]
            fn push_child(&mut self, p: PageNumber, sum: Checksum) {
                panic!()
            }
            fn push_key(&mut self, k: impl KeyBytes) {
                self.add_key(k.bytes())
            }
            #[anneal::assume_stub(reason = "append a separator")]
            fn add_key(&mut self, k: &[u8]) {
                panic!()
            }
            #[anneal::assume_stub(reason = "replace one child in the builder")]
            fn replace_child(&mut self, i: usize, p: PageNumber, sum: Checksum) {
                panic!()
            }
            #[anneal::assume_stub(reason = "extract a sole child")]
            fn to_single_child(&self) -> Option<(PageNumber, Checksum)> {
                panic!()
            }
            #[anneal::assume_stub(reason = "measure a branch allocation")]
            fn required_bytes(&self) -> usize {
                panic!()
            }
            #[anneal::assume_stub(reason = "recover the ordered builder inputs")]
            fn into_parts(self) -> (Vec<(PageNumber, Checksum)>, Vec<Vec<u8>>) {
                panic!()
            }
            #[anneal::assume_stub(reason = "test the branch size and count")]
            fn should_split(&self) -> bool {
                panic!()
            }
            #[anneal::assume_stub(reason = "write a new branch")]
            fn build<'t>(self) -> Result<PageMut<'t>> {
                panic!()
            }
            #[anneal::assume_stub(reason = "write both branches and promote a key")]
            fn build_split<'t>(self) -> Result<Split<'t>> {
                panic!()
            }
        }
        pub(crate) struct AccessGuard<'a, V>(usize, PhantomData<(&'a (), V)>);
        impl<'a, V> AccessGuard<'a, V> {
            fn with_owned_value(v: Vec<u8>) -> Self {
                Self(owned_guard(v), PhantomData)
            }
            fn with_arc_page(p: Buffer, r: Range<usize>) -> Self {
                Self(shared_guard(p, r), PhantomData)
            }
            fn with_page(p: PageImpl, r: Range<usize>) -> Self {
                Self(page_guard(p, r), PhantomData)
            }
            fn remove_on_drop(
                p: PageMut<'a>,
                pos: usize,
                len: usize,
                index: usize,
                kw: Width,
            ) -> Self {
                Self(deferred_remove(p, pos, len, index, kw), PhantomData)
            }
        }
        #[anneal::assume_stub(reason = "owned value guard")]
        fn owned_guard(v: Vec<u8>) -> usize {
            panic!()
        }
        #[anneal::assume_stub(reason = "shared page guard")]
        fn shared_guard(p: Buffer, r: Range<usize>) -> usize {
            panic!()
        }
        #[anneal::assume_stub(reason = "page guard")]
        fn page_guard(p: PageImpl, r: Range<usize>) -> usize {
            panic!()
        }
        #[anneal::assume_stub(reason = "single erase at guard drop")]
        fn deferred_remove(
            p: PageMut<'_>,
            pos: usize,
            len: usize,
            index: usize,
            kw: Width,
        ) -> usize {
            panic!()
        }
        #[anneal::assume_stub(reason = "value write guard")]
        fn write_guard(p: PageMut<'_>, off: usize, length: usize) -> usize {
            panic!()
        }
        pub(crate) struct AccessGuardMutInPlace<'a, V>(usize, PhantomData<(&'a (), V)>);
        impl<'a, V> AccessGuardMutInPlace<'a, V> {
            fn new(p: PageMut<'a>, off: usize, length: usize) -> Self {
                Self(write_guard(p, off, length), PhantomData)
            }
        }
        fn branch_separator<'a, K: Key>(left: &'a [u8], right: &'a [u8]) -> Cow<'a, [u8]> {
            separator(left, right)
        }
        #[anneal::assume_stub(reason = "separator policy")]
        fn separator<'a>(left: &'a [u8], right: &'a [u8]) -> Cow<'a, [u8]> {
            panic!()
        }
        #[anneal::assume_stub(reason = "oversized singleton test")]
        fn is_single_large_value(a: &LeafAccessor<'_>, n: usize) -> bool {
            panic!()
        }
        #[anneal::assume_stub(reason = "leaf byte and pair limit test")]
        fn leaf_split_required(n: usize, bytes: usize, kw: Width, vw: Width, size: usize) -> bool {
            panic!()
        }

        // The builder input contract keeps Vec calls as events. Identify
        // each vector by its receiver and check every item, capacity and
        // counter in the surrounding methods.
        mod fill {
            use super::{
                BranchAccessor, Checksum, Cow, LeafAccessor, PageAllocator, PageNumber,
                PageTracker, PhantomData,
            };

            struct Vec<T>(usize, usize, PhantomData<T>);
            impl<T> Vec<T> {
                fn with_capacity(capacity: usize) -> Self {
                    Self(0, capacity, PhantomData)
                }

                fn push(&mut self, value: T) {
                    self.0 += 1;
                }

                fn replace(&mut self, index: usize, value: T) {
                    assert!(index < self.0);
                }
            }

            // Extracted builder inputs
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
                pub(super) fn new(
                    page_allocator: &'b PageAllocator,
                    allocated_pages: &'b PageTracker,
                    capacity: usize,
                    fixed_key_size: Option<usize>,
                    fixed_value_size: Option<usize>,
                ) -> Self {
                    Self {
                        pairs: Vec::with_capacity(capacity),
                        fixed_key_size,
                        fixed_value_size,
                        total_key_bytes: 0,
                        total_value_bytes: 0,
                        page_allocator,
                        allocated_pages,
                    }
                }

                pub(super) fn push(&mut self, key: &'a [u8], value: &'a [u8]) {
                    self.total_key_bytes += key.len();
                    self.total_value_bytes += value.len();
                    self.pairs.push((key, value));
                }

                pub(super) fn push_all_except(
                    &mut self,
                    accessor: &'a LeafAccessor<'_>,
                    except: Option<usize>,
                ) {
                    if let Some(except) = except {
                        self.push_all_except_indexes(accessor, &[except]);
                    } else {
                        self.push_all_except_indexes(accessor, &[]);
                    }
                }

                // `except` must contain valid leaf indexes in strictly
                // ascending order.
                pub(super) fn push_all_except_indexes(
                    &mut self,
                    accessor: &'a LeafAccessor<'_>,
                    except: &[usize],
                ) {
                    debug_assert!(except.windows(2).all(|pair| pair[0] < pair[1]));
                    let mut next_except = 0;
                    for i in 0..accessor.num_pairs() {
                        if next_except < except.len() && except[next_except] == i {
                            next_except += 1;
                            continue;
                        }
                        let entry = accessor.entry(i).unwrap();
                        self.push(entry.key(), entry.value());
                    }
                    debug_assert_eq!(next_except, except.len());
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
                pub(super) fn new(
                    page_allocator: &'b PageAllocator,
                    allocated_pages: &'b PageTracker,
                    child_capacity: usize,
                    fixed_key_size: Option<usize>,
                ) -> Self {
                    Self {
                        children: Vec::with_capacity(child_capacity),
                        keys: Vec::with_capacity(child_capacity - 1),
                        total_key_bytes: 0,
                        fixed_key_size,
                        page_allocator,
                        allocated_pages,
                    }
                }

                pub(super) fn replace_child(
                    &mut self,
                    index: usize,
                    child: PageNumber,
                    checksum: Checksum,
                ) {
                    self.children.replace(index, (child, checksum));
                }

                pub(super) fn push_child(&mut self, child: PageNumber, checksum: Checksum) {
                    self.children.push((child, checksum));
                }

                pub(super) fn push_key(&mut self, key: impl Into<Cow<'a, [u8]>>) {
                    let key = key.into();
                    self.total_key_bytes += key.len();
                    self.keys.push(key);
                }

                pub(super) fn push_all(&mut self, accessor: &'a BranchAccessor<'_>) {
                    for i in 0..accessor.count_children() {
                        let child = accessor.child_page(i).unwrap();
                        let checksum = accessor.child_checksum(i).unwrap();
                        self.push_child(child, checksum);
                    }
                    for i in 0..(accessor.count_children() - 1) {
                        self.push_key(accessor.key(i).unwrap());
                    }
                }
            }
        }
        // Extracted controllers
        #[derive(Debug)]
        enum DeletionResult {
            // A proper subtree
            Subtree(PageNumber),
            // A child subtree was removed completely and should be removed
            // from its parent. If this reaches the root, the tree
            // becomes empty.
            DeletedSubtree,
            // A leaf with fewer entries than desired
            PartialLeaf { page: Buffer, deleted_pairs: DeletedPairs },
            // A branch page subtree with fewer children than desired.
            // Held in unbuilt form: the caller will merge it with a sibling
            // and build a new page, so allocating a page here
            // just to free it again would be wasteful.
            // Checksums are retained because preserved children may be clean
            // pages whose real checksums must be propagated
            // (finalize only recomputes uncommitted pages).
            PartialBranch { children: Vec<(PageNumber, Checksum)>, keys: Vec<Vec<u8>> },
            // Indicates that the branch node was deleted, and includes the
            // only remaining child. Checksum is retained for the
            // same reason as `PartialBranch`.
            DeletedBranch(PageNumber, Checksum),
        }

        #[derive(Debug)]
        enum DeletedPairs {
            One(usize),
            Many(Vec<usize>),
        }

        impl DeletedPairs {
            fn len(&self) -> usize {
                match self {
                    Self::One(_) => 1,
                    Self::Many(indexes) => indexes.len(),
                }
            }
        }

        // A page produced while splicing an insert run into the tree, with a
        // bound on its subtree: a separator no less than the subtree's
        // greatest key. The bound is None when the parent's stored
        // separator still covers the subtree, which includes the node
        // holding the tree's original last entry.
        type SplicedNode = (PageNumber, Checksum, Option<Vec<u8>>);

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

        struct InsertionResult<'a, V: Value + 'static> {
            // the new root page
            new_root: PageNumber,
            // checksum of the root page
            root_checksum: Checksum,
            // Following sibling, if the root had to be split
            additional_sibling: Option<(Vec<u8>, PageNumber, Checksum)>,
            // The inserted value for .insert_reserve() to use
            inserted_value: AccessGuardMutInPlace<'a, V>,
            // The previous value, if any
            old_value: Option<AccessGuard<'a, V>>,
        }

        pub(crate) struct MutateHelper<'a, 'b, K: Key, V: Value> {
            root: &'b mut Option<BtreeHeader>,
            page_allocator: &'b PageAllocator,
            freed: &'b mut Freed,
            allocated: &'b PageTracker,
            _key_type: PhantomData<K>,
            _value_type: PhantomData<V>,
            _lifetime: ScopedBorrow<'a>,
        }

        impl<'a, 'b, K: Key + 'static, V: Value + 'static> MutateHelper<'a, 'b, K, V> {
            fn conditional_free(&mut self, page_number: PageNumber) {
                self.page_allocator.conditional_free(page_number, self.allocated, self.freed);
            }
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

            fn finish_deletion(
                &mut self,
                deletion_result: DeletionResult,
                new_length: u64,
            ) -> Result {
                let new_root = match deletion_result {
                    Subtree(page) => Some(BtreeHeader::new(page, DEFERRED, new_length)),
                    DeletedSubtree => None,
                    PartialLeaf { ref page, ref deleted_pairs } => {
                        let accessor = LeafAccessor::new(&page, K::fixed_width(), V::fixed_width());
                        let mut builder = LeafBuilder::new(
                            self.page_allocator,
                            self.allocated,
                            accessor.num_pairs() - deleted_pairs.len(),
                            K::fixed_width(),
                            V::fixed_width(),
                        );
                        Self::push_all_except_deleted(&mut builder, &accessor, &deleted_pairs);
                        let page = builder.build()?;
                        assert_eq!(
                            new_length,
                            accessor.num_pairs() as u64 - deleted_pairs.len() as u64
                        );
                        Some(BtreeHeader::new(page.get_page_number(), DEFERRED, new_length))
                    }
                    PartialBranch { ref children, ref keys } => {
                        let mut builder = BranchBuilder::new(
                            self.page_allocator,
                            self.allocated,
                            children.len(),
                            K::fixed_width(),
                        );
                        for i in 0..children.len() {
                            let (child, child_checksum) = children[i];
                            builder.push_child(child, child_checksum);
                        }
                        for i in 0..keys.len() {
                            let key = &keys[i];
                            builder.push_key(key);
                        }
                        let page = builder.build()?;
                        Some(BtreeHeader::new(page.get_page_number(), DEFERRED, new_length))
                    }
                    DeletedBranch(remaining_child, checksum) => {
                        Some(BtreeHeader::new(remaining_child, checksum, new_length))
                    }
                };
                *self.root = new_root;
                Ok(())
            }
            #[allow(clippy::type_complexity)]
            pub(super) fn insert_bytes(
                &mut self,
                key_bytes: &[u8],
                value_bytes: &[u8],
            ) -> Result<(Option<AccessGuard<'a, V>>, AccessGuardMutInPlace<'a, V>)> {
                let (new_root, old_value, guard) =
                    if let Some(BtreeHeader { root: p, checksum, length }) = *self.root {
                        let result = self.insert_helper(
                            self.page_allocator.get_page(p, PageHint::None)?,
                            checksum,
                            key_bytes,
                            value_bytes,
                            true,
                        )?;

                        let new_length =
                            if result.old_value.is_some() { length } else { length + 1 };

                        let new_root =
                            if let Some((key, page2, page2_checksum)) = result.additional_sibling {
                                let mut builder = BranchBuilder::new(
                                    self.page_allocator,
                                    self.allocated,
                                    2,
                                    K::fixed_width(),
                                );
                                builder.push_child(result.new_root, result.root_checksum);
                                builder.push_key(&key);
                                builder.push_child(page2, page2_checksum);
                                let new_page = builder.build()?;
                                BtreeHeader::new(new_page.get_page_number(), DEFERRED, new_length)
                            } else {
                                BtreeHeader::new(result.new_root, result.root_checksum, new_length)
                            };
                        (new_root, result.old_value, result.inserted_value)
                    } else {
                        let mut builder = LeafBuilder::new(
                            self.page_allocator,
                            self.allocated,
                            1,
                            K::fixed_width(),
                            V::fixed_width(),
                        );
                        builder.push(key_bytes, value_bytes);
                        let page = builder.build()?;

                        let accessor =
                            LeafAccessor::new(page.memory(), K::fixed_width(), V::fixed_width());
                        let offset = accessor.offset_of_first_value();
                        let page_num = page.get_page_number();
                        let guard = AccessGuardMutInPlace::new(page, offset, value_bytes.len());

                        (BtreeHeader::new(page_num, DEFERRED, 1), None, guard)
                    };
                *self.root = Some(new_root);
                Ok((old_value, guard))
            }

            // `rightmost` is true when every branch above descended into its
            // last child, so the greatest key in this subtree is
            // also the greatest in the tree
            fn insert_helper(
                &mut self,
                page: PageImpl,
                page_checksum: Checksum,
                key: &[u8],
                value: &[u8],
                rightmost: bool,
            ) -> Result<InsertionResult<'a, V>> {
                let node_mem = page.memory();
                Ok(match node_mem[0] {
                    LEAF => {
                        let accessor =
                            LeafAccessor::new(page.memory(), K::fixed_width(), V::fixed_width());
                        let (position, found) = accessor.position::<K>(key);

                        // Fast-path to avoid re-building and splitting pages
                        // with a single large value
                        if !found
                            && is_single_large_value(&accessor, self.page_allocator.get_page_size())
                        {
                            let mut builder = LeafBuilder::new(
                                self.page_allocator,
                                self.allocated,
                                1,
                                K::fixed_width(),
                                V::fixed_width(),
                            );
                            builder.push(key, value);
                            let new_page = builder.build()?;
                            let new_page_number = new_page.get_page_number();
                            let new_page_accessor = LeafAccessor::new(
                                new_page.memory(),
                                K::fixed_width(),
                                V::fixed_width(),
                            );
                            let offset = new_page_accessor.offset_of_first_value();
                            let guard = AccessGuardMutInPlace::new(new_page, offset, value.len());
                            return if position == 0 {
                                let split_key =
                                    branch_separator::<K>(key, accessor.entry(0).unwrap().key())
                                        .into_owned();
                                Ok(InsertionResult {
                                    new_root: new_page_number,
                                    root_checksum: DEFERRED,
                                    additional_sibling: Some((
                                        split_key,
                                        page.get_page_number(),
                                        page_checksum,
                                    )),
                                    inserted_value: guard,
                                    old_value: None,
                                })
                            } else {
                                let split_key =
                                    branch_separator::<K>(accessor.last_entry().key(), key)
                                        .into_owned();
                                Ok(InsertionResult {
                                    new_root: page.get_page_number(),
                                    root_checksum: page_checksum,
                                    additional_sibling: Some((
                                        split_key,
                                        new_page_number,
                                        DEFERRED,
                                    )),
                                    inserted_value: guard,
                                    old_value: None,
                                })
                            };
                        }

                        // Fast-path for uncommitted pages, that can be modified
                        // in-place
                        if self.page_allocator.uncommitted(page.get_page_number()) && {
                            if found {
                                LeafMutator::sufficient_replace_inplace_space(
                                    &page,
                                    position,
                                    K::fixed_width(),
                                    V::fixed_width(),
                                    value,
                                )
                            } else {
                                LeafMutator::sufficient_insert_inplace_space(
                                    &page,
                                    position,
                                    K::fixed_width(),
                                    V::fixed_width(),
                                    key,
                                    value,
                                )
                            }
                        } {
                            let page_number = page.get_page_number();
                            let existing_value = if found {
                                let copied_value =
                                    accessor.entry(position).unwrap().value().owned();
                                Some(AccessGuard::with_owned_value(copied_value))
                            } else {
                                None
                            };
                            drop(page);
                            let mut page_mut = self.page_allocator.get_page_mut(page_number)?;
                            let mut mutator = LeafMutator::new(
                                page_mut.memory_mut(),
                                K::fixed_width(),
                                V::fixed_width(),
                            );
                            if found {
                                mutator.replace(position, value);
                            } else {
                                mutator.insert(position, key, value);
                            }
                            let new_page_accessor = LeafAccessor::new(
                                page_mut.memory(),
                                K::fixed_width(),
                                V::fixed_width(),
                            );
                            let offset = new_page_accessor.offset_of_value(position).unwrap();
                            let guard = AccessGuardMutInPlace::new(page_mut, offset, value.len());
                            return Ok(InsertionResult {
                                new_root: page_number,
                                root_checksum: DEFERRED,
                                additional_sibling: None,
                                inserted_value: guard,
                                old_value: existing_value,
                            });
                        }

                        // A same-size replacement leaves every leaf offset
                        // unchanged. Preserve copy-on-
                        // write by cloning the committed page, then patch only
                        // the value bytes.
                        if found && accessor.entry(position).unwrap().value().len() == value.len() {
                            let page_number = page.get_page_number();
                            // Only committed pages reach here:
                            // sufficient_replace_inplace_space() is
                            // always satisfied when the value length is
                            // unchanged, so an uncommitted
                            // page took the in-place path above.
                            debug_assert!(!self.page_allocator.uncommitted(page_number));
                            let (value_start, value_end) = accessor.value_range(position).unwrap();
                            let mut new_page = self
                                .page_allocator
                                .allocate(page.memory().len(), self.allocated)?;
                            new_page.memory_mut().copy_from_slice(page.memory());
                            new_page.memory_mut()[value_start..value_end].copy_from_slice(value);
                            let new_page_number = new_page.get_page_number();
                            let inserted_value =
                                AccessGuardMutInPlace::new(new_page, value_start, value.len());
                            // Deferred, not conditional_free()'d: the old value
                            // returned below borrows
                            // this page, and releasing it now would let the
                            // allocator hand it out again
                            // while that guard is still reading it.
                            self.freed.push(page_number);
                            let old_value = AccessGuard::with_page(page, value_start..value_end);
                            return Ok(InsertionResult {
                                new_root: new_page_number,
                                root_checksum: DEFERRED,
                                additional_sibling: None,
                                inserted_value,
                                old_value: Some(old_value),
                            });
                        }

                        // Fast-path for a key greater than every key in the
                        // tree, when the rightmost leaf
                        // is too full to take it: leave that leaf packed and
                        // start a new one holding only
                        // the new pair. Splitting evenly instead would strand
                        // half of a leaf that an
                        // ascending load, having moved past it, never returns
                        // to.
                        if rightmost
                            && position == accessor.num_pairs()
                            && leaf_split_required(
                                accessor.num_pairs() + 1,
                                accessor.length_of_pairs(0, accessor.num_pairs())
                                    + key.len()
                                    + value.len(),
                                K::fixed_width(),
                                V::fixed_width(),
                                self.page_allocator.get_page_size(),
                            )
                        {
                            let split_key = branch_separator::<K>(accessor.last_entry().key(), key)
                                .into_owned();
                            let mut builder = LeafBuilder::new(
                                self.page_allocator,
                                self.allocated,
                                1,
                                K::fixed_width(),
                                V::fixed_width(),
                            );
                            builder.push(key, value);
                            let new_page = builder.build()?;
                            let new_page_number = new_page.get_page_number();
                            let new_page_accessor = LeafAccessor::new(
                                new_page.memory(),
                                K::fixed_width(),
                                V::fixed_width(),
                            );
                            let offset = new_page_accessor.offset_of_first_value();
                            let guard = AccessGuardMutInPlace::new(new_page, offset, value.len());
                            return Ok(InsertionResult {
                                new_root: page.get_page_number(),
                                root_checksum: page_checksum,
                                additional_sibling: Some((split_key, new_page_number, DEFERRED)),
                                inserted_value: guard,
                                old_value: None,
                            });
                        }

                        let mut builder = LeafBuilder::new(
                            self.page_allocator,
                            self.allocated,
                            accessor.num_pairs() + 1,
                            K::fixed_width(),
                            V::fixed_width(),
                        );
                        for i in 0..accessor.num_pairs() {
                            if i == position {
                                builder.push(key, value);
                            }
                            if !found || i != position {
                                let entry = accessor.entry(i).unwrap();
                                builder.push(entry.key(), entry.value());
                            }
                        }
                        if accessor.num_pairs() == position {
                            builder.push(key, value);
                        }
                        if !builder.should_split() {
                            let new_page = builder.build()?;

                            let page_number = page.get_page_number();
                            let existing_value = if found {
                                let (start, end) = accessor.value_range(position).unwrap();
                                if self.page_allocator.uncommitted(page_number) {
                                    let arc = page.to_arc();
                                    drop(page);
                                    self.page_allocator.free(page_number, self.allocated);
                                    Some(AccessGuard::with_arc_page(arc, start..end))
                                } else {
                                    self.freed.push(page_number);
                                    Some(AccessGuard::with_page(page, start..end))
                                }
                            } else {
                                drop(page);
                                self.conditional_free(page_number);
                                None
                            };

                            let new_page_number = new_page.get_page_number();
                            let accessor = LeafAccessor::new(
                                new_page.memory(),
                                K::fixed_width(),
                                V::fixed_width(),
                            );
                            let offset = accessor.offset_of_value(position).unwrap();
                            let guard = AccessGuardMutInPlace::new(new_page, offset, value.len());

                            InsertionResult {
                                new_root: new_page_number,
                                root_checksum: DEFERRED,
                                additional_sibling: None,
                                inserted_value: guard,
                                old_value: existing_value,
                            }
                        } else {
                            let Split(new_page1, split_key, new_page2) =
                                builder.build_split::<K>()?;
                            let split_key = split_key.owned();
                            let page_number = page.get_page_number();
                            let existing_value = if found {
                                let (start, end) = accessor.value_range(position).unwrap();
                                if self.page_allocator.uncommitted(page_number) {
                                    let arc = page.to_arc();
                                    drop(page);
                                    self.page_allocator.free(page_number, self.allocated);
                                    Some(AccessGuard::with_arc_page(arc, start..end))
                                } else {
                                    self.freed.push(page_number);
                                    Some(AccessGuard::with_page(page, start..end))
                                }
                            } else {
                                drop(page);
                                self.conditional_free(page_number);
                                None
                            };

                            let new_page_number = new_page1.get_page_number();
                            let new_page_number2 = new_page2.get_page_number();
                            let accessor = LeafAccessor::new(
                                new_page1.memory(),
                                K::fixed_width(),
                                V::fixed_width(),
                            );
                            let division = accessor.num_pairs();
                            let guard = if position < division {
                                let accessor = LeafAccessor::new(
                                    new_page1.memory(),
                                    K::fixed_width(),
                                    V::fixed_width(),
                                );
                                let offset = accessor.offset_of_value(position).unwrap();
                                AccessGuardMutInPlace::new(new_page1, offset, value.len())
                            } else {
                                let accessor = LeafAccessor::new(
                                    new_page2.memory(),
                                    K::fixed_width(),
                                    V::fixed_width(),
                                );
                                let offset = accessor.offset_of_value(position - division).unwrap();
                                AccessGuardMutInPlace::new(new_page2, offset, value.len())
                            };

                            InsertionResult {
                                new_root: new_page_number,
                                root_checksum: DEFERRED,
                                additional_sibling: Some((split_key, new_page_number2, DEFERRED)),
                                inserted_value: guard,
                                old_value: existing_value,
                            }
                        }
                    }
                    BRANCH => {
                        let accessor = BranchAccessor::new(&page, K::fixed_width());
                        let (child_index, child_page) = accessor.child_for_key::<K>(key);
                        let child_checksum = accessor.child_checksum(child_index).unwrap();
                        let sub_result = self.insert_helper(
                            self.page_allocator.get_page(child_page, PageHint::None)?,
                            child_checksum,
                            key,
                            value,
                            rightmost && child_index == accessor.count_children() - 1,
                        )?;

                        // Skip-path: if child page number and checksum haven't
                        // changed, no branch update is
                        // needed. This avoids redundant get_page_mut +
                        // write_child_page calls on repeat visits to the same
                        // subtree within a transaction.
                        if sub_result.additional_sibling.is_none()
                            && sub_result.new_root == child_page
                            && sub_result.root_checksum == child_checksum
                        {
                            return Ok(InsertionResult {
                                new_root: page.get_page_number(),
                                root_checksum: page_checksum,
                                additional_sibling: None,
                                inserted_value: sub_result.inserted_value,
                                old_value: sub_result.old_value,
                            });
                        }

                        if sub_result.additional_sibling.is_none()
                            && self.page_allocator.uncommitted(page.get_page_number())
                        {
                            let page_number = page.get_page_number();
                            drop(page);
                            let mut mutpage = self.page_allocator.get_page_mut(page_number)?;
                            let mut mutator = BranchMutator::new(mutpage.memory_mut());
                            mutator.write_child_page(
                                child_index,
                                sub_result.new_root,
                                sub_result.root_checksum,
                            );
                            return Ok(InsertionResult {
                                new_root: mutpage.get_page_number(),
                                root_checksum: DEFERRED,
                                additional_sibling: None,
                                inserted_value: sub_result.inserted_value,
                                old_value: sub_result.old_value,
                            });
                        }

                        // Without a split, only one child pointer and checksum
                        // changed. Preserve copy-on-
                        // write by cloning the committed branch, then patch
                        // those fields.
                        if sub_result.additional_sibling.is_none() {
                            let page_number = page.get_page_number();
                            let mut new_page = self
                                .page_allocator
                                .allocate(page.memory().len(), self.allocated)?;
                            new_page.memory_mut().copy_from_slice(page.memory());
                            BranchMutator::new(new_page.memory_mut()).write_child_page(
                                child_index,
                                sub_result.new_root,
                                sub_result.root_checksum,
                            );
                            let new_page_number = new_page.get_page_number();
                            drop(page);
                            self.conditional_free(page_number);
                            return Ok(InsertionResult {
                                new_root: new_page_number,
                                root_checksum: DEFERRED,
                                additional_sibling: None,
                                inserted_value: sub_result.inserted_value,
                                old_value: sub_result.old_value,
                            });
                        }

                        // A child was added, so rebuild the branch and split it
                        // if necessary.
                        let mut builder = BranchBuilder::new(
                            self.page_allocator,
                            self.allocated,
                            accessor.count_children() + 1,
                            K::fixed_width(),
                        );
                        if child_index == 0 {
                            builder.push_child(sub_result.new_root, sub_result.root_checksum);
                            if let Some((ref index_key2, page2, page2_checksum)) =
                                sub_result.additional_sibling
                            {
                                builder.push_key(index_key2);
                                builder.push_child(page2, page2_checksum);
                            }
                        } else {
                            builder.push_child(
                                accessor.child_page(0).unwrap(),
                                accessor.child_checksum(0).unwrap(),
                            );
                        }
                        for i in 1..accessor.count_children() {
                            if let Some(key) = accessor.key(i - 1) {
                                builder.push_key(key);
                                if i == child_index {
                                    builder
                                        .push_child(sub_result.new_root, sub_result.root_checksum);
                                    if let Some((ref index_key2, page2, page2_checksum)) =
                                        sub_result.additional_sibling
                                    {
                                        builder.push_key(index_key2);
                                        builder.push_child(page2, page2_checksum);
                                    }
                                } else {
                                    builder.push_child(
                                        accessor.child_page(i).unwrap(),
                                        accessor.child_checksum(i).unwrap(),
                                    );
                                }
                            } else {
                                unreachable!();
                            }
                        }

                        let result = if builder.should_split() {
                            let Split(new_page1, split_key, new_page2) = builder.build_split()?;
                            InsertionResult {
                                new_root: new_page1.get_page_number(),
                                root_checksum: DEFERRED,
                                additional_sibling: Some((
                                    split_key.owned(),
                                    new_page2.get_page_number(),
                                    DEFERRED,
                                )),
                                inserted_value: sub_result.inserted_value,
                                old_value: sub_result.old_value,
                            }
                        } else {
                            let new_page = builder.build()?;
                            InsertionResult {
                                new_root: new_page.get_page_number(),
                                root_checksum: DEFERRED,
                                additional_sibling: None,
                                inserted_value: sub_result.inserted_value,
                                old_value: sub_result.old_value,
                            }
                        };
                        // Free the original page, since we've replaced it
                        let page_number = page.get_page_number();
                        drop(page);
                        self.conditional_free(page_number);

                        result
                    }
                    _ => unreachable!(),
                })
            }
            fn insert_inplace_helper(
                &mut self,
                mut page: PageMut,
                key: &[u8],
                value: &[u8],
            ) -> Result<()> {
                assert!(self.page_allocator.uncommitted(page.get_page_number()));

                let node_mem = page.memory();
                match node_mem[0] {
                    LEAF => {
                        let accessor =
                            LeafAccessor::new(page.memory(), K::fixed_width(), V::fixed_width());
                        let (position, found) = accessor.position::<K>(key);
                        assert!(found);
                        let old_len = accessor.entry(position).unwrap().value().len();
                        assert!(value.len() <= old_len);
                        let mut mutator =
                            LeafMutator::new(page.memory_mut(), K::fixed_width(), V::fixed_width());
                        mutator.replace(position, value);
                    }
                    BRANCH => {
                        let accessor = BranchAccessor::new(&page, K::fixed_width());
                        let (child_index, child_page) = accessor.child_for_key::<K>(key);
                        self.insert_inplace_helper(
                            self.page_allocator.get_page_mut(child_page)?,
                            key,
                            value,
                        )?;
                        let mut mutator = BranchMutator::new(page.memory_mut());
                        mutator.write_child_page(child_index, child_page, DEFERRED);
                    }
                    _ => unreachable!(),
                }

                Ok(())
            }

            fn delete_leaf_at_position(
                &mut self,
                page: PageImpl,
                position: usize,
                want_key: bool,
                allow_in_place: bool,
            ) -> Result<(DeletionResult, Option<AccessGuard<'a, K>>, AccessGuard<'a, V>)>
            {
                let accessor = LeafAccessor::new(page.memory(), K::fixed_width(), V::fixed_width());
                assert!(position < accessor.num_pairs());
                let plan = self.plan_leaf_delete(&accessor, &[position]);
                let uncommitted = self.page_allocator.uncommitted(page.get_page_number());

                // Fast-path for dirty pages: perform in-place removal without
                // allocating a new page. The threshold matches
                // the merge threshold (page_size/3) so that we use in-place
                // removal for all cases where the page won't need merging with
                // a sibling.
                if allow_in_place
                    && uncommitted
                    && plan.disposition == LeafDeleteDisposition::Rebuild
                {
                    let (start, end) = accessor.value_range(position).unwrap();
                    let key_guard = if want_key {
                        // The returned value guard owns the mutable page and
                        // removes the entry on drop, so
                        // we can't hand the key back as a borrow into the same
                        // page. Copy it instead.
                        Some(AccessGuard::with_owned_value(
                            accessor.entry(position).unwrap().key().owned(),
                        ))
                    } else {
                        None
                    };
                    let page_number = page.get_page_number();
                    drop(page);
                    let page_mut = self.page_allocator.get_page_mut(page_number)?;

                    let guard = AccessGuard::remove_on_drop(
                        page_mut,
                        start,
                        end - start,
                        position,
                        K::fixed_width(),
                    );
                    return Ok((Subtree(page_number), key_guard, guard));
                }

                let result = match plan.disposition {
                    LeafDeleteDisposition::Delete => DeletedSubtree,
                    LeafDeleteDisposition::Merge => PartialLeaf {
                        page: page.to_arc(),
                        deleted_pairs: DeletedPairs::One(position),
                    },
                    LeafDeleteDisposition::Rebuild => Subtree(self.build_leaf_except_indexes(
                        &accessor,
                        plan.retained_pairs,
                        &[position],
                    )?),
                };
                let (key_range, value_range) = accessor.entry_ranges(position).unwrap();
                let (key_guard, value_guard) = if uncommitted {
                    let page_number = page.get_page_number();
                    let arc = page.to_arc();
                    drop(page);
                    self.page_allocator.free(page_number, self.allocated);
                    let key_guard = if want_key {
                        Some(AccessGuard::with_arc_page(arc.owned(), key_range))
                    } else {
                        None
                    };
                    (key_guard, AccessGuard::with_arc_page(arc, value_range))
                } else {
                    // Won't be freed until the end of the transaction, so
                    // returning the page in the AccessGuard
                    // below is still safe
                    let key_guard = if want_key {
                        Some(AccessGuard::with_page(page.clone(), key_range))
                    } else {
                        None
                    };
                    self.freed.push(page.get_page_number());
                    (key_guard, AccessGuard::with_page(page, value_range))
                };
                Ok((result, key_guard, value_guard))
            }

            fn delete_leaf_helper(
                &mut self,
                page: PageImpl,
                key: &[u8],
                allow_in_place: bool,
            ) -> Result<(DeletionResult, Option<AccessGuard<'a, V>>)> {
                let (position, found) = {
                    let accessor =
                        LeafAccessor::new(page.memory(), K::fixed_width(), V::fixed_width());
                    accessor.position::<K>(key)
                };
                if !found {
                    // Leaf is unchanged; caller short-circuits via
                    // `found.is_none()`.
                    return Ok((Subtree(page.get_page_number()), None));
                }
                let (result, key_guard, value_guard) =
                    self.delete_leaf_at_position(page, position, false, allow_in_place)?;
                assert!(key_guard.is_none());
                Ok((result, Some(value_guard)))
            }

            fn delete_leaf_indexes(
                &mut self,
                page: PageImpl,
                indexes: &[usize],
                allow_in_place: bool,
            ) -> Result<DeletionResult> {
                debug_assert!(!indexes.is_empty());
                debug_assert!(indexes.windows(2).all(|pair| pair[0] < pair[1]));

                let accessor = LeafAccessor::new(page.memory(), K::fixed_width(), V::fixed_width());
                assert!(*indexes.last().unwrap() < accessor.num_pairs());

                let plan = self.plan_leaf_delete(&accessor, indexes);
                let page_number = page.get_page_number();

                if allow_in_place
                    && self.page_allocator.uncommitted(page_number)
                    && plan.disposition == LeafDeleteDisposition::Rebuild
                {
                    drop(page);
                    let mut page_mut = self.page_allocator.get_page_mut(page_number)?;
                    let mut mutator =
                        LeafMutator::new(page_mut.memory_mut(), K::fixed_width(), V::fixed_width());
                    mutator.remove_indices(indexes);
                    return Ok(Subtree(page_number));
                }

                let result = match plan.disposition {
                    LeafDeleteDisposition::Delete => DeletedSubtree,
                    LeafDeleteDisposition::Merge => PartialLeaf {
                        page: page.to_arc(),
                        deleted_pairs: DeletedPairs::Many(indexes.owned()),
                    },
                    LeafDeleteDisposition::Rebuild => Subtree(self.build_leaf_except_indexes(
                        &accessor,
                        plan.retained_pairs,
                        indexes,
                    )?),
                };

                drop(page);
                self.conditional_free(page_number);
                Ok(result)
            }
            fn build_leaf_except_indexes(
                &mut self,
                accessor: &LeafAccessor<'_>,
                retained_pairs: usize,
                indexes: &[usize],
            ) -> Result<PageNumber> {
                let mut builder = LeafBuilder::new(
                    self.page_allocator,
                    self.allocated,
                    retained_pairs,
                    K::fixed_width(),
                    V::fixed_width(),
                );
                builder.push_all_except_indexes(accessor, indexes);
                let new_page = builder.build()?;
                Ok(new_page.get_page_number())
            }

            fn push_all_except_deleted<'leaf>(
                builder: &mut LeafBuilder<'leaf, '_>,
                accessor: &'leaf LeafAccessor<'_>,
                deleted_pairs: &DeletedPairs,
            ) {
                match deleted_pairs {
                    DeletedPairs::One(index) => builder.push_all_except(accessor, Some(*index)),
                    DeletedPairs::Many(indexes) => {
                        builder.push_all_except_indexes(accessor, indexes)
                    }
                }
            }

            fn finalize_branch_builder(
                builder: BranchBuilder<'_, '_>,
                page_size: usize,
            ) -> Result<DeletionResult> {
                let result = if let Some((only_child, checksum)) = builder.to_single_child() {
                    DeletedBranch(only_child, checksum)
                } else if builder.required_bytes() < page_size / 3 {
                    // Merge when less than 33% full. Splits occur when a page
                    // is full and produce two 50%
                    // full pages, so we use 33% instead of 50% to avoid
                    // oscillating. Skip the page
                    // allocation: the caller will immediately merge this with a
                    // sibling.
                    let (children, keys) = builder.into_parts();
                    PartialBranch { children, keys }
                } else {
                    let new_page = builder.build()?;
                    Subtree(new_page.get_page_number())
                };
                Ok(result)
            }
            fn replace_branch_child(
                &mut self,
                page: PageImpl,
                child_index: usize,
                new_child: PageNumber,
            ) -> Result<(PageNumber, bool)> {
                let accessor = BranchAccessor::new(&page, K::fixed_width());
                let original_page_number = page.get_page_number();
                let child_page_number = accessor.child_page(child_index).unwrap();
                let child_checksum = accessor.child_checksum(child_index).unwrap();
                // Skip-path: the child's in-parent entry is already
                // (child_page_number, DEFERRED) and the mutated
                // child kept its page number, so no write to this branch is
                // needed. This preserves the optimization from
                // f8ccc39 without carrying a checksum on
                // `Subtree` (a modified `Subtree` always has checksum
                // DEFERRED).
                if new_child == child_page_number && child_checksum == DEFERRED {
                    return Ok((original_page_number, false));
                }

                if self.page_allocator.uncommitted(original_page_number) {
                    drop(page);
                    let mut mutpage = self.page_allocator.get_page_mut(original_page_number)?;
                    let mut mutator = BranchMutator::new(mutpage.memory_mut());
                    mutator.write_child_page(child_index, new_child, DEFERRED);
                    Ok((original_page_number, false))
                } else {
                    let mut builder = BranchBuilder::new(
                        self.page_allocator,
                        self.allocated,
                        accessor.count_children(),
                        K::fixed_width(),
                    );
                    builder.push_all(&accessor);
                    builder.replace_child(child_index, new_child, DEFERRED);
                    let new_page = builder.build()?;
                    Ok((new_page.get_page_number(), true))
                }
            }

            fn apply_child_deletion_result(
                &mut self,
                page: PageImpl,
                child_index: usize,
                result: DeletionResult,
            ) -> Result<DeletionResult> {
                let original_page_number = page.get_page_number();
                if let Subtree(new_child) = result {
                    let (result_page, replaced) =
                        self.replace_branch_child(page, child_index, new_child)?;
                    if replaced {
                        self.conditional_free(original_page_number);
                    }
                    return Ok(Subtree(result_page));
                }

                let accessor = BranchAccessor::new(&page, K::fixed_width());
                // Child is requesting to be merged with a sibling
                let mut builder = BranchBuilder::new(
                    self.page_allocator,
                    self.allocated,
                    accessor.count_children(),
                    K::fixed_width(),
                );

                let final_result = match result {
                    Subtree(_) => {
                        // Handled in the if above
                        unreachable!();
                    }
                    DeletedSubtree => {
                        for i in 0..accessor.count_children() {
                            if i == child_index {
                                continue;
                            }
                            builder.push_child(
                                accessor.child_page(i).unwrap(),
                                accessor.child_checksum(i).unwrap(),
                            );
                        }
                        let end = if child_index == accessor.count_children() - 1 {
                            // Skip the last key, which precedes the child
                            accessor.count_children() - 2
                        } else {
                            accessor.count_children() - 1
                        };
                        for i in 0..end {
                            if i == child_index {
                                continue;
                            }
                            builder.push_key(accessor.key(i).unwrap());
                        }
                        Self::finalize_branch_builder(builder, self.page_allocator.get_page_size())?
                    }
                    PartialLeaf { page: ref partial_child_page, ref deleted_pairs } => {
                        let partial_child_accessor = LeafAccessor::new(
                            &partial_child_page,
                            K::fixed_width(),
                            V::fixed_width(),
                        );
                        assert!(partial_child_accessor.num_pairs() > 1);
                        let retained_pairs =
                            partial_child_accessor.num_pairs() - deleted_pairs.len();

                        let merge_with = if child_index == 0 { 1 } else { child_index - 1 };
                        assert!(merge_with < accessor.count_children());
                        let merge_with_page = self
                            .page_allocator
                            .get_page(accessor.child_page(merge_with).unwrap(), PageHint::None)?;
                        let merge_with_accessor = LeafAccessor::new(
                            merge_with_page.memory(),
                            K::fixed_width(),
                            V::fixed_width(),
                        );

                        // Don't try to merge or rebalance, if the sibling
                        // contains a single large value
                        if is_single_large_value(
                            &merge_with_accessor,
                            self.page_allocator.get_page_size(),
                        ) {
                            let mut child_builder = LeafBuilder::new(
                                self.page_allocator,
                                self.allocated,
                                retained_pairs,
                                K::fixed_width(),
                                V::fixed_width(),
                            );
                            Self::push_all_except_deleted(
                                &mut child_builder,
                                &partial_child_accessor,
                                deleted_pairs,
                            );
                            let new_page = child_builder.build()?;
                            builder.push_all(&accessor);
                            builder.replace_child(
                                child_index,
                                new_page.get_page_number(),
                                DEFERRED,
                            );

                            let result = Self::finalize_branch_builder(
                                builder,
                                self.page_allocator.get_page_size(),
                            )?;

                            drop(page);
                            self.conditional_free(original_page_number);
                            // The leaf helper already handled the original
                            // child page lifetime.

                            return Ok(result);
                        }

                        for i in 0..accessor.count_children() {
                            if i == child_index {
                                continue;
                            }
                            let page_number = accessor.child_page(i).unwrap();
                            let page_checksum = accessor.child_checksum(i).unwrap();
                            if i == merge_with {
                                let mut child_builder = LeafBuilder::new(
                                    self.page_allocator,
                                    self.allocated,
                                    retained_pairs + merge_with_accessor.num_pairs(),
                                    K::fixed_width(),
                                    V::fixed_width(),
                                );
                                if child_index < merge_with {
                                    Self::push_all_except_deleted(
                                        &mut child_builder,
                                        &partial_child_accessor,
                                        deleted_pairs,
                                    );
                                }
                                child_builder.push_all_except(&merge_with_accessor, None);
                                if child_index > merge_with {
                                    Self::push_all_except_deleted(
                                        &mut child_builder,
                                        &partial_child_accessor,
                                        deleted_pairs,
                                    );
                                }
                                if child_builder.should_split() {
                                    let Split(new_page1, split_key, new_page2) =
                                        child_builder.build_split::<K>()?;
                                    builder.push_key(split_key);
                                    builder.push_child(new_page1.get_page_number(), DEFERRED);
                                    builder.push_child(new_page2.get_page_number(), DEFERRED);
                                } else {
                                    let new_page = child_builder.build()?;
                                    builder.push_child(new_page.get_page_number(), DEFERRED);
                                }

                                let merged_key_index = max(child_index, merge_with);
                                if merged_key_index < accessor.count_children() - 1 {
                                    builder.push_key(accessor.key(merged_key_index).unwrap());
                                }
                            } else {
                                builder.push_child(page_number, page_checksum);
                                if i < accessor.count_children() - 1 {
                                    builder.push_key(accessor.key(i).unwrap());
                                }
                            }
                        }

                        let result = Self::finalize_branch_builder(
                            builder,
                            self.page_allocator.get_page_size(),
                        )?;

                        let page_number = merge_with_page.get_page_number();
                        drop(merge_with_page);
                        self.conditional_free(page_number);
                        // The leaf helper already handled the original child
                        // page lifetime.

                        result
                    }
                    DeletedBranch(only_grandchild, grandchild_checksum) => {
                        let merge_with = if child_index == 0 { 1 } else { child_index - 1 };
                        let merge_with_page = self
                            .page_allocator
                            .get_page(accessor.child_page(merge_with).unwrap(), PageHint::None)?;
                        let merge_with_accessor =
                            BranchAccessor::new(&merge_with_page, K::fixed_width());
                        assert!(merge_with < accessor.count_children());
                        for i in 0..accessor.count_children() {
                            if i == child_index {
                                continue;
                            }
                            let page_number = accessor.child_page(i).unwrap();
                            let page_checksum = accessor.child_checksum(i).unwrap();
                            if i == merge_with {
                                let mut child_builder = BranchBuilder::new(
                                    self.page_allocator,
                                    self.allocated,
                                    merge_with_accessor.count_children() + 1,
                                    K::fixed_width(),
                                );
                                let separator_key =
                                    accessor.key(min(child_index, merge_with)).unwrap();
                                if child_index < merge_with {
                                    child_builder.push_child(only_grandchild, grandchild_checksum);
                                    child_builder.push_key(separator_key);
                                }
                                child_builder.push_all(&merge_with_accessor);
                                if child_index > merge_with {
                                    child_builder.push_key(separator_key);
                                    child_builder.push_child(only_grandchild, grandchild_checksum);
                                }
                                if child_builder.should_split() {
                                    let Split(new_page1, separator, new_page2) =
                                        child_builder.build_split()?;
                                    builder.push_child(new_page1.get_page_number(), DEFERRED);
                                    builder.push_key(separator);
                                    builder.push_child(new_page2.get_page_number(), DEFERRED);
                                } else {
                                    let new_page = child_builder.build()?;
                                    builder.push_child(new_page.get_page_number(), DEFERRED);
                                }

                                let merged_key_index = max(child_index, merge_with);
                                if merged_key_index < accessor.count_children() - 1 {
                                    builder.push_key(accessor.key(merged_key_index).unwrap());
                                }
                            } else {
                                builder.push_child(page_number, page_checksum);
                                if i < accessor.count_children() - 1 {
                                    builder.push_key(accessor.key(i).unwrap());
                                }
                            }
                        }
                        let result = Self::finalize_branch_builder(
                            builder,
                            self.page_allocator.get_page_size(),
                        )?;

                        let page_number = merge_with_page.get_page_number();
                        drop(merge_with_page);
                        self.conditional_free(page_number);

                        result
                    }
                    PartialBranch { children: ref partial_children, keys: ref partial_keys } => {
                        let merge_with = if child_index == 0 { 1 } else { child_index - 1 };
                        let merge_with_page = self
                            .page_allocator
                            .get_page(accessor.child_page(merge_with).unwrap(), PageHint::None)?;
                        let merge_with_accessor =
                            BranchAccessor::new(&merge_with_page, K::fixed_width());
                        assert!(merge_with < accessor.count_children());
                        for i in 0..accessor.count_children() {
                            if i == child_index {
                                continue;
                            }
                            let page_number = accessor.child_page(i).unwrap();
                            let page_checksum = accessor.child_checksum(i).unwrap();
                            if i == merge_with {
                                let mut child_builder = BranchBuilder::new(
                                    self.page_allocator,
                                    self.allocated,
                                    merge_with_accessor.count_children() + partial_children.len(),
                                    K::fixed_width(),
                                );
                                let separator_key =
                                    accessor.key(min(child_index, merge_with)).unwrap();
                                if child_index < merge_with {
                                    for i in 0..partial_children.len() {
                                        let (child, child_checksum) = partial_children[i];
                                        child_builder.push_child(child, child_checksum);
                                    }
                                    for i in 0..partial_keys.len() {
                                        let key = &partial_keys[i];
                                        child_builder.push_key(key);
                                    }
                                    child_builder.push_key(separator_key);
                                }
                                child_builder.push_all(&merge_with_accessor);
                                if child_index > merge_with {
                                    child_builder.push_key(separator_key);
                                    for i in 0..partial_children.len() {
                                        let (child, child_checksum) = partial_children[i];
                                        child_builder.push_child(child, child_checksum);
                                    }
                                    for i in 0..partial_keys.len() {
                                        let key = &partial_keys[i];
                                        child_builder.push_key(key);
                                    }
                                }
                                if child_builder.should_split() {
                                    let Split(new_page1, separator, new_page2) =
                                        child_builder.build_split()?;
                                    builder.push_child(new_page1.get_page_number(), DEFERRED);
                                    builder.push_key(separator);
                                    builder.push_child(new_page2.get_page_number(), DEFERRED);
                                } else {
                                    let new_page = child_builder.build()?;
                                    builder.push_child(new_page.get_page_number(), DEFERRED);
                                }

                                let merged_key_index = max(child_index, merge_with);
                                if merged_key_index < accessor.count_children() - 1 {
                                    builder.push_key(accessor.key(merged_key_index).unwrap());
                                }
                            } else {
                                builder.push_child(page_number, page_checksum);
                                if i < accessor.count_children() - 1 {
                                    builder.push_key(accessor.key(i).unwrap());
                                }
                            }
                        }
                        let result = Self::finalize_branch_builder(
                            builder,
                            self.page_allocator.get_page_size(),
                        )?;

                        let page_number = merge_with_page.get_page_number();
                        drop(merge_with_page);
                        self.conditional_free(page_number);

                        result
                    }
                };

                drop(page);
                self.conditional_free(original_page_number);

                Ok(final_result)
            }
        }
        // Cursor adapters
        // Paths have root-first order. Each step transfers the immutable
        // page handle and slot from a saved path entry.
        struct SavedPath(usize);
        impl SavedPath {
            #[anneal::assume_stub(reason = "cursor path length")]
            fn len(&self) -> usize {
                panic!()
            }
            #[anneal::assume_stub(reason = "cursor path entry")]
            fn step(&self, i: usize) -> (PageImpl, usize) {
                panic!()
            }
        }
        struct RawBranchBuilder;
        impl RawBranchBuilder {
            #[anneal::assume_stub(reason = "branch layout sizing")]
            fn required_bytes(count: usize, bytes: usize, width: Width) -> usize {
                panic!()
            }
        }
        use alloc::vec;
        #[anneal::assume_stub(reason = "discard two final ranges")]
        fn earlier(plan: Vec<Range<usize>>) -> Vec<Range<usize>> {
            panic!()
        }
        #[anneal::assume_stub(reason = "retain the last upper bound")]
        fn owned_bound(o: &Option<Buffer>) -> Option<Buffer> {
            panic!()
        }
        struct OwnedEntryBuffer(usize);
        impl OwnedEntryBuffer {
            #[anneal::assume_stub(reason = "buffered row count")]
            fn num_pairs(&self) -> usize {
                panic!()
            }
            #[anneal::assume_stub(reason = "buffered row payload")]
            fn total_bytes(&self) -> usize {
                panic!()
            }
            #[anneal::assume_stub(reason = "buffered row with borrowed spans")]
            fn entry(&self, index: usize) -> (&[u8], &[u8]) {
                panic!()
            }
        }
        #[anneal::assume_stub(reason = "user key order")]
        fn routes_le(bound: &[u8], stored: &[u8]) -> bool {
            panic!()
        }
        #[anneal::assume_stub(reason = "adjoin a complete adjacent leaf to the buffered rows")]
        fn extend(
            entries: OwnedEntryBuffer,
            src: &LeafAccessor<'_>,
            at_back: bool,
        ) -> OwnedEntryBuffer {
            panic!()
        }
        // End cursor adapters
        pub(super) fn pack_leaf_ranges(
            entries: &OwnedEntryBuffer,
            fixed_key_size: Option<usize>,
            fixed_value_size: Option<usize>,
            page_size: usize,
        ) -> Vec<Range<usize>> {
            let mut plan = Vec::new();
            let mut start = 0;
            let mut end = 0;
            let mut bytes = 0;
            for i in 0..entries.num_pairs() {
                let (key, value) = entries.entry(i);
                let pair_bytes = key.len() + value.len();
                if leaf_split_required(
                    end - start + 1,
                    bytes + pair_bytes,
                    fixed_key_size,
                    fixed_value_size,
                    page_size,
                ) {
                    plan.push(start..end);
                    start = end;
                    bytes = 0;
                }
                bytes += pair_bytes;
                end += 1;
            }
            if start < end {
                plan.push(start..end);
            }
            plan
        }
        fn fill<'a, 'b>(
            allocator: &'b PageAllocator,
            allocated: &'b PageTracker,
            entries: &'a OwnedEntryBuffer,
            range: Range<usize>,
            fixed_key: Width,
            fixed_value: Width,
        ) -> LeafBuilder<'a, 'b> {
            let mut builder =
                LeafBuilder::new(allocator, allocated, range.len(), fixed_key, fixed_value);
            for i in range {
                let (key, value) = entries.entry(i);
                builder.push(key, value);
            }
            builder
        }
        fn preserved(accessor: &BranchAccessor<'_>, i: usize) -> SplicedNode {
            (
                accessor.child_page(i).unwrap(),
                accessor.child_checksum(i).unwrap(),
                match accessor.key(i) {
                    Some(k) => Some(k.owned()),
                    None => None,
                },
            )
        }
        impl<'a, 'b, K: Key + 'static, V: Value + 'static> MutateHelper<'a, 'b, K, V> {
            pub(super) fn delete_key(
                &mut self,
                key: &[u8],
                allow_in_place: bool,
            ) -> Result<Option<AccessGuard<'a, V>>> {
                if let Some(BtreeHeader { root: p, length, .. }) = *self.root {
                    let (deletion_result, found) = self.delete_helper(
                        self.page_allocator.get_page(p, PageHint::None)?,
                        key,
                        allow_in_place,
                    )?;
                    if found.is_none() {
                        // The tree was not modified; leave *self.root untouched
                        // so that any clean
                        // root page keeps its already-valid checksum.
                        return Ok(None);
                    }
                    self.finish_deletion(deletion_result, length - 1)?;
                    Ok(found)
                } else {
                    Ok(None)
                }
            }
            pub(super) fn pop_leaf_entry(
                &mut self,
                leaf: PageImpl,
                path: SavedPath,
                position: usize,
            ) -> Result<(AccessGuard<'a, K>, AccessGuard<'a, V>)> {
                let length = self.root.unwrap().length;
                let (mut result, key, value) =
                    self.delete_leaf_at_position(leaf, position, true, true)?;
                for i in 0..path.len() {
                    let (page, child_index) = path.step(path.len() - (i + 1));
                    result = self.apply_child_deletion_result(page, child_index, result)?;
                }
                self.finish_deletion(result, length - 1)?;
                Ok((key.unwrap(), value))
            }

            // If `allow_in_place` is false, the leaf's memory is left untouched
            // so that guards backed by it remain valid after the
            // deletion.
            pub(super) fn delete_leaf_entries(
                &mut self,
                leaf: PageImpl,
                path: SavedPath,
                indexes: &[usize],
                allow_in_place: bool,
            ) -> Result {
                if indexes.is_empty() {
                    return Ok(());
                }
                let length = self.root.unwrap().length;
                let mut result = self.delete_leaf_indexes(leaf, indexes, allow_in_place)?;
                for i in 0..path.len() {
                    let (page, child_index) = path.step(path.len() - (i + 1));
                    result = self.apply_child_deletion_result(page, child_index, result)?;
                }
                self.finish_deletion(result, length - indexes.len() as u64)
            }
            fn delete_branch_helper(
                &mut self,
                page: PageImpl,
                key: &[u8],
                allow_in_place: bool,
            ) -> Result<(DeletionResult, Option<AccessGuard<'a, V>>)> {
                let original_page_number = page.get_page_number();
                let (child_index, child_page_number) = {
                    let accessor = BranchAccessor::new(&page, K::fixed_width());
                    accessor.child_for_key::<K>(key)
                };
                let (result, found) = self.delete_helper(
                    self.page_allocator.get_page(child_page_number, PageHint::None)?,
                    key,
                    allow_in_place,
                )?;
                if found.is_none() {
                    // Subtree unchanged; caller identifies this via
                    // `found.is_none()`.
                    return Ok((Subtree(original_page_number), None));
                }
                let final_result = self.apply_child_deletion_result(page, child_index, result)?;
                Ok((final_result, found))
            }
            fn delete_helper(
                &mut self,
                page: PageImpl,
                key: &[u8],
                allow_in_place: bool,
            ) -> Result<(DeletionResult, Option<AccessGuard<'a, V>>)> {
                let node_mem = page.memory();
                match node_mem[0] {
                    LEAF => self.delete_leaf_helper(page, key, allow_in_place),
                    BRANCH => self.delete_branch_helper(page, key, allow_in_place),
                    _ => unreachable!(),
                }
            }
            pub(super) fn replace_leaf_children(
                &mut self,
                path: SavedPath,
                mut replaced_children: Range<usize>,
                mut entries: OwnedEntryBuffer,
                removed_pairs: u64,
            ) -> Result {
                assert!(replaced_children.start < replaced_children.end);
                let length = self.root.unwrap().length;
                let ancestors = path.len() - 1;
                let (parent_page, _) = path.step(ancestors);
                let parent_page_number = parent_page.get_page_number();
                let (mut result, removed_leaf_pages) = {
                    let accessor = BranchAccessor::new(&parent_page, K::fixed_width());
                    let old_children = accessor.count_children();
                    assert!(replaced_children.end <= old_children);

                    // Entries that pack below the merge threshold would strand
                    // a sparse leaf that nothing later
                    // re-merges (inserts only split),
                    // so absorb the adjacent preserved child `plan_leaf_delete`
                    // would merge with, unless it holds a
                    // single large value. Empty entries
                    // just remove their children.
                    if entries.num_pairs() > 0
                        && leaf_below_merge_threshold(
                            entries.num_pairs(),
                            entries.total_bytes(),
                            K::fixed_width(),
                            V::fixed_width(),
                            self.page_allocator.get_page_size(),
                        )
                    {
                        let neighbor_index = if replaced_children.start == 0 {
                            replaced_children.end
                        } else {
                            replaced_children.start - 1
                        };
                        if neighbor_index < old_children {
                            let page = self.page_allocator.get_page(
                                accessor.child_page(neighbor_index).unwrap(),
                                PageHint::None,
                            )?;
                            let neighbor = LeafAccessor::new(
                                page.memory(),
                                K::fixed_width(),
                                V::fixed_width(),
                            );
                            if !is_single_large_value(
                                &neighbor,
                                self.page_allocator.get_page_size(),
                            ) {
                                let at_back = neighbor_index == replaced_children.end;
                                entries = extend(entries, &neighbor, at_back);
                                if at_back {
                                    replaced_children =
                                        replaced_children.start..replaced_children.end + 1;
                                } else {
                                    replaced_children =
                                        replaced_children.start - 1..replaced_children.end;
                                }
                            }
                        }
                    }
                    let replacement_leaves = self.build_replacement_leaves(&entries)?;

                    let mut removed_leaf_pages = Vec::with_capacity(replaced_children.len());
                    for i in replaced_children.start..replaced_children.end {
                        removed_leaf_pages.push(accessor.child_page(i).unwrap());
                    }
                    let new_children =
                        old_children - replaced_children.len() + replacement_leaves.len();
                    let result = if new_children == 0 {
                        DeletedSubtree
                    } else {
                        let mut builder = BranchBuilder::new(
                            self.page_allocator,
                            self.allocated,
                            new_children,
                            K::fixed_width(),
                        );
                        // Preserved children reuse their original checksum and
                        // separator; freshly built replacements have a deferred
                        // checksum and the separators computed above.
                        let mut pushed = 0;
                        for i in 0..replaced_children.start {
                            let page = accessor.child_page(i).unwrap();
                            let checksum = accessor.child_checksum(i).unwrap();
                            let key = accessor.key(i);
                            builder.push_child(page, checksum);
                            pushed += 1;
                            if pushed < new_children {
                                builder.push_key(key.unwrap());
                            }
                        }
                        for i in 0..replacement_leaves.len() {
                            let (page, ref bound) = replacement_leaves[i];
                            builder.push_child(page, DEFERRED);
                            pushed += 1;
                            if pushed < new_children {
                                builder.push_key(bound);
                            }
                        }
                        for i in replaced_children.end..old_children {
                            let page = accessor.child_page(i).unwrap();
                            let checksum = accessor.child_checksum(i).unwrap();
                            let key = accessor.key(i);
                            builder.push_child(page, checksum);
                            pushed += 1;
                            if pushed < new_children {
                                builder.push_key(key.unwrap());
                            }
                        }
                        Self::finalize_branch_builder(builder, self.page_allocator.get_page_size())?
                    };
                    (result, removed_leaf_pages)
                };
                drop(parent_page);

                for i in 0..ancestors {
                    let (page, child_index) = path.step(ancestors - (i + 1));
                    result = self.apply_child_deletion_result(page, child_index, result)?;
                }

                let new_length = length.checked_sub(removed_pairs).unwrap();
                self.finish_deletion(result, new_length)?;
                // Freed only after every fallible step, so an error never
                // leaves the surviving root referencing a freed
                // page.
                self.conditional_free(parent_page_number);
                for i in 0..removed_leaf_pages.len() {
                    let page_number = removed_leaf_pages[i];
                    self.conditional_free(page_number);
                }
                Ok(())
            }
            fn build_replacement_leaves(
                &self,
                buffer: &OwnedEntryBuffer,
            ) -> Result<Vec<(PageNumber, Vec<u8>)>> {
                let fixed_key = K::fixed_width();
                let fixed_value = V::fixed_width();
                let page_size = self.page_allocator.get_page_size();
                let entries = buffer;

                // Greedy packing: every page is packed as full as the entry
                // stream allows; like the ordinary merge path,
                // a page can still end up sparse when the next
                // entry is close to a page in size.
                let mut plan = pack_leaf_ranges(entries, fixed_key, fixed_value, page_size);

                // Greedy packing can strand a sparse trailing page, which
                // nothing would ever re-merge; rebuild the last
                // two pages with build_split's
                // balanced division instead. The combined range cannot fit one
                // page, or greedy would not have cut it.
                let mut balance_tail = None;
                if plan.len() >= 2 {
                    let last = plan[plan.len() - 1].clone();
                    let mut last_bytes = 0;
                    for i in last.start..last.end {
                        let (key, value) = entries.entry(i);
                        last_bytes += key.len() + value.len();
                    }
                    if leaf_below_merge_threshold(
                        last.len(),
                        last_bytes,
                        fixed_key,
                        fixed_value,
                        page_size,
                    ) {
                        let prev = plan[plan.len() - 2].clone();
                        plan = earlier(plan);
                        balance_tail = Some(prev.start..last.end);
                    }
                }

                // Build the planned pages. Every page but the last is separated
                // from the one that follows it; the last has no
                // successor here, so it falls back to its greatest key, which
                // separates it from whatever the caller places after it.
                let mut leaves = vec![];
                for index in 0..plan.len() {
                    let range = plan[index].clone();
                    let page = fill(
                        self.page_allocator,
                        self.allocated,
                        entries,
                        range.clone(),
                        fixed_key,
                        fixed_value,
                    )
                    .build()?;
                    let last_key = entries.entry(range.end - 1).0;
                    let next = if index + 1 < plan.len() {
                        Some(plan[index + 1].start)
                    } else {
                        match balance_tail {
                            Some(ref x) => Some(x.start),
                            None => None,
                        }
                    };
                    let separator = match next {
                        Some(next) => branch_separator::<K>(last_key, entries.entry(next).0),
                        None => Cow::Borrowed(last_key),
                    };
                    leaves.push((page.get_page_number(), separator.into_owned()));
                }
                if let Some(ref range) = balance_tail {
                    let Split(page1, split_key, page2) = fill(
                        self.page_allocator,
                        self.allocated,
                        entries,
                        range.clone(),
                        fixed_key,
                        fixed_value,
                    )
                    .build_split::<K>()?;
                    leaves.push((page1.get_page_number(), split_key));
                    leaves.push((page2.get_page_number(), entries.entry(range.end - 1).0.owned()));
                }
                Ok(leaves)
            }
            pub(super) fn splice_insert_run(
                &mut self,
                replaced: Option<(SavedPath, PageNumber)>,
                entries: &OwnedEntryBuffer,
                inserted_pairs: u64,
            ) -> Result {
                assert!(entries.num_pairs() > 0);
                assert!(matches!(replaced, Some(_)) == matches!(*self.root, Some(_)));
                let length = match *self.root {
                    Some(header) => header.length,
                    None => 0,
                };
                let leaves = self.build_replacement_leaves(entries)?;
                let mut nodes: Vec<SplicedNode> = Vec::with_capacity(leaves.len());
                for i in 0..leaves.len() {
                    let (page, ref bound) = leaves[i];
                    nodes.push((page, DEFERRED, Some(bound.owned())));
                }
                // Freed only after every fallible step, so an error never
                // leaves the surviving root referencing a freed
                // page.
                let mut removed_pages = vec![];
                if let Some((ref path, replaced_leaf)) = replaced {
                    removed_pages.push(replaced_leaf);
                    for i in 0..path.len() {
                        let (page, child_index) = path.step(path.len() - (i + 1));
                        // Once the replacement has collapsed to a single node
                        // that the stored separator
                        // still routes to, the remaining ancestors
                        // need only their child pointer replaced. This shares
                        // the deletion path's pointer
                        // swap, whose in-place write for
                        // uncommitted pages keeps repeated flushes from
                        // rebuilding the whole spine.
                        if nodes.len() == 1 {
                            let accessor = BranchAccessor::new(&page, K::fixed_width());
                            let stored = accessor.key(child_index);
                            let routes = match stored {
                                None => true,
                                Some(stored) => match &nodes[0].2 {
                                    Some(bound) => routes_le(bound, stored),
                                    None => true,
                                },
                            };
                            if routes {
                                let carried = if matches!(stored, None) {
                                    owned_bound(&nodes[0].2)
                                } else {
                                    None
                                };
                                let original = page.get_page_number();
                                let (new_page, replaced_page) =
                                    self.replace_branch_child(page, child_index, nodes[0].0)?;
                                if replaced_page {
                                    removed_pages.push(original);
                                }
                                nodes = Vec::with_capacity(1);
                                nodes.push((new_page, DEFERRED, carried));
                                continue;
                            }
                        }
                        nodes = self.rebuild_branch_level(&page, child_index, nodes)?;
                        removed_pages.push(page.get_page_number());
                        drop(page);
                    }
                }
                while nodes.len() > 1 {
                    nodes = self.build_branch_nodes(&nodes)?;
                }
                let root = nodes[0].0;
                *self.root = Some(BtreeHeader::new(root, DEFERRED, length + inserted_pairs));
                for i in 0..removed_pages.len() {
                    let page_number = removed_pages[i];
                    self.conditional_free(page_number);
                }
                Ok(())
            }
            fn rebuild_branch_level(
                &mut self,
                parent: &PageImpl,
                child_index: usize,
                replacement: Vec<SplicedNode>,
            ) -> Result<Vec<SplicedNode>> {
                let accessor = BranchAccessor::new(parent, K::fixed_width());
                let count = accessor.count_children();
                assert!(child_index < count);
                // A replacement ending in None is still covered by what this
                // level stores for the slot, so that separator
                // is its bound. It stays None only for the
                // parent's own last child, so after this, None appears
                // only at the end of the level.
                // Preserved children keep their checksum, and reuse the
                // original separator as their bound; only the
                // original last child's is unknown (None), and
                // it stays last through every rebuild above.
                let mut children = Vec::with_capacity(count - 1 + replacement.len());
                for i in 0..child_index {
                    children.push(preserved(&accessor, i));
                }
                for i in 0..replacement.len() {
                    let node = &replacement[i];
                    let bound = if i + 1 == replacement.len() && matches!(node.2, None) {
                        match accessor.key(child_index) {
                            Some(k) => Some(k.owned()),
                            None => None,
                        }
                    } else {
                        owned_bound(&node.2)
                    };
                    children.push((node.0, node.1, bound));
                }
                for i in child_index + 1..count {
                    children.push(preserved(&accessor, i));
                }
                self.build_branch_nodes(&children)
            }
            fn build_branch_nodes(
                &mut self,
                children: &Vec<SplicedNode>,
            ) -> Result<Vec<SplicedNode>> {
                fn separator(node: &SplicedNode) -> &[u8] {
                    match &node.2 {
                        Some(k) => k,
                        None => panic!(),
                    }
                }

                assert!(children.len() >= 2);
                let page_size = self.page_allocator.get_page_size();

                let mut plan: Vec<Range<usize>> = vec![];
                let mut start = 0;
                let mut key_bytes = 0;
                for index in 1..children.len() {
                    // Extending the page to `children[index]` stores the
                    // separator of the previously-last
                    // child.
                    let separator_bytes = separator(&children[index - 1]).len();
                    let required = RawBranchBuilder::required_bytes(
                        index - start,
                        key_bytes + separator_bytes,
                        K::fixed_width(),
                    );
                    // num_keys is stored as a u16, so the page must also be cut
                    // before it would exceed u16::MAX keys,
                    // even when the bytes still fit
                    // (possible with large pages); otherwise build() would
                    // panic in RawBranchBuilder::new.
                    let too_many_keys = index - start > usize::from(u16::MAX);
                    if (required > page_size || too_many_keys) && index - start >= 2 {
                        plan.push(start..index);
                        start = index;
                        key_bytes = 0;
                    } else {
                        key_bytes += separator_bytes;
                    }
                }
                plan.push(start..children.len());
                // A single child cannot form a branch page; put it back with
                // its neighbor, slightly overfilling that page.
                // If the neighbor is at the u16::MAX key limit,
                // take its last child instead, so both pages stay
                // within the limit.
                if plan[plan.len() - 1].len() == 1 && plan.len() >= 2 {
                    let last = plan[plan.len() - 1].clone();
                    let previous = plan[plan.len() - 2].clone();
                    plan = earlier(plan);
                    if previous.len() > usize::from(u16::MAX) {
                        let middle = previous.end - 1;
                        plan.push(previous.start..middle);
                        plan.push(middle..last.end);
                    } else {
                        plan.push(previous.start..last.end);
                    }
                }

                let mut nodes = Vec::with_capacity(plan.len());
                for i in 0..plan.len() {
                    let range = plan[i].clone();
                    let n = range.end - range.start;
                    let mut builder = BranchBuilder::new(
                        self.page_allocator,
                        self.allocated,
                        n,
                        K::fixed_width(),
                    );
                    for j in 0..n {
                        let (ref page, ref checksum, _) = children[range.start + j];
                        builder.push_child(*page, *checksum);
                    }
                    for j in 0..n - 1 {
                        let node = &children[range.start + j];
                        builder.push_key(separator(node));
                    }
                    let page = builder.build()?;
                    nodes.push((
                        page.get_page_number(),
                        DEFERRED,
                        owned_bound(&children[range.end - 1].2),
                    ));
                }
                Ok(nodes)
            }
            pub(crate) fn delete(&mut self, key: &[u8]) -> Result<Option<AccessGuard<'a, V>>> {
                self.delete_key(key, true)
            }
            #[allow(clippy::type_complexity)]
            pub(crate) fn insert(
                &mut self,
                key: &[u8],
                value: &[u8],
            ) -> Result<(Option<AccessGuard<'a, V>>, AccessGuardMutInPlace<'a, V>)> {
                self.insert_bytes(key, value)
            }
            pub(crate) fn insert_inplace(&mut self, key: &[u8], value: &[u8]) -> Result<()> {
                let header = self.root.unwrap();
                self.insert_inplace_helper(
                    self.page_allocator.get_page_mut(header.root)?,
                    key,
                    value,
                )?;
                *self.root = Some(BtreeHeader::new(header.root, DEFERRED, header.length));
                Ok(())
            }
        }
    }
}
