// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

pub const READERS: &[(&str, &str)] = &[
    ("beginRead", "<db::Database as db::ReadableDatabase>::begin_read"),
    ("getMemory", "db::Database::get_memory"),
    ("allocateRead", "db::TransactionGuard::allocate_read"),
    ("newRead", "db::TransactionGuard::new_read"),
    ("registerRead", "transaction_tracker::TransactionTracker::register_read_transaction"),
    (
        "snapshot",
        "tree_store::page_store::page_manager::TransactionalMemory::latest_committed_snapshot",
    ),
    ("activeCount", "transaction_tracker::State::active_transaction_lock_references"),
    ("addRef", "transaction_tracker::State::add_active_transaction_lock_reference"),
    ("removeRef", "transaction_tracker::State::remove_active_transaction_lock_reference"),
    ("decrement", "transaction_tracker::State::decrement_reference_count"),
    ("guardDrop", "<db::TransactionGuard as core::ops::Drop>::drop"),
    ("deallocate", "transaction_tracker::TransactionTracker::deallocate_read_transaction"),
    ("transaction", "transactions::ReadTransaction::new"),
    ("tableTree", "tree_store::table_tree::TableTree::new"),
    ("treeGuard", "tree_store::table_tree::TableTree::transaction_guard"),
    ("openTable", "transactions::ReadTransaction::open_table"),
    ("close", "transactions::ReadTransaction::close"),
    ("readTable", "table::ReadOnlyTable::<K, V>::new"),
    ("point", "<table::ReadOnlyTable<K, V> as table::ReadableTable<K, V>>::get"),
    ("ownedGet", "table::ReadOnlyTable::<K, V>::get_owned"),
    ("ownResult", "table::ReadOnlyTable::<K, V>::get_owned::{closure#0}"),
    ("borrowRange", "<table::ReadOnlyTable<K, V> as table::ReadableTable<K, V>>::range"),
    ("rangeIn", "table::ReadOnlyTable::<K, V>::range_in_bounds"),
    ("wrapRange", "table::ReadOnlyTable::<K, V>::range_in_bounds::{closure#0}"),
    ("newRange", "table::Range::<'_, K, V>::new"),
    ("ownedRange", "table::ReadOnlyTable::<K, V>::range_owned"),
    ("wrapOwned", "table::OwnedRange::<K, V>::new"),
    ("ownedNext", "<table::OwnedRange<K, V> as core::iter::Iterator>::next"),
    ("ownedBack", "<table::OwnedRange<K, V> as core::iter::DoubleEndedIterator>::next_back"),
    (
        "yieldNext",
        "<table::OwnedRange<K, V> as core::iter::Iterator>::next::{closure#0}::{closure#0}",
    ),
    (
        "yieldBack",
        "<table::OwnedRange<K, V> as core::iter::DoubleEndedIterator>::next_back::{closure#0}::{closure#0}",
    ),
    ("ownedValue", "table::OwnedAccessGuard::<V>::new"),
    ("lower", "<table::ReadOnlyTable<K, V> as table::ReadableTable<K, V>>::lower_bound"),
    ("upper", "<table::ReadOnlyTable<K, V> as table::ReadableTable<K, V>>::upper_bound"),
    ("cursor", "table::Cursor::<'_, K, V>::new"),
    ("btree", "tree_store::btree::Btree::<K, V>::new"),
    ("btreeGuard", "tree_store::btree::Btree::<K, V>::transaction_guard"),
    ("ownedMapNext", "<table::OwnedRange<K, V> as core::iter::Iterator>::next::{closure#0}"),
    (
        "ownedMapBack",
        "<table::OwnedRange<K, V> as core::iter::DoubleEndedIterator>::next_back::{closure#0}",
    ),
    ("openRaw", "transactions::ReadTransaction::open_untyped_table"),
    ("openMulti", "transactions::ReadTransaction::open_multimap_table"),
    ("openMultiRaw", "transactions::ReadTransaction::open_untyped_multimap_table"),
    ("raw", "table::ReadOnlyUntypedTable::new"),
    ("rawBtree", "tree_store::btree::RawBtree::new"),
    ("multi", "multimap_table::ReadOnlyMultimapTable::<K, V>::new"),
    ("rawMulti", "multimap_table::ReadOnlyUntypedMultimapTable::new"),
    ("cloneRange", "<table::Range<'a, K, V> as core::clone::Clone>::clone"),
    ("cloneOwned", "<table::OwnedRange<K, V> as core::clone::Clone>::clone"),
    (
        "multiGet",
        "<multimap_table::ReadOnlyMultimapTable<K, V> as multimap_table::ReadableMultimapTable<K, V>>::get",
    ),
    ("multiInner", "multimap_table::ReadOnlyMultimapTable::<K, V>::get_inner"),
    ("multiOwnedGet", "multimap_table::ReadOnlyMultimapTable::<K, V>::get_owned"),
    (
        "multiRange",
        "<multimap_table::ReadOnlyMultimapTable<K, V> as multimap_table::ReadableMultimapTable<K, V>>::range",
    ),
    ("multiBounded", "multimap_table::ReadOnlyMultimapTable::<K, V>::range_in_bounds"),
    ("multiOwnedRange", "multimap_table::ReadOnlyMultimapTable::<K, V>::range_owned"),
    ("multiIter", "multimap_table::MultimapRange::<'_, K, V>::new"),
    ("fromCollection", "multimap_table::MultimapValue::<'a, V>::from_collection"),
    ("newSubtree", "multimap_table::MultimapValue::<'a, V>::new_subtree"),
    ("newInline", "multimap_table::MultimapValue::<'a, V>::new_inline"),
    ("multiNext", "<multimap_table::MultimapRange<'a, K, V> as core::iter::Iterator>::next"),
    (
        "multiBack",
        "<multimap_table::MultimapRange<'_, K, V> as core::iter::DoubleEndedIterator>::next_back",
    ),
    (
        "multiNextResult",
        "<multimap_table::MultimapRange<'a, K, V> as core::iter::Iterator>::next::{closure#0}",
    ),
    (
        "multiBackResult",
        "<multimap_table::MultimapRange<'_, K, V> as core::iter::DoubleEndedIterator>::next_back::{closure#0}",
    ),
    ("ownedSet", "multimap_table::OwnedMultimapValue::<V>::new"),
    ("ownedPairs", "multimap_table::OwnedMultimapRange::<K, V>::new"),
    ("setNext", "<multimap_table::OwnedMultimapValue<V> as core::iter::Iterator>::next"),
    (
        "setNextMap",
        "<multimap_table::OwnedMultimapValue<V> as core::iter::Iterator>::next::{closure#0}",
    ),
    (
        "setNextBuild",
        "<multimap_table::OwnedMultimapValue<V> as core::iter::Iterator>::next::{closure#0}::{closure#0}",
    ),
    (
        "setBack",
        "<multimap_table::OwnedMultimapValue<V> as core::iter::DoubleEndedIterator>::next_back",
    ),
    (
        "setBackMap",
        "<multimap_table::OwnedMultimapValue<V> as core::iter::DoubleEndedIterator>::next_back::{closure#0}",
    ),
    (
        "setBackBuild",
        "<multimap_table::OwnedMultimapValue<V> as core::iter::DoubleEndedIterator>::next_back::{closure#0}::{closure#0}",
    ),
    ("pairsNext", "<multimap_table::OwnedMultimapRange<K, V> as core::iter::Iterator>::next"),
    (
        "pairsNextMap",
        "<multimap_table::OwnedMultimapRange<K, V> as core::iter::Iterator>::next::{closure#0}",
    ),
    (
        "pairsNextBuild",
        "<multimap_table::OwnedMultimapRange<K, V> as core::iter::Iterator>::next::{closure#0}::{closure#0}",
    ),
    (
        "pairsBack",
        "<multimap_table::OwnedMultimapRange<K, V> as core::iter::DoubleEndedIterator>::next_back",
    ),
    (
        "pairsBackMap",
        "<multimap_table::OwnedMultimapRange<K, V> as core::iter::DoubleEndedIterator>::next_back::{closure#0}",
    ),
    (
        "pairsBackBuild",
        "<multimap_table::OwnedMultimapRange<K, V> as core::iter::DoubleEndedIterator>::next_back::{closure#0}::{closure#0}",
    ),
];
