// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Exact rustc definitions at the boundaries of progress arguments.
//! A separately composed call has both a body and a service site: the
//! proof constructs its execution before using its result in the caller.

pub const ROOTS: &[(&str, &str)] = &[
    ("multimap_table::LeafKeyIter::<'a, V>::new", "newLeafKeys"),
    ("multimap_table::MultimapValue::<'a, V>::from_collection", "collection"),
    ("tree_store::btree_cursor::park_bound", "parkBound"),
    ("tree_store::btree_cursor::RangeMut::<'a, K, V>::end_mut", "endMut"),
    ("tree_store::btree_cursor::RangeMut::<'a, K, V>::end_ref", "endRef"),
    ("tree_store::btree_cursor::RangeMut::<'a, K, V>::check_not_poisoned", "sound"),
    ("tree_store::btree_cursor::RangeMut::<'a, K, V>::poisoned", "rangePoisoned"),
    ("tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::poisoned", "editPoisoned"),
    ("tree_store::btree_cursor::BtreeCursorMut::<'a, K, V>::poisoned", "cursorPoisoned"),
    ("tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::poison", "taint"),
    ("tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::into_state", "intoState"),
    ("tree_store::btree_cursor::InsertRun::buffered_next", "buffered"),
    ("tree_store::btree_base::OwnedEntryBuffer::extend_from_leaf_range", "extendLeaf"),
    ("multimap_table::LeafKeyIter::<'a, V>::next_key", "inlineNext"),
    ("multimap_table::LeafKeyIter::<'a, V>::next_key_back", "inlineBack"),
    ("multimap_table::MultimapValue::<'a, V>::len", "multiLen"),
    ("multimap_table::MultimapValue::<'a, V>::is_empty", "multiEmpty"),
    ("<multimap_table::MultimapValue<'a, V> as core::iter::Iterator>::next", "multiNext"),
    (
        "<multimap_table::MultimapValue<'_, V> as core::iter::DoubleEndedIterator>::next_back",
        "multiBack",
    ),
    ("<multimap_table::MultimapValue<'_, V> as core::ops::Drop>::drop", "multiDrop"),
    ("<multimap_table::MultimapRange<'a, K, V> as core::iter::Iterator>::next", "outerNext"),
    (
        "<multimap_table::MultimapRange<'_, K, V> as core::iter::DoubleEndedIterator>::next_back",
        "outerBack",
    ),
    ("multimap_table::OwnedMultimapValue::<V>::len", "ownedMultiLen"),
    ("multimap_table::OwnedMultimapValue::<V>::is_empty", "ownedMultiEmpty"),
    ("<multimap_table::OwnedMultimapValue<V> as core::iter::Iterator>::next", "ownedMultiNext"),
    (
        "<multimap_table::OwnedMultimapValue<V> as core::iter::DoubleEndedIterator>::next_back",
        "ownedMultiBack",
    ),
    ("<multimap_table::OwnedMultimapRange<K, V> as core::iter::Iterator>::next", "ownedOuterNext"),
    (
        "<multimap_table::OwnedMultimapRange<K, V> as core::iter::DoubleEndedIterator>::next_back",
        "ownedOuterBack",
    ),
    ("table::Table::<'txn, K, V>::extract_if", "extract"),
    ("table::Table::<'txn, K, V>::retain", "retain"),
    ("table::Table::<'txn, K, V>::retain_in", "retainIn"),
    ("table::Table::<'txn, K, V>::retain_in_bounds", "retainBounds"),
    ("table::ExtractIf::<'a, K, V, F>::close", "publicClose"),
    ("<table::ExtractIf<'_, K, V, F> as core::ops::Drop>::drop", "publicDrop"),
    ("<table::ExtractIf<'a, K, V, F> as core::iter::Iterator>::next", "publicNext"),
    ("<table::ExtractIf<'_, K, V, F> as core::iter::DoubleEndedIterator>::next_back", "publicBack"),
    ("table::CursorMut::<'a, K, V>::close", "cursorClose"),
    ("table::CursorMut::<'a, K, V>::finish", "cursorFinish"),
    ("<table::CursorMut<'_, K, V> as core::ops::Drop>::drop", "cursorDrop"),
    ("tree_store::btree::BtreeMut::<K, V>::retain_in_bounds", "keepBounds"),
    ("tree_store::btree::BtreeMut::<K, V>::retain_in_helper", "keepHelper"),
    ("tree_store::btree::BtreeMut::<K, V>::retain_scan", "retainScan"),
    (
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::finish_pending_removals",
        "finishRemovals",
    ),
    ("tree_store::btree_cursor::BtreeCursorMut::<'a, K, V>::finish", "finishCursor"),
    ("tree_store::btree_cursor::RangeMut::<'a, K, V>::close", "rangeClose"),
    (
        "tree_store::extract_if::BtreeExtractIf::<'a, K, V, F>::predicate_panicked",
        "predicatePanicked",
    ),
    ("tree_store::extract_if::BtreeExtractIf::<'a, K, V, F>::close", "extractClose"),
    ("tree_store::extract_if::BtreeExtractIf::<'a, K, V, F>::close_failed", "closeFailed"),
    ("tree_store::extract_if::BtreeExtractIf::<'a, K, V, F>::latch_error", "latchError"),
    ("tree_store::extract_if::BtreeExtractIf::<'a, K, V, F>::next_inner", "extractStep"),
    ("tree_store::extract_if::BtreeExtractIf::<'a, K, V, F>::next_back_inner", "extractBack"),
    ("tree_store::extract_if::BtreeExtractIf::<'a, K, V, F>::advance", "advance"),
    (
        "<tree_store::extract_if::BtreeExtractIf<'a, K, V, F> as core::iter::Iterator>::next",
        "extractNext",
    ),
    (
        "<tree_store::extract_if::BtreeExtractIf<'_, K, V, F> as core::iter::DoubleEndedIterator>::next_back",
        "extractNextBack",
    ),
    (
        "<tree_store::extract_if::BtreeExtractIf<'_, K, V, F> as core::ops::Drop>::drop",
        "extractDrop",
    ),
    ("tree_store::btree_cursor::CursorMut::<'_, '_, K, V>::flush_insert_run", "flushInsert"),
    ("tree_store::btree_cursor::RangeMut::<'a, K, V>::flush_end", "flushEnd"),
    ("tree_store::btree_cursor::RangeMut::<'a, K, V>::apply_pending", "applyPending"),
    ("tree_store::btree_cursor::RangeMut::<'a, K, V>::resolve_batch", "resolveBatch"),
    ("tree_store::btree_cursor::CursorTree::<'a, K, V>::drain_freed", "drainFreed"),
    ("tree_store::btree_cursor::RangeMut::<'a, K, V>::activate", "activate"),
    ("tree_store::btree_cursor::RangeMut::<'a, K, V>::seek_end", "seekEnd"),
    ("tree_store::btree_cursor::RangeMut::<'a, K, V>::park", "park"),
];

pub fn method(path: &str) -> Option<&'static str> {
    if let Some((_, role)) = ROOTS.iter().find(|(name, _)| *name == path) {
        return Some(*role);
    }
    Some(match path {
        "<multimap_table::MultimapRange<'a, K, V> as core::iter::Iterator>::next::{closure#0}" => {
            "outerNextMap"
        }
        "<multimap_table::MultimapRange<'_, K, V> as core::iter::DoubleEndedIterator>::next_back::{closure#0}" => {
            "outerBackMap"
        }
        "<multimap_table::OwnedMultimapValue<V> as core::iter::Iterator>::next::{closure#0}" => {
            "ownedMultiNextMap"
        }
        "<multimap_table::OwnedMultimapValue<V> as core::iter::Iterator>::next::{closure#0}::{closure#0}" => {
            "ownedMultiNextGuard"
        }
        "<multimap_table::OwnedMultimapValue<V> as core::iter::DoubleEndedIterator>::next_back::{closure#0}" => {
            "ownedMultiBackMap"
        }
        "<multimap_table::OwnedMultimapValue<V> as core::iter::DoubleEndedIterator>::next_back::{closure#0}::{closure#0}" => {
            "ownedMultiBackGuard"
        }
        "<multimap_table::OwnedMultimapRange<K, V> as core::iter::Iterator>::next::{closure#0}" => {
            "ownedOuterNextMap"
        }
        "<multimap_table::OwnedMultimapRange<K, V> as core::iter::Iterator>::next::{closure#0}::{closure#0}" => {
            "ownedOuterNextGuard"
        }
        "<multimap_table::OwnedMultimapRange<K, V> as core::iter::DoubleEndedIterator>::next_back::{closure#0}" => {
            "ownedOuterBackMap"
        }
        "<multimap_table::OwnedMultimapRange<K, V> as core::iter::DoubleEndedIterator>::next_back::{closure#0}::{closure#0}" => {
            "ownedOuterBackGuard"
        }
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::finish_pending_removals::{closure#0}" => {
            "finishRemovalsMap"
        }
        "tree_store::btree_cursor::BtreeCursorMut::<'a, K, V>::finish::{closure#0}" => {
            "finishCursorMap"
        }
        "multimap_table::OwnedMultimapValue::<V>::new" => "makeOwnedMulti",
        "tree_store::btree_cursor::BtreeCursorMut::<'a, K, V>::with_cursor" => "withCursor",
        "tree_store::btree_cursor::RangeMut::<'a, K, V>::flush_end::{closure#0}" => "finishLive",
        "tree_store::btree_cursor::CursorMut::<'_, '_, K, V>::flush_insert_run::{closure#0}" => {
            "saveKey"
        }
        "tree_store::btree_cursor::CursorTree::<'a, K, V>::cursor" => "makeEditor",
        "tree_store::btree_cursor::RangeMut::<'a, K, V>::apply_pending::{closure#0}" => {
            "finishParked"
        }
        "tree_store::btree_cursor::RangeMut::<'a, K, V>::park::{closure#0}" => "parkSplice",
        "table::Table::<'txn, K, V>::extract_in_bounds" => "extractBounds",
        "table::ExtractIf::<'a, K, V, F>::new" => "wrapExtract",
        "tree_store::extract_if::BtreeExtractIf::<'a, K, V, F>::new" => "openExtract",
        "tree_store::btree::BtreeMut::<K, V>::extract_from_bounds" => "startExtract",
        "tree_store::btree_cursor::RangeMut::<'a, K, V>::new" => "rangeMut",
        "tree_store::btree_cursor::CursorTree::<'a, K, V>::new" => "newCursorTree",
        "multimap_table::MultimapValue::<'a, V>::new_inline" => "newInline",
        "multimap_table::MultimapValue::<'a, V>::new_subtree" => "newSubtree",
        "tree_store::btree_cursor_range::BtreeCursorRange::<K, V>::new" => "openMembers",
        _ => return None,
    })
}

pub fn separate(role: &str) -> bool {
    matches!(
        role,
        "collection"
            | "newLeafKeys"
            | "multiNext"
            | "multiBack"
            | "outerNext"
            | "outerBack"
            | "retainScan"
            | "finishRemovals"
            | "extractClose"
            | "extractNext"
            | "extractNextBack"
            | "cursorFinish"
            | "finishCursor"
            | "keepHelper"
            | "keepBounds"
            | "flushInsert"
            | "flushEnd"
            | "applyPending"
            | "resolveBatch"
            | "drainFreed"
            | "activate"
            | "seekEnd"
            | "park"
            | "inlineNext"
            | "inlineBack"
            | "parkBound"
            | "endMut"
            | "endRef"
            | "sound"
            | "rangePoisoned"
            | "editPoisoned"
            | "cursorPoisoned"
            | "taint"
            | "intoState"
            | "buffered"
            | "extendLeaf"
    )
}

pub fn service(path: &str) -> &'static str {
    if let Some(role) = method(path).filter(|role| separate(role)) {
        return role;
    }
    match path {
        "<&'a alloc::vec::Vec<T, A> as core::iter::IntoIterator>::into_iter" => "intoIter",
        "<T as core::convert::TryInto<U>>::try_into" => "tryIndex",
        "<core::option::Option<T> as core::ops::FromResidual<core::option::Option<core::convert::Infallible>>>::from_residual" => {
            "residual"
        }
        "<core::option::Option<T> as core::ops::Try>::branch" => "optBranch",
        "<core::slice::Iter<'a, T> as core::iter::Iterator>::next" => "pageNext",
        "<sync::spin::MutexGuard<'_, T> as core::ops::DerefMut>::deref_mut" => "deref",
        "<tree_store::extract_if::ExtractState as core::cmp::PartialEq>::eq" => "stateEq",
        "alloc::boxed::iter::<impl core::iter::DoubleEndedIterator for alloc::boxed::Box<I, A>>::next_back" => {
            "boxBack"
        }
        "alloc::boxed::iter::<impl core::iter::Iterator for alloc::boxed::Box<I, A>>::next" => {
            "boxNext"
        }
        "alloc::vec::Vec::<T, A>::push" => "deferPage",
        "core::cmp::PartialEq::ne" => "stateNe",
        "core::mem::drop" => "dropValue",
        "core::mem::take" => "take",
        "core::ops::FnMut::call_mut" => "predicate",
        "core::option::Option::<T>::as_mut" => "optionMut",
        "core::option::Option::<T>::is_some" => "isSome",
        "core::option::Option::<T>::map_or" => "mapOr",
        "core::option::Option::<T>::unwrap" => "optionUnwrap",
        "core::result::Result::<T, E>::and" => "resultAnd",
        "core::result::Result::<T, E>::is_err" => "isErr",
        "core::result::Result::<T, E>::unwrap" => "resultUnwrap",
        "core::result::Result::<core::option::Option<T>, E>::transpose" => "transpose",
        "multimap_table::LeafKeyIter::<'a, V>::key_at" => "keyAt",
        "sync::spin::Mutex::<T>::lock" => "lock",
        "table::PanicGuard::<'txn>::disarm" => "disarm",
        "table::PanicGuard::<'txn>::new" => "arm",
        "transactions::WriteTransaction::poison" => "poison",
        "tree_store::btree::BtreeMut::<K, V>::before_upper_bound" => "below",
        "tree_store::btree_base::AccessGuard::<'a, V>::with_owned_value" => "guardOwned",
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::close_current_leaf" => "closeLeaf",
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::move_next" => "moveRight",
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::peek_next" => "peekRight",
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::remove_next_discard" => "discard",
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::splice_open_run" => "splice",
        "tree_store::btree_cursor::EntryRef::<'_, K, V>::key" => "keyRef",
        "tree_store::btree_cursor::EntryRef::<'_, K, V>::key_bytes" => "keyBytes",
        "tree_store::btree_cursor::EntryRef::<'_, K, V>::value" => "valueRef",
        "tree_store::btree_cursor::RangeMut::<'a, K, V>::next" => "proceed",
        "tree_store::btree_cursor::RangeMut::<'a, K, V>::peek_next" => "inspectNext",
        "tree_store::btree_cursor::RangeMut::<'a, K, V>::peek_prev" => "inspectPrev",
        "tree_store::btree_cursor::RangeMut::<'a, K, V>::prev" => "retreat",
        "tree_store::btree_cursor::RangeMut::<'a, K, V>::remove_next" => "harvestNext",
        "tree_store::btree_cursor::RangeMut::<'a, K, V>::remove_prev" => "harvestPrev",
        "tree_store::btree_iters::EntryGuard::<K, V>::key_data" => "inlineKey",
        "tree_store::btree_iters::bounds_are_empty" => "boundsEmpty",
        "tree_store::page_store::page_manager::PageAllocator::free_if_uncommitted" => "tryFree",
        "<alloc::boxed::Box<T, A> as core::ops::Drop>::drop" => "dropBox",
        "<alloc::vec::Vec<T, A> as core::ops::Deref>::deref" => "deref",
        "<core::array::IntoIter<T, N> as core::iter::Iterator>::next" => "sideNext",
        "<tree_store::btree_cursor::RunDirection as core::cmp::PartialEq>::eq" => "stateEq",
        "<tree_store::page_store::base::PageImpl as tree_store::page_store::base::Page>::get_page_number" => {
            "number"
        }
        "<tree_store::page_store::base::PageImpl as tree_store::page_store::base::Page>::memory" => {
            "pageBytes"
        }
        "<u64 as types::Value>::fixed_width" => "fixed",
        "core::array::iter::<impl core::iter::IntoIterator for [T; N]>::into_iter" => "intoIter",
        "tree_store::btree_base::EntryAccessor::<'a>::key" => "keyOf",
        "tree_store::btree_base::LeafAccessor::<'a>::entry" => "entryAt",
        "tree_store::btree_base::LeafAccessor::<'a>::new" => "accessor",
        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::delete_key" => "eraseByKey",
        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::splice_insert_run" => "spliceRun",
        "<&[u8] as types::Value>::fixed_width" => "fixed",
        "alloc::vec::Vec::<T, A>::drain" => "drain",
        "<alloc::vec::Drain<'_, T, A> as core::iter::Iterator>::next" => "drainNext",
        "core::mem::replace" => "replace",
        "tree_store::btree_cursor::Direction::opposite" => "opposite",
        "tree_store::btree_cursor::snapshot_matches" => "matchesPage",
        "core::panicking::panic_fmt" => "abort",
        "<core::ops::Bound<T> as core::clone::Clone>::clone" => "cloneBound",
        "tree_store::page_store::base::PageImpl::to_arc" => "toArc",
        "core::fmt::Arguments::<'a>::from_str_nonconst" => "panicArgs",
        "<tree_store::page_store::page_manager::PageAllocator as core::clone::Clone>::clone" => {
            "cloneAllocator"
        }
        "alloc::collections::VecDeque::<T, A>::push_back" => "pushBack",
        "alloc::collections::VecDeque::<T, A>::push_front" => "pushFront",
        "alloc::collections::VecDeque::<T, A>::reserve" => "reservePairs",
        "alloc::vec::Vec::<T, A>::reserve" => "reserveData",
        "core::iter::ExactSizeIterator::len" => "iterLength",
        "core::iter::range::<impl core::iter::Iterator for core::ops::Range<A>>::next" => {
            "rangeNext"
        }
        "tree_store::btree_base::EntryAccessor::<'a>::value" => "valueOf",
        "tree_store::btree_base::LeafAccessor::<'a>::length_of_pairs" => "pairLength",
        "tree_store::btree_base::OwnedEntryBuffer::front" => "bufferFront",
        "tree_store::btree_base::OwnedEntryBuffer::store" => "storePair",
        "alloc::vec::Vec::<T, A>::clear" => "clearVec",
        "tree_store::btree_cursor::key_data" => "keyData",
        "tree_store::btree_cursor::scan_boundary_key" => "boundaryKey",
        "tree_store::btree_base::AccessGuard::<'a, V>::arc_view" => "arcView",
        "tree_store::multimap_btree::DynamicCollection::<V>::inline_range_within" => "inlineRange",
        "<core::ops::Range<Idx> as core::clone::Clone>::clone" => "cloneRange",
        "core::slice::index::<impl core::ops::Index<I> for [T]>::index" => "sliceIndex",
        "tree_store::btree_base::LeafAccessor::<'a>::num_pairs" => "pairCount",
        "core::convert::num::<impl core::convert::TryFrom<usize> for isize>::try_from" => {
            "signedIndex"
        }
        "multimap_table::LeafKeyIter::<'a, V>::num_values" => "inlineCount",
        "tree_store::page_store::base::PageTracker::closed" => "closedTracker",
        "alloc::sync::Arc::<T>::new" => "newArc",
        "alloc::boxed::Box::<T>::new" => "newBox",
        "tree_store::btree_base::AccessGuard::<'a, V>::value" => "collectionValue",
        "tree_store::multimap_btree::DynamicCollection::<V>::collection_type" => "collectionType",
        "<() as types::Value>::fixed_width" => "unitWidth",
        "tree_store::multimap_btree::DynamicCollection::<V>::as_subtree" => "collectionRoot",
        "tree_store::multimap_btree::DynamicCollection::<V>::get_num_values" => "collectionSize",
        "tree_store::btree_cursor_range::BtreeCursorRange::<K, V>::from_bounds" => {
            "membersFromBounds"
        }
        "<core::ops::RangeFull as core::ops::RangeBounds<T>>::start_bound" => "fullStart",
        "<core::ops::RangeFull as core::ops::RangeBounds<T>>::end_bound" => "fullEnd",
        "<&T as core::borrow::Borrow<T>>::borrow" => "borrow",
        _ => panic!("unexpected service {path}"),
    }
}
