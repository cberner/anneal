// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Export mutable cursor calls from the same pinned crate and rustc invocation
//! as scan_mir.rs. Keep project.rs alongside this file. Send the output to
//! MutMir.lean. This projection describes control flow and values only.

#![feature(rustc_private)]
#![forbid(unsafe_code)]

mod project;

const MUTABLE: bool = true;
const MODULE: &str = "MutCursor";
const PRELUDE: &str = "MutCodeSpec";
const ROOTS: usize = 16;
const INSTANCES: usize = 96;
const METHODS: usize = 78;
const LAYOUTS: usize = 24;

const PEEKS: &[&str] = &[];
const DROP: &str = "<table::CursorMut<'_, K, V> as core::ops::Drop>::drop";

fn root(path: &str) -> bool {
    matches!(
        path,
        DROP | "table::Table::<'txn, K, V>::lower_bound_mut"
            | "table::Table::<'txn, K, V>::upper_bound_mut"
    ) || path.starts_with("table::CursorMut::<'a, K, V>::")
}

fn method(path: &str) -> Option<&'static str> {
    if let Some(name) = path.strip_prefix("table::CursorMut::<'a, K, V>::") {
        return Some(match name {
            "new" => "newCursor",
            "check_usable" => "usable",
            "latch_error" => "latch",
            "finish" => "finish",
            "close" => "close",
            "peek_next" => "peekNext",
            "peek_prev" => "peekPrev",
            "next" => "next",
            "prev" => "prev",
            "remove_next" => "removeNext",
            "remove_prev" => "removePrev",
            "insert_before" => "insertBefore",
            "insert_after" => "insertAfter",
            _ => return None,
        });
    }
    if let Some(name) = path.strip_prefix("table::Table::<'txn, K, V>::") {
        return Some(match name {
            "lower_bound_mut" => "lower",
            "upper_bound_mut" => "upper",
            "lower_bound_mut::{closure#0}" | "upper_bound_mut::{closure#0}" => "boundBytes",
            _ => return None,
        });
    }
    if let Some(name) = path.strip_prefix("tree_store::btree_cursor::BtreeCursorMut::<'a, K, V>::")
    {
        return Some(match name {
            "apply_pending_inserts" => "applyRun",
            "apply_pending_inserts::{closure#0}" => "applyBody",
            "finish" => "endRun",
            "finish::{closure#0}" => "endBody",
            "insert_before" => "addBefore",
            "insert_before::{closure#0}" => "beforeBody",
            "insert_after" => "addAfter",
            "insert_after::{closure#0}" => "afterBody",
            "peek_next" => "inspectNext",
            "peek_prev" => "inspectPrev",
            "peek_next::{closure#0}" => "inspectRight",
            "peek_prev::{closure#0}" => "inspectLeft",
            "peek_next::{closure#0}::{closure#0}"
            | "peek_prev::{closure#0}::{closure#0}"
            | "next::{closure#0}::{closure#0}"
            | "prev::{closure#0}::{closure#0}" => "guards",
            "next" => "moveNext",
            "prev" => "movePrev",
            "next::{closure#0}" => "moveRight",
            "prev::{closure#0}" => "moveLeft",
            "remove_next" => "deleteNext",
            "remove_prev" => "deletePrev",
            "remove_next::{closure#0}" => "deleteRight",
            "remove_prev::{closure#0}" => "deleteLeft",
            "remove_next::{closure#1}" | "remove_prev::{closure#1}" => "remember",
            "seek_lower_bound" => "seekLower",
            "seek_upper_bound" => "seekUpper",
            "seek_lower_bound::{closure#0}" => "lowerBody",
            "seek_upper_bound::{closure#0}" => "upperBody",
            "settle_reseek" => "settle",
            "settle_reseek::{closure#0}" => "reseek",
            "poisoned" => "poisoned",
            "with_cursor" => "withCursor",
            _ => return None,
        });
    }
    if let Some(name) = path.strip_prefix("tree_store::btree_cursor::CursorMut::<'_, '_, K, V>::") {
        return Some(match name {
            "insert_before" => "ascending",
            "insert_after" => "descending",
            "open_insert_run" => "openRun",
            "open_insert_run::{closure#0}" | "open_insert_run::{closure#1}" => "copyKey",
            "ensure_insert_run" => "ensureRun",
            "flush_insert_run" => "flush",
            "flush_insert_run::{closure#0}" => "copyFirst",
            _ => return None,
        });
    }
    if let Some(name) = path.strip_prefix("tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::") {
        return Some(match name {
            "check_not_poisoned" => "check",
            "poison" => "poison",
            "into_state" => "intoState",
            "seek_to" => "seek",
            "seek_to::{closure#0}" => "fetch",
            "ensure_has_entry" => "ensure",
            "move_next" => "stepNext",
            "move_prev" => "stepPrev",
            "next" => "forward",
            "prev" => "backward",
            "peek_next" => "right",
            "peek_prev" => "left",
            "remove_next_taking_key" => "takeNext",
            "remove_prev_taking_key" => "takePrev",
            "remove_taking_key" => "takeEntry",
            "remove_taking_key::{closure#0}" => "addKey",
            "remove_leaf_entry" => "removeLeaf",
            _ => return None,
        });
    }
    if let Some(name) = path.strip_prefix("tree_store::btree_cursor::CursorPosition::") {
        return Some(match name {
            "has_entry" => "available",
            "entry_index" => "index",
            "move_once" => "shift",
            _ => return None,
        });
    }
    if let Some(name) = path.strip_prefix("tree_store::btree_cursor::Position::<'a>::") {
        return Some(match name {
            "from_lower_bound" => "fromLower",
            "from_upper_bound" => "fromUpper",
            _ => return None,
        });
    }
    Some(match path {
        DROP => "dropCursor",
        "table::bound_to_bytes" => "encodeBound",
        "tree_store::btree_base::check_entry_lengths" => "lengths",
        _ => return None,
    })
}

fn primitive(path: &str, name: &str, key: &str) -> &'static str {
    if name == format!("<{key} as types::Value>::as_bytes::<'_, '_>") {
        return "encode";
    }
    if name == format!("<{key} as types::Value>::fixed_width") {
        return "width";
    }
    match path {
        "core::array::<impl core::convert::AsRef<[T]> for [T; N]>::as_ref"
            if name == "core::array::<impl core::convert::AsRef<[u8]> for [u8; 8]>::as_ref" =>
        {
            "bytes"
        }
        "<&T as core::convert::AsRef<U>>::as_ref"
            if name == "<&[u8] as core::convert::AsRef<[u8]>>::as_ref" =>
        {
            "bytes"
        }
        "<core::result::Result<T, F> as core::ops::FromResidual<core::result::Result<core::convert::Infallible, E>>>::from_residual" => {
            if name.starts_with("<core::result::Result<(), error::CursorError>") {
                "intoCursor"
            } else {
                assert!(name.contains(", error::StorageError> as core::ops::FromResidual"));
                "residual"
            }
        }
        "<T as core::borrow::Borrow<T>>::borrow" => "borrow",
        "<T as core::convert::Into<U>>::into" => "cursorError",
        "<alloc::boxed::Box<T, A> as core::ops::Drop>::drop" => "releaseBox",
        "<alloc::vec::Vec<T, A> as core::iter::IntoIterator>::into_iter" => "intoPath",
        "<alloc::vec::Vec<T, A> as core::ops::Deref>::deref" => "deref",
        "<core::result::Result<T, E> as core::ops::Try>::branch" => "tryResult",
        "<tree_store::btree_base::OwnedEntryBuffer as core::default::Default>::default" => {
            "emptyBuffer"
        }
        "<tree_store::btree_cursor::RunDirection as core::cmp::PartialEq>::eq" => "sameDirection",
        "<tree_store::page_store::base::PageImpl as tree_store::page_store::base::Page>::get_page_number" => {
            "pageNumber"
        }
        "<tree_store::page_store::base::PageImpl as tree_store::page_store::base::Page>::memory" => {
            "memory"
        }
        "alloc::boxed::Box::<T>::new" => "newBox",
        "alloc::slice::<impl [T]>::to_vec" => "copyBytes",
        "alloc::vec::Vec::<T, A>::as_slice" => "asSlice",
        "alloc::vec::Vec::<T, A>::clear" => "clear",
        "alloc::vec::Vec::<T, A>::is_empty" => "empty",
        "alloc::vec::Vec::<T>::new" => "newPath",
        "core::iter::Iterator::collect" => "collect",
        "core::iter::Iterator::map" => "mapPath",
        "core::mem::drop" => "release",
        "core::mem::take" => "takeState",
        "core::ops::Bound::<T>::as_ref" => "boundRef",
        "core::ops::Bound::<T>::map" => "mapBound",
        "core::option::Option::<T>::as_mut" => "asMut",
        "core::option::Option::<T>::as_ref" => "asRef",
        "core::option::Option::<T>::expect" => "expect",
        "core::option::Option::<T>::is_none" => "isNone",
        "core::option::Option::<T>::map" => "mapOption",
        "core::option::Option::<T>::take" => "takeOption",
        "core::option::Option::<T>::unwrap" => "unwrap",
        "core::panicking::panic" => "abort",
        "core::result::Result::<T, E>::is_err" => "isErr",
        "core::slice::<impl [T]>::len" => "len",
        "transactions::WriteTransaction::poison" => "poisonTx",
        "tree_store::btree::BtreeMut::<K, V>::cursor_mut" => "fresh",
        "tree_store::btree_base::AccessGuard::<'a, V>::with_owned_value" => "owned",
        "tree_store::btree_base::LeafAccessor::<'a>::new" => "access",
        "tree_store::btree_base::OwnedEntryBuffer::extend_from_leaf_range" => "extend",
        "tree_store::btree_base::OwnedEntryBuffer::push_back" => "pushBack",
        "tree_store::btree_base::OwnedEntryBuffer::push_front" => "pushFront",
        "tree_store::btree_base::OwnedEntryBuffer::total_bytes" => "size",
        "tree_store::btree_base::check_fixed_width" => "checkWidth",
        "tree_store::btree_cursor::Cursor::<K, V>::new" => "reader",
        "tree_store::btree_cursor::Cursor::<K, V>::next" => "readNext",
        "tree_store::btree_cursor::Cursor::<K, V>::seek_to" => "readSeek",
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::advance_past_closed_leaf" => {
            "advance"
        }
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::check_pending_removals" => {
            "checkRemoved"
        }
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::mutate_helper" => "mutator",
        "tree_store::btree_cursor::CursorTree::<'a, K, V>::cursor" => "attach",
        "tree_store::btree_cursor::CursorTree::<'a, K, V>::drain_freed" => "drain",
        "tree_store::btree_cursor::EntryRef::<'_, K, V>::key_bytes" => "keyBytes",
        "tree_store::btree_cursor::EntryRef::<'_, K, V>::to_guards" => "toGuards",
        "tree_store::btree_cursor::InsertRun::buffered_next" => "bufferedNext",
        "tree_store::btree_cursor::InsertRun::buffered_previous" => "bufferedPrev",
        "tree_store::btree_cursor::InsertRun::rejects" => "rejects",
        "tree_store::btree_cursor::descend_to_position" => "descend",
        "tree_store::btree_cursor::entry_guards" => "entryGuards",
        "tree_store::btree_cursor::entry_ref" => "entryRef",
        "tree_store::btree_cursor::key_data" => "keyData",
        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::pop_leaf_entry" => "pop",
        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::splice_insert_run" => "splice",
        "tree_store::page_store::page_manager::PageAllocator::get_page" => "getPage",
        "tree_store::page_store::page_manager::PageAllocator::resolver" => "resolver",
        _ => panic!("unknown target {path} ({name})"),
    }
}

fn main() {
    project::run();
}
