// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Export the value and control operands of redb's read-only range methods.
//! Run on the source staged by stage_redb at c64caaa41b96 with nightly
//! 2026-05-31 and rustc-dev. Keep project.rs alongside this file.
//! Compile with --edition 2024 and -Lnative=<sysroot>/lib. From the
//! staged root, use these rustc arguments
//! and write standard output to ScanMir.lean.
//!
//! ```text
//! --sysroot <sysroot> --crate-type lib --crate-name redb --edition 2024
//! --target x86_64-unknown-linux-gnu -Cpanic=abort -Copt-level=0
//! -Cdebug-assertions=no -Coverflow-checks=yes -Zmir-preserve-ub
//! -Zmir-opt-level=0 -Zallow-features= --emit=metadata --out-dir=<out>
//! src/lib.rs
//! ```
//!
//! ScanRunSpec interprets the result, including calls between these bodies.
//! This fixture grants no authority to verify Rust memory safety.

#![feature(rustc_private)]
#![forbid(unsafe_code)]

mod project;

const MUTABLE: bool = false;
const MODULE: &str = "Scan";
const PRELUDE: &str = "ScanCodeSpec";
const ROOTS: usize = 5;
const INSTANCES: usize = 57;
const METHODS: usize = 50;
const LAYOUTS: usize = 20;

fn root(path: &str) -> bool {
    matches!(path, RANGE | NEXT | BACK)
}

const PEEKS: &[&str] = &[PEEK_NEXT, PEEK_PREV];
const PEEK_NEXT: &str = "tree_store::btree_cursor::Cursor::<K, V>::peek_next";
const PEEK_PREV: &str = "tree_store::btree_cursor::Cursor::<K, V>::peek_prev";
const RANGE: &str = "tree_store::btree::Btree::<K, V>::range_bounds";
const NEXT: &str =
    "<tree_store::btree_cursor_range::BtreeCursorRange<K, V> as core::iter::Iterator>::next";
const BACK: &str = "<tree_store::btree_cursor_range::BtreeCursorRange<K, V> as core::iter::DoubleEndedIterator>::next_back";

// Match resolved definitions. The compiler supplies generic arguments
// when traversing each edge, including closure environments and shims.
fn method(path: &str) -> Option<&'static str> {
    let tag = if let Some(name) =
        path.strip_prefix("tree_store::btree_cursor_range::BtreeCursorRange::<K, V>::")
    {
        match name {
            "from_bounds" => "fromBounds",
            "empty" => "empty",
            "close" => "close",
            "initialize_side" => "initSide",
            "prepare" => "prepare",
            "slot" => "slot",
            "slot_mut" => "slotMut",
            "opposite_slot" => "opposite",
            "active_cursor_mut" => "cursorMut",
            "cursors_have_remaining" => "remaining",
            "advance_cursor" => "advance",
            "entry_within_open_bound" => "within",
            "next_from" => "nextFrom",
            "next_from_inner" => "inner",
            _ => panic!("unexpected range method {path}"),
        }
    } else if let Some(name) = path.strip_prefix("tree_store::btree_cursor::Cursor::<K, V>::") {
        match name {
            "new" => "newCursor",
            "latch_errors" => "latch",
            "check_not_errored" => "check",
            "seek_to" => "seek",
            "seek_to::{closure#0}" => "seekBody",
            "seek_to::{closure#0}::{closure#0}"
            | "ensure_has_entry::{closure#0}"
            | "normalize_forward_gap::{closure#1}" => "fetch",
            "ensure_has_entry" => "ensure",
            "normalize_forward_gap" => "normalize",
            "normalize_forward_gap::{closure#0}" => "inLeaf",
            "next" => "forward",
            "prev" => "backward",
            "peek_next" => "peekNext",
            "peek_prev" => "peekPrev",
            "page_number" => "number",
            "position" => "position",
            "compare_position" => "compare",
            _ => panic!("unexpected cursor method {path}"),
        }
    } else {
        match path {
            RANGE => "rangeBounds",
            "tree_store::btree_iters::EntryGuard::<K, V>::key_bytes" => "keyBytes",
            "tree_store::btree_iters::EntryGuard::<K, V>::new" => "guard",
            NEXT => "next",
            BACK => "nextBack",
            "tree_store::btree::Btree::<K, V>::range_bounds::{closure#0}" => "pickRoot",
            "tree_store::btree_iters::bounds_are_empty" => "boundsEmpty",
            "tree_store::btree_cursor::Branch::adjacent_child" => "adjacent",
            "tree_store::btree_cursor::Branch::new" => "branch",
            "tree_store::btree_cursor::Direction::is_next" => "isNext",
            "tree_store::btree_cursor::lower_bound_entry" => "lowerEntry",
            "tree_store::btree_cursor::child_to_visit" => "child",
            "tree_store::btree_cursor::descend_to_position" => "descend",
            "tree_store::btree_cursor::move_to_adjacent_leaf" => "moveLeaf",
            "tree_store::btree_cursor::prepare_leaf" => "prepareLeaf",
            "tree_store::btree_cursor::entry" => "entry",
            "tree_store::btree_base::LeafAccessor::<'a>::entry_ranges" => "ranges",
            "tree_store::btree_cursor_range::Slot::<C>::active" => "active",
            "tree_store::btree_cursor_range::Slot::<C>::active_mut" => "activeMut",
            "tree_store::btree_cursor_range::Slot::<C>::is_uninitialized" => "pending",
            _ => return None,
        }
    };
    Some(tag)
}

fn primitive(path: &str, name: &str, key: &str) -> &'static str {
    if name == format!("<{key} as types::Key>::compare") {
        return "keyCmp";
    }
    if name == format!("<{key} as types::Value>::fixed_width") {
        return "width";
    }
    match path {
        "tree_store::page_store::page_manager::PageResolver::get_page" => "getPage",
        "<tree_store::page_store::page_manager::PageResolver as core::clone::Clone>::clone" => {
            "cloneResolver"
        }
        "<tree_store::page_store::base::PageImpl as core::clone::Clone>::clone" => "clonePage",
        "<tree_store::page_store::base::PageImpl as tree_store::page_store::base::Page>::get_page_number" => {
            "pageNo"
        }
        "<tree_store::page_store::base::PageImpl as tree_store::page_store::base::Page>::memory" => {
            "memory"
        }
        "<tree_store::page_store::base::PageNumber as core::cmp::PartialEq>::eq" => "pageEq",
        "tree_store::btree_base::BranchAccessor::<'b, T>::child_for_key"
            if name.ends_with(&format!("::<{key}>")) =>
        {
            "childForKey"
        }
        "tree_store::btree_base::BranchAccessor::<'b, T>::child_page" => "childPage",
        "tree_store::btree_base::BranchAccessor::<'b, T>::count_children" => "children",
        "tree_store::btree_base::BranchAccessor::<'b, T>::new" => "branchNew",
        "tree_store::btree_base::LeafAccessor::<'a>::key_start" => "keyStart",
        "tree_store::btree_base::LeafAccessor::<'a>::key_end" => "keyEnd",
        "tree_store::btree_base::LeafAccessor::<'a>::value_start" => "valueStart",
        "tree_store::btree_base::LeafAccessor::<'a>::value_end" => "valueEnd",
        "tree_store::btree_base::LeafAccessor::<'a>::new" => "leafNew",
        "tree_store::btree_base::LeafAccessor::<'a>::num_pairs" => "pairs",
        "tree_store::btree_base::LeafAccessor::<'a>::position"
            if name.ends_with(&format!("::<{key}>")) =>
        {
            "find"
        }
        "<core::ops::Range<Idx> as core::clone::Clone>::clone"
            if name == "<core::ops::Range<usize> as core::clone::Clone>::clone" =>
        {
            "cloneSpan"
        }
        "core::slice::index::<impl core::ops::Index<I> for [T]>::index"
            if name
                == "core::slice::index::<impl core::ops::Index<core::ops::Range<usize>> for [u8]>::index" =>
        {
            "slice"
        }
        "alloc::vec::Vec::<T, A>::clear" => "clear",
        "alloc::vec::Vec::<T, A>::len" => "len",
        "alloc::vec::Vec::<T, A>::push" => "push",
        "alloc::vec::Vec::<T, A>::truncate" => "truncate",
        "alloc::vec::Vec::<T>::new" => "newPath",
        "<alloc::vec::Vec<T, A> as core::ops::Deref>::deref" => "deref",
        "<alloc::vec::Vec<T, A> as core::ops::Index<I>>::index" => "index",
        "<alloc::vec::Vec<T, A> as core::ops::IndexMut<I>>::index_mut" => "indexMut",
        "core::ops::Bound::<T>::as_ref" => "boundRef",
        "core::ops::Bound::<T>::map" => "boundMap",
        "core::option::Option::<T>::as_mut" => "asMut",
        "core::option::Option::<T>::as_ref" => "asRef",
        "core::option::Option::<T>::expect" => "expect",
        "core::option::Option::<T>::is_none" => "noneTest",
        "core::option::Option::<T>::is_none_or" => "noneOr",
        "core::option::Option::<T>::is_some" => "someTest",
        "core::option::Option::<T>::map" => "mapRoot",
        "core::option::Option::<T>::unwrap" => "unwrap",
        "core::result::Result::<T, E>::is_err" => "errTest",
        "core::result::Result::<T, E>::map" => "mapSome",
        "<core::option::Option<T> as core::ops::Try>::branch" => "optBranch",
        "<core::result::Result<T, E> as core::ops::Try>::branch" => "resBranch",
        "<core::option::Option<T> as core::ops::FromResidual<core::option::Option<core::convert::Infallible>>>::from_residual" => {
            "optResidual"
        }
        "<core::result::Result<T, F> as core::ops::FromResidual<core::result::Result<core::convert::Infallible, E>>>::from_residual" => {
            "resResidual"
        }
        "core::bool::<impl bool>::then_some" => "thenSome",
        "core::cmp::Ordering::is_ge" => "ge",
        "core::cmp::Ordering::is_gt" => "gt",
        "core::cmp::Ordering::is_le" => "le",
        "core::cmp::Ordering::is_lt" => "lt",
        "core::cmp::impls::<impl core::cmp::Ord for usize>::cmp" => "indexCmp",
        "<core::cmp::Ordering as core::cmp::PartialEq>::eq" => "orderEq",
        "core::num::<impl usize>::checked_sub" => "checkedSub",
        "core::slice::<impl [T]>::iter" => "iter",
        "core::iter::Iterator::rev" => "rev",
        "core::iter::Iterator::zip" => "zip",
        "<I as core::iter::IntoIterator>::into_iter"
            if name
                == concat!(
                    "<core::iter::Rev<core::ops::Range<usize>>",
                    " as core::iter::IntoIterator>::into_iter"
                ) =>
        {
            "rangeIntoIter"
        }
        "<I as core::iter::IntoIterator>::into_iter"
            if name
                == concat!(
                    "<core::iter::Zip<core::slice::Iter<'_, tree_store::btree_cursor::Branch>, ",
                    "core::slice::Iter<'_, tree_store::btree_cursor::Branch>>",
                    " as core::iter::IntoIterator>::into_iter"
                ) =>
        {
            "zipIntoIter"
        }
        "<core::iter::Rev<I> as core::iter::Iterator>::next" => "revNext",
        "<core::iter::Zip<A, B> as core::iter::Iterator>::next" => "zipNext",
        // Even building diagnostics on a failed assertion has no success
        // rule. A proof must show every such block is unreachable.
        "core::panicking::assert_failed"
        | "core::panicking::panic"
        | "core::panicking::panic_fmt"
        | "core::fmt::Arguments::<'a>::from_str_nonconst"
        | "<T as alloc::string::ToString>::to_string" => "abort",
        _ => panic!("unknown target {path} ({name})"),
    }
}

fn main() {
    project::run();
}
