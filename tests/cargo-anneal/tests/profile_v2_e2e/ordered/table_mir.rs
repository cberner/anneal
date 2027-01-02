// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Compile the table wrappers and their closures at the pinned redb revision.
//! The main capture rejects the write transaction layout and escaping
//! closures. Keep this projection separate from the memory-safety unit.
//! Like scan_mir.rs, use the monomorphic value and control operands, not a
//! Rust shim or a hand-written version of the wrappers. ordered::projection
//! checks the exact output before it enters the specification.

#![feature(rustc_private)]
#![forbid(unsafe_code)]

extern crate rustc_abi;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;
extern crate rustc_target;

use std::collections::{BTreeMap, BTreeSet};

use rustc_hir::def::DefKind;
use rustc_middle::{
    mir,
    ty::{self, TyCtxt, TypeVisitableExt, TypingEnv},
};

mod entry_mir;
mod progress_mir;

// redb requires one shared late-bound lifetime for both predicate arguments.
fn predicate<'tcx>(tcx: TyCtxt<'tcx>, key: ty::Ty<'tcx>) -> ty::Ty<'tcx> {
    let (arg, vars) = if key == tcx.types.u64 {
        (key, ty::List::empty())
    } else {
        let bound = ty::BoundRegionKind::Anon;
        let region = ty::Region::new_bound(
            tcx,
            ty::INNERMOST,
            ty::BoundRegion { var: ty::BoundVar::ZERO, kind: bound },
        );
        let arg = ty::Ty::new_imm_ref(tcx, region, ty::Ty::new_slice(tcx, tcx.types.u8));
        (arg, tcx.mk_bound_variable_kinds(&[ty::BoundVariableKind::Region(bound)]))
    };
    let sig = tcx.mk_fn_sig(
        [arg, arg],
        tcx.types.bool,
        ty::FnSigKind::default().set_safety(rustc_hir::Safety::Safe),
    );
    ty::Ty::new_fn_ptr(tcx, ty::Binder::bind_with_vars(sig, vars))
}
fn methods<'tcx>(tcx: TyCtxt<'tcx>, key: ty::Ty<'tcx>) -> Vec<ty::Instance<'tcx>> {
    let named = |name: &str| {
        tcx.hir_crate_items(())
            .definitions()
            .map(|d| d.to_def_id())
            .find(|d| tcx.def_path_str(*d) == name)
            .unwrap_or_else(|| panic!("missing {name}"))
    };
    let args_for = |id, self_ty: ty::Ty<'tcx>, range: ty::Ty<'tcx>| {
        ty::GenericArgs::for_item(tcx, id, |param, _| match param.kind {
            ty::GenericParamDefKind::Lifetime => tcx.lifetimes.re_erased.into(),
            ty::GenericParamDefKind::Type { .. } => match param.name.as_str() {
                "F" => predicate(tcx, key).into(),
                "Self" => self_ty.into(),
                "impl KeyRange<K>" => range.into(),
                _ => key.into(),
            },
            _ => panic!("unexpected parameter"),
        })
    };
    let get_ty = |id| {
        tcx.normalize_erasing_regions(
            TypingEnv::fully_monomorphized(),
            tcx.type_of(id).instantiate(tcx, args_for(id, key, key)),
        )
    };
    let range =
        get_ty(tcx.parent(named("<core::ops::Range<KR> as key_range::KeyRange<K>>::key_bounds")));
    let pair = get_ty(tcx.parent(named(
        "<(core::ops::Bound<KR>, core::ops::Bound<KR>) as key_range::KeyRange<K>>::key_bounds",
    )));
    let full =
        get_ty(tcx.parent(named("<core::ops::RangeFull as key_range::KeyRange<K>>::key_bounds")));
    let mut pending = entry_mir::roots(tcx, key);
    let entry_roots = pending.len();
    // Visit the multimap roots last so existing call indices stay stable.
    for path in [
        "<multimap_table::MultimapTable<'_, K, V> as table::ReadableTableMetadata>::len",
        "<multimap_table::MultimapTable<'_, K, V> as multimap_table::ReadableMultimapTable<K, V>>::get",
        "<multimap_table::MultimapTable<'_, K, V> as multimap_table::ReadableMultimapTable<K, V>>::range",
        "<multimap_table::ReadOnlyMultimapTable<K, V> as table::ReadableTableMetadata>::len",
        "<multimap_table::ReadOnlyMultimapTable<K, V> as multimap_table::ReadableMultimapTable<K, V>>::get",
        "<multimap_table::ReadOnlyMultimapTable<K, V> as multimap_table::ReadableMultimapTable<K, V>>::range",
        "multimap_table::MultimapTable::<'txn, K, V>::insert",
        "multimap_table::MultimapTable::<'txn, K, V>::remove",
        "multimap_table::MultimapTable::<'txn, K, V>::remove_all",
        "multimap_table::MultimapTable::<'txn, K, V>::insert_inner",
        "multimap_table::MultimapTable::<'txn, K, V>::remove_inner",
        "multimap_table::ReadOnlyMultimapTable::<K, V>::get_owned",
        "multimap_table::ReadOnlyMultimapTable::<K, V>::range_owned",
    ] {
        let id = named(path);
        let mut push = |r| {
            let args = args_for(id, key, r);
            pending.push(
                ty::Instance::try_resolve(tcx, TypingEnv::fully_monomorphized(), id, args)
                    .unwrap()
                    .unwrap(),
            );
        };
        push(range);
        if path.ends_with("::range") || path.ends_with("::range_owned") {
            push(pair);
            push(full);
        }
    }
    for path in
        ["table::ReadableTableMetadata::is_empty", "multimap_table::ReadableMultimapTable::iter"]
    {
        let id = named(path);
        for owner in ["multimap_table::MultimapTable", "multimap_table::ReadOnlyMultimapTable"] {
            let args = args_for(id, get_ty(named(owner)), range);
            pending.push(
                ty::Instance::try_resolve(tcx, TypingEnv::fully_monomorphized(), id, args)
                    .unwrap()
                    .unwrap(),
            );
        }
    }
    // The progress roots follow the original table roots.
    for &(path, _) in progress_mir::ROOTS {
        let id = named(path);
        let args = args_for(id, key, range);
        let inst = ty::Instance::try_resolve(tcx, TypingEnv::fully_monomorphized(), id, args)
            .unwrap()
            .unwrap();
        assert_eq!(inst.def_id(), id);
        pending.push(inst);
    }
    for d in tcx.hir_crate_items(()).definitions() {
        if !matches!(tcx.def_kind(d), DefKind::AssocFn | DefKind::Fn) {
            continue;
        }
        let id = d.to_def_id();
        let path = tcx.def_path_str(id);
        let mut push = |owner, range| {
            let args = args_for(id, owner, range);
            let instance =
                ty::Instance::try_resolve(tcx, TypingEnv::fully_monomorphized(), id, args)
                    .unwrap()
                    .unwrap();
            assert_eq!(instance.def_id(), id);
            pending.push(instance);
        };
        if is_root(&path) || boundary(&path) {
            push(key, range);
            if path.ends_with("::range") || path.ends_with("::range_owned") {
                push(key, pair);
            }
            if path.ends_with("::range_owned") {
                push(key, full);
            }
        }
        if path == "table::ReadableTable::iter" || path == "table::ReadableTableMetadata::is_empty"
        {
            push(get_ty(named("table::Table")), range);
            push(get_ty(named("table::ReadOnlyTable")), range);
        }
    }
    assert_eq!(pending.len(), 66 + progress_mir::ROOTS.len() + entry_roots);
    pending
}
fn is_root(path: &str) -> bool {
    matches!(
        method(path, ""),
        Some("writeRange")
            | Some("writeLowerBound")
            | Some("writeUpperBound")
            | Some("readRange")
            | Some("readLowerBound")
            | Some("readUpperBound")
            | Some("writeGet")
            | Some("writeFirst")
            | Some("writeLast")
            | Some("writeLen")
            | Some("readGetOwned")
            | Some("readRangeInBounds")
            | Some("readRangeOwned")
            | Some("writeRangeInBounds")
            | Some("writePopFirst")
            | Some("writePopLast")
            | Some("writeInsert")
            | Some("writeRemove")
            | Some("borrowedNext")
            | Some("borrowedNextBack")
            | Some("ownedNext")
            | Some("ownedNextBack")
            | Some("cursorNext")
            | Some("cursorPrev")
            | Some("cursorPeekNext")
            | Some("cursorPeekPrev")
    )
}

// Different instantiations with the same definition can call different
// closures. Identify them by the compiler's closure DefId (not its span).
fn instance_role<'tcx>(
    tcx: TyCtxt<'tcx>,
    inst: ty::Instance<'tcx>,
    path: &str,
    name: &str,
) -> Option<&'static str> {
    if path == "tree_store::btree_cursor::RangeMut::<'a, K, V>::with_live_cursor" {
        let mut captures = inst.args.types().filter_map(|ty| match *ty.kind() {
            ty::Closure(id, _) => Some(tcx.def_path_str(id)),
            _ => None,
        });
        let capture = captures.next().unwrap();
        assert!(captures.next().is_none());
        return Some(match progress_mir::method(&capture) {
            Some("parkSplice") => "livePark",
            Some("finishLive") => "liveFlush",
            Some("finishParked") => "livePending",
            _ => panic!("unexpected live operation {capture}"),
        });
    }
    method(path, name)
}

fn method(path: &str, name: &str) -> Option<&'static str> {
    Some(match path {
        "<multimap_table::MultimapTable<'_, K, V> as table::ReadableTableMetadata>::len" => {
            "groupWriteLen"
        }
        "<multimap_table::MultimapTable<'_, K, V> as multimap_table::ReadableMultimapTable<K, V>>::get" => {
            "groupWriteGet"
        }
        "<multimap_table::MultimapTable<'_, K, V> as multimap_table::ReadableMultimapTable<K, V>>::range" => {
            if name.contains("RangeFull") {
                "groupWriteRangeAll"
            } else if name.contains("Bound<") {
                "groupWriteRangePair"
            } else {
                "groupWriteRange"
            }
        }
        "<multimap_table::ReadOnlyMultimapTable<K, V> as table::ReadableTableMetadata>::len" => {
            "groupReadLen"
        }
        "<multimap_table::ReadOnlyMultimapTable<K, V> as multimap_table::ReadableMultimapTable<K, V>>::get" => {
            "groupReadGet"
        }
        "<multimap_table::ReadOnlyMultimapTable<K, V> as multimap_table::ReadableMultimapTable<K, V>>::range" => {
            if name.contains("RangeFull") {
                "groupReadRangeAll"
            } else if name.contains("Bound<") {
                "groupReadRangePair"
            } else {
                "groupReadRange"
            }
        }
        "multimap_table::MultimapTable::<'txn, K, V>::insert" => "groupInsert",
        "multimap_table::MultimapTable::<'txn, K, V>::remove" => "groupRemove",
        "multimap_table::MultimapTable::<'txn, K, V>::remove_all" => "groupRemoveAll",
        "multimap_table::MultimapTable::<'txn, K, V>::insert_inner" => "groupInsertInner",
        "multimap_table::MultimapTable::<'txn, K, V>::remove_inner" => "groupRemoveInner",
        "multimap_table::MultimapTable::<'_, K, V>::range_in_bounds" => "groupWriteBounds",
        "multimap_table::ReadOnlyMultimapTable::<K, V>::get_inner" => "groupGetInner",
        "multimap_table::ReadOnlyMultimapTable::<K, V>::get_owned" => "groupGetOwned",
        "multimap_table::ReadOnlyMultimapTable::<K, V>::range_owned" => {
            if name.contains("RangeFull") {
                "groupRangeOwnedAll"
            } else if name.contains("Bound<") {
                "groupRangeOwnedPair"
            } else {
                "groupRangeOwned"
            }
        }
        "multimap_table::MultimapRange::<'_, K, V>::new" => "makeGroupRange",
        "multimap_table::OwnedMultimapRange::<K, V>::new" => "makeOwnedGroupRange",
        "multimap_table::ReadOnlyMultimapTable::<K, V>::range_in_bounds" => "groupReadBounds",
        "multimap_table::MultimapValue::<'a, V>::from_collection_free_on_drop" => "retireGroup",
        "multimap_table::MultimapValue::<'a, V>::new_subtree_free_on_drop" => "retireTree",
        "multimap_table::ReadableMultimapTable::iter" => {
            if name.contains("ReadOnlyMultimapTable<") { "groupReadIter" } else { "groupWriteIter" }
        }
        "table::ReadableTableMetadata::is_empty" if name.contains("ReadOnlyMultimapTable<") => {
            "groupReadEmpty"
        }
        "table::ReadableTableMetadata::is_empty" if name.contains("MultimapTable<") => {
            "groupWriteEmpty"
        }
        "table::ReadableTable::iter" => {
            if name.contains("ReadOnlyTable<") {
                "readIter"
            } else {
                "writeIter"
            }
        }
        "table::ReadableTableMetadata::is_empty" => {
            if name.contains("ReadOnlyTable<") {
                "readEmpty"
            } else {
                "writeEmpty"
            }
        }
        "<core::ops::Range<KR> as key_range::KeyRange<K>>::key_bounds" => "halfBounds",
        "<core::ops::RangeFull as key_range::KeyRange<K>>::key_bounds" => "fullBounds",
        "<table::OwnedRange<K, V> as core::iter::DoubleEndedIterator>::next_back" => {
            "ownedNextBack"
        }
        "<table::OwnedRange<K, V> as core::iter::DoubleEndedIterator>::next_back::{closure#0}" => {
            "ownedNextBackMap"
        }
        "<table::OwnedRange<K, V> as core::iter::DoubleEndedIterator>::next_back::{closure#0}::{closure#0}" => {
            "ownedNextBackPair"
        }
        "<table::OwnedRange<K, V> as core::iter::Iterator>::next" => "ownedNext",
        "<table::OwnedRange<K, V> as core::iter::Iterator>::next::{closure#0}" => "ownedNextMap",
        "<table::OwnedRange<K, V> as core::iter::Iterator>::next::{closure#0}::{closure#0}" => {
            "ownedNextPair"
        }
        "<table::Range<'_, K, V> as core::iter::DoubleEndedIterator>::next_back" => {
            "borrowedNextBack"
        }
        "<table::Range<'_, K, V> as core::iter::DoubleEndedIterator>::next_back::{closure#0}" => {
            "borrowedNextBackMap"
        }
        "<table::Range<'_, K, V> as core::iter::DoubleEndedIterator>::next_back::{closure#0}::{closure#0}" => {
            "borrowedNextBackPair"
        }
        "<table::Range<'a, K, V> as core::iter::Iterator>::next" => "borrowedNext",
        "<table::Range<'a, K, V> as core::iter::Iterator>::next::{closure#0}" => "borrowedNextMap",
        "<table::Range<'a, K, V> as core::iter::Iterator>::next::{closure#0}::{closure#0}" => {
            "borrowedNextPair"
        }
        "<table::ReadOnlyTable<K, V> as table::ReadableTable<K, V>>::lower_bound" => {
            "readLowerBound"
        }
        "<table::ReadOnlyTable<K, V> as table::ReadableTable<K, V>>::lower_bound::{closure#0}" => {
            "readLowerBoundMap"
        }
        "<table::ReadOnlyTable<K, V> as table::ReadableTable<K, V>>::range" => {
            if name.contains("RangeFull") {
                "readAll"
            } else if name.contains("Bound<") {
                "readPair"
            } else {
                "readRange"
            }
        }
        "<table::ReadOnlyTable<K, V> as table::ReadableTable<K, V>>::upper_bound" => {
            "readUpperBound"
        }
        "<table::ReadOnlyTable<K, V> as table::ReadableTable<K, V>>::upper_bound::{closure#0}" => {
            "readUpperBoundMap"
        }
        "<table::ReadOnlyTable<K, V> as table::ReadableTableMetadata>::len" => "readLen",
        "<table::Table<'_, K, V> as table::ReadableTable<K, V>>::first" => "writeFirst",
        "<table::Table<'_, K, V> as table::ReadableTable<K, V>>::get" => "writeGet",
        "<table::Table<'_, K, V> as table::ReadableTable<K, V>>::last" => "writeLast",
        "<table::Table<'_, K, V> as table::ReadableTable<K, V>>::lower_bound" => "writeLowerBound",
        "<table::Table<'_, K, V> as table::ReadableTable<K, V>>::lower_bound::{closure#0}" => {
            "writeLowerBoundMap"
        }
        "<table::Table<'_, K, V> as table::ReadableTable<K, V>>::range" => {
            if name.contains("RangeFull") {
                "writeAll"
            } else if name.contains("Bound<") {
                "writePair"
            } else {
                "writeRange"
            }
        }
        "<table::Table<'_, K, V> as table::ReadableTable<K, V>>::upper_bound" => "writeUpperBound",
        "<table::Table<'_, K, V> as table::ReadableTable<K, V>>::upper_bound::{closure#0}" => {
            "writeUpperBoundMap"
        }
        "<table::Table<'_, K, V> as table::ReadableTableMetadata>::len" => "writeLen",
        "table::Cursor::<'_, K, V>::new" => "makeCursor",
        "table::Cursor::<'a, K, V>::next" => "cursorNext",
        "table::Cursor::<'a, K, V>::peek_next" => "cursorPeekNext",
        "table::Cursor::<'a, K, V>::peek_prev" => "cursorPeekPrev",
        "table::Cursor::<'a, K, V>::prev" => "cursorPrev",
        "table::OwnedAccessGuard::<V>::new" => "makeOwnedAccessGuard",
        "table::OwnedRange::<K, V>::new" => "makeOwnedRange",
        "table::Range::<'_, K, V>::new" => "makeRange",
        "table::ReadOnlyTable::<K, V>::get_owned" => "readGetOwned",
        "table::ReadOnlyTable::<K, V>::get_owned::{closure#0}" => "readGetOwnedMap",
        "table::ReadOnlyTable::<K, V>::range_in_bounds" => "readRangeInBounds",
        "table::ReadOnlyTable::<K, V>::range_in_bounds::{closure#0}" => "readRangeInBoundsMap",
        "table::ReadOnlyTable::<K, V>::range_owned" => {
            if name.contains("RangeFull") {
                "readAllOwned"
            } else if name.contains("Bound<") {
                "readPairOwned"
            } else {
                "readRangeOwned"
            }
        }
        "table::Table::<'txn, K, V>::insert" => "writeInsert",
        "table::Table::<'txn, K, V>::pop_first" => "writePopFirst",
        "table::Table::<'txn, K, V>::pop_last" => "writePopLast",
        "table::Table::<'txn, K, V>::range_in_bounds" => "writeRangeInBounds",
        "table::Table::<'txn, K, V>::range_in_bounds::{closure#0}" => "writeRangeInBoundsMap",
        "table::Table::<'txn, K, V>::remove" => "writeRemove",
        "table::bound_to_bytes" => "packBound",
        "tree_store::btree::BtreeMut::<K, V>::cursor" => "mutCursor",
        "tree_store::btree::BtreeMut::<K, V>::first" => "mutFirst",
        "tree_store::btree::BtreeMut::<K, V>::get" => "mutGet",
        "tree_store::btree::BtreeMut::<K, V>::get_root" => "mutGetRoot",
        "tree_store::btree::BtreeMut::<K, V>::insert" => "mutInsert",
        "tree_store::btree::BtreeMut::<K, V>::last" => "mutLast",
        "tree_store::btree::BtreeMut::<K, V>::len" => "mutLen",
        "tree_store::btree::BtreeMut::<K, V>::pop_first" => "mutPopFirst",
        "tree_store::btree::BtreeMut::<K, V>::pop_first::{closure#0}" => "mutPopFirstMap",
        "tree_store::btree::BtreeMut::<K, V>::pop_last" => "mutPopLast",
        "tree_store::btree::BtreeMut::<K, V>::pop_last::{closure#0}" => "mutPopLastMap",
        "tree_store::btree::BtreeMut::<K, V>::range_bounds" => "mutRangeBounds",
        "tree_store::btree::BtreeMut::<K, V>::read_tree" => "mutReadTree",
        "tree_store::btree::BtreeMut::<K, V>::remove" => "mutRemove",
        "tree_store::btree_iters::EntryGuard::<K, V>::into_raw" => {
            if name.contains("DynamicCollection<") {
                "groupParts"
            } else if name.contains(", ()>") {
                "memberParts"
            } else {
                "entryParts"
            }
        }
        "<(core::ops::Bound<KR>, core::ops::Bound<KR>) as key_range::KeyRange<K>>::key_bounds" => {
            "pairBounds"
        }
        "tree_store::btree_iters::encode_bounds" => {
            if name.contains("RangeFull") {
                "encodeFull"
            } else if name.contains("Bound<") {
                "encodePair"
            } else {
                "encodeHalf"
            }
        }
        "tree_store::btree_iters::encode_bounds::{closure#0}" => {
            if name.contains("RangeFull") {
                "fullKey"
            } else if name.contains("Bound<") {
                "pairKey"
            } else {
                "halfKey"
            }
        }
        "tree_store::btree_cursor::BtreeCursor::<K, V>::seek_lower_bound" => "btLower",
        "tree_store::btree_cursor::BtreeCursor::<K, V>::seek_upper_bound" => "btUpper",
        "tree_store::btree_cursor::BtreeCursor::<K, V>::new" => "btNew",
        "tree_store::btree_cursor::BtreeCursor::<K, V>::new::{closure#0}" => "btOpen",
        "tree_store::btree_cursor::BtreeCursor::<K, V>::next" => "btNext",
        "tree_store::btree_cursor::BtreeCursor::<K, V>::prev" => "btPrev",
        "tree_store::btree_cursor::BtreeCursor::<K, V>::peek_next" => "btPeekNext",
        "tree_store::btree_cursor::BtreeCursor::<K, V>::peek_prev" => "btPeekPrev",
        "tree_store::btree_cursor::Position::<'a>::from_lower_bound" => "fromLower",
        "tree_store::btree_cursor::Position::<'a>::from_upper_bound" => "fromUpper",
        "tree_store::btree::Btree::<K, V>::cursor" => "openCursor",
        "tree_store::btree_cursor::entry_guards" => "entryGuards",
        "tree_store::btree_base::check_entry_lengths" => "checkLengths",
        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::pop_leaf_entry" => "popLeaf",
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::remove_next" => "cutNext",
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::remove_prev" => "cutPrev",
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::remove_leaf_entry" => "removeLeaf",
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::seek_to" => "seekTo",
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::ensure_has_entry" => "ensureRow",
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::new" => "startMut",
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::mutate_helper" => "editCursor",
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::with_state" => "newState",
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::check_not_poisoned" => "clean",
        "tree_store::btree_cursor::CursorPosition::has_entry" => "hasEntry",
        "tree_store::btree_cursor::Branch::into_parts" => "intoParts",
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::seek_to::{closure#0}" => "seekFetch",
        _ => return progress_mir::method(path).or_else(|| entry_mir::method(path)),
    })
}
// These calls have their own executions and state transitions. Preserve
// the resolved target on the caller, as for the scan and update services.
fn boundary(path: &str) -> bool {
    matches!(
        method(path, ""),
        Some("checkLengths")
            | Some("cutNext")
            | Some("cutPrev")
            | Some("ensureRow")
            | Some("hasEntry")
            | Some("intoParts")
            | Some("popLeaf")
            | Some("seekTo")
            | Some("startMut")
    )
}

// An inner edit may run a loop. Check its trace separately from the
// panic guard. Keep BtreeMut<K, &DynamicCollection<V>> and BtreeMut<V, ()>
// calls as services. Neither has the ordinary K,V layout.
fn multi_service(caller: &str, path: &str) -> Option<&'static str> {
    if !caller.starts_with("group") {
        return None;
    }
    Some(match path {
        "multimap_table::MultimapTable::<'txn, K, V>::insert_inner" => "groupInsertInner",
        "multimap_table::MultimapTable::<'txn, K, V>::remove_inner" => "groupRemoveInner",
        "tree_store::btree::BtreeMut::<K, V>::get" => "groupGet",
        "tree_store::btree::BtreeMut::<K, V>::insert" => "groupPut",
        "tree_store::btree::BtreeMut::<K, V>::remove" => "groupErase",
        "tree_store::btree::BtreeMut::<K, V>::get_root" => "memberRoot",
        "tree_store::btree::BtreeMut::<K, V>::range_bounds" => "groupRange",
        _ => return None,
    })
}

fn service(path: &str) -> &'static str {
    match path {
        "<T as core::borrow::Borrow<T>>::borrow" => "borrow",
        "<alloc::sync::Arc<T, A> as core::clone::Clone>::clone" => "cloneTx",
        "<alloc::sync::Arc<T, A> as core::ops::Deref>::deref" => "deref",
        "<core::result::Result<T, E> as core::ops::Try>::branch" => "branch",
        "<core::result::Result<T, F> as core::ops::FromResidual<core::result::Result<core::convert::Infallible, E>>>::from_residual" => {
            "residual"
        }
        "<tree_store::btree_cursor_range::BtreeCursorRange<K, V> as core::iter::DoubleEndedIterator>::next_back" => {
            "back"
        }
        "<tree_store::btree_cursor_range::BtreeCursorRange<K, V> as core::iter::Iterator>::next" => {
            "front"
        }
        "<tree_store::page_store::base::PageImpl as core::clone::Clone>::clone" => "clonePage",
        "<tree_store::page_store::base::ScopedBorrow<'a> as core::default::Default>::default" => {
            "lifetime"
        }
        "<&[u8] as types::Value>::as_bytes" | "<u64 as types::Value>::as_bytes" => "encode",
        "alloc::slice::<impl [T]>::to_vec" => "toVec",
        "alloc::vec::Vec::<T, A>::as_slice" => "slice",
        "<&T as core::convert::AsRef<U>>::as_ref"
        | "core::array::<impl core::convert::AsRef<[T]> for [T; N]>::as_ref" => "arrayRef",
        "core::ops::Bound::<T>::as_ref" => "boundRef",
        "core::ops::Bound::<T>::map" => "mapBound",
        "core::option::Option::<T>::map" => "mapOption",
        "core::result::Result::<T, E>::and_then" => "bindResult",
        "core::result::Result::<T, E>::map" => "mapResult",
        "core::slice::<impl [T]>::len" => "length",
        "transactions::WriteTransaction::transaction_guard" => "transaction",
        "tree_store::btree::Btree::<K, V>::first" => "first",
        "tree_store::btree::Btree::<K, V>::get" => "get",
        "tree_store::btree::Btree::<K, V>::last" => "last",
        "tree_store::btree::Btree::<K, V>::len" => "len",
        "tree_store::btree::Btree::<K, V>::new" => "fresh",
        "tree_store::btree::Btree::<K, V>::range_bounds" => "range",
        "tree_store::btree::merge_freed_pages" => "merge",
        "tree_store::btree_base::AccessGuard::<'a, V>::with_page" => "guard",
        "tree_store::btree_base::check_entry_lengths" => "validate",
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::new" => "newMut",
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::remove_next" => "removeNext",
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::remove_prev" => "removePrev",
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::seek_to" => "seek",
        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::delete" => "delete",
        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::insert" => "insert",
        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::new" => "newEdit",
        "tree_store::page_store::page_manager::PageAllocator::resolver" => "resolver",
        "<(core::ops::Bound<T>, core::ops::Bound<T>) as core::ops::RangeBounds<T>>::start_bound" => {
            "pairStart"
        }
        "<(core::ops::Bound<T>, core::ops::Bound<T>) as core::ops::RangeBounds<T>>::end_bound" => {
            "pairEnd"
        }
        "<core::ops::Range<T> as core::ops::RangeBounds<T>>::start_bound" => "halfStart",
        "<core::ops::Range<T> as core::ops::RangeBounds<T>>::end_bound" => "halfEnd",
        "<tree_store::page_store::page_manager::PageResolver as core::clone::Clone>::clone" => {
            "cloneResolver"
        }
        "tree_store::btree_cursor::Cursor::<K, V>::new" => "newCursor",
        "tree_store::btree_cursor::Cursor::<K, V>::next" => "stepNext",
        "tree_store::btree_cursor::Cursor::<K, V>::prev" => "stepPrev",
        "tree_store::btree_cursor::Cursor::<K, V>::peek_next" => "peekNext",
        "tree_store::btree_cursor::Cursor::<K, V>::peek_prev" => "peekPrev",
        "tree_store::btree_cursor::Cursor::<K, V>::seek_to" => "position",
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::advance_past_closed_leaf" => {
            "adjacent"
        }
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::check_pending_removals" => "pending",
        "tree_store::btree_cursor::CursorMut::<'a, 'b, K, V>::ensure_has_entry" => "ensureRow",
        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::apply_child_deletion_result" => {
            "repair"
        }
        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::finish_deletion" => "commitEdit",
        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::delete_leaf_at_position" => {
            "eraseSlot"
        }
        "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::pop_leaf_entry" => "popLeaf",
        "tree_store::btree_cursor::CursorPosition::has_entry" => "hasEntry",
        "tree_store::btree_cursor::descend_to_position" => "descend",
        "tree_store::page_store::page_manager::PageAllocator::get_page" => "getPage",
        "tree_store::btree_base::check_fixed_width" => "width",
        "core::panicking::panic" => "abort",
        "core::option::Option::<T>::as_ref" => "optionRef",
        "core::option::Option::<T>::expect" => "expect",
        "core::option::Option::<T>::is_none" => "isNone",
        "core::option::Option::<T>::take" => "take",
        "core::iter::Iterator::rev" => "rev",
        "core::iter::Iterator::map" => "mapParts",
        "core::iter::Iterator::collect" => "collect",
        "alloc::vec::Vec::<T>::new" => "makePath",
        "alloc::vec::Vec::<T, A>::is_empty" => "vecEmpty",
        "<I as core::iter::IntoIterator>::into_iter" => "intoIter",
        "<alloc::vec::Vec<T, A> as core::iter::IntoIterator>::into_iter" => "intoIter",
        "<core::iter::Rev<I> as core::iter::Iterator>::next" => "revNext",
        "<tree_store::btree_cursor::CursorState as core::default::Default>::default" => "initial",
        "<() as types::Value>::as_bytes" => "unitBytes",
        "<[T] as core::convert::AsRef<[T]>>::as_ref" => "arrayRef",
        "<alloc::vec::Vec<T, A> as core::ops::DerefMut>::deref_mut" => "vecMut",
        "<tree_store::btree_iters::AllPageNumbersBtreeIter as core::iter::Iterator>::next" => {
            "allNext"
        }
        "<tree_store::page_store::base::PageMut<'_> as tree_store::page_store::base::Page>::get_page_number" => {
            "mutNumber"
        }
        "alloc::vec::from_elem" => "zeros",
        "core::convert::num::ptr_try_from_impls::<impl core::convert::TryFrom<usize> for u16>::try_from" => {
            "shortCount"
        }
        "core::panicking::assert_failed" => "abort",
        "core::result::Result::<T, E>::is_ok" => "isOk",
        "core::slice::<impl [T]>::copy_from_slice" => "copyLeaf",
        "core::slice::index::<impl core::ops::IndexMut<I> for [T]>::index_mut" => "sliceMut",
        "tree_store::btree::BtreeMut::<K, V>::new" => "memberTree",
        "tree_store::btree_base::BtreeHeader::new" => "memberHeader",
        "tree_store::btree_iters::AllPageNumbersBtreeIter::new" => "allPages",
        "tree_store::page_store::base::PageMut::<'_>::memory_mut" => "pageMut",
        "tree_store::btree_base::RawLeafBuilder::<'a>::append" => "appendKey",
        "tree_store::btree_base::RawLeafBuilder::<'a>::new" => "leafBuilder",
        "tree_store::btree_base::RawLeafBuilder::<'a>::required_bytes" => "requiredBytes",
        "tree_store::btree_base::LeafAccessor::<'a>::position" => "leafPosition",
        "tree_store::btree_base::LeafAccessor::<'a>::find_key" => "findKey",
        "tree_store::btree_base::LeafAccessor::<'a>::length_of_keys" => "keyLength",
        "tree_store::btree_base::LeafAccessor::<'a>::total_length" => "leafLength",
        "tree_store::multimap_btree::DynamicCollection::<V>::new" => "wrapGroup",
        "tree_store::multimap_btree::DynamicCollection::<V>::as_inline" => "asInline",
        "tree_store::multimap_btree::DynamicCollection::<V>::make_inline_data" => "makeInline",
        "tree_store::multimap_btree::DynamicCollection::<V>::make_subtree_data" => "makeSubtree",
        "tree_store::page_store::page_manager::PageAllocator::allocate" => "grantPage",
        "tree_store::page_store::page_manager::PageAllocator::conditional_free" => "freeMember",
        "tree_store::page_store::page_manager::PageAllocator::get_page_size" => "pageSize",
        _ => progress_mir::service(path),
    }
}
fn check_layout<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>, checked: &mut BTreeSet<String>) {
    let ty::Adt(adt, _) = *ty.peel_refs().kind() else { return };
    let path = tcx.def_path_str(adt.did());
    if checked.contains(&path) {
        return;
    }
    let (variants, names): (bool, &[&str]) = match path.as_str() {
        "tree_store::btree_cursor::BtreeCursor" => (false, &["inner"]),
        "tree_store::btree::Btree" => (
            false,
            &[
                "mem",
                "transaction_guard",
                "cached_root",
                "root",
                "hint",
                "_key_type",
                "_value_type",
            ],
        ),
        "tree_store::btree_base::BtreeHeader" => (false, &["root", "checksum", "length"]),
        "multimap_table::MultimapTable" => (
            false,
            &[
                "name",
                "num_values",
                "transaction",
                "freed_pages",
                "allocated_pages",
                "tree",
                "page_allocator",
                "_value_type",
            ],
        ),
        "multimap_table::ReadOnlyMultimapTable" => {
            (false, &["name", "tree", "num_values", "mem", "transaction_guard", "_value_type"])
        }
        "table::Table" => (false, &["name", "transaction", "tree"]),
        "table::Entry" => (true, &["Occupied", "Vacant"]),
        "table::OccupiedEntry" | "table::VacantEntry" => (false, &["tree", "key"]),
        "table::ReadOnlyTable" => (false, &["name", "tree", "transaction_guard"]),
        "table::OwnedAccessGuard" => (false, &["inner", "_transaction_guard"]),
        "table::Range" | "table::Cursor" => (false, &["inner", "_transaction_guard", "_lifetime"]),
        "table::OwnedRange" => (false, &["inner", "transaction_guard"]),
        "tree_store::btree::BtreeMut" => (
            false,
            &[
                "page_allocator",
                "transaction_guard",
                "root",
                "freed_pages",
                "local_freed",
                "allocated_pages",
                "_key_type",
                "_value_type",
            ],
        ),
        "tree_store::page_store::base::PageHint" => (true, &["None", "Clean", "NoReuse"]),
        "tree_store::btree_cursor::Position" => (true, &["Start", "End", "Before", "After"]),
        "tree_store::btree_iters::EntryGuard" => {
            (false, &["page", "key_range", "value_range", "_key_type", "_value_type"])
        }
        "core::ops::Range" => (false, &["start", "end"]),
        "core::ops::Bound" => (true, &["Included", "Excluded", "Unbounded"]),
        "core::option::Option" => (true, &["None", "Some"]),
        "core::result::Result" => (true, &["Ok", "Err"]),
        "core::ops::ControlFlow" => (true, &["Continue", "Break"]),
        "tree_store::btree_cursor::CursorMut" => (
            false,
            &[
                "root",
                "page_allocator",
                "freed",
                "allocated",
                "state",
                "_key_type",
                "_value_type",
                "_lifetime",
            ],
        ),
        "tree_store::btree_cursor::CursorState" => (
            false,
            &[
                "position",
                "removed_indexes",
                "detached_guards",
                "poisoned",
                "leaf_run_rewrite",
                "insert_run",
            ],
        ),
        "tree_store::btree_cursor::CursorPosition" => (false, &["path", "leaf"]),
        "tree_store::btree_cursor::Branch" => (false, &["page", "child_index"]),
        "tree_store::btree_cursor::Leaf" => (false, &["page", "position", "len"]),
        "tree_store::btree_cursor::Direction" => (true, &["Next", "Previous"]),
        "tree_store::btree_mutator::MutateHelper" => (
            false,
            &[
                "root",
                "page_allocator",
                "freed",
                "allocated",
                "_key_type",
                "_value_type",
                "_lifetime",
            ],
        ),
        "tree_store::extract_if::BtreeExtractIf" => {
            (false, &["range", "predicate", "predicate_running", "state", "close_failed"])
        }
        "tree_store::extract_if::ExtractState" => (true, &["Running", "Closed", "Errored"]),
        "tree_store::btree_cursor::EntryRef" => {
            (false, &["page", "key_range", "value_range", "_key_type", "_value_type"])
        }
        "tree_store::btree_cursor::RangeMut" => {
            (false, &["tree", "front", "back", "settled", "poisoned"])
        }
        "tree_store::page_store::base::PageImpl" => (false, &["mem", "page_number"]),
        "tree_store::btree_base::AccessGuard" => {
            (false, &["page", "offset", "len", "on_drop", "_value_type"])
        }
        "tree_store::btree_base::AccessGuardMut" => (false, &["entry", "tree", "key_width"]),
        "tree_store::btree_base::MutEntry" => (true, &["Leaf", "Detached"]),
        "tree_store::btree_base::AccessGuardMutInPlace" => {
            (false, &["page", "offset", "len", "_value_type"])
        }
        "error::StorageError" => (
            true,
            &[
                "Corrupted",
                "ValueTooLarge",
                "Backend",
                "Unsupported",
                "PreviousIo",
                "DatabaseClosed",
                "LockPoisoned",
            ],
        ),
        "tree_store::btree_cursor::BtreeCursorMut" => (false, &["tree", "state", "pending_reseek"]),
        "tree_store::btree_cursor::LeafCloseOutcome" => {
            (true, &["Unchanged", "Flushed", "AbsorbedIntoRun"])
        }
        "tree_store::btree_cursor::LeafRunRewrite" => {
            (false, &["parent_page", "direction", "replaced_children", "entries", "removed_pairs"])
        }
        "table::CursorMut" => (false, &["inner", "transaction", "errored", "closed"]),
        "table::ExtractIf" => (false, &["inner", "poison_target"]),
        "table::PanicGuard" => (false, &["transaction", "disarmed"]),
        "multimap_table::OwnedMultimapRange" => (false, &["inner", "transaction_guard"]),
        "multimap_table::MultimapRange" => {
            (false, &["inner", "mem", "transaction_guard", "_key_type", "_value_type", "_lifetime"])
        }
        "multimap_table::MultimapValue" => (
            false,
            &[
                "inner",
                "remaining",
                "freed_pages",
                "allocated_pages",
                "free_on_drop",
                "_transaction_guard",
                "page_allocator",
                "_value_type",
            ],
        ),
        "multimap_table::OwnedMultimapValue" => (false, &["inner", "transaction_guard"]),
        "multimap_table::ValueIterState" => (true, &["Subtree", "InlineLeaf"]),
        "multimap_table::LeafKeyIter" => (
            false,
            &[
                "_inline_collection",
                "page_data",
                "inline_range",
                "fixed_key_size",
                "fixed_value_size",
                "start_entry",
                "end_entry",
            ],
        ),
        "tree_store::btree_cursor::CursorTree" => (
            false,
            &[
                "root",
                "page_allocator",
                "allocated",
                "master_free_list",
                "freed",
                "_key_type",
                "_value_type",
            ],
        ),
        "tree_store::btree_cursor::ParkedBatch" => {
            (false, &["bound", "leaf_bytes", "removed_indexes"])
        }
        "tree_store::btree_cursor::EndState" => (true, &["Parked", "Pending", "Live"]),
        "tree_store::multimap_btree::DynamicCollectionType" => (true, &["Inline", "SubtreeV2"]),
        "core::ops::RangeFull" => (false, &[]),
        "tree_store::btree_base::EntryAccessor" => (false, &["key", "value"]),
        "tree_store::btree_base::LeafAccessor" => {
            (false, &["page", "fixed_key_size", "fixed_value_size", "num_pairs"])
        }
        "tree_store::btree_cursor::InsertRun" => {
            (false, &["direction", "opening_next_key", "previous_key", "entries", "inserted_pairs"])
        }
        "tree_store::btree_cursor::RunDirection" => (true, &["Ascending", "Descending"]),
        "tree_store::btree_base::OwnedEntryBuffer" => (false, &["pairs", "data"]),
        _ => return,
    };
    if variants {
        assert!(adt.is_enum());
        assert_eq!(adt.variants().len(), names.len());
        for (i, variant) in adt.variants().iter_enumerated() {
            assert_eq!(variant.name.as_str(), names[i.as_usize()], "{path}");
            let bits = u128::from(i.as_u32());
            assert_eq!(adt.discriminant_for_variant(tcx, i).val, bits, "{path}");
        }
    } else {
        assert!(adt.is_struct());
        let fields = &adt.non_enum_variant().fields;
        assert_eq!(fields.len(), names.len());
        for (f, name) in fields.iter().zip(names) {
            assert_eq!(f.name.as_str(), *name, "{path}");
        }
    }
    checked.insert(path);
}

fn list(xs: impl Iterator<Item = String>) -> String {
    format!("[{}]", xs.collect::<Vec<_>>().join(", "))
}

// No source text can become an identifier or expression in the witness.
fn literal(s: &str) -> String {
    assert!(s.bytes().all(|b| b == b' ' || (b.is_ascii_graphic() && !matches!(b, b'"' | b'\\'))));
    format!("\"{s}\"")
}

fn place(p: mir::Place<'_>) -> String {
    let parts = list(p.projection.iter().map(|elem| match elem {
        mir::ProjectionElem::Index(i) => format!(".index {}", i.as_u32()),
        mir::ProjectionElem::Deref => ".deref".into(),
        mir::ProjectionElem::Field(f, _) => format!(".field {}", f.as_u32()),
        mir::ProjectionElem::Downcast(_, v) => format!(".variant {}", v.as_u32()),
        _ => panic!("unknown projection {p:?}"),
    }));
    format!("⟨{}, {parts}⟩", p.local.as_u32())
}

fn arg<'tcx>(tcx: TyCtxt<'tcx>, op: &mir::Operand<'tcx>) -> String {
    let env = TypingEnv::fully_monomorphized();
    match op {
        mir::Operand::Copy(p) => format!(".copy {}", place(*p)),
        mir::Operand::Move(p) => format!(".move {}", place(*p)),
        mir::Operand::Constant(c) if c.const_.ty().is_unit() => ".unit".into(),
        mir::Operand::Constant(c) => match *c.const_.ty().kind() {
            // The two signed leaf indexes are encoded with a 2^63 bias.
            // Encode an initial zero as an index and a unit delta in
            // checked addition/subtraction as a displacement.
            ty::Int(ty::IntTy::Isize) => {
                match c.const_.try_eval_scalar_int(tcx, env).unwrap().to_bits_unchecked() {
                    0 => format!(".bits {}", 1u64 << 63),
                    1 => ".bits 1".into(),
                    n => panic!("unexpected signed literal {n}"),
                }
            }
            ty::Ref(_, t, _) if t.is_unit() => ".unit".into(),
            ty::Bool
            | ty::Uint(ty::UintTy::Usize | ty::UintTy::U64 | ty::UintTy::U8 | ty::UintTy::U128) => {
                let n = c.const_.try_eval_scalar_int(tcx, env).unwrap();
                format!(".bits {}", n.to_bits_unchecked())
            }
            ty::FnDef(id, _)
                if matches!(
                    tcx.def_path_str(id).as_str(),
                    "tree_store::btree_cursor::entry_guards" | "alloc::vec::Vec::<T, A>::as_slice"
                ) =>
            {
                ".unit".into()
            }
            ty::Ref(_, t, _) if t.is_str() => ".text".into(),
            ty::FnDef(id, _)
                if tcx.def_path_str(id) == "tree_store::btree_cursor::Branch::into_parts" =>
            {
                ".someFn".into()
            }
            t => panic!("unexpected constant {t:?}"),
        },
        _ => panic!("unexpected operand {op:?}"),
    }
}

fn expression<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    rv: &mir::Rvalue<'tcx>,
    pending: &mut Vec<ty::Instance<'tcx>>,
) -> String {
    use mir::Rvalue::*;
    match rv {
        // Constants such as `&ExtractState::Running` are promoted. Read the
        // variant from its actual initializer, not its promotion index.
        Use(mir::Operand::Constant(c), _) if matches!(c.const_.ty().kind(),ty::Ref(_, t, _) if t.is_adt()) =>
        {
            let mir::Const::Unevaluated(uc, _) = c.const_ else {
                panic!("unexpected promoted {c:?}")
            };
            let promoted = &tcx.promoted_mir(uc.def)[uc.promoted.unwrap()];
            assert_eq!(promoted.basic_blocks.len(), 1);
            let bb = &promoted.basic_blocks[mir::START_BLOCK];
            assert!(matches!(bb.terminator().kind, mir::TerminatorKind::Return));
            assert_eq!(bb.statements.len(), 2);
            let mir::StatementKind::Assign(init) = &bb.statements[0].kind else { panic!() };
            let mir::StatementKind::Assign(ret) = &bb.statements[1].kind else { panic!() };
            assert_eq!(ret.0.as_local(), Some(mir::RETURN_PLACE));
            let Ref(_, mir::BorrowKind::Shared, from) = ret.1 else { panic!() };
            assert_eq!(init.0, from);
            let Aggregate(kind, fields) = &init.1 else { panic!() };
            let mir::AggregateKind::Adt(id, _, _, _, None) = &**kind else { panic!() };
            assert!(fields.is_empty());
            assert!(tcx.adt_def(*id).is_enum() || tcx.def_path_str(*id) == "core::ops::RangeFull");
            expression(tcx, promoted, &init.1, pending)
        }
        Use(op, retag) => format!(".use ({}) {}", arg(tcx, op), retag.yes()),
        Ref(_, kind, p) => {
            let mutable = match kind {
                mir::BorrowKind::Shared => false,
                mir::BorrowKind::Mut { .. } => true,
                _ => panic!("unexpected borrow {kind:?}"),
            };
            format!(".borrow {} {mutable}", place(*p))
        }
        // rustc exposes Box<InsertRun>'s data pointer when it moves out
        // fields. Preserve that exact source place. The behavioral model
        // requires the live box, not an arbitrary pointer bit-pattern.
        Cast(mir::CastKind::Transmute, op @ mir::Operand::Copy(_), to) => {
            let ty::RawPtr(target, mir::Mutability::Not) = *to.kind() else {
                panic!("unexpected cast {rv:?}")
            };
            assert_eq!(
                tcx.def_path_str(target.ty_adt_def().unwrap().did()),
                "tree_store::btree_cursor::InsertRun"
            );
            let ty::Adt(adt, ga) = *op.ty(&body.local_decls, tcx).kind() else { panic!() };
            assert_eq!(tcx.def_path_str(adt.did()), "core::ptr::NonNull");
            assert_eq!(ga.type_at(0), target);
            format!(".use ({}) false", arg(tcx, op))
        }
        Cast(
            mir::CastKind::PointerCoercion(ty::adjustment::PointerCoercion::ReifyFnPointer(_), _),
            mir::Operand::Constant(c),
            to,
        ) => {
            assert!(matches!(to.kind(), ty::FnPtr(..)));
            let ty::FnDef(id, ga) = *c.const_.ty().kind() else { panic!("unexpected function") };
            let path = tcx.def_path_str(id);
            let tag = match progress_mir::method(&path) {
                Some("extractStep") => 0,
                Some("extractBack") => 1,
                _ => panic!("unexpected reification {path}"),
            };
            pending.push(ty::Instance::new_raw(id, ga));
            format!(".aggregate (some {tag}) []")
        }
        Cast(
            mir::CastKind::PointerCoercion(ty::adjustment::PointerCoercion::Unsize, _),
            op,
            to,
        ) => {
            // The detached entry concatenates a two-element array of
            // slices. In the projection the array already carries its length.
            let ty::Ref(_, slice, mir::Mutability::Not) = *to.kind() else {
                panic!("unexpected unsizing target {to:?}")
            };
            let from = op.ty(&body.local_decls, tcx);
            let ty::Ref(_, array, mir::Mutability::Not) = *from.kind() else {
                panic!("unexpected unsizing source {from:?}")
            };
            let ty::Array(item, count) = *array.kind() else {
                panic!("unexpected unsizing source {from:?}")
            };
            assert_eq!(count.try_to_target_usize(tcx), Some(2));
            assert!(matches!(*slice.kind(), ty::Slice(of) if of == item));
            assert!(matches!(*item.kind(), ty::Ref(_, el, mir::Mutability::Not)
                if matches!(*el.kind(), ty::Slice(u8) if u8 == tcx.types.u8)));
            format!(".use ({}) false", arg(tcx, op))
        }
        // On the pinned target the pair count cast preserves all bits.
        Cast(mir::CastKind::IntToInt, op, to)
            if op.ty(&body.local_decls, tcx) == tcx.types.usize && *to == tcx.types.u64 =>
        {
            format!(".use ({}) false", arg(tcx, op))
        }
        UnaryOp(mir::UnOp::PtrMetadata, op) => {
            assert!(op.ty(&body.local_decls, tcx).peel_refs().is_slice());
            format!(".len ({})", arg(tcx, op))
        }
        Discriminant(p) => format!(".discr {}", place(*p)),
        UnaryOp(mir::UnOp::Not, op) => {
            assert!(op.ty(&body.local_decls, tcx).is_bool());
            format!(".binary .ne ({}) (.bits 1)", arg(tcx, op))
        }
        BinaryOp(op, pair) => {
            let name = match op {
                mir::BinOp::Div => {
                    assert_eq!(pair.0.ty(&body.local_decls, tcx), tcx.types.usize);
                    assert_eq!(arg(tcx, &pair.1), ".bits 2");
                    "div"
                }
                mir::BinOp::Ne => "ne",
                mir::BinOp::Eq => "eq",
                mir::BinOp::Gt => "gt",
                mir::BinOp::Lt => "lt",
                mir::BinOp::AddWithOverflow => "add",
                mir::BinOp::SubWithOverflow => "sub",
                _ => panic!("unexpected op {op:?}"),
            };
            format!(".binary .{name} ({}) ({})", arg(tcx, &pair.0), arg(tcx, &pair.1))
        }
        Aggregate(kind, fields) => {
            let args = list(fields.iter().map(|op| arg(tcx, op)));
            let tag = match &**kind {
                mir::AggregateKind::Array(t) => {
                    assert_eq!(fields.len(), 2);
                    assert!(
                        t.ty_adt_def().is_some_and(|adt| tcx.def_path_str(adt.did())
                            == "tree_store::btree_cursor::Direction")
                            || matches!(t.kind(), ty::Ref(_, el, m)
                            if *m == mir::Mutability::Not && el.is_slice()
                                && el.sequence_element_type(tcx) == tcx.types.u8)
                    );
                    "none".to_owned()
                }
                mir::AggregateKind::Tuple => "none".to_owned(),
                mir::AggregateKind::Closure(id, ga) => {
                    // A map site resolves its one statically typed closure.
                    // Carry the actual captures, in the compiler's field order.
                    pending.push(ty::Instance::new_raw(*id, ga));
                    "none".to_owned()
                }
                mir::AggregateKind::Adt(id, v, _, _, None) => {
                    let adt = tcx.adt_def(*id);
                    if adt.is_enum() {
                        let discr = adt.discriminant_for_variant(tcx, *v);
                        assert_eq!(discr.val, u128::from(v.as_u32()));
                        format!("(some {})", v.as_u32())
                    } else {
                        assert!(adt.is_struct());
                        "none".to_owned()
                    }
                }
                _ => panic!("unexpected aggregate {kind:?}"),
            };
            format!(".aggregate {tag} {args}")
        }
        _ => panic!("unexpected expression {rv:?}"),
    }
}

fn statement<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    stmt: &mir::Statement<'tcx>,
    pending: &mut Vec<ty::Instance<'tcx>>,
) -> String {
    match &stmt.kind {
        mir::StatementKind::Assign(pair) => {
            format!(".assign {} ({})", place(pair.0), expression(tcx, body, &pair.1, pending))
        }
        mir::StatementKind::StorageLive(i) => format!(".live {}", i.as_u32()),
        mir::StatementKind::StorageDead(i) => format!(".dead {}", i.as_u32()),
        mir::StatementKind::PlaceMention(p) => format!(".mention {}", place(**p)),
        _ => panic!("unexpected statement {stmt:?}"),
    }
}

fn blocks<'tcx>(
    tcx: TyCtxt<'tcx>,
    role: &str,
    body: &mir::Body<'tcx>,
    pending: &mut Vec<ty::Instance<'tcx>>,
) -> (String, String) {
    use mir::TerminatorKind::*;
    let mut targets = Vec::new();
    let mut code = Vec::new();
    for (pc, block) in body.basic_blocks.iter_enumerated() {
        assert!(!block.is_cleanup);
        let stmts = list(block.statements.iter().map(|s| statement(tcx, body, s, pending)));
        let exit = match &block.terminator().kind {
            Goto { target } => format!(".jump {}", target.as_u32()),
            Return => ".done".into(),
            Unreachable => ".dead".into(),
            Drop {
                place: p,
                target,
                unwind: mir::UnwindAction::Unreachable,
                drop: None,
                async_fut: None,
                replace,
            } => format!(".drop {} {replace} {}", place(*p), target.as_u32()),
            Assert { cond, expected, target, unwind: mir::UnwindAction::Unreachable, .. } => {
                format!(".check ({}) {expected} {}", arg(tcx, cond), target.as_u32())
            }
            SwitchInt { discr, targets } => {
                let arms = list(targets.iter().map(|(n, p)| format!("({n}, {})", p.as_u32())));
                format!(".switch ({}) {arms} {}", arg(tcx, discr), targets.otherwise().as_u32())
            }
            Call {
                func,
                args,
                destination,
                target,
                unwind: mir::UnwindAction::Unreachable,
                ..
            } => {
                if matches!(func.ty(&body.local_decls, tcx).kind(), ty::FnPtr(..)) {
                    // Only advance takes an indirect step, moving the callback
                    // copied from argument two. Require exactly its receiver
                    // and return slot, in both admitted instantiations.
                    assert_eq!(
                        (role, pc.as_u32(), body.arg_count, args.len()),
                        ("advance", 2, 2, 1)
                    );
                    let mir::Operand::Move(place) = func else { panic!("step not moved") };
                    let step = place.as_local().unwrap();
                    let sig = body.local_decls[step].ty;
                    assert_eq!(sig, body.local_decls[mir::Local::from_u32(2)].ty);
                    let sig = tcx.instantiate_bound_regions_with_erased(sig.fn_sig(tcx));
                    let receiver = body.local_decls[mir::Local::from_u32(1)].ty;
                    assert!(matches!(receiver.kind(), ty::Ref(_, _, m) if m.is_mut()));
                    assert_eq!(sig.inputs(), &[receiver]);
                    assert_eq!(args[0].node.ty(&body.local_decls, tcx), receiver);
                    assert_eq!(sig.output(), body.local_decls[destination.as_local().unwrap()].ty);
                    let args = list(
                        std::iter::once(arg(tcx, func))
                            .chain(args.iter().map(|a| arg(tcx, &a.node))),
                    );
                    targets.push(format!(
                        "({}, {})",
                        pc.as_u32(),
                        literal(&func.ty(&body.local_decls, tcx).to_string())
                    ));
                    format!(
                        ".call (.service .innerStep) {args} {} {}",
                        destination.as_local().unwrap().as_u32(),
                        target.unwrap().as_u32()
                    )
                } else {
                    assert!(matches!(func, mir::Operand::Constant(_)));
                    let ty::FnDef(id, ga) = *func.ty(&body.local_decls, tcx).kind() else {
                        panic!("indirect call")
                    };
                    let inst =
                        ty::Instance::try_resolve(tcx, TypingEnv::fully_monomorphized(), id, ga)
                            .unwrap()
                            .unwrap();
                    if let ty::InstanceKind::FnPtrShim(_, sig) = inst.def {
                        let kind = if entry_mir::is_entry(role) {
                            "core::ops::FnOnce::call_once"
                        } else {
                            "core::ops::FnMut::call_mut"
                        };
                        assert_eq!(tcx.def_path_str(inst.def_id()), kind);
                        assert_eq!(inst.args.type_at(0), sig);
                    } else if matches!(inst.def, ty::InstanceKind::Virtual(..)) {
                        assert_eq!(
                            (role, tcx.def_path_str(inst.def_id()).as_str()),
                            (
                                "entryGuardInsert",
                                "tree_store::btree_base::ReplaceValue::replace_value"
                            )
                        );
                    } else {
                        assert!(matches!(inst.def, ty::InstanceKind::Item(_)), "{inst:?}");
                    }
                    let path = tcx.def_path_str(inst.def_id());
                    let name = tcx.def_path_str_with_args(inst.def_id(), inst.args);
                    let separate = multi_service(role, &path).or_else(|| {
                        if entry_mir::is_entry(role) {
                            entry_mir::service(tcx, role, &path, inst)
                        } else {
                            None
                        }
                    });
                    let site = if let Some(role) =
                        instance_role(tcx, inst, &path, &name).filter(|m| {
                            separate.is_none() && !boundary(&path) && !progress_mir::separate(m)
                        }) {
                        pending.push(inst);
                        if tcx.def_path_str(id) == "core::ops::FnOnce::call_once" {
                            assert!(
                                matches!(*args[0].node.ty(&body.local_decls, tcx).kind(), ty::Closure(id,_) if inst.def_id() == id)
                            );
                            format!("(.callOnce .{role})")
                        } else {
                            format!("(.invoke .{role})")
                        }
                    } else {
                        let op = separate.unwrap_or_else(|| service(&path));
                        if matches!(
                            op,
                            "mapBound"
                                | "mapOption"
                                | "mapResult"
                                | "bindResult"
                                | "mapOr"
                                | "okOrElse"
                        ) {
                            let closure = args[if op == "mapOr" { 2 } else { 1 }]
                                .node
                                .ty(&body.local_decls, tcx);
                            let (id, ga) = match *closure.kind() {
                                ty::Closure(id, ga) => (id, ga),
                                ty::FnDef(id, ga) => {
                                    if op == "mapBound" {
                                        assert_eq!(
                                            tcx.def_path_str(id),
                                            "alloc::vec::Vec::<T, A>::as_slice"
                                        );
                                    } else {
                                        assert_eq!(op, "mapOption");
                                        assert_eq!(
                                            tcx.def_path_str(id),
                                            "tree_store::btree_cursor::entry_guards"
                                        );
                                        pending.push(ty::Instance::new_raw(id, ga));
                                    }
                                    (id, ga)
                                }
                                _ => panic!("unexpected map"),
                            };
                            assert!(inst.args.types().any(|ty| ty == closure));
                            if op == "mapBound" && matches!(*closure.kind(), ty::FnDef(..)) {
                                "(.service .boundSlice)".into()
                            } else {
                                let role = method(
                                    &tcx.def_path_str(id),
                                    &tcx.def_path_str_with_args(id, ga),
                                )
                                .unwrap();
                                if matches!(*closure.kind(), ty::FnDef(..)) {
                                    format!("(.mapFunction .{role})")
                                } else {
                                    format!("(.{op} .{role})")
                                }
                            }
                        } else {
                            format!("(.service .{op})")
                        }
                    };
                    targets.push(format!("({}, {})", pc.as_u32(), literal(&name)));
                    let args = list(args.iter().map(|a| arg(tcx, &a.node)));
                    if let Some(next) = target {
                        format!(
                            ".call {site} {args} {} {}",
                            destination.as_local().unwrap().as_u32(),
                            next.as_u32()
                        )
                    } else {
                        assert_eq!(site, "(.service .abort)");
                        format!(".abort {args}")
                    }
                }
            }
            other => panic!("unexpected terminator {other:?}"),
        };
        code.push(format!("⟨{stmts}, {exit}⟩"));
    }
    (format!("[{}]", code.join(",\n   ")), list(targets.into_iter()))
}

#[derive(Default)]
struct Driver {
    bodies: BTreeMap<&'static str, (usize, String)>,
    definitions: String,
}

impl Driver {
    fn visit<'tcx>(&mut self, tcx: TyCtxt<'tcx>, suffix: &str, ty: ty::Ty<'tcx>) {
        let env = TypingEnv::fully_monomorphized();
        let mut pending = methods(tcx, ty);
        let mut seen = BTreeMap::new();
        let mut roles = BTreeSet::new();

        let mut checked = BTreeSet::new();
        let mut ids = Vec::new();
        while let Some(inst) = pending.pop() {
            let id = inst.def_id();
            let name = tcx.def_path_str_with_args(id, inst.args);
            if let Some(previous) = seen.insert(name.clone(), inst) {
                assert_eq!(previous, inst, "ambiguous instance {name}");
                continue;
            }
            assert!(matches!(inst.def, ty::InstanceKind::Item(_)));
            let path = tcx.def_path_str(id);
            let role =
                instance_role(tcx, inst, &path, &name).unwrap_or_else(|| panic!("unmapped {path}"));
            roles.insert(role);
            let mir = tcx.mir_drops_elaborated_and_const_checked(id.expect_local()).borrow();
            assert!(mir.phase == mir::MirPhase::Runtime(mir::RuntimePhase::PostCleanup));
            assert!(mir.injection_phase.is_none() && mir.tainted_by_errors.is_none());
            assert!(mir.coroutine.is_none() && mir.spread_arg.is_none());
            assert!(mir.local_decls.len() < 1000);
            let body = inst
                .try_instantiate_mir_and_normalize_erasing_regions(
                    tcx,
                    env,
                    ty::EarlyBinder::bind(mir.clone()),
                )
                .unwrap();
            let types = list(body.local_decls.iter().map(|t| {
                let ty = t.ty;
                assert!(!ty.has_non_region_param() && !ty.has_non_region_infer());
                assert!(!ty.references_error() && !ty.has_escaping_bound_vars());

                check_layout(tcx, ty, &mut checked);
                literal(&ty.to_string())
            }));
            let (code, targets) = blocks(tcx, role, &body, &mut pending);
            let count = body.arg_count;
            if let Some((prev_count, prev_code)) = self.bodies.get(role) {
                assert_eq!(*prev_count, count);
                assert_eq!(prev_code, &code, "different value or control operands for {name}");
            } else {
                self.bodies.insert(role, (count, code));
            }
            let definition = literal(&path);
            let identity = literal(&name);
            let entry = format!("{suffix}{}", ids.len());
            self.definitions.push_str(&format!(
                "def {entry} : Instance :=\n  ⟨{definition}, {identity}, .{role}, {count}, {types}, {targets}, {role}Code⟩\n\n"
            ));
            ids.push(entry);
        }

        assert_eq!(checked.len(), 62, "{checked:?}");
        assert_eq!(ids.len(), 262);
        assert_eq!(roles.len(), 262);

        self.definitions
            .push_str(&format!("def {suffix} : List Instance := {}\n\n", list(ids.into_iter())));
    }
}

impl rustc_driver::Callbacks for Driver {
    fn after_analysis<'tcx>(
        &mut self,
        _: &rustc_interface::interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> rustc_driver::Compilation {
        assert!(tcx.dcx().has_errors().is_none());
        assert!(matches!(
            &tcx.sess.opts.target_triple,
            rustc_target::spec::TargetTuple::TargetTuple(t) if t == "x86_64-unknown-linux-gnu"
        ));
        assert_eq!(tcx.data_layout.pointer_size().bits(), 64);
        assert_eq!(tcx.sess.panic_strategy(), rustc_target::spec::PanicStrategy::Abort);
        assert!(tcx.sess.overflow_checks() && !tcx.sess.opts.debug_assertions);
        assert!(tcx.sess.opts.unstable_opts.mir_preserve_ub && !tcx.sess.ub_checks());
        assert_eq!(tcx.sess.mir_opt_level(), 0);
        assert_eq!(tcx.sess.opts.optimize, rustc_session::config::OptLevel::No);
        self.visit(tcx, "words", tcx.types.u64);
        let bytes =
            ty::Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, ty::Ty::new_slice(tcx, tcx.types.u8));
        self.visit(tcx, "slices", bytes);
        assert!(tcx.dcx().has_errors().is_none());
        rustc_driver::Compilation::Stop
    }
}

fn main() {
    let mut driver = Driver::default();
    rustc_driver::run_compiler(&std::env::args().collect::<Vec<_>>(), &mut driver);

    assert_eq!(driver.bodies.len(), 262);
    println!("prelude\nimport TableCodeSpec\n\nnamespace TableApi.Mir\n");
    for (role, (_, code)) in &driver.bodies {
        println!("def {role}Code : List Block :=\n  {code}\n");
    }
    println!("def code : Method → List Block");
    for role in driver.bodies.keys() {
        println!("  | .{role} => {role}Code");
    }
    println!("\ndef arity : Method → Nat");
    for (role, (count, _)) in &driver.bodies {
        println!("  | .{role} => {count}");
    }
    println!("\n{}end TableApi.Mir", driver.definitions);
}
