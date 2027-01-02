// Copyright 2027 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Roots of the single-key entry projection. Internal tree operations keep
//! their resolved identities as services of these wrappers.

use rustc_middle::ty::{self, TyCtxt};

const ROOTS: &[(&str, &str)] = &[
    ("table::Table::<'txn, K, V>::entry", "tableEntry"),
    ("table::Table::<'txn, K, V>::get_mut", "tableGetMut"),
    ("table::Table::<'_, K, V>::insert_reserve", "tableReserve"),
    ("table::Entry::<'a, 'k, K, V>::key", "entryKey"),
    ("table::Entry::<'a, 'k, K, V>::or_insert", "entryOrInsert"),
    ("table::Entry::<'a, 'k, K, V>::or_insert_with", "entryOrInsertWith"),
    ("table::Entry::<'a, 'k, K, V>::or_insert_with_key", "entryOrInsertWithKey"),
    ("table::Entry::<'a, 'k, K, V>::and_modify", "entryAndModify"),
    ("table::OccupiedEntry::<'a, 'k, K, V>::key", "occupiedKey"),
    ("table::OccupiedEntry::<'a, 'k, K, V>::get", "occupiedGet"),
    ("table::OccupiedEntry::<'a, 'k, K, V>::get_mut", "occupiedGetMut"),
    ("table::OccupiedEntry::<'a, 'k, K, V>::into_mut", "occupiedIntoMut"),
    ("table::OccupiedEntry::<'a, 'k, K, V>::insert", "occupiedInsert"),
    ("table::OccupiedEntry::<'a, 'k, K, V>::remove", "occupiedRemove"),
    ("table::OccupiedEntry::<'a, 'k, K, V>::remove_entry", "occupiedRemoveEntry"),
    ("table::VacantEntry::<'a, 'k, K, V>::key", "vacantKey"),
    ("table::VacantEntry::<'a, 'k, K, V>::into_key", "vacantIntoKey"),
    ("table::VacantEntry::<'a, 'k, K, V>::insert", "vacantInsert"),
    ("tree_store::btree_base::AccessGuardMut::<'a, V>::value", "entryGuardValue"),
    ("tree_store::btree_base::AccessGuardMut::<'a, V>::insert", "entryGuardInsert"),
    ("tree_store::btree::BtreeMut::<K, V>::insert_reserve", "treeReserve"),
    (
        "<tree_store::btree_base::AccessGuardMutInPlace<'_, V> as core::convert::AsMut<<V as types::MutInPlaceValue>::BaseRefType>>::as_mut",
        "reservedBytes",
    ),
];

pub(super) fn method(path: &str) -> Option<&'static str> {
    if let Some((_, role)) = ROOTS.iter().find(|&&(name, _)| name == path) {
        return Some(role);
    }
    let outer = path.strip_suffix("::{closure#0}")?;
    Some(match method(outer)? {
        "occupiedGet" => "occupiedGetMissing",
        "occupiedGetMut" => "occupiedMutMissing",
        "occupiedIntoMut" => "occupiedIntoMissing",
        "occupiedInsert" => "occupiedInsertMissing",
        "occupiedRemove" => "occupiedRemoveMissing",
        "occupiedRemoveEntry" => "occupiedPairMissing",
        "vacantInsert" => "vacantInsertMissing",
        _ => return None,
    })
}

pub(super) fn roots<'tcx>(tcx: TyCtxt<'tcx>, key: ty::Ty<'tcx>) -> Vec<ty::Instance<'tcx>> {
    let named = |name: &str| {
        tcx.hir_crate_items(())
            .definitions()
            .find(|&id| tcx.def_path_str(id) == name)
            .unwrap_or_else(|| panic!("missing {name}"))
            .to_def_id()
    };
    let env = ty::TypingEnv::fully_monomorphized();
    let region = tcx.lifetimes.re_erased;
    let bytes = ty::Ty::new_imm_ref(tcx, region, ty::Ty::new_slice(tcx, tcx.types.u8));
    let guard = ty::Ty::new_adt(
        tcx,
        tcx.adt_def(named("tree_store::btree_base::AccessGuardMut")),
        tcx.mk_args(&[region.into(), key.into()]),
    );
    let error = ty::Ty::new_adt(tcx, tcx.adt_def(named("error::StorageError")), ty::List::empty());
    let result = ty::Ty::new_adt(
        tcx,
        tcx.adt_def(tcx.get_diagnostic_item(rustc_span::sym::Result).unwrap()),
        tcx.mk_args(&[tcx.types.unit.into(), error.into()]),
    );
    let safe = ty::FnSigKind::default().set_safety(rustc_hir::Safety::Safe);
    let key_ref = ty::Ty::new_imm_ref(tcx, region, key);
    let guard_ref = ty::Ty::new_mut_ref(tcx, region, guard);
    ROOTS
        .iter()
        .map(|&(path, role)| {
            let id = named(path);
            let value = if matches!(role, "tableReserve" | "treeReserve" | "reservedBytes") {
                bytes
            } else {
                key
            };
            let callback = |inputs, output| {
                ty::Ty::new_fn_ptr(tcx, ty::Binder::dummy(tcx.mk_fn_sig(inputs, output, safe)))
            };
            let args = ty::GenericArgs::for_item(tcx, id, |param, _| match param.kind {
                ty::GenericParamDefKind::Lifetime => region.into(),
                ty::GenericParamDefKind::Type { .. } => match param.name.as_str() {
                    "K" | "impl Borrow<K::SelfType<'k>>" | "impl Borrow<K::SelfType<'a>>" => {
                        key.into()
                    }
                    "V" | "B" | "impl Borrow<V::SelfType<'v>>" => value.into(),
                    "F" => match role {
                        "entryOrInsertWith" => callback(Vec::new(), value).into(),
                        "entryOrInsertWithKey" => callback(vec![key_ref], value).into(),
                        "entryAndModify" => callback(vec![guard_ref], result).into(),
                        _ => panic!("unexpected callback in {path}"),
                    },
                    _ => panic!("unexpected parameter {} in {path}", param.name),
                },
                _ => panic!("unexpected generic parameter in {path}"),
            });
            let instance = ty::Instance::try_resolve(tcx, env, id, args).unwrap().unwrap();
            assert_eq!(instance.def_id(), id);
            instance
        })
        .collect()
}

pub(super) fn service<'tcx>(
    tcx: TyCtxt<'tcx>,
    caller: &str,
    path: &str,
    instance: ty::Instance<'tcx>,
) -> Option<&'static str> {
    Some(match path {
        "tree_store::btree::BtreeMut::<K, V>::get" => "entryLookup",
        "tree_store::btree::BtreeMut::<K, V>::get_mut" => "entryBorrowMut",
        "tree_store::btree::BtreeMut::<K, V>::insert_reserve" => "entryReserve",
        "tree_store::btree::BtreeMut::<K, V>::insert" => "entryPut",
        "tree_store::btree::BtreeMut::<K, V>::remove" => "entryErase",
        "core::option::Option::<T>::ok_or_else" => "okOrElse",
        "<T as alloc::string::ToString>::to_string" => "ownedMessage",
        "<&[u8] as types::Value>::from_bytes" | "<u64 as types::Value>::from_bytes" => {
            "decodeEntry"
        }
        "<&[u8] as types::MutInPlaceValue>::initialize" => "initializeBytes",
        "<&[u8] as types::MutInPlaceValue>::from_bytes_mut" => "viewBytes",
        "tree_store::btree_base::LeafAccessor::<'a>::new" => "entryLeaf",
        "tree_store::btree_base::LeafAccessor::<'a>::entry" => "readLeafEntry",
        "tree_store::btree_base::LeafAccessor::<'a>::offset_of_value" => "valueOffset",
        "tree_store::btree_base::LeafMutator::<'b>::new" => "entryLeafMut",
        "tree_store::btree_base::LeafMutator::<'b>::sufficient_replace_inplace_space" => {
            "canReplace"
        }
        "tree_store::btree_base::LeafMutator::<'b>::replace" => "replaceValue",
        "tree_store::btree_base::ReplaceValue::replace_value" => "rebuildValue",
        "tree_store::btree_base::EntryAccessor::<'a>::key" => "keyRef",
        "tree_store::btree_base::EntryAccessor::<'a>::value" => "valueRef",
        "alloc::slice::<impl [T]>::concat" => "concatEntry",
        "core::slice::index::<impl core::ops::Index<I> for [T]>::index" => "sliceIndex",
        "<alloc::vec::Vec<T, A> as core::ops::Index<I>>::index" => {
            // Both index arguments carry one number. Their resolved Rust
            // types determine whether it is the beginning or end of the slice.
            let sig = tcx.fn_sig(instance.def_id()).instantiate(tcx, instance.args).skip_binder();
            let range = sig.inputs()[1].ty_adt_def().expect("index range");
            match tcx.def_path_str(range.did()).as_str() {
                "core::ops::RangeTo" => "entryPrefix",
                "core::ops::RangeFrom" => "entrySuffix",
                name => panic!("unexpected entry index {name}"),
            }
        }
        "<tree_store::page_store::base::PageMut<'_> as tree_store::page_store::base::Page>::memory" => {
            "pageBytes"
        }
        "core::ops::FnOnce::call_once" => match caller {
            "entryOrInsertWith" => "entryDefault",
            "entryOrInsertWithKey" => "entryDefaultAtKey",
            "entryAndModify" => "entryModify",
            _ => return None,
        },
        _ => return None,
    })
}

pub(super) fn is_entry(role: &str) -> bool {
    ROOTS.iter().any(|&(_, name)| name == role) || role.ends_with("Missing")
}
