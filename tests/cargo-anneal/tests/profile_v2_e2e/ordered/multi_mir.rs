// Copyright 2027 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Observe generic multimap control and value flow before monomorphization.
//! Reuse the transaction observer, not a Rust substitute for the table.
//! This supplementary projection adds no body to the safety judgment.

#![feature(rustc_private)]
#![forbid(unsafe_code)]

extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_target;

use rustc_hir::def::DefKind;
use rustc_middle::ty::TyCtxt;

#[allow(dead_code)] // The transaction projection also exports enum tag helpers.
mod projection;

const METHODS: &[(&str, &str)] = &[
    (
        "writeGet",
        "<multimap_table::MultimapTable<'_, K, V> as multimap_table::ReadableMultimapTable<K, V>>::get",
    ),
    (
        "writeRange",
        "<multimap_table::MultimapTable<'_, K, V> as multimap_table::ReadableMultimapTable<K, V>>::range",
    ),
    ("writeLen", "<multimap_table::MultimapTable<'_, K, V> as table::ReadableTableMetadata>::len"),
    (
        "readGet",
        "<multimap_table::ReadOnlyMultimapTable<K, V> as multimap_table::ReadableMultimapTable<K, V>>::get",
    ),
    (
        "readRange",
        "<multimap_table::ReadOnlyMultimapTable<K, V> as multimap_table::ReadableMultimapTable<K, V>>::range",
    ),
    (
        "readLen",
        "<multimap_table::ReadOnlyMultimapTable<K, V> as table::ReadableTableMetadata>::len",
    ),
    ("insert", "multimap_table::MultimapTable::<'txn, K, V>::insert"),
    ("insertInner", "multimap_table::MultimapTable::<'txn, K, V>::insert_inner"),
    ("remove", "multimap_table::MultimapTable::<'txn, K, V>::remove"),
    ("removeInner", "multimap_table::MultimapTable::<'txn, K, V>::remove_inner"),
    ("removeAll", "multimap_table::MultimapTable::<'txn, K, V>::remove_all"),
    ("writeBounds", "multimap_table::MultimapTable::<'_, K, V>::range_in_bounds"),
    ("getInner", "multimap_table::ReadOnlyMultimapTable::<K, V>::get_inner"),
    ("getOwned", "multimap_table::ReadOnlyMultimapTable::<K, V>::get_owned"),
    ("ownedValue", "multimap_table::OwnedMultimapValue::<V>::new"),
    ("rangeOwned", "multimap_table::ReadOnlyMultimapTable::<K, V>::range_owned"),
    ("readBounds", "multimap_table::ReadOnlyMultimapTable::<K, V>::range_in_bounds"),
    (
        "fromCollectionFreeOnDrop",
        "multimap_table::MultimapValue::<'a, V>::from_collection_free_on_drop",
    ),
    ("newSubtreeFreeOnDrop", "multimap_table::MultimapValue::<'a, V>::new_subtree_free_on_drop"),
    ("iter", "multimap_table::ReadableMultimapTable::iter"),
    ("makeRange", "multimap_table::MultimapRange::<'_, K, V>::new"),
    ("ownedRange", "multimap_table::OwnedMultimapRange::<K, V>::new"),
    ("empty", "table::ReadableTableMetadata::is_empty"),
];

struct Driver;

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
        let mut ids = std::collections::BTreeMap::new();
        for &id in tcx.mir_keys(()) {
            if matches!(tcx.def_kind(id), DefKind::AssocFn | DefKind::Fn) {
                ids.entry(tcx.def_path_str(id.to_def_id())).or_insert_with(Vec::new).push(id);
            }
        }
        println!("prelude\nimport MultiFlow\n\nnamespace MultiMir\nopen MultiFlow\n");
        for &(name, path) in METHODS {
            let Some([id]) = ids.get(path).map(Vec::as_slice) else {
                panic!("missing or ambiguous multimap method {path}");
            };
            let body = tcx.mir_drops_elaborated_and_const_checked(*id).borrow();
            assert!(body.injection_phase.is_none() && body.tainted_by_errors.is_none());
            print!("{}", projection::emit(tcx, &body, name, path));
        }
        println!("end MultiMir");
        assert!(tcx.dcx().has_errors().is_none());
        rustc_driver::Compilation::Stop
    }
}

fn main() {
    rustc_driver::run_compiler(&std::env::args().collect::<Vec<_>>(), &mut Driver);
}
