// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Types of iterators and the calls that make them.
//! No source is quoted here. The module under test quotes what it models.

use std::collections::BTreeSet;

use rustc_hir::LangItem;
use rustc_span::DUMMY_SP;

use super::{
    super::{types::ty as lower, with_aliasing_mode},
    *,
};
use crate::{family::lower::tests::run_unit_tcx, ir::AliasingMode};

/// The other models have no contract for the operations of an iterator, and
/// would read the logical fields of its state as `rustc`'s.
#[test]
fn only_the_sequential_model_has_iterators() {
    let src = "pub fn f(v: &[u8]) { let _a = v.iter(); let _b = (0..v.len()).skip(1); }";
    run_unit_tcx("adapters", src, |tcx| {
        let mut defs = tcx.hir_crate_items(()).definitions();
        let def = defs.find(|d| tcx.def_path_str(d.to_def_id()) == "f").unwrap();
        let body = tcx.mir_drops_elaborated_and_const_checked(def).borrow();
        for name in ["std::slice::Iter<", "std::iter::Skip<std::ops::Range<usize>>"] {
            let mut tys = body.local_decls.iter().map(|decl| decl.ty);
            let t = tys.find(|t| t.to_string().starts_with(name));
            let t = t.unwrap_or_else(|| panic!("no local of type `{name}`"));
            let in_mode = |mode| with_aliasing_mode(mode, || lower(tcx, t));
            in_mode(AliasingMode::NoAliasingV2).unwrap();
            for mode in [AliasingMode::TreeBorrowsV3, AliasingMode::ConcurrentV2] {
                let err = in_mode(mode).unwrap_err();
                assert!(err.contains("unsupported type"), "{mode:?}: {name}: {err}");
            }
        }
    });
}

/// What the adapters have besides iterators, items, and closures. A function
/// may take an adapter in any state
/// (`crate::ir::Body::check_iterator_parameters`), so for a new field, decide
/// whether a caller can choose its value.
#[test]
fn the_state_of_every_adapter_is_known() {
    let known = [
        // An iterator that is used up is `None`.
        "Chain::a: std::option::Option<A>",
        "Chain::b: std::option::Option<B>",
        "FlattenCompat::backiter: std::option::Option<U>",
        "FlattenCompat::frontiter: std::option::Option<U>",
        "Fuse::iter: std::option::Option<I>",
        "Item::opt: std::option::Option<A>",
        // The arguments of `skip` and `take`.
        "Skip::n: usize",
        "Take::n: usize",
        // The number of the items so far. No function takes an `Enumerate`.
        "Enumerate::count: usize",
    ];
    run_unit_tcx("adapter_state", "", |tcx| {
        let is_adapter = |adt: ty::AdtDef<'_>| {
            with_aliasing_mode(AliasingMode::NoAliasingV2, || is_adapter(tcx, adt.did()))
        };
        let next = tcx.require_lang_item(LangItem::IteratorNext, DUMMY_SP);
        let mut found = BTreeSet::new();
        for imp in tcx.all_impls(tcx.trait_of_assoc(next).unwrap()) {
            let Some(adt) = tcx.type_of(imp).skip_binder().ty_adt_def() else { continue };
            for field in adt.all_fields().filter(|_| is_adapter(adt)) {
                let t = tcx.type_of(field.did).instantiate_identity().skip_norm_wip();
                if !matches!(t.kind(), ty::Param(_)) && !t.ty_adt_def().is_some_and(is_adapter) {
                    found.insert(format!("{}::{}: {t}", tcx.item_name(adt.did()), field.name));
                }
            }
        }
        assert_eq!(found, known.map(Into::into).into());
    });
}
