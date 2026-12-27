// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `alloc`'s collections, whose types and operations have contracts instead of
//! captured bodies (`Trusted.MirSemantics.CollectionContracts`).
//!
//! `BTreeSet<T>` translates to a struct with one field, the `Vec<T>` of its
//! elements in ascending order. The contracts are over that struct.

use rustc_middle::ty::{self, TyCtxt, TypingEnv};

use super::{
    Result,
    calls::{StructuralTrait, check_structural, core_or_alloc_def_path, is_global_allocator},
    drops::check_callee_drop_glue,
    types::{current_aliasing_mode, std_adt_key, ty},
};
use crate::ir;

/// The element type of `t` if it is `alloc::collections::BTreeSet<T, Global>`
/// (`library/alloc/src/collections/btree/set.rs:78-83`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`).
pub(crate) fn btree_set_elem<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Option<ty::Ty<'tcx>> {
    let ty::Adt(adt, args) = *t.kind() else {
        return None;
    };
    (core_or_alloc_def_path(tcx, adt.did()).as_deref()
        == Some("alloc::collections::btree::set::BTreeSet")
        && is_global_allocator(tcx, args.type_at(1)))
    .then(|| args.type_at(0))
}

/// Translate `BTreeSet<T>`, given as `t` with `elem` the translation of `T`.
/// The struct has the size and alignment that `rustc` gives `t`
/// ([`stand_in_layout`]). Its field must fit, so those must be at least the
/// ones of a `Vec`.
///
/// The bytes of the struct are not those of a set, so no body may read them. In
/// a sequential program, a body with a `Vec` in the type of a local has no raw
/// pointers (`Trusted.MirSemantics.bodyMixesRefsAndRawPtrsV2`). Under Tree
/// Borrows and in a concurrent program, a raw pointer can reach the memory next
/// to the place that it was made from, so capture refuses the type there.
///
/// The elements of a `Vec` take at most `isize::MAX` bytes. A set keeps its
/// elements in many allocations, so where pointers have fewer than 64 bits they
/// can take more. No value of the struct would stand for such a set, so capture
/// refuses the type there.
pub(super) fn btree_set_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    elem: ir::Ty,
) -> Result<ir::Ty> {
    if !elem.is_sized() || !elem.is_owned_data() {
        return Err(format!("unsupported element type in {t:?}"));
    }
    let raw_pointers = match current_aliasing_mode() {
        ir::AliasingMode::NoAliasingV2 => None,
        ir::AliasingMode::TreeBorrowsV3 => Some("under Tree Borrows"),
        ir::AliasingMode::ConcurrentV2 => Some("in a concurrent program"),
    };
    if let Some(mode) = raw_pointers {
        return Err(format!(
            "{t:?} is unsupported {mode}: raw pointers can reach its memory there, and the model \
             does not represent it as it is in memory"
        ));
    }
    let pointer_bits = ir::TargetLayout::current().pointer_bits;
    if pointer_bits < 64 {
        return Err(format!(
            "{t:?} is unsupported on a target with {pointer_bits}-bit pointers: its elements can \
             take more than `isize::MAX` bytes"
        ));
    }
    let (size, align_log2) = stand_in_layout(tcx, t)?;
    let elems = ir::Ty::Vec { elem: Box::new(elem) };
    ir::StructTy::try_new_synthetic(std_adt_key(t), size, align_log2, vec![0], vec![elems])
        .map(ir::Ty::Struct)
        .map_err(|reason| format!("{reason}: {t:?}"))
}

/// The size and the binary logarithm of the alignment that `rustc` gives `t`,
/// for a struct that stands for `t` but has other fields. A type with a niche
/// is refused: an enum may keep its variant there, in bytes that the struct
/// uses for something else. A `BTreeSet` has none.
fn stand_in_layout<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Result<(usize, u32)> {
    let layout = tcx
        .layout_of(TypingEnv::fully_monomorphized().as_query_input(t))
        .map_err(|err| format!("failed to compute the layout of {t:?}: {err:?}"))?;
    if layout.largest_niche.is_some() {
        return Err(format!("{t:?} is unsupported: it has a niche, which its model does not have"));
    }
    let size = usize::try_from(layout.size.bytes())
        .map_err(|_| format!("the size of {t:?} overflows usize"))?;
    Ok((size, layout.align.abi.bytes().trailing_zeros()))
}

/// Map the resolved callee whose path is `path` to an operation of `BTreeSet`,
/// or return `None` for any other callee. `fn_args` are its generic arguments.
///
/// The contracts compare elements by their `Ord` impl, which must be
/// structural ([`check_structural`]). `insert` drops its argument if the set
/// already contains an equal element ([`check_callee_drop_glue`]).
pub(super) fn btree_set_op<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    path: &str,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ir::CoreCallOp>> {
    let Some(method) = path
        .strip_prefix("alloc::collections::btree::set::BTreeSet::<T")
        .and_then(|rest| rest.strip_prefix(", A").unwrap_or(rest).strip_prefix(">::"))
    else {
        return Ok(None);
    };
    let elem = fn_args.type_at(0);
    let (new_op, first_method_arg): (fn(ir::Ty) -> ir::BTreeSetOp, usize) = match method {
        "new" => (|elem| ir::BTreeSetOp::New { elem }, 1),
        "len" => (|elem| ir::BTreeSetOp::Len { elem }, 2),
        "contains" => (|elem| ir::BTreeSetOp::Contains { elem }, 2),
        "insert" => (|elem| ir::BTreeSetOp::Insert { elem }, 2),
        _ => return Ok(None),
    };
    // `BTreeSet::new` is defined for the global allocator only.
    if first_method_arg == 2 && !is_global_allocator(tcx, fn_args.type_at(1)) {
        return Err(format!("non-Global allocator in `{path}` is unsupported"));
    }
    // `contains::<Q>` looks up a borrowed form `Q` of `T`.
    if fn_args.types().skip(first_method_arg).any(|borrowed| borrowed != elem) {
        return Err(format!("`{path}` of a borrowed form of `{elem:?}` is unsupported"));
    }
    check_structural(tcx, typing_env, StructuralTrait::Ord, elem, path)?;
    if method == "insert" {
        check_callee_drop_glue(tcx, typing_env, elem, path)?;
    }
    Ok(Some(ir::CoreCallOp::BtreeSet { op: new_op(ty(tcx, elem)?) }))
}

#[cfg(test)]
mod tests {
    /// A set has no niche. A `Vec` has one in its capacity, and could not have
    /// a stand-in.
    #[test]
    fn a_type_with_a_niche_has_no_stand_in() {
        let src = r#"
extern crate alloc;
pub struct Seen { pub set: alloc::collections::BTreeSet<u8>, pub vec: alloc::vec::Vec<u8> }
"#;
        crate::family::lower::tests::run_unit_tcx("stand_in_layout", src, |tcx| {
            let seen = tcx
                .hir_crate_items(())
                .definitions()
                .find(|d| tcx.def_path_str(d.to_def_id()) == "Seen")
                .expect("find Seen");
            let layouts: Vec<_> = tcx
                .adt_def(seen)
                .all_fields()
                .map(|field| tcx.type_of(field.did).instantiate_identity().skip_norm_wip())
                .map(|field| super::stand_in_layout(tcx, field))
                .collect();
            assert_eq!(layouts[0], Ok((24, 3)));
            let err = layouts[1].as_ref().expect_err("a `Vec` has a niche");
            assert!(err.contains("it has a niche"), "{err}");
        });
    }
}
