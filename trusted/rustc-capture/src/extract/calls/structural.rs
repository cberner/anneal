// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Recognition of `Clone`, `PartialEq`, and `Ord` impls that only combine the
//! impls of a value's parts. The model evaluates them on the value instead of
//! calling them (`Trusted.MirSemantics.StructuralContracts`).

use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_span::{def_id::DefId, sym};

use super::{
    check_trivial_clone_arg, core_or_alloc_def_path, has_library_ops, implements_trivial_clone,
    is_global_allocator,
};
use crate::{
    extract::{Result, collections::btree_set_elem, types::ty},
    ir,
};

#[cfg(test)]
mod tests;

/// Map the resolved callee `def_id`, whose path is `path`, to
/// [`ir::StructuralOp::Clone`] if it is `Clone::clone` of a `Vec`, a `Box`, an
/// `Option`, a `Result`, a `BTreeSet`, an array, or a tuple that
/// [`check_structural`] accepts. Refuse the other types of these kinds, and
/// return `None` for any other callee. `fn_args` are its generic arguments.
pub(in crate::extract) fn structural_clone_op<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    path: &str,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ir::CoreCallOp>> {
    if !has_library_ops() {
        return Ok(None);
    }
    let cloned = match path {
        // The compiler makes up the impl of a tuple, so this is the method of
        // the trait itself.
        "core::clone::Clone::clone" => match fn_args.types().next() {
            Some(tuple) if matches!(tuple.kind(), ty::Tuple(fields) if !fields.is_empty()) => tuple,
            _ => return Ok(None),
        },
        "<alloc::vec::Vec<T, A> as core::clone::Clone>::clone"
        | "<alloc::boxed::Box<T, A> as core::clone::Clone>::clone"
        | "<alloc::boxed::Box<[T], A> as core::clone::Clone>::clone"
        | "<core::option::Option<T> as core::clone::Clone>::clone"
        | "<core::result::Result<T, E> as core::clone::Clone>::clone"
        | "<alloc::collections::btree::set::BTreeSet<T, A> as core::clone::Clone>::clone"
        | "core::array::<impl core::clone::Clone for [T; N]>::clone" => {
            let Some(impl_did) = tcx.impl_of_assoc(def_id) else {
                return Err(format!("`{path}` is not an impl method"));
            };
            tcx.try_normalize_erasing_regions(
                typing_env,
                tcx.type_of(impl_did).instantiate(tcx, fn_args),
            )
            .map_err(|_| format!("the `Self` type of `{path}` does not normalize"))?
        }
        _ => return Ok(None),
    };
    // A `Box` of `TrivialClone` values is `CoreCallOp::BoxClone`.
    if cloned.is_box() && check_trivial_clone_arg(tcx, fn_args, path).is_ok() {
        return Ok(None);
    }
    let copies = check_structural_clone(tcx, typing_env, cloned, path)?;
    let cloned_ty = ty(tcx, cloned)?;
    if !cloned_ty.is_owned_data() {
        return Err(format!("`{path}` of `{cloned}` is unsupported: it is not owned data"));
    }
    Ok(Some(ir::CoreCallOp::Structural { op: ir::StructuralOp::Clone { ty: cloned_ty, copies } }))
}

/// Map the trait method `def_id` with the generic arguments `fn_args` to
/// [`ir::StructuralOp::Eq`] or [`ir::StructuralOp::Cmp`] if it is
/// `PartialEq::{eq, ne}` or `Ord::cmp` of two values of one type, or of two
/// references to them, that the library compares part by part. Refuse such a
/// type if [`check_structural`] does not accept its parts. Return `None` for
/// any other callee, and where [`ir::CoreCallOp`] has another operation, such
/// as for `ne` and `cmp` of integers. A type of the captured crate also gives
/// `None`, since its own impl is captured.
pub(in crate::extract) fn structural_compare_op<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ir::CoreCallOp>> {
    if !has_library_ops() {
        return Ok(None);
    }
    let is_method = |name| tcx.get_diagnostic_item(name) == Some(def_id);
    let is_ne = is_method(sym::cmp_partialeq_ne);
    let (compare, path) = if is_method(sym::cmp_partialeq_eq) {
        (StructuralTrait::PartialEq, "core::cmp::PartialEq::eq")
    } else if is_ne {
        (StructuralTrait::PartialEq, "core::cmp::PartialEq::ne")
    } else if is_method(sym::ord_cmp_method) {
        (StructuralTrait::Ord, "core::cmp::Ord::cmp")
    } else {
        return Ok(None);
    };
    let mut args = fn_args.types();
    let (Some(lhs), rhs) = (args.next(), args.next()) else {
        return Ok(None);
    };
    if rhs.is_some_and(|rhs| rhs != lhs) {
        return Ok(None);
    }
    let (compared, by_ref) = match *lhs.kind() {
        ty::Ref(_, pointee, ty::Mutability::Not) => (pointee, true),
        _ => (lhs, false),
    };
    let is_library_type = match *compared.kind() {
        _ if btree_set_elem(tcx, compared).is_some() => true,
        ty::Adt(adt, _) => matches!(
            core_or_alloc_def_path(tcx, adt.did()).as_deref(),
            Some(
                "core::option::Option"
                    | "core::result::Result"
                    | "alloc::vec::Vec"
                    | "alloc::boxed::Box"
            )
        ),
        ty::Slice(_) | ty::Array(..) | ty::Bool | ty::Char => true,
        // Generic code calls this `eq`, for example the derived impl for `T`.
        ty::Int(_) | ty::Uint(_) => compare == StructuralTrait::PartialEq && !by_ref,
        ty::Tuple(fields) => !fields.is_empty(),
        _ => false,
    };
    if !is_library_type {
        return Ok(None);
    }
    // Option<&usize> compares the referenced integers. Leave this
    // to the reference-forwarding check in try_verify_sysroot_partial_eq_call.
    if !by_ref
        && !is_ne
        && compare == StructuralTrait::PartialEq
        && let ty::Adt(adt, args) = *compared.kind()
        && super::is_core_option(tcx, adt.did())
        && matches!(args.types().next().map(|t| *t.kind()),
            Some(ty::Ref(_, elem, ty::Mutability::Not)) if elem == tcx.types.usize)
    {
        return Ok(None);
    }
    let compared_ty = ty(tcx, compared)?;
    // `CoreCallOp::ArrayEq` and `CoreCallOp::PartialEqNe`.
    if !by_ref
        && compare == StructuralTrait::PartialEq
        && compared_ty.is_array_eq_elem_supported()
        && (is_ne || compared.is_array())
    {
        return Ok(None);
    }
    check_structural(tcx, typing_env, compare, compared, path)?;
    let op = match compare {
        StructuralTrait::Ord => ir::StructuralOp::Cmp { ty: compared_ty },
        _ => ir::StructuralOp::Eq { ty: compared_ty, is_ne },
    };
    Ok(Some(ir::CoreCallOp::Structural { op }))
}

/// A trait whose impl for a type may be structural ([`check_structural`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::extract) enum StructuralTrait {
    Clone,
    PartialEq,
    Ord,
}

/// Check that the impl of `wanted` for `ty` is structural: its method applies
/// the same method to the parts of the value and does nothing else, all the
/// way down. `clone` and `cmp` take the parts in declaration order. `eq` may
/// use another order, which cannot be observed: the derived one compares
/// scalar fields first
/// (`compiler/rustc_builtin_macros/src/deriving/cmp/partial_eq.rs:141-146`).
/// `Trusted.MirSemantics.cloneValV2` and `structCmpV2` model exactly that, so
/// capture may state a library call that clones or compares `ty` without
/// calling its impl.
///
/// Accepted are:
/// - every `TrivialClone` type, whose `clone` is a copy
///   ([`super::check_trivial_clone_arg`]), and, for a comparison, the
///   integers, `bool`, and `char`;
/// - tuples, arrays, and slices of accepted types. `clone` of an array clones
///   the elements in order (`library/core/src/array/mod.rs:463-489`), and the
///   compiler makes `clone` of a tuple the same way out of its fields
///   (`compiler/rustc_mir_transform/src/shim.rs:539-562,741-750`);
/// - `core`'s `Option` and `Result` and `alloc`'s `Vec` and `Box` with the
///   global allocator, over accepted types. Their impls apply the method to
///   the payload (`library/core/src/{option,result}.rs`) or to the elements in
///   order (`library/alloc/src/slice.rs:425-433` and
///   `library/core/src/slice/cmp.rs`), or they clone the elements by copying
///   their bytes ([`check_structural_clone`]);
/// - `alloc`'s `BTreeSet` with the global allocator, over an accepted type. The
///   model represents it by the `Vec` of its elements in order
///   ([`crate::extract::collections`]), and its impls also handle the elements
///   in order
///   (`library/alloc/src/collections/btree/map.rs:226-309,2605-2628`);
/// - a crate-local type whose impl the compiler's own `#[derive]` generated
///   ([`TyCtxt::is_builtin_derived`], which also checks that the impl came out
///   of the built-in derive macro, not only for the `#[automatically_derived]`
///   attribute that any code can write), and whose fields are all accepted.
///   For example, the derive of `Clone` clones each field of the value
///   (`compiler/rustc_builtin_macros/src/deriving/clone.rs:193-196`):
///
///   > "let subcall = |cx: &ExtCtxt<'_>, field: &FieldInfo| {
///   >     let args = thin_vec![field.self_expr.clone()];
///   >     cx.expr_call_global(field.span, fn_path.clone(), args)
///   > };"
///
/// Everything else is refused, above all a hand-written impl anywhere in the
/// value, which can have any effect. So is a type that contains itself, which
/// the model neither clones nor compares.
///
/// The quotes are from `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`.
pub(in crate::extract) fn check_structural<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    wanted: StructuralTrait,
    ty: ty::Ty<'tcx>,
    path: &str,
) -> Result<()> {
    walk_structural(tcx, typing_env, wanted, ty, path).map(|_| ())
}

/// [`check_structural`] for `Clone`. Return how the library clones the elements
/// of the buffers in `cloned`, or of `cloned` itself if it is a slice: `true`
/// if it copies their bytes, which it does for `TrivialClone` types
/// (`library/alloc/src/slice.rs:444-459`), and `false` if it clones them one by
/// one (`Trusted.MirSemantics.clonesBytesV2`).
///
/// Two kinds of elements do not count, because the model knows how the library
/// clones them: one by one if they own heap memory, and by their bytes if they
/// are scalars or arrays of scalars. The operation has one answer for all
/// others, so a value for which the library does both is refused.
// RUSTC-WORKAROUND(#177): no interface says which items a `Vec` copies whole.
pub(in crate::extract) fn check_structural_clone<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    cloned: ty::Ty<'tcx>,
    path: &str,
) -> Result<bool> {
    let walk = walk_structural(tcx, typing_env, StructuralTrait::Clone, cloned, path)?;
    Ok(walk.copies.unwrap_or(true))
}

fn walk_structural<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    wanted: StructuralTrait,
    ty: ty::Ty<'tcx>,
    path: &str,
) -> Result<StructuralCheck<'tcx>> {
    let method = match wanted {
        StructuralTrait::Clone => tcx.lang_items().get(rustc_hir::LangItem::CloneFn),
        StructuralTrait::PartialEq => tcx.get_diagnostic_item(sym::cmp_partialeq_eq),
        StructuralTrait::Ord => tcx.get_diagnostic_item(sym::ord_cmp_method),
    };
    let (Some(method), Some(trivial_clone)) =
        (method, tcx.lang_items().get(rustc_hir::LangItem::TrivialClone))
    else {
        return Err(format!("missing `{wanted:?}` or `TrivialClone` for `{path}`"));
    };
    let mut walk = StructuralCheck {
        tcx,
        typing_env,
        wanted,
        method,
        trivial_clone,
        open: Vec::new(),
        copies: None,
    };
    walk.check(ty).map_err(|reason| {
        format!("`{path}` uses the `{wanted:?}` impl of `{ty:?}`, which is unsupported: {reason}")
    })?;
    Ok(walk)
}

/// The walk of [`check_structural`].
struct StructuralCheck<'tcx> {
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    wanted: StructuralTrait,
    /// The method of `wanted` that the model stands in for.
    method: DefId,
    trivial_clone: DefId,
    /// The types being checked, from the outermost in.
    open: Vec<ty::Ty<'tcx>>,
    /// How `clone` clones the elements that count, once there are any
    /// ([`check_structural_clone`]).
    copies: Option<bool>,
}

impl<'tcx> StructuralCheck<'tcx> {
    fn check(&mut self, part: ty::Ty<'tcx>) -> Result<()> {
        let (tcx, wanted) = (self.tcx, self.wanted);
        let is_leaf = match wanted {
            StructuralTrait::Clone => implements_trivial_clone(tcx, self.trivial_clone, part),
            StructuralTrait::PartialEq | StructuralTrait::Ord => {
                matches!(part.kind(), ty::Int(_) | ty::Uint(_) | ty::Bool | ty::Char)
            }
        };
        if is_leaf {
            return Ok(());
        }
        if self.open.contains(&part) {
            return Err(format!("`{part:?}` contains itself"));
        }
        self.open.push(part);
        match *part.kind() {
            ty::Tuple(fields) => fields.iter().try_for_each(|field| self.check(field))?,
            ty::Array(elem, _) => self.check(elem)?,
            ty::Slice(elem) => self.check_buffer(elem, false)?,
            ty::Adt(adt, args) if adt.did().is_local() => {
                if !self.has_derived_impl(part)? {
                    return Err(format!("the `{wanted:?}` impl of `{part:?}` is not derived"));
                }
                for field in adt.all_fields() {
                    let field_ty = tcx
                        .try_normalize_erasing_regions(self.typing_env, field.ty(tcx, args))
                        .map_err(|_| format!("a field type of `{part:?}` does not normalize"))?;
                    self.check(field_ty)?;
                }
            }
            _ if let Some(elem) = btree_set_elem(tcx, part) => self.check_buffer(elem, true)?,
            ty::Adt(adt, args) => match core_or_alloc_def_path(tcx, adt.did()).as_deref() {
                Some("core::option::Option") => self.check(args.type_at(0))?,
                Some("core::result::Result") => {
                    self.check(args.type_at(0))?;
                    self.check(args.type_at(1))?;
                }
                Some("alloc::vec::Vec" | "alloc::boxed::Box")
                    if is_global_allocator(tcx, args.type_at(1)) =>
                {
                    match args.type_at(0) {
                        slice if slice.is_slice() => self.check(slice)?,
                        elem => self.check_buffer(elem, false)?,
                    }
                }
                _ => return Err(format!("the `{wanted:?}` impl of `{part:?}` is not modeled")),
            },
            _ => return Err(format!("the `{wanted:?}` impl of `{part:?}` is not modeled")),
        }
        self.open.pop();
        Ok(())
    }

    /// Check the type `elem` of the elements of a buffer, or of a set. For
    /// `Clone`, note how the library clones them. A set clones them one by one
    /// ("`out_node.push(k.clone(), v.clone());`",
    /// `library/alloc/src/collections/btree/map.rs:257`).
    fn check_buffer(&mut self, elem: ty::Ty<'tcx>, in_set: bool) -> Result<()> {
        self.check(elem)?;
        if self.wanted != StructuralTrait::Clone {
            return Ok(());
        }
        let elem_ty = ty(self.tcx, elem)?;
        if elem_ty.is_bytewise_v2() || elem_ty.has_heap_handle_v2() {
            return Ok(());
        }
        let copied = !in_set && implements_trivial_clone(self.tcx, self.trivial_clone, elem);
        if *self.copies.get_or_insert(copied) != copied {
            return Err("the library clones some elements by copying their bytes and others \
                        one by one"
                .into());
        }
        Ok(())
    }

    /// Whether the `wanted` impl of `part` comes from the built-in derive.
    fn has_derived_impl(&self, part: ty::Ty<'tcx>) -> Result<bool> {
        let trait_args = match self.wanted {
            StructuralTrait::PartialEq => vec![part.into(), part.into()],
            StructuralTrait::Clone | StructuralTrait::Ord => vec![part.into()],
        };
        let args = self.tcx.mk_args(&trait_args);
        match ty::Instance::try_resolve(self.tcx, self.typing_env, self.method, args) {
            Ok(Some(ty::Instance { def: ty::InstanceKind::Item(method), .. })) => Ok(self
                .tcx
                .impl_of_assoc(method)
                .is_some_and(|imp| self.tcx.is_builtin_derived(imp))),
            _ => Err(format!("the `{:?}` method of `{part:?}` does not resolve", self.wanted)),
        }
    }
}
