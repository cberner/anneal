// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Recognition of trait impls that only combine the impls of a value's parts,
//! which the model evaluates on the value instead of calling them.

use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_span::def_id::DefId;

use super::{
    check_trivial_clone_arg, core_or_alloc_def_path, has_library_ops, implements_trivial_clone,
    is_global_allocator,
};
use crate::{
    extract::{Result, types::ty},
    ir,
};

/// Map the resolved callee `def_id`, whose path is `path`, to
/// [`ir::StructuralOp::Clone`] if it is `Clone::clone` of a `Vec` or a `Box`
/// that [`check_structural_clone`] accepts, and return `None` for any other
/// callee. `fn_args` are its generic arguments.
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
    if !matches!(
        path,
        "<alloc::vec::Vec<T, A> as core::clone::Clone>::clone"
            | "<alloc::boxed::Box<T, A> as core::clone::Clone>::clone"
            | "<alloc::boxed::Box<[T], A> as core::clone::Clone>::clone"
    ) {
        return Ok(None);
    }
    let Some(impl_did) = tcx.impl_of_assoc(def_id) else {
        return Err(format!("`{path}` is not an impl method"));
    };
    let cloned = tcx
        .try_normalize_erasing_regions(typing_env, tcx.type_of(impl_did).instantiate(tcx, fn_args))
        .map_err(|_| format!("the `Self` type of `{path}` does not normalize"))?;
    // A `Box` of `TrivialClone` values is `CoreCallOp::BoxClone`.
    if cloned.is_box() && check_trivial_clone_arg(tcx, fn_args, path).is_ok() {
        return Ok(None);
    }
    let copies = check_structural_clone(tcx, typing_env, cloned, path)?;
    let op = ir::StructuralOp::Clone { ty: ty(tcx, cloned)?, copies };
    Ok(Some(ir::CoreCallOp::Structural { op }))
}

/// Check that `cloned`'s `Clone` is structural: it rebuilds the value from
/// clones of its parts, in declaration order, and does nothing else, all the
/// way down. `Trusted.MirSemantics.cloneValV2` models exactly that, so capture
/// may state a library call that clones `cloned` without calling its impl.
///
/// Return how the library clones the elements of the buffers in `cloned`, or of
/// `cloned` itself if it is a slice: `true` if it copies their bytes, which it
/// does for `TrivialClone` types, and `false` if it clones them one by one
/// (`Trusted.MirSemantics.clonesBytesV2`). Two kinds of elements do not count,
/// because the model knows how the library clones them: one by one if they own
/// heap memory, and by their bytes if they are scalars or arrays of scalars.
/// The operation has one answer for all others, so a value for which the
/// library does both is refused.
///
/// Accepted are:
/// - every `TrivialClone` type, whose `clone` is a copy
///   ([`super::check_trivial_clone_arg`]);
/// - tuples and arrays of accepted types;
/// - `core`'s `Option` and `Result` and `alloc`'s `Vec` and `Box` with the
///   global allocator, over accepted types. Their impls clone the payload
///   (`library/core/src/{option,result}.rs`), copy the bytes of the elements,
///   or clone every element in order (`library/alloc/src/slice.rs:425-459`);
/// - a crate-local type whose impl the compiler's own `#[derive(Clone)]`
///   generated ([`TyCtxt::is_builtin_derived`], which also checks that the
///   impl came out of the built-in derive macro, not only for the
///   `#[automatically_derived]` attribute that any code can write), and whose
///   fields are all accepted. That derive clones each field of the value
///   (`compiler/rustc_builtin_macros/src/deriving/clone.rs:193-196`):
///
///   > "let subcall = |cx: &ExtCtxt<'_>, field: &FieldInfo| {
///   >     let args = thin_vec![field.self_expr.clone()];
///   >     cx.expr_call_global(field.span, fn_path.clone(), args)
///   > };"
///
/// Everything else is refused, above all a hand-written `Clone` anywhere in
/// the value, which can have any effect. So is a type that contains itself,
/// which the model does not clone.
///
/// The quotes are from `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`.
// RUSTC-WORKAROUND(#177): no interface says which items a `Vec` copies whole.
pub(in crate::extract) fn check_structural_clone<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    cloned: ty::Ty<'tcx>,
    path: &str,
) -> Result<bool> {
    let lang_items = tcx.lang_items();
    let (Some(trivial_clone), Some(clone_fn)) = (
        lang_items.get(rustc_hir::LangItem::TrivialClone),
        lang_items.get(rustc_hir::LangItem::CloneFn),
    ) else {
        return Err(format!("missing `Clone` lang items for `{path}`"));
    };
    let mut walk = StructuralClone {
        tcx,
        typing_env,
        trivial_clone,
        clone_fn,
        open: Vec::new(),
        copies: None,
    };
    walk.check(cloned).map_err(|reason| {
        format!("`{path}` clones `{cloned:?}`, which is unsupported: {reason}")
    })?;
    Ok(walk.copies.unwrap_or(true))
}

/// The walk of [`check_structural_clone`].
struct StructuralClone<'tcx> {
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    trivial_clone: DefId,
    clone_fn: DefId,
    /// The types being checked, from the outermost in.
    open: Vec<ty::Ty<'tcx>>,
    /// How the library clones the elements that count, once there are any.
    copies: Option<bool>,
}

impl<'tcx> StructuralClone<'tcx> {
    fn check(&mut self, part: ty::Ty<'tcx>) -> Result<()> {
        let tcx = self.tcx;
        if implements_trivial_clone(tcx, self.trivial_clone, part) {
            return Ok(());
        }
        if self.open.contains(&part) {
            return Err(format!("`{part:?}` contains itself"));
        }
        self.open.push(part);
        match *part.kind() {
            ty::Tuple(fields) => fields.iter().try_for_each(|field| self.check(field))?,
            ty::Array(elem, _) => self.check(elem)?,
            ty::Slice(elem) => self.check_buffer(elem)?,
            ty::Adt(adt, args) if adt.did().is_local() => {
                if !self.has_derived_impl(part)? {
                    return Err(format!("the `Clone` impl of `{part:?}` is not derived"));
                }
                for field in adt.all_fields() {
                    let field_ty = tcx
                        .try_normalize_erasing_regions(self.typing_env, field.ty(tcx, args))
                        .map_err(|_| format!("a field type of `{part:?}` does not normalize"))?;
                    self.check(field_ty)?;
                }
            }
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
                        elem => self.check_buffer(elem)?,
                    }
                }
                _ => return Err(format!("the `Clone` impl of `{part:?}` is not modeled")),
            },
            _ => return Err(format!("the `Clone` impl of `{part:?}` is not modeled")),
        }
        self.open.pop();
        Ok(())
    }

    /// Check the type `elem` of the elements of a buffer, and note how the
    /// library clones them.
    fn check_buffer(&mut self, elem: ty::Ty<'tcx>) -> Result<()> {
        self.check(elem)?;
        let elem_ty = ty(self.tcx, elem)?;
        if elem_ty.is_bytewise_v2() || elem_ty.has_heap_handle_v2() {
            return Ok(());
        }
        let copied = implements_trivial_clone(self.tcx, self.trivial_clone, elem);
        if *self.copies.get_or_insert(copied) != copied {
            return Err("the library clones some elements by copying their bytes and others \
                        one by one"
                .into());
        }
        Ok(())
    }

    /// Whether `<part as Clone>::clone` comes from the built-in derive.
    fn has_derived_impl(&self, part: ty::Ty<'tcx>) -> Result<bool> {
        let args = self.tcx.mk_args(&[part.into()]);
        match ty::Instance::try_resolve(self.tcx, self.typing_env, self.clone_fn, args) {
            Ok(Some(ty::Instance { def: ty::InstanceKind::Item(method), .. })) => Ok(self
                .tcx
                .impl_of_assoc(method)
                .is_some_and(|imp| self.tcx.is_builtin_derived(imp))),
            _ => Err(format!("`{part:?}::clone` does not resolve to an item")),
        }
    }
}
