// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Classification of the library calls that clone, move, or drop the elements
//! of a `Vec`.

use rustc_hir::LangItem;
use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_span::DUMMY_SP;
use rustc_trait_selection::infer::{InferCtxtExt as _, TyCtxtInferExt as _};

use super::{
    check_alloc_global_arg, check_structural_clone, check_trivial_clone_arg,
    core_or_alloc_def_path, core_range, is_global_allocator,
};
use crate::{
    extract::{
        Result,
        drops::check_callee_drop_glue,
        types::{current_aliasing_mode, ty},
    },
    ir,
};

#[cfg(test)]
mod tests;

/// Whether capture knows the operations of `ir/library_ops.rs`. Only the
/// sequential model has rules for them. In the other modes the calls stay
/// refused, because every run that gets to one would fault.
pub(super) fn has_library_ops() -> bool {
    current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
}

/// Map the resolved `core` or `alloc` callee whose path is `path` to an
/// operation that clones, moves, or drops elements, or return `None` for any
/// other callee. `fn_args` are its generic arguments.
///
/// The library source of each operation is quoted in
/// `Trusted.MirSemantics.VecContracts`. Two callees are captured as the
/// operation they forward to. At `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`:
/// - `<Vec<T> as From<&[T]>>::from(s)` is "s.to_vec()"
///   (`library/alloc/src/vec/mod.rs:4355`);
/// - `<Vec<T> as Extend<&T>>::extend(iter)` is
///   "self.spec_extend(iter.into_iter())" (`:4235`). For a slice of
///   `TrivialClone` elements, that is
///   (`library/alloc/src/vec/spec_extend.rs:55-56`)
///
///   > "let slice = iterator.as_slice();
///   > unsafe { self.append_elements(slice) };"
///
///   which `Vec::extend_from_slice` does as well, with
///   "self.spec_extend(other.iter())" (`library/alloc/src/vec/mod.rs:3564`).
///   A `&Vec<T>` is an operation of its own. This refuses other arguments, for
///   which capture runs the body that `extract::expand` builds instead.
///
/// Some of these functions drop elements: `clear` and `truncate` the ones that
/// they remove, `from_elem` its argument if the new `Vec` is empty, and
/// `insert` its argument if it panics. They are refused for an element type
/// whose drop glue the model does not run ([`check_callee_drop_glue`]). `push`
/// has a rule of its own ([`push_op`]).
pub(in crate::extract) fn vec_core_call_op<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    path: &str,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ir::CoreCallOp>> {
    if !has_library_ops() {
        return Ok(None);
    }
    let types: Vec<ty::Ty<'tcx>> = fn_args.types().collect();
    let type_arg = |i: usize| {
        types.get(i).copied().ok_or_else(|| format!("missing type argument {i} in `{path}`"))
    };
    let global_alloc = |i: usize| {
        if is_global_allocator(tcx, type_arg(i)?) {
            Ok(())
        } else {
            Err(format!("non-Global allocator in `{path}` is unsupported"))
        }
    };
    let vec = |op| ir::CoreCallOp::Vec { op };
    Ok(Some(match path {
        "alloc::vec::from_elem" => {
            let elem = type_arg(0)?;
            let copies = check_structural_clone(tcx, typing_env, elem, path)?;
            check_callee_drop_glue(tcx, typing_env, elem, path)?;
            let zeroes = from_elem_zeroes(tcx, typing_env, elem, path)?;
            vec(ir::VecOp::FromElem { elem: ty(tcx, elem)?, copies, zeroes })
        }
        "alloc::slice::<impl [T]>::to_vec"
        | "<alloc::vec::Vec<T> as core::convert::From<&[T]>>::from" => {
            let elem = type_arg(0)?;
            let slice = ty::Ty::new_slice(tcx, elem);
            let copies = check_structural_clone(tcx, typing_env, slice, path)?;
            vec(ir::VecOp::FromSlice { elem: ty(tcx, elem)?, copies })
        }
        "alloc::vec::Vec::<T, A>::is_empty" => {
            global_alloc(1)?;
            vec(ir::VecOp::IsEmpty)
        }
        "alloc::vec::Vec::<T, A>::clear" => {
            global_alloc(1)?;
            check_callee_drop_glue(tcx, typing_env, type_arg(0)?, path)?;
            vec(ir::VecOp::Clear)
        }
        "alloc::vec::Vec::<T, A>::truncate" => {
            global_alloc(1)?;
            check_callee_drop_glue(tcx, typing_env, type_arg(0)?, path)?;
            vec(ir::VecOp::Truncate)
        }
        "alloc::vec::Vec::<T, A>::pop" => {
            global_alloc(1)?;
            vec(ir::VecOp::Pop)
        }
        "alloc::vec::Vec::<T, A>::insert" => {
            global_alloc(1)?;
            check_callee_drop_glue(tcx, typing_env, type_arg(0)?, path)?;
            vec(ir::VecOp::Insert)
        }
        "alloc::vec::Vec::<T, A>::remove" => {
            global_alloc(1)?;
            vec(ir::VecOp::Remove)
        }
        "alloc::vec::Vec::<T, A>::swap_remove" => {
            global_alloc(1)?;
            vec(ir::VecOp::SwapRemove)
        }
        "<alloc::vec::Vec<T, A> as core::iter::traits::collect::Extend<&'a T>>::extend" => {
            global_alloc(1)?;
            let (elem, source) = (type_arg(0)?, type_arg(2)?);
            check_trivial_clone_arg(tcx, tcx.mk_args(&[elem.into()]), path)?;
            match *source.kind() {
                ty::Ref(_, slice, ty::Mutability::Not) if *slice.kind() == ty::Slice(elem) => {
                    ir::CoreCallOp::VecExtendFromSlice
                }
                ty::Ref(_, other, ty::Mutability::Not)
                    if matches!(ty(tcx, other), Ok(ir::Ty::Vec { .. })) =>
                {
                    vec(ir::VecOp::ExtendVec)
                }
                _ => {
                    return Err(format!(
                        "`{path}` from `{source:?}`, not a slice or `Vec`, is unsupported"
                    ));
                }
            }
        }
        "core::mem::take" => {
            let taken = type_arg(0)?;
            check_modeled_default(tcx, taken, path)?;
            vec(ir::VecOp::MemTake { ty: ty(tcx, taken)? })
        }
        _ => return Ok(None),
    }))
}

/// The operation for a call of `Vec::<elem>::push`, whose path is `path`.
///
/// The call drops its argument only when it panics because the `Vec` cannot
/// grow. So an element type whose drop glue the model does not run
/// ([`check_callee_drop_glue`]) does not rule the call out, as it does for
/// `Vec::insert`: it has the operation [`ir::VecOp::PushDrop`], for which that
/// panic is unsupported. Only the default model knows this operation.
pub(super) fn push_op<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    elem: ty::Ty<'tcx>,
    path: &str,
) -> Result<ir::CoreCallOp> {
    // A path element moves a page owner into the buffer. Distinguish that
    // operation before the interpreter consumes the operands.
    if ty(tcx, elem).is_ok_and(|elem| elem.is_path_element()) {
        return Ok(ir::CoreCallOp::VecPushPath);
    }
    match check_callee_drop_glue(tcx, typing_env, elem, path) {
        Ok(()) => Ok(ir::CoreCallOp::VecPush),
        Err(_) if has_library_ops() => Ok(ir::CoreCallOp::Vec { op: ir::VecOp::PushDrop }),
        Err(reason) => Err(reason),
    }
}

/// The [`ir::VecOp::IndexRange`] for `Vec::index` or `Vec::index_mut` if the
/// index is a `core::ops` range over `usize`. These are the index types of
/// `Trusted.MirSemantics.sliceRangeBoundsV2`.
pub(in crate::extract) fn vec_index_range_op<'tcx>(
    tcx: TyCtxt<'tcx>,
    path: &str,
    fn_args: ty::GenericArgsRef<'tcx>,
    mutability: ir::Mutability,
) -> Result<Option<ir::CoreCallOp>> {
    let is_usize_range = fn_args.types().nth(1).is_some_and(|index| {
        matches!(*index.kind(), ty::Adt(adt, args)
            if core_range(tcx, adt.did()).is_some()
                && args.types().all(|bound| bound == tcx.types.usize))
    });
    if !is_usize_range || !has_library_ops() {
        return Ok(None);
    }
    check_alloc_global_arg(tcx, fn_args, 2, path)?;
    Ok(Some(ir::CoreCallOp::Vec { op: ir::VecOp::IndexRange { mutability } }))
}

/// Whether `vec![x; n]` fills its buffer with zero bytes, padding included, if
/// every byte of `x: elem` that has a value is zero
/// (`Trusted.MirSemantics.evalVecFromElemOutcome`).
///
/// It does so if `x.is_zero()` holds for the trait `IsZero` of `alloc`
/// (`library/alloc/src/vec/is_zero.rs`). For a number, `bool`, `char`, or
/// `Option`, `is_zero` is true for exactly the value with these bytes. For a
/// tuple, it is true if it is for every field, and for an array of `N`
/// elements, according to `:51-57,63-80`:
///
/// > "default fn is_zero(&self) -> bool {
/// > ...
/// >     N == 0
/// > }"
///
/// > "if T::IS_ZST {
/// > ...
/// >     self.get(0).is_none_or(IsZero::is_zero)
/// > } else {
/// > ...
/// >     N <= 16 && self.iter().all(IsZero::is_zero)
/// > }"
///
/// The quotes are from `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`.
// RUSTC-WORKAROUND(#177): no interface says when `vec![x; n]` writes zeros.
fn from_elem_zeroes<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    elem: ty::Ty<'tcx>,
    path: &str,
) -> Result<bool> {
    let alloc = tcx.require_lang_item(LangItem::OwnedBox, DUMMY_SP).krate;
    let is_zero = tcx.traits(alloc).iter().copied().find(|&def_id| {
        core_or_alloc_def_path(tcx, def_id).as_deref() == Some("alloc::vec::is_zero::IsZero")
    });
    let Some(is_zero) = is_zero else {
        return Err(format!("missing trait `IsZero` for `{path}`"));
    };
    let (infcx, param_env) = tcx.infer_ctxt().build_with_typing_env(typing_env);
    let mut parts = vec![elem];
    while let Some(part) = parts.pop() {
        if !infcx.type_implements_trait(is_zero, [part], param_env).must_apply_modulo_regions() {
            return Ok(false);
        }
        match *part.kind() {
            ty::Int(_) | ty::Uint(_) | ty::Float(_) | ty::Bool | ty::Char => {}
            ty::Adt(adt, _) if tcx.is_lang_item(adt.did(), LangItem::Option) => {}
            ty::Tuple(fields) => parts.extend(fields),
            ty::Array(elem, len) => {
                let Some(len) = len.try_to_target_usize(tcx) else {
                    return Err(format!("`{path}` on `{part:?}` is unsupported: unknown length"));
                };
                let layout = tcx
                    .layout_of(typing_env.as_query_input(elem))
                    .map_err(|err| format!("`{path}` on `{part:?}` is unsupported: {err}"))?;
                if len > 16 && !layout.is_zst() {
                    return Ok(false);
                }
                if len > 0 {
                    parts.push(elem);
                }
            }
            _ => {
                return Err(format!("the `IsZero` impl of `{part:?}` for `{path}` is not modeled"));
            }
        }
    }
    Ok(true)
}

/// Check that `<taken as Default>::default()` is a value that
/// `Trusted.MirSemantics.defaultOwnedValV2` models: `0`, `false`, `None`, or an
/// empty `Vec`.
fn check_modeled_default<'tcx>(tcx: TyCtxt<'tcx>, taken: ty::Ty<'tcx>, path: &str) -> Result<()> {
    let modeled = match *taken.kind() {
        ty::Int(_) | ty::Uint(_) | ty::Bool => true,
        ty::Adt(adt, args) => match core_or_alloc_def_path(tcx, adt.did()).as_deref() {
            Some("core::option::Option") => true,
            Some("alloc::vec::Vec") => is_global_allocator(tcx, args.type_at(1)),
            _ => false,
        },
        _ => false,
    };
    if modeled {
        Ok(())
    } else {
        Err(format!("`{path}` on `{taken:?}` is unsupported: its default value is not modeled"))
    }
}
