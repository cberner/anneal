// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Classification of the calls whose contracts are in
//! `Trusted.MirSemantics.SliceContracts`, and of `get_unchecked_mut`.

use rustc_middle::ty::{self, TyCtxt};

use super::has_library_ops;
use crate::{
    extract::{Result, types::ty},
    ir,
};

/// Map the resolved `core` callee whose path is `path` to an operation on the
/// elements of a slice, or return `None` for any other callee. `fn_args` are
/// its generic arguments. `Trusted.MirSemantics` quotes the library source of
/// each operation.
///
/// The library function "`get_unchecked_mut<I>(&mut self, index: I)`" takes any
/// `SliceIndex`. The operation stands for the one with a `usize`.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/mod.rs#L684-L692
pub(in crate::extract) fn slice_core_call_op<'tcx>(
    tcx: TyCtxt<'tcx>,
    path: &str,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ir::CoreCallOp>> {
    let type_arg = |i: usize| {
        fn_args.types().nth(i).ok_or_else(|| format!("missing type argument {i} in `{path}`"))
    };
    Ok(Some(match path {
        "core::slice::<impl [T]>::get_unchecked_mut" => {
            let index = type_arg(1)?;
            if index != tcx.types.usize {
                return Err(format!("index type `{index:?}` in `{path}` is unsupported"));
            }
            ir::CoreCallOp::SliceGetUncheckedIndex
        }
        _ if !has_library_ops() => return Ok(None),
        "core::slice::<impl [T]>::swap" => {
            ir::CoreCallOp::Slice { op: ir::SliceOp::Swap { elem: ty(tcx, type_arg(0)?)? } }
        }
        "core::slice::<impl [T]>::reverse" => {
            ir::CoreCallOp::Slice { op: ir::SliceOp::Reverse { elem: ty(tcx, type_arg(0)?)? } }
        }
        "core::slice::<impl [T]>::binary_search" => {
            let elem = type_arg(0)?;
            let ir::Ty::Int(int) = ty(tcx, elem)? else {
                return Err(format!("`{path}` over `{elem:?}`, not an integer, is unsupported"));
            };
            ir::CoreCallOp::Slice { op: ir::SliceOp::BinarySearch(int) }
        }
        _ => return Ok(None),
    }))
}
