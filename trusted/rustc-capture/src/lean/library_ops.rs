// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Rendering of the families of `Trusted.MirAst.CoreCallOp`.

use super::{TyDefs, ty_at};
use crate::ir::{BTreeSetOp, SliceOp, StructuralOp, VecOp};

pub(super) fn structural_op(tys: &TyDefs, op: &StructuralOp, indent: usize) -> String {
    match op {
        StructuralOp::Clone { ty, copies } => family(
            "structural",
            "StructuralOp.clone",
            &[ty_at(tys, ty, indent), copies.to_string()],
        ),
        StructuralOp::Eq { ty, is_ne } => {
            family("structural", "StructuralOp.eq", &[ty_at(tys, ty, indent), is_ne.to_string()])
        }
        StructuralOp::Cmp { ty } => {
            family("structural", "StructuralOp.cmp", &[ty_at(tys, ty, indent)])
        }
    }
}

pub(super) fn slice_op(tys: &TyDefs, op: &SliceOp, indent: usize) -> String {
    match op {
        SliceOp::Swap { elem } => family("slice", "SliceOp.swap", &[ty_at(tys, elem, indent)]),
        SliceOp::Reverse { elem } => {
            family("slice", "SliceOp.reverse", &[ty_at(tys, elem, indent)])
        }
        SliceOp::BinarySearch(int) => family(
            "slice",
            "SliceOp.binarySearch",
            &[format!("Trusted.MirAst.IntWidth.{}", int.width.lean_name()), int.signed.to_string()],
        ),
    }
}

pub(super) fn vec_op(tys: &TyDefs, op: &VecOp, indent: usize) -> String {
    let (constructor, args) = match op {
        VecOp::IsEmpty => ("isEmpty", vec![]),
        VecOp::Clear => ("clear", vec![]),
        VecOp::Truncate => ("truncate", vec![]),
        VecOp::Pop => ("pop", vec![]),
        VecOp::Insert => ("insert", vec![]),
        VecOp::PushDrop => ("pushDrop", vec![]),
        VecOp::Remove => ("remove", vec![]),
        VecOp::SwapRemove => ("swapRemove", vec![]),
        VecOp::ExtendVec => ("extendVec", vec![]),
        VecOp::IndexRange { mutability } => {
            ("indexRange", vec![format!("Trusted.MirAst.Mutability.{}", mutability.lean_name())])
        }
        VecOp::FromElem { elem, copies, zeroes } => {
            ("fromElem", vec![ty_at(tys, elem, indent), copies.to_string(), zeroes.to_string()])
        }
        VecOp::FromSlice { elem, copies } => {
            ("fromSlice", vec![ty_at(tys, elem, indent), copies.to_string()])
        }
        VecOp::MemTake { ty } => ("memTake", vec![ty_at(tys, ty, indent)]),
    };
    family("vec", &format!("VecOp.{constructor}"), &args)
}

pub(super) fn btree_set_op(tys: &TyDefs, op: &BTreeSetOp, indent: usize) -> String {
    let (constructor, elem) = match op {
        BTreeSetOp::New { elem } => ("new", elem),
        BTreeSetOp::Len { elem } => ("len", elem),
        BTreeSetOp::Contains { elem } => ("contains", elem),
        BTreeSetOp::Insert { elem } => ("insert", elem),
    };
    family("btreeSet", &format!("BTreeSetOp.{constructor}"), &[ty_at(tys, elem, indent)])
}

/// The operation `constructor args` of the family `CoreCallOp.{name}`.
fn family(name: &str, constructor: &str, args: &[String]) -> String {
    let mut op = format!("(Trusted.MirAst.CoreCallOp.{name} (Trusted.MirAst.{constructor}");
    for arg in args {
        op.push(' ');
        op.push_str(arg);
    }
    op + "))"
}
