// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Whole-crate admission of immutable `static` items, which are captured
//! without fabricated bodies.

use rustc_middle::ty::{TyCtxt, TypingEnv};
use rustc_span::def_id::LocalDefId;

use super::{ExclusionIndex, ExtraAttr, check_const_hir_safety, check_non_callable_attrs};
use crate::{extract, mir_shared, tripwires};

/// Admit a `static` item that leaves nothing to prove, or say why it stays
/// refused.
///
/// No code of a static runs in the program. "The static initializer is a
/// constant expression evaluated at compile time", so an initializer that
/// panics or that the interpreter finds to have undefined behavior is a
/// compiler error, and "Static items do not call `drop` at the end of the
/// program." What remains is that every body which reads the static sees the
/// value of its initializer. Bodies read it as the bytes that
/// [`mir_shared::read_rodata_static`] returns, so an item is admitted only if
/// that function admits it. The function refuses a static whose memory can
/// differ from its initializer and one that holds a pointer.
///
/// The type needs no check here. No runtime code constructs the value, and a
/// body that names the static must translate the type of the reference.
///
/// The initializer passes the checks that `admit_const_item` applies to that
/// of a `const`: it has no `unsafe` block or inline assembly of its own, and
/// its MIR passes the tripwires and refers to no item that `--exclude-trait`
/// leaves out.
/// https://github.com/rust-lang/reference/blob/ad35aca481751a06afeb23820a672b0f3b11a476/src/items/static-items.md
pub(in crate::capture) fn admit_static_item(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
    exclusion_index: &ExclusionIndex,
    crate_facts: &tripwires::CrateFacts<'_>,
) -> extract::Result<()> {
    let context = "whole-crate obligation is unsupported: Static";
    // This refuses foreign and compiler-generated statics, which own no HIR
    // body for the checks below.
    mir_shared::read_rodata_static(tcx, def.to_def_id())
        .map_err(|reason| format!("{context}: {reason}"))?;
    check_non_callable_attrs(tcx, def, ExtraAttr::None, context)?;
    check_const_hir_safety(tcx, def, false, context)?;
    let ctfe_mir = tcx.mir_for_ctfe(def.to_def_id());
    if ctfe_mir.tainted_by_errors.is_some() {
        return Err(format!("{context}: initializer MIR tainted by compiler errors"));
    }
    let def_path = extract::canonical_def_path(tcx, def);
    tripwires::check_mir_body(crate_facts, &def_path, ctfe_mir)?;
    exclusion_index
        .check_body_disjoint(tcx, TypingEnv::fully_monomorphized(), ctfe_mir)
        .map_err(|reason| format!("{context}: {reason}"))
}
