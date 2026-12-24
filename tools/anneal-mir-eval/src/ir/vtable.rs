// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Vtables of the trait objects that a captured program builds.

use alloc::vec::Vec;

use serde::{Deserialize, Serialize};

use super::Ty;

/// One method of a [`VtableDesc`] (`Trusted.MirAst.VTableMethodEntry`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VtableMethod {
    pub slot_idx: usize,
    /// Index of the method's body in the program.
    pub callee: usize,
    /// Whether the receiver is `&mut self`.
    #[serde(default, skip_serializing_if = "core::ops::Not::not")]
    pub requires_mut: bool,
}

/// Vtable of one trait for one concrete type (`Trusted.MirAst.VTableDesc`).
/// A trait-object pointer names it by its index in `Program::vtables`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VtableDesc {
    pub trait_id: u32,
    pub concrete_ty: Ty,
    pub size: u64,
    pub align_log2: u32,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub methods: Vec<VtableMethod>,
}
