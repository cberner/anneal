// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Check explicit typed capture and its separation from raw compiler arguments.
//!
//! Tests are organized into additive domain modules under `tests/ops/`
//! sharing harness utilities in `tests/typed_capture/common.rs`. They stay
//! in this single `typed_capture` integration test binary so Cargo discovery
//! and CI sharding need no manifest edits.

// These tests capture for `x86_64-unknown-linux-gnu`, whose standard library
// every x86-64 Linux toolchain has. `ops/targets.rs` and `ops/neon_targets.rs`
// also capture for other targets. They fail, and do not skip, on a toolchain
// without the standard library of a target in `anneal_testkit::CI_TARGETS`. For
// the rest they compile `core` from source, and skip only what needs `std`.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

#[path = "typed_capture/common.rs"]
mod common;

#[path = "ops/adapters.rs"]
mod adapters;
#[path = "ops/alloc_and_box.rs"]
mod alloc_and_box;
#[path = "ops/assume_stub.rs"]
mod assume_stub;
#[path = "ops/canonical_paths.rs"]
mod canonical_paths;
#[path = "ops/casts_and_pointers.rs"]
mod casts_and_pointers;
#[path = "ops/cli_and_namespace.rs"]
mod cli_and_namespace;
#[path = "ops/closures_and_abi.rs"]
mod closures_and_abi;
#[path = "ops/collections.rs"]
mod collections;
#[path = "ops/control_flow_and_drops.rs"]
mod control_flow_and_drops;
#[path = "ops/core_calls.rs"]
mod core_calls;
#[path = "ops/crate_scope_and_attributes.rs"]
mod crate_scope_and_attributes;
#[path = "ops/ctfe_and_consts.rs"]
mod ctfe_and_consts;
#[path = "ops/ctfe_audit_regressions.rs"]
mod ctfe_audit_regressions;
#[path = "ops/dyn_trait.rs"]
mod dyn_trait;
#[path = "ops/element_impls.rs"]
mod element_impls;
#[path = "ops/enums.rs"]
mod enums;
#[path = "ops/function_addresses.rs"]
mod function_addresses;
#[path = "ops/generic_items.rs"]
mod generic_items;
#[path = "ops/generics_and_mono.rs"]
mod generics_and_mono;
#[path = "ops/iterators.rs"]
mod iterators;
#[path = "ops/library_bodies.rs"]
mod library_bodies;
#[path = "ops/library_closures.rs"]
mod library_closures;
#[path = "ops/mir_observations.rs"]
mod mir_observations;
#[path = "ops/neon_targets.rs"]
mod neon_targets;
#[path = "ops/panic_args.rs"]
mod panic_args;
#[path = "ops/primitives_and_arith.rs"]
mod primitives_and_arith;
#[path = "ops/slice_ops.rs"]
mod slice_ops;
#[path = "ops/ref_holders.rs"]
mod ref_holders;
#[path = "ops/service_contracts.rs"]
mod service_contracts;
#[path = "ops/slices_and_arrays.rs"]
mod slices_and_arrays;
#[path = "ops/statics.rs"]
mod statics;
#[path = "ops/stored_cells.rs"]
mod stored_cells;
#[path = "ops/structs_and_tuples.rs"]
mod structs_and_tuples;
#[path = "ops/structural.rs"]
mod structural;
#[path = "ops/sysroot_and_externs.rs"]
mod sysroot_and_externs;
#[path = "ops/targets.rs"]
mod targets;
#[path = "ops/traits_and_exclude_trait.rs"]
mod traits_and_exclude_trait;
#[path = "ops/unchecked_references.rs"]
mod unchecked_references;
#[path = "ops/vec_ops.rs"]
mod vec_ops;
#[path = "ops/vec_raw_pointers.rs"]
mod vec_raw_pointers;
#[path = "ops/x86_features.rs"]
#[cfg(target_arch = "x86_64")]
mod x86_features;
#[path = "ops/x86_intrinsics.rs"]
#[cfg(target_arch = "x86_64")]
mod x86_intrinsics;
#[path = "ops/x86_tree_borrows.rs"]
#[cfg(target_arch = "x86_64")]
mod x86_tree_borrows;

// Keep the five `ci/contracts/assume_stub.toml` capture-property entrypoints
// directly in `typed_capture.rs` so contract lockstep checks stay satisfied
// without editing `ci/contracts/assume_stub.toml`.
#[test]
fn assume_stub_cli_and_attr_isolate_asm_target_feature_and_foreign_mod() {
    assume_stub::run_assume_stub_cli_and_attr_isolate_asm_target_feature_and_foreign_mod();
}

#[test]
fn assume_stub_scan_skips_synthetic_opaque_lifetime_def_ids_without_hir_id() {
    assume_stub::run_assume_stub_scan_skips_synthetic_opaque_lifetime_def_ids_without_hir_id();
}

#[test]
fn assume_stub_late_bound_regions_in_vec_and_option_box_do_not_ice() {
    assume_stub::run_assume_stub_late_bound_regions_in_vec_and_option_box_do_not_ice();
}

#[test]
fn assume_stub_cli_resolves_fn_despite_same_path_type_or_mod_siblings() {
    assume_stub::run_assume_stub_cli_resolves_fn_despite_same_path_type_or_mod_siblings();
}

#[test]
fn assume_stub_emits_schema_v5_external_stub_body() {
    assume_stub::run_assume_stub_emits_schema_v5_external_stub_body();
}
