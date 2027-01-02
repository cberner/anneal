// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Deterministic small-step MIR evaluator (`eval_body` / `MachineState`)
//! aligned with `Trusted.MirSemantics.{State,Step,Boundary}` across both
//! Profile v1 and Profile v2. Both run intra-crate `Call` and pinned
//! `SysrootCall`. Profile v2 adds caller memory, references, raw pointers,
//! slices, iterators, x86 vectors, `CoreCall`, `Assert`, and moves out of tuple
//! fields.

mod admission_v2;
mod bytes_v2;
mod calls_v2;
mod casts_v2;
mod cells_v2;
mod copy_hazard_v2;
mod downcast_v2;
mod drops_v2;
mod enums_v2;
mod heap_v2;
mod iterators_v2;
mod library_ops_v2;
mod num_v2;
mod options_v2;
mod owning_iterators_v2;
mod pointers_v2;
mod simd_v2;
mod slices_v2;
mod step_v2;
mod unions_v2;
mod values_v2;
mod vec_ops_v2;
mod x86_dispatch_v2;
mod x86_ops_v2;

use alloc::{
    borrow::Cow, boxed::Box, collections::BTreeSet, format, string::String, sync::Arc, vec,
    vec::Vec,
};

use serde::{Deserialize, Serialize};

pub(crate) use self::admission_v2::body_operands;
pub use self::admission_v2::single_array_access_v2;
use self::{
    admission_v2::{
        assert_condition_types_valid, body_has_fn_ptr_source_v2, body_returns_fn_ptr_v2,
        body_returns_nested_ref_v2, body_takes_ptr_in_cell_v2, check_reachable_targets_v2,
    },
    casts_v2::{
        box_as_ref_v2, raw_ptr_from_parts_v2, transmute_v2, union_from_field_v2, unsize_to_dyn_v2,
    },
    copy_hazard_v2::check_assign_copy_hazard_v2,
    downcast_v2::{
        project_memory_place_v2, projs_downcast_mut_unsafe_v2, projs_downcast_non_option_v2,
        projs_have_downcast,
    },
    enums_v2::{mem_discriminant_v2, variant_discriminant_v2},
    iterators_v2::{body_iterator_uses_valid_v2, contains_iterator},
    unions_v2::{read_union_part_v2, union_discriminant_v2},
    x86_dispatch_v2::build_covers_x86,
};
use crate::{
    ir::{
        AggregateKind, BTreeSetOp, BinOp, Block, Body, CastKind, ConstLit, CoreCallOp, IntTy,
        IntWidth, Mutability, Operand, Place, Program, ProjectionElem, RodataByte, Rvalue,
        Statement, SysrootNumKind, SysrootNumOp, Terminator, Ty, UnOp, UnwindAction, VecOp,
        X86Features,
    },
    memory::{
        CallerMemory, LayoutData, MemPlace, MemoryState, TargetEndian, decode_val, decode_variant,
        deinit_indirect, encode_val, entry_args_disjoint, entry_ownership_ok, entry_refs_valid,
        eval_const_lit, has_escaping_rodata_ptr, int_layout, layout_of_ty, leaves_caller_safe,
        load_indirect, offset_is_aligned, ptr_add_in_mem, ref_or_refs_valid, ref_valid_in_mem,
        span_fault, store_indirect, str_slice_utf8_in_mem, valid_caller_memory,
    },
    ops::{eval_bin_op, eval_float_cmp, eval_float_neg, eval_int_to_int_cast, eval_un_op},
    target::{TargetLayout, with_target_layout},
    value::{
        AllocByte, FaultDetail, FaultKind, OrderingVal, PtrVal, ScalarVal, UbClass, Val,
        check_args_match, check_val, enum_admitted, has_handle_slice_ptr_v2, has_heap_handle_v2,
        has_provenance, is_data_ty_v2, is_int_like_ty, is_owned_data_ty_v2,
        is_primitive_readable_ty, is_rec_ty_well_formed, is_supported_pointee_v2,
        is_supported_v1_local_ty, is_supported_v2_local_ty, is_unicode_scalar, is_zst_enum_ty,
        simd_int_elem, unfolded, val_words_fit_target,
    },
};

/// Evaluation query matching `Trusted.MirModel.Query`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Query {
    pub args: Vec<Val>,
    #[serde(default)]
    pub caller_mem: CallerMemory,
}

/// Storage state of a single MIR local slot (`Trusted.MirModel.LocalSlot`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum LocalSlot {
    Dead,
    Immediate {
        val: Option<Val>,
    },
    PartialTuple {
        fields: Vec<Option<Val>>,
    },
    /// An enum whose variant `variant` lost its only field to a move. The drop
    /// glue that `rustc` generates still reads the discriminant.
    MovedEnum {
        variant: u32,
    },
    Indirect {
        place: MemPlace,
    },
}

/// Return continuation of a nested call frame.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallReturnTarget {
    pub block_idx: Option<usize>,
    pub dst_local: u32,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub dst_projection: Vec<ProjectionElem>,
}

/// Active call stack frame (`Trusted.MirSemantics.FrameState`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FrameState {
    pub def_id: usize,
    pub block_idx: usize,
    pub stmt_idx: usize,
    pub locals: Vec<LocalSlot>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub sysroot_op: Option<SysrootNumOp>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub return_to: Option<CallReturnTarget>,
}

/// Observable terminal value matching `Trusted.MirModel.TerminalOut`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum TerminalOut {
    Returned { ret: Val, caller_mem: CallerMemory },
    Unwound { caller_mem: CallerMemory },
}

/// Result of running an evaluation trace to completion, abort, fault, or fuel
/// limit.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case")]
pub enum Outcome {
    Returned(TerminalOut),
    /// Process abort with the caller-visible memory at that point
    /// (`Trusted.MirSemantics.TerminalOut.aborted`), from a Profile v2
    /// `CoreCallOp::PanicAbort`, failing safe `Terminator::Assert`, or
    /// panicking `CoreCallOp` (such as `Option::unwrap` on `None`) under
    /// `-Cpanic=abort`.
    Aborted {
        caller_mem: CallerMemory,
    },
    Fault(FaultDetail),
    OutOfFuel,
}

/// Execution profile enforcing either Profile v1 or Profile v2 semantics
/// matching `Trusted.MirSemantics`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EvalProfile {
    /// Profile v1 (`mir_profile_version == 1`): scalars/enums/overflow pairs
    /// with multi-frame intra-crate `Call` and pinned `SysrootCall`.
    StrictV1,
    /// Profile v2 (`mir_profile_version == 2`): multi-frame execution with
    /// caller memory, references, raw pointers, slices, iterators, vectors,
    /// `CoreCall`, and `Assert`. `SysrootCall` runs without a frame.
    ProfileV2,
}

/// Configuration knobs for MIR stepping.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EvalConfig {
    /// Selected semantic profile (`StrictV1` vs `ProfileV2`).
    pub profile: EvalProfile,
    /// Target memory byte order (`TargetEndian::Big` for Profile v1, that of
    /// the program's target for Profile v2).
    pub endian: TargetEndian,
    /// Record per-step execution events inside [`StepTrace`].
    pub record_events: bool,
    /// The features that the detectors (`CoreCallOp::X86Detect`) report on the
    /// modeled machine, each independent of the others as in
    /// `Trusted.MirSemantics.onX86Machine`. The evaluator never asks the host
    /// CPU.
    pub x86_features: X86Features,
}

impl Default for EvalConfig {
    fn default() -> Self {
        Self::profile_v1()
    }
}

impl EvalConfig {
    /// Profile v1 configuration matching
    /// `Trusted.MirSemantics.profileTargetEndian`.
    pub const fn profile_v1() -> Self {
        Self {
            profile: EvalProfile::StrictV1,
            endian: TargetEndian::Big,
            record_events: true,
            x86_features: X86Features::EMPTY,
        }
    }

    /// Profile v2 configuration matching
    /// `Trusted.MirSemantics.profileV2TargetEndian`, on a machine whose x86
    /// feature detectors all answer `false`.
    pub const fn profile_v2(endian: TargetEndian) -> Self {
        Self {
            profile: EvalProfile::ProfileV2,
            endian,
            record_events: true,
            x86_features: X86Features::EMPTY,
        }
    }

    /// Set the features that the x86 feature detectors report.
    pub const fn with_x86_features(mut self, features: X86Features) -> Self {
        self.x86_features = features;
        self
    }

    /// Profile v2 in the byte order `endian`, or in that of the program's
    /// target if none is given. Refuse an order that the target does not have.
    pub fn profile_v2_for(
        program: &Program,
        endian: Option<TargetEndian>,
    ) -> Result<Self, FaultDetail> {
        let endian = endian.or(program.target.byte_order()).unwrap_or(TargetEndian::Little);
        check_byte_order_v2(program, endian)?;
        Ok(Self::profile_v2(endian))
    }

    /// Select the configuration matching `program.mir_profile_version` (`1` ->
    /// Profile v1, `2` -> [`Self::profile_v2_for`]), failing closed on any
    /// other version.
    pub fn for_program(
        program: &Program,
        manifest_endian: Option<TargetEndian>,
    ) -> Result<Self, FaultDetail> {
        match program.mir_profile_version {
            1 => Ok(Self::profile_v1()),
            2 => Self::profile_v2_for(program, manifest_endian),
            other => Err(FaultDetail::unsupported(format!(
                "unsupported mir_profile_version {other} (expected 1 or 2)"
            ))),
        }
    }

    pub const fn is_strict_profile_v1(&self) -> bool {
        matches!(self.profile, EvalProfile::StrictV1)
    }

    pub const fn enable_profile_v2(&self) -> bool {
        matches!(self.profile, EvalProfile::ProfileV2)
    }
}

/// Single step transition summary emitted in [`StepTrace::events`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StepEvent {
    pub step: usize,
    pub def_id: usize,
    pub block_idx: usize,
    pub stmt_idx: usize,
    pub kind: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fault: Option<FaultDetail>,
}

/// Complete trace returned by [`eval_body`], [`eval_body_with_config`], and
/// [`eval_body_with_query`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StepTrace {
    pub body_id: usize,
    pub identity: String,
    pub steps_executed: usize,
    pub fuel_limit: usize,
    pub outcome: Outcome,
    pub events: Vec<StepEvent>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub final_state: Option<MachineState>,
    /// x86 features that the modeled machine reported to feature detection.
    #[serde(default, skip_serializing_if = "X86Features::is_empty")]
    pub x86_features: X86Features,
}

/// Single-step result before fuel accounting (`StepResult`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepOutcome {
    Stepped { summary: String },
    Done(TerminalOut),
    Aborted { caller_mem: CallerMemory },
    Fault(FaultDetail),
}

/// Addresses `(alloc_id, offset)` that a move left uninitialized.
type MoveDeinitBytes = Arc<BTreeSet<(u64, u64)>>;

/// Running machine state of the concrete MIR stepper
/// (`Trusted.MirSemantics.State`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MachineState {
    pub frames: Vec<FrameState>,
    pub caller_mem: CallerMemory,
    pub mem: MemoryState,
    pub step_count: usize,
    #[serde(skip)]
    moved_locals_per_frame: Vec<BTreeSet<u32>>,
    /// Bytes that a move left uninitialized. Shared with the copy that a
    /// Profile v2 step keeps for rollback, so writers go through
    /// [`Arc::make_mut`] and only when they change the set.
    #[serde(skip)]
    move_deinit_bytes: MoveDeinitBytes,
}

/// Underlying MIR binary operator implemented by each [`SysrootNumKind`],
/// matching `Trusted.MirSemantics.sysrootNumBinOp`.
pub const fn sysroot_num_bin_op(kind: SysrootNumKind) -> BinOp {
    match kind {
        SysrootNumKind::UncheckedAdd => BinOp::AddUnchecked,
        SysrootNumKind::UncheckedSub => BinOp::SubUnchecked,
        SysrootNumKind::UncheckedMul => BinOp::MulUnchecked,
        SysrootNumKind::WrappingAdd => BinOp::Add,
        SysrootNumKind::WrappingSub => BinOp::Sub,
        SysrootNumKind::WrappingMul => BinOp::Mul,
    }
}

/// Pinned synthetic MIR [`Body`] for a verified `core::num` sysroot call,
/// matching `Trusted.MirSemantics.sysrootNumBody`.
pub fn sysroot_num_body(op: SysrootNumOp) -> Body {
    let ty = Ty::Int(op.ty);
    let is_unsafe = matches!(
        op.kind,
        SysrootNumKind::UncheckedAdd | SysrootNumKind::UncheckedSub | SysrootNumKind::UncheckedMul
    );
    Body {
        arg_count: 2,
        is_unsafe,
        target_feature: None,
        local_tys: vec![ty.clone(), ty.clone(), ty],
        blocks: vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                projection: Vec::new(),
                value: Rvalue::Binary {
                    op: sysroot_num_bin_op(op.kind),
                    left: Operand::Copy { local: 1, projection: Vec::new() },
                    right: Operand::Copy { local: 2, projection: Vec::new() },
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        identity: String::from("core::num::sysroot"),
        ..Body::default()
    }
}

fn active_frame_body<'a>(program: &'a Program, frame: &FrameState) -> Option<Cow<'a, Body>> {
    match frame.sysroot_op {
        Some(op) => Some(Cow::Owned(sysroot_num_body(op))),
        None => program.bodies.get(frame.def_id).map(Cow::Borrowed),
    }
}

fn proj_elem_mentions_local_v2(elem: &ProjectionElem, lid: u32) -> bool {
    match elem {
        ProjectionElem::Index { local } => *local == lid,
        ProjectionElem::Deref
        | ProjectionElem::Field { .. }
        | ProjectionElem::ConstantIndex { .. }
        | ProjectionElem::Subslice { .. }
        | ProjectionElem::Downcast { .. }
        | ProjectionElem::Unsupported => false,
    }
}

fn place_parts_mention_local_v2(local: u32, proj: &[ProjectionElem], lid: u32) -> bool {
    local == lid || proj.iter().any(|e| proj_elem_mentions_local_v2(e, lid))
}

fn place_mentions_local_v2(place: &Place, lid: u32) -> bool {
    place_parts_mention_local_v2(place.local, &place.projection, lid)
}

fn operand_mentions_local_v2(op: &Operand, lid: u32) -> bool {
    op.as_place().is_some_and(|(local, proj, _)| place_parts_mention_local_v2(local, proj, lid))
}

fn rvalue_mentions_local_v2(rv: &Rvalue, lid: u32) -> bool {
    match rv {
        Rvalue::Use { operand, .. }
        | Rvalue::UseRetag { operand }
        | Rvalue::Unary { operand, .. }
        | Rvalue::Cast { operand, .. }
        | Rvalue::ReifyFnPtr { operand, .. }
        | Rvalue::Repeat { operand, .. }
        | Rvalue::AggregateRangeTo { end: operand, .. }
        | Rvalue::AggregateRangeFrom { start: operand, .. } => {
            operand_mentions_local_v2(operand, lid)
        }
        Rvalue::AggregateOption { payload, .. } => {
            payload.as_ref().is_some_and(|op| operand_mentions_local_v2(op, lid))
        }
        Rvalue::AggregateUnion { val, .. } => operand_mentions_local_v2(val, lid),
        Rvalue::Binary { left, right, .. }
        | Rvalue::AggregateRange { start: left, end: right, .. }
        | Rvalue::AggregateRawPtr { data_ptr: left, meta: right, .. } => {
            operand_mentions_local_v2(left, lid) || operand_mentions_local_v2(right, lid)
        }
        Rvalue::Discriminant { place }
        | Rvalue::Ref { place, .. }
        | Rvalue::AddressOf { place, .. }
        | Rvalue::FakeAddressOf { place } => place_mentions_local_v2(place, lid),
        Rvalue::AggregateTuple { fields }
        | Rvalue::AggregateStruct { fields, .. }
        | Rvalue::AggregateAdtEnum { fields, .. }
        | Rvalue::Aggregate { fields, .. } => {
            fields.iter().any(|op| operand_mentions_local_v2(op, lid))
        }
        Rvalue::AggregateArray { elems, .. } => {
            elems.iter().any(|op| operand_mentions_local_v2(op, lid))
        }
        Rvalue::AggregateOrdering { .. } | Rvalue::Unsupported => false,
    }
}

fn terminator_mentions_local_v2(term: &Terminator, lid: u32) -> bool {
    match term {
        Terminator::Goto { .. }
        | Terminator::Ret
        | Terminator::Unreachable
        | Terminator::UnwindResume
        | Terminator::Unsupported => false,
        Terminator::SwitchInt { operand, .. } => operand_mentions_local_v2(operand, lid),
        Terminator::Assert { cond, .. } => operand_mentions_local_v2(cond, lid),
        Terminator::CoreCall { args, dst, .. } | Terminator::OsSync { args, dst, .. } => {
            args.iter().any(|op| operand_mentions_local_v2(op, lid))
                || place_mentions_local_v2(dst, lid)
        }
        Terminator::Call { args, dst_local, dst_projection, .. }
        | Terminator::SysrootCall { args, dst_local, dst_projection, .. }
        | Terminator::CallNe { args, dst_local, dst_projection, .. }
        | Terminator::CallVia { args, dst_local, dst_projection, .. } => {
            args.iter().any(|op| operand_mentions_local_v2(op, lid))
                || place_parts_mention_local_v2(*dst_local, dst_projection, lid)
        }
        Terminator::VtableCall { args, dst_local, .. } => {
            args.iter().any(|op| operand_mentions_local_v2(op, lid)) || *dst_local == lid
        }
        Terminator::CallIndirect { func, args, dst_local, dst_projection, .. } => {
            operand_mentions_local_v2(func, lid)
                || args.iter().any(|op| operand_mentions_local_v2(op, lid))
                || place_parts_mention_local_v2(*dst_local, dst_projection, lid)
        }
        Terminator::Drop { place, .. } => place_mentions_local_v2(place, lid),
    }
}

fn fake_address_of_types_match_v2(local_tys: &[Ty], dst_id: u32, src: &Place) -> bool {
    if src.local == dst_id || src.projection.as_slice() != [ProjectionElem::Deref] {
        return false;
    }
    let (Some(base_ty), Some(dst_ty)) =
        (local_tys.get(src.local as usize), local_tys.get(dst_id as usize))
    else {
        return false;
    };
    let (Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. }) = base_ty else {
        return false;
    };
    pointee.as_overflow_pair().is_none()
        && dst_ty
            .structural_eq(&Ty::RawPtr { mutability: Mutability::Shared, pointee: pointee.clone() })
}

/// Return `true` when local `lid` of `body` is a metadata-only
/// `FakeForPtrMetadata` temporary, matching
/// `Trusted.MirSemantics.isFakePtrMetadataLocalV2`.
pub fn is_fake_ptr_metadata_local_v2(body: &Body, lid: usize) -> bool {
    if lid <= body.arg_count {
        return false;
    }
    let Ok(lid_u32) = u32::try_from(lid) else {
        return false;
    };
    if !matches!(body.local_tys.get(lid), Some(Ty::RawPtr { mutability: Mutability::Shared, .. })) {
        return false;
    }
    let mut saw_fake_assign = false;
    for bb in &body.blocks {
        for stmt in &bb.statements {
            if let Some((dst_local, dst_proj, rv)) = stmt.as_assign() {
                if place_parts_mention_local_v2(dst_local, dst_proj, lid_u32) {
                    if !dst_proj.is_empty() {
                        return false;
                    }
                    let Rvalue::FakeAddressOf { place } = rv else {
                        return false;
                    };
                    if !fake_address_of_types_match_v2(&body.local_tys, lid_u32, place) {
                        return false;
                    }
                    saw_fake_assign = true;
                } else if rvalue_mentions_local_v2(rv, lid_u32) {
                    let ok = match rv {
                        Rvalue::Unary { op: UnOp::PtrMetadata, operand } => operand
                            .as_place()
                            .is_some_and(|(loc, proj, _)| loc == lid_u32 && proj.is_empty()),
                        _ => false,
                    };
                    if !ok {
                        return false;
                    }
                }
            } else {
                match stmt {
                    Statement::PlaceMentionPlace { place }
                    | Statement::SetDiscriminant { place, .. } => {
                        if place_mentions_local_v2(place, lid_u32) {
                            return false;
                        }
                    }
                    Statement::PlaceMention { local, projection } => {
                        if place_parts_mention_local_v2(*local, projection, lid_u32) {
                            return false;
                        }
                    }
                    Statement::IntrinsicAssume { cond } => {
                        if operand_mentions_local_v2(cond, lid_u32) {
                            return false;
                        }
                    }
                    Statement::IntrinsicCopyNonoverlapping { src, dst, count, .. } => {
                        if [src, dst, count].iter().any(|op| operand_mentions_local_v2(op, lid_u32))
                        {
                            return false;
                        }
                    }
                    Statement::StorageLive { .. }
                    | Statement::StorageDead { .. }
                    | Statement::Nop
                    | Statement::Unsupported => {}
                    Statement::Assign { .. } | Statement::AssignPlace { .. } => unreachable!(),
                }
            }
        }
        if terminator_mentions_local_v2(&bb.terminator, lid_u32) {
            return false;
        }
    }
    saw_fake_assign
}

/// Return `true` when every `Rvalue::FakeAddressOf` in `body` writes to an
/// unprojected local satisfying [`is_fake_ptr_metadata_local_v2`], matching
/// `Trusted.MirSemantics.bodyFakeAddressOfValidV2`.
pub fn body_fake_address_of_valid_v2(body: &Body) -> bool {
    body.blocks.iter().all(|bb| {
        bb.statements.iter().all(|stmt| match stmt.as_assign() {
            Some((dst_local, dst_proj, Rvalue::FakeAddressOf { .. })) => {
                dst_proj.is_empty() && is_fake_ptr_metadata_local_v2(body, dst_local as usize)
            }
            _ => true,
        })
    })
}

/// Return `true` when `body` declares any non-`FakeForPtrMetadata` raw-pointer
/// local, matching `Trusted.MirSemantics.bodyHasRawPtrLocalV2`.
pub fn body_has_raw_ptr_local_v2(body: &Body) -> bool {
    body.local_tys
        .iter()
        .enumerate()
        .any(|(idx, ty)| ty.has_raw_ptr_v2() && !is_fake_ptr_metadata_local_v2(body, idx))
}

/// Return `true` when `body` contains both non-fake raw-pointer-typed locals
/// and reference-typed locals, function addresses, the private state of an
/// iterator, or raw pointers to slices whose elements own heap buffers
/// ([`has_handle_slice_ptr_v2`]), or that returns a function pointer that it
/// could have read through a raw pointer, matching
/// `Trusted.MirSemantics.bodyMixesRefsAndRawPtrsV2`. The one shape in which
/// both may appear is [`single_array_access_v2`].
pub fn body_mixes_refs_and_raw_ptrs_v2(body: &Body) -> bool {
    body.local_tys.iter().any(has_handle_slice_ptr_v2) && body_has_raw_ptr_local_v2(body)
        || (body.local_tys.iter().any(|ty| ty.has_ref_v2() || contains_iterator(ty))
            || body_has_fn_ptr_source_v2(body)
            || body_returns_fn_ptr_v2(body))
            && body_has_raw_ptr_local_v2(body)
            && !single_array_access_v2(body)
}

/// `Trusted.MirSemantics.byteOrderAdmittedV2`: the machine stores integers in
/// the byte order of the program's target. A target without a model has none,
/// and `check_reachable_targets_v2` refuses its bodies.
fn check_byte_order_v2(program: &Program, endian: TargetEndian) -> Result<(), FaultDetail> {
    match program.target.byte_order() {
        Some(order) if order != endian => Err(FaultDetail::unsupported(format!(
            "Profile v2 runs a program for {} only in {}-endian memory \
             (Trusted.MirSemantics.byteOrderAdmittedV2)",
            program.target.name(),
            order.name(),
        ))),
        _ => Ok(()),
    }
}

/// Validate program-level target, MIR profile, and body-table invariants
/// (`ProgramVerified` / `ProgramVerifiedV2` structural preconditions).
pub fn validate_program_config(program: &Program, config: &EvalConfig) -> Result<(), FaultDetail> {
    let target_bits = u64::from(program.target.layout().pointer_bits);
    if program.pointer_width_bits != target_bits {
        return Err(FaultDetail::unsupported(format!(
            "pointer_width_bits is {}, but {} has {target_bits}-bit pointers",
            program.pointer_width_bits,
            program.target.name()
        )));
    }
    if config.is_strict_profile_v1() && target_bits != 64 {
        return Err(FaultDetail::unsupported("Profile v1 supports only 64-bit targets"));
    }
    if config.is_strict_profile_v1() && program.mir_profile_version != 1 {
        return Err(FaultDetail::unsupported(
            "strict Profile v1 requires mir_profile_version == 1",
        ));
    }
    if config.enable_profile_v2() {
        if program.mir_profile_version != 2 {
            return Err(FaultDetail::unsupported(format!(
                "Profile v2 requires mir_profile_version == 2 (got {})",
                program.mir_profile_version
            )));
        }
        check_byte_order_v2(program, config.endian)?;
    }
    if program.bodies.is_empty() {
        return Err(FaultDetail::unsupported("MIR program has no bodies"));
    }
    if (program.entry_def_id as usize) >= program.bodies.len() {
        return Err(FaultDetail::unsupported("MIR program entry_def_id out of bounds"));
    }
    let mut seen_identities = BTreeSet::new();
    for body in &program.bodies {
        if body.identity.is_empty() {
            return Err(FaultDetail::unsupported("MIR body identity is empty"));
        }
        if !seen_identities.insert(body.identity.as_str()) {
            return Err(FaultDetail::unsupported(format!(
                "duplicate MIR body identity '{}'",
                body.identity
            )));
        }
    }
    Ok(())
}

impl MachineState {
    /// Initialize execution state for `body_id` with empty caller memory.
    pub fn init(
        program: &Program,
        body_id: usize,
        args: &[Val],
        config: &EvalConfig,
    ) -> Result<Self, FaultDetail> {
        Self::init_with_caller_mem(program, body_id, args, CallerMemory::default(), config)
    }

    /// Initialize execution state with explicit initial `caller_mem`,
    /// matching `Trusted.MirSemantics.initState` (Profile v1) and
    /// `Trusted.MirSemantics.initStateV2` (Profile v2).
    pub fn init_with_caller_mem(
        program: &Program,
        body_id: usize,
        args: &[Val],
        caller_mem: CallerMemory,
        config: &EvalConfig,
    ) -> Result<Self, FaultDetail> {
        with_target_layout(program.target.layout(), || {
            Self::init_for_target(program, body_id, args, caller_mem, config)
        })
    }

    fn init_for_target(
        program: &Program,
        body_id: usize,
        args: &[Val],
        caller_mem: CallerMemory,
        config: &EvalConfig,
    ) -> Result<Self, FaultDetail> {
        validate_program_config(program, config)?;
        let body = program
            .bodies
            .get(body_id)
            .ok_or_else(|| FaultDetail::unsupported("entry body id out of bounds"))?;
        if config.enable_profile_v2() {
            if !valid_caller_memory(&caller_mem) {
                return Err(FaultDetail::unsupported(
                    "invalid Profile v2 caller memory allocations",
                ));
            }
            validate_body_in_program(program, body, config)?;
            let param_tys = body
                .param_tys()
                .ok_or_else(|| FaultDetail::unsupported("argument count exceeds local count"))?;
            if !check_args_match(args, param_tys, true) {
                return Err(FaultDetail::unsupported(
                    "entry arguments do not match Profile v2 body parameter types",
                ));
            }
            if !args.iter().all(val_words_fit_target) {
                return Err(FaultDetail::unsupported(
                    "an entry argument holds an address or a length that the target's pointers \
                     cannot",
                ));
            }
            let mut entry_mem =
                MemoryState::entry_memory_for_args_v2(&caller_mem, param_tys, args)?;
            entry_mem.set_vtables(&program.vtables);
            if let Err(err) = entry_refs_valid(&entry_mem, config.endian, param_tys, args) {
                let reason =
                    |what| format!("{what} Profile v2 entry reference argument: {}", err.reason);
                return Err(match err.kind {
                    FaultKind::Undefined => FaultDetail::undefined_classified(
                        UbClass::EntryInvalidRefArg,
                        reason("invalid"),
                    ),
                    FaultKind::Unsupported => FaultDetail::unsupported(reason("unchecked")),
                });
            }
            if !entry_args_disjoint(&entry_mem, config.endian, param_tys, args) {
                return Err(FaultDetail::undefined_classified(
                    UbClass::EntryInvalidRefArg,
                    "overlapping mutable reference arguments at Profile v2 entry",
                ));
            }
            if !entry_ownership_ok(&entry_mem, config.endian, param_tys, args) {
                return Err(FaultDetail::undefined_classified(
                    UbClass::EntryInvalidRefArg,
                    "heap buffer with more than one owner at Profile v2 entry",
                ));
            }
            let locals = init_locals(body, args);
            let frame = FrameState {
                def_id: body_id,
                block_idx: 0,
                stmt_idx: 0,
                locals,
                sysroot_op: None,
                return_to: None,
            };
            Ok(Self {
                frames: vec![frame],
                caller_mem,
                mem: entry_mem,
                step_count: 0,
                moved_locals_per_frame: vec![BTreeSet::new()],
                move_deinit_bytes: MoveDeinitBytes::default(),
            })
        } else {
            if !caller_mem.is_empty() {
                return Err(FaultDetail::unsupported(
                    "non-empty callerMem at entry is unsupported in Profile v1",
                ));
            }
            validate_body_in_program(program, body, config)?;
            let param_tys = body
                .param_tys()
                .ok_or_else(|| FaultDetail::unsupported("argument count exceeds local count"))?;
            if !check_args_match(args, param_tys, false) {
                return Err(FaultDetail::unsupported(
                    "entry arguments do not match body parameter types",
                ));
            }
            let locals = init_locals(body, args);
            let frame = FrameState {
                def_id: body_id,
                block_idx: 0,
                stmt_idx: 0,
                locals,
                sysroot_op: None,
                return_to: None,
            };
            Ok(Self {
                frames: vec![frame],
                caller_mem,
                mem: MemoryState::entry_memory(),
                step_count: 0,
                moved_locals_per_frame: vec![BTreeSet::new()],
                move_deinit_bytes: MoveDeinitBytes::default(),
            })
        }
    }

    fn ensure_moved_tracking(&mut self) {
        if self.moved_locals_per_frame.len() != self.frames.len() {
            self.moved_locals_per_frame.resize_with(self.frames.len(), BTreeSet::new);
        }
    }

    /// Move immediate local `local_id` of the active frame into a fresh
    /// stack allocation, matching `Trusted.MirSemantics.forceAllocation`.
    pub fn force_allocation(
        &mut self,
        program: &Program,
        local_id: u32,
        config: &EvalConfig,
    ) -> Result<MemPlace, FaultDetail> {
        with_target_layout(program.target.layout(), || {
            self.force_allocation_for_target(program, local_id, config)
        })
    }

    fn force_allocation_for_target(
        &mut self,
        program: &Program,
        local_id: u32,
        config: &EvalConfig,
    ) -> Result<MemPlace, FaultDetail> {
        let Some(frame_idx) = self.frames.len().checked_sub(1) else {
            return Err(FaultDetail::unsupported("empty call stack"));
        };
        let body = active_frame_body(program, &self.frames[frame_idx])
            .ok_or_else(|| FaultDetail::unsupported("active frame body id out of bounds"))?;
        let idx = local_id as usize;
        let ty = body
            .local_tys
            .get(idx)
            .ok_or_else(|| FaultDetail::unsupported("local id out of bounds"))?;
        let slot = self.frames[frame_idx]
            .locals
            .get(idx)
            .ok_or_else(|| FaultDetail::unsupported("local slot out of bounds"))?
            .clone();
        match slot {
            LocalSlot::Dead => Err(FaultDetail::undefined_classified(
                UbClass::DeadLocalAccess,
                "force_allocation on dead local",
            )),
            LocalSlot::Indirect { place } => Ok(place),
            LocalSlot::Immediate { val } => {
                self.ensure_moved_tracking();
                let layout = layout_of_ty(ty, config.enable_profile_v2())
                    .ok_or_else(|| FaultDetail::unsupported("local type has no layout"))?;
                let mut next_mem = self.mem.clone();
                let place = next_mem.try_allocate_stack(layout)?;
                let mut next_move_bytes = self.move_deinit_bytes.clone();
                if let Some(v) = val {
                    store_indirect(
                        &mut next_mem,
                        config.endian,
                        ty,
                        place,
                        &v,
                        config.enable_profile_v2(),
                    )?;
                } else if self.moved_locals_per_frame[frame_idx].contains(&local_id) {
                    mark_move_deinit_span(&mut next_move_bytes, place, layout.size);
                }
                self.mem = next_mem;
                self.move_deinit_bytes = next_move_bytes;
                self.frames[frame_idx].locals[idx] = LocalSlot::Indirect { place };
                Ok(place)
            }
            LocalSlot::PartialTuple { .. } | LocalSlot::MovedEnum { .. } => {
                Err(FaultDetail::unsupported("force_allocation on partially moved tuple"))
            }
        }
    }

    /// Execute one small-step transition matching `Trusted.MirSemantics`'s
    /// `evalStep` (Profile v1) or `evalStepV2` (Profile v2).
    pub fn step(&mut self, program: &Program, config: &EvalConfig) -> StepOutcome {
        with_target_layout(program.target.layout(), || {
            if config.enable_profile_v2() {
                self.step_v2(program, config)
            } else {
                self.step_v1(program, config)
            }
        })
    }

    fn step_v1(&mut self, program: &Program, config: &EvalConfig) -> StepOutcome {
        self.ensure_moved_tracking();
        let Some(frame_idx) = self.frames.len().checked_sub(1) else {
            return StepOutcome::Fault(FaultDetail::unsupported("empty call stack"));
        };
        let Some(body) = active_frame_body(program, &self.frames[frame_idx]) else {
            return StepOutcome::Fault(FaultDetail::unsupported("frame def_id out of bounds"));
        };
        let block_idx = self.frames[frame_idx].block_idx;
        let stmt_idx = self.frames[frame_idx].stmt_idx;
        let Some(bb) = body.blocks.get(block_idx) else {
            return StepOutcome::Fault(FaultDetail::unsupported("basic block index out of bounds"));
        };
        self.step_count += 1;
        if let Some(stmt) = bb.statements.get(stmt_idx) {
            self.eval_statement_v1(&body, frame_idx, stmt, config)
        } else if stmt_idx == bb.statements.len() {
            self.eval_terminator_v1(program, &body, bb, frame_idx, config)
        } else {
            StepOutcome::Fault(FaultDetail::unsupported("statement index out of bounds"))
        }
    }

    fn eval_statement_v1(
        &mut self,
        body: &Body,
        frame_idx: usize,
        stmt: &Statement,
        config: &EvalConfig,
    ) -> StepOutcome {
        let summary = match stmt {
            Statement::Nop => {
                self.frames[frame_idx].stmt_idx += 1;
                "nop".into()
            }
            Statement::PlaceMention { local, projection } => {
                if !projection.is_empty() {
                    return StepOutcome::Fault(FaultDetail::unsupported(
                        "PlaceMention with non-empty projection is unsupported",
                    ));
                }
                let Some(ty) = body.local_tys.get(*local as usize) else {
                    return StepOutcome::Fault(FaultDetail::unsupported(
                        "PlaceMention local out of bounds",
                    ));
                };
                if !ty.is_sized() {
                    return StepOutcome::Fault(FaultDetail::unsupported(
                        "PlaceMention on unsized local is unsupported",
                    ));
                }
                self.frames[frame_idx].stmt_idx += 1;
                format!("place_mention(_{local})")
            }
            Statement::StorageLive { local } => {
                let idx = *local as usize;
                let Some(local_ty) = body.local_tys.get(idx) else {
                    return StepOutcome::Fault(FaultDetail::unsupported(
                        "StorageLive local out of bounds in body",
                    ));
                };
                let Some(old) = self.frames[frame_idx].locals.get(idx).cloned() else {
                    return StepOutcome::Fault(FaultDetail::unsupported(
                        "StorageLive local out of bounds in frame",
                    ));
                };
                self.frames[frame_idx].locals[idx] = live_uninit_slot(local_ty);
                self.moved_locals_per_frame[frame_idx].remove(local);
                if let Err(err) = deallocate_local(&mut self.mem, &mut self.move_deinit_bytes, &old)
                {
                    return StepOutcome::Fault(err);
                }
                self.frames[frame_idx].stmt_idx += 1;
                format!("storage_live(_{local})")
            }
            Statement::StorageDead { local } => {
                if *local == 0 {
                    return StepOutcome::Fault(FaultDetail::unsupported(
                        "StorageDead on return place _0 is unsupported",
                    ));
                }
                let idx = *local as usize;
                let Some(old) = self.frames[frame_idx].locals.get(idx).cloned() else {
                    return StepOutcome::Fault(FaultDetail::unsupported(
                        "StorageDead local out of bounds",
                    ));
                };
                self.frames[frame_idx].locals[idx] = LocalSlot::Dead;
                self.moved_locals_per_frame[frame_idx].remove(local);
                if let Err(err) = deallocate_local(&mut self.mem, &mut self.move_deinit_bytes, &old)
                {
                    return StepOutcome::Fault(err);
                }
                self.frames[frame_idx].stmt_idx += 1;
                format!("storage_dead(_{local})")
            }
            stmt if stmt.as_assign().is_some() => {
                let (local, projection, value) = stmt.as_assign().expect("checked is_some");
                if !projection.is_empty() {
                    return StepOutcome::Fault(FaultDetail::unsupported(
                        "projected assignment is unsupported in Profile v1",
                    ));
                }
                let Some(dst_ty) = body.local_tys.get(local as usize) else {
                    return StepOutcome::Fault(FaultDetail::unsupported(
                        "assignment destination local out of bounds",
                    ));
                };
                let mut next_locals = self.frames[frame_idx].locals.clone();
                let mut next_moved = self.moved_locals_per_frame[frame_idx].clone();
                let mut next_move_bytes = self.move_deinit_bytes.clone();
                let mut next_mem = self.mem.clone();
                let mut moved =
                    MoveTracker { locals: &mut next_moved, bytes: &mut next_move_bytes };
                let val = match eval_rvalue_v1(
                    &body.local_tys,
                    &mut next_locals,
                    &mut moved,
                    &mut next_mem,
                    dst_ty,
                    value,
                    config.endian,
                ) {
                    Ok(v) => v,
                    Err(err) => return StepOutcome::Fault(err),
                };
                if let Err(err) = write_place_v1(
                    &mut next_locals,
                    &mut moved,
                    &mut next_mem,
                    local,
                    dst_ty,
                    val,
                    config.endian,
                ) {
                    return StepOutcome::Fault(err);
                }
                self.frames[frame_idx].locals = next_locals;
                self.moved_locals_per_frame[frame_idx] = next_moved;
                self.move_deinit_bytes = next_move_bytes;
                self.mem = next_mem;
                self.frames[frame_idx].stmt_idx += 1;
                format!("assign(_{local})")
            }
            _ => {
                return StepOutcome::Fault(FaultDetail::unsupported("unmodeled MIR statement"));
            }
        };
        StepOutcome::Stepped { summary }
    }

    fn eval_terminator_v1(
        &mut self,
        program: &Program,
        body: &Body,
        bb: &Block,
        frame_idx: usize,
        config: &EvalConfig,
    ) -> StepOutcome {
        match &bb.terminator {
            Terminator::Goto { block } => {
                self.frames[frame_idx].block_idx = *block as usize;
                self.frames[frame_idx].stmt_idx = 0;
                StepOutcome::Stepped { summary: format!("goto(bb{block})") }
            }
            Terminator::Ret => {
                if bb.cleanup {
                    return StepOutcome::Fault(FaultDetail::unsupported(
                        "Return from cleanup block is unsupported",
                    ));
                }
                if frame_idx > 0
                    && self.frames[frame_idx]
                        .locals
                        .iter()
                        .any(|s| matches!(s, LocalSlot::Indirect { .. }))
                {
                    return StepOutcome::Fault(FaultDetail::unsupported(
                        "non-root callee return with indirect locals is unsupported in Profile v1",
                    ));
                }
                let ret_val = match self.frames[frame_idx].locals.first() {
                    Some(LocalSlot::Immediate { val: Some(v) }) => v.clone(),
                    Some(LocalSlot::Immediate { val: None }) => {
                        let class = uninit_class(&self.moved_locals_per_frame[frame_idx], 0);
                        return StepOutcome::Fault(FaultDetail::undefined_classified(
                            class,
                            "returning with uninitialized _0",
                        ));
                    }
                    Some(LocalSlot::Dead) => {
                        return StepOutcome::Fault(FaultDetail::undefined_classified(
                            UbClass::DeadLocalAccess,
                            "returning with dead _0",
                        ));
                    }
                    Some(LocalSlot::PartialTuple { .. } | LocalSlot::MovedEnum { .. }) => {
                        return StepOutcome::Fault(FaultDetail::unsupported(
                            "partially moved tuple in Profile v1 return",
                        ));
                    }
                    Some(LocalSlot::Indirect { place }) => {
                        let Some(ret_ty) = body.local_tys.first() else {
                            return StepOutcome::Fault(FaultDetail::unsupported(
                                "body missing return local _0 type",
                            ));
                        };
                        match load_indirect(&self.mem, config.endian, ret_ty, *place, false) {
                            Ok(Some(v)) => v,
                            Ok(None) => {
                                let moved = MoveView {
                                    locals: &self.moved_locals_per_frame[frame_idx],
                                    bytes: &self.move_deinit_bytes,
                                };
                                let class = moved.uninit_indirect_local(0, *place, ret_ty, false);
                                return StepOutcome::Fault(FaultDetail::undefined_classified(
                                    class,
                                    "returning with uninitialized indirect _0",
                                ));
                            }
                            Err(err) => return StepOutcome::Fault(err),
                        }
                    }
                    None => {
                        return StepOutcome::Fault(FaultDetail::unsupported(
                            "frame missing return local _0",
                        ));
                    }
                };
                if frame_idx == 0 {
                    if self.frames[0].return_to.is_some() {
                        return StepOutcome::Fault(FaultDetail::unsupported(
                            "root frame cannot carry a return_to continuation",
                        ));
                    }
                    return StepOutcome::Done(TerminalOut::Returned {
                        ret: ret_val,
                        caller_mem: self.caller_mem.clone(),
                    });
                }
                let Some(return_to) = self.frames[frame_idx].return_to.clone() else {
                    return StepOutcome::Fault(FaultDetail::unsupported(
                        "non-root frame missing return destination",
                    ));
                };
                if !return_to.dst_projection.is_empty() {
                    return StepOutcome::Fault(FaultDetail::unsupported(
                        "projected call return destination is unsupported in Profile v1",
                    ));
                }
                let caller_idx = frame_idx - 1;
                let Some(caller_body) = active_frame_body(program, &self.frames[caller_idx]) else {
                    return StepOutcome::Fault(FaultDetail::unsupported(
                        "caller body id out of bounds",
                    ));
                };
                let Some(dst_ty) = caller_body.local_tys.get(return_to.dst_local as usize) else {
                    return StepOutcome::Fault(FaultDetail::unsupported(
                        "call return destination local out of bounds",
                    ));
                };
                let mut next_locals = self.frames[caller_idx].locals.clone();
                let mut next_moved = self.moved_locals_per_frame[caller_idx].clone();
                let mut next_move_bytes = self.move_deinit_bytes.clone();
                let mut next_mem = self.mem.clone();
                let mut moved =
                    MoveTracker { locals: &mut next_moved, bytes: &mut next_move_bytes };
                if let Err(err) = write_place_v1(
                    &mut next_locals,
                    &mut moved,
                    &mut next_mem,
                    return_to.dst_local,
                    dst_ty,
                    ret_val,
                    config.endian,
                ) {
                    return StepOutcome::Fault(err);
                }
                let Some(tgt_block) = return_to.block_idx else {
                    return StepOutcome::Fault(FaultDetail::undefined_classified(
                        UbClass::DivergingCallReturned,
                        "diverging call returned to caller with no continuation block",
                    ));
                };
                self.frames.pop();
                self.moved_locals_per_frame.pop();
                self.frames[caller_idx].locals = next_locals;
                self.moved_locals_per_frame[caller_idx] = next_moved;
                self.move_deinit_bytes = next_move_bytes;
                self.mem = next_mem;
                self.frames[caller_idx].block_idx = tgt_block;
                self.frames[caller_idx].stmt_idx = 0;
                StepOutcome::Stepped { summary: format!("return_to_caller(bb{tgt_block})") }
            }
            Terminator::Unreachable => StepOutcome::Fault(FaultDetail::undefined_classified(
                UbClass::UnreachableExecuted,
                "executed Unreachable terminator",
            )),
            Terminator::SwitchInt { operand, targets, otherwise } => {
                let mut next_locals = self.frames[frame_idx].locals.clone();
                let mut next_moved = self.moved_locals_per_frame[frame_idx].clone();
                let mut next_move_bytes = self.move_deinit_bytes.clone();
                let mut next_mem = self.mem.clone();
                let mut moved =
                    MoveTracker { locals: &mut next_moved, bytes: &mut next_move_bytes };
                let discr_val = match eval_primitive_operand_v1(
                    &body.local_tys,
                    &mut next_locals,
                    &mut moved,
                    &mut next_mem,
                    operand,
                    config.endian,
                ) {
                    Ok(v) => v,
                    Err(err) => return StepOutcome::Fault(err),
                };
                match eval_switch_target(&discr_val, *otherwise, targets) {
                    Ok(target) => {
                        self.frames[frame_idx].locals = next_locals;
                        self.moved_locals_per_frame[frame_idx] = next_moved;
                        self.move_deinit_bytes = next_move_bytes;
                        self.mem = next_mem;
                        self.frames[frame_idx].block_idx = target as usize;
                        self.frames[frame_idx].stmt_idx = 0;
                        StepOutcome::Stepped { summary: format!("switch_int(->bb{target})") }
                    }
                    Err(err) => StepOutcome::Fault(err),
                }
            }
            Terminator::Call { callee, args, dst_local, dst_projection, target, unwind } => {
                let Some(callee_body) = program.bodies.get(*callee as usize) else {
                    return StepOutcome::Fault(FaultDetail::unsupported(
                        "callee body index out of bounds",
                    ));
                };
                if callee_body.is_unsafe {
                    return StepOutcome::Fault(FaultDetail::unsupported(
                        "Profile v1 refuses intra-crate calls to unsafe fn callees",
                    ));
                }
                if !build_covers_x86(program, body, callee_body.target_feature) {
                    return StepOutcome::Fault(FaultDetail::unsupported(
                        "callee requires CPU features that its caller does not",
                    ));
                }
                self.eval_call_terminator_v1(
                    body,
                    bb,
                    frame_idx,
                    *callee as usize,
                    None,
                    callee_body,
                    args,
                    *dst_local,
                    dst_projection,
                    *target,
                    *unwind,
                    config.endian,
                )
            }
            Terminator::SysrootCall { op, args, dst_local, dst_projection, target, unwind } => {
                let callee_body = sysroot_num_body(*op);
                self.eval_call_terminator_v1(
                    body,
                    bb,
                    frame_idx,
                    0,
                    Some(*op),
                    &callee_body,
                    args,
                    *dst_local,
                    dst_projection,
                    *target,
                    *unwind,
                    config.endian,
                )
            }
            Terminator::CoreCall { .. }
            | Terminator::Assert { .. }
            | Terminator::CallNe { .. }
            | Terminator::CallVia { .. }
            | Terminator::VtableCall { .. }
            | Terminator::OsSync { .. }
            | Terminator::CallIndirect { .. }
            | Terminator::Drop { .. }
            | Terminator::UnwindResume
            | Terminator::Unsupported => {
                StepOutcome::Fault(FaultDetail::unsupported("unmodeled Profile v1 MIR terminator"))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_call_terminator_v1(
        &mut self,
        caller_body: &Body,
        bb: &Block,
        frame_idx: usize,
        callee_def_id: usize,
        sysroot_op: Option<SysrootNumOp>,
        callee_body: &Body,
        args: &[Operand],
        dst_local: u32,
        dst_projection: &[ProjectionElem],
        target: Option<u32>,
        unwind: UnwindAction,
        endian: TargetEndian,
    ) -> StepOutcome {
        if !call_target_admitted(
            caller_body,
            bb,
            callee_body,
            args,
            dst_local,
            dst_projection,
            target,
            unwind,
        ) || callee_body.blocks.is_empty()
            || !storage_annotations_in_bounds(callee_body)
            || !discriminant_types_valid(callee_body)
            || !cast_types_valid(callee_body)
            || !assign_types_valid(callee_body)
            || !callee_body.local_tys.iter().all(is_supported_v1_local_ty)
        {
            return StepOutcome::Fault(FaultDetail::unsupported(
                "call site or callee body rejected by Profile v1 static admission",
            ));
        }
        let has_move = args.iter().any(|a| a.as_place().is_some_and(|(_, _, is_move)| is_move));
        let Some(param_tys) = callee_body.param_tys() else {
            return StepOutcome::Fault(FaultDetail::unsupported(
                "callee argument count exceeds locals",
            ));
        };
        let mut next_locals = self.frames[frame_idx].locals.clone();
        let mut next_moved = self.moved_locals_per_frame[frame_idx].clone();
        let mut next_move_bytes = self.move_deinit_bytes.clone();
        let mut next_mem = self.mem.clone();
        let mut moved = MoveTracker { locals: &mut next_moved, bytes: &mut next_move_bytes };
        let mut arg_vals = Vec::with_capacity(args.len());
        for (opnd, param_ty) in args.iter().zip(param_tys.iter()) {
            let indirect_blocked = match opnd.as_place() {
                Some((local, _, false)) => {
                    has_move
                        && matches!(
                            next_locals.get(local as usize),
                            Some(LocalSlot::Indirect { .. })
                        )
                }
                Some((local, _, true)) => {
                    matches!(next_locals.get(local as usize), Some(LocalSlot::Indirect { .. }))
                }
                None => false,
            };
            if indirect_blocked {
                return StepOutcome::Fault(FaultDetail::unsupported(
                    "indirect call argument with move is unsupported in Profile v1",
                ));
            }
            let (src_ty, slot_val) = match eval_operand_to_slot_v1(
                &caller_body.local_tys,
                &mut next_locals,
                &mut moved,
                &mut next_mem,
                |src_ty| src_ty.structural_eq(param_ty),
                opnd,
                endian,
            ) {
                Ok(res) => res,
                Err(err) => return StepOutcome::Fault(err),
            };
            if !src_ty.structural_eq(param_ty) {
                return StepOutcome::Fault(FaultDetail::unsupported(
                    "call argument type disagrees with callee parameter type",
                ));
            }
            match slot_val {
                ReadSlotVal::Init(v) => arg_vals.push(v),
                ReadSlotVal::Uninit(class) => {
                    return StepOutcome::Fault(FaultDetail::undefined_classified(
                        class,
                        "passing uninitialized argument to call",
                    ));
                }
            }
        }
        match next_locals.get(dst_local as usize) {
            None => {
                return StepOutcome::Fault(FaultDetail::unsupported(
                    "call destination local out of bounds",
                ));
            }
            Some(LocalSlot::Dead) => {
                return StepOutcome::Fault(FaultDetail::undefined_classified(
                    UbClass::DeadLocalAccess,
                    "call destination local is storage-dead",
                ));
            }
            Some(LocalSlot::Indirect { .. }) => {
                return StepOutcome::Fault(FaultDetail::unsupported(
                    "indirect call destination is unsupported in Profile v1",
                ));
            }
            Some(LocalSlot::PartialTuple { .. } | LocalSlot::MovedEnum { .. }) => {
                return StepOutcome::Fault(FaultDetail::unsupported(
                    "partially moved tuple call destination in Profile v1",
                ));
            }
            Some(LocalSlot::Immediate { .. }) => {}
        }
        self.frames[frame_idx].locals = next_locals;
        self.moved_locals_per_frame[frame_idx] = next_moved;
        self.move_deinit_bytes = next_move_bytes;
        self.mem = next_mem;
        let callee_locals = init_locals(callee_body, &arg_vals);
        self.frames.push(FrameState {
            def_id: callee_def_id,
            block_idx: 0,
            stmt_idx: 0,
            locals: callee_locals,
            sysroot_op,
            return_to: Some(CallReturnTarget {
                block_idx: target.map(|b| b as usize),
                dst_local,
                dst_projection: Vec::new(),
            }),
        });
        self.moved_locals_per_frame.push(BTreeSet::new());
        let summary = match sysroot_op {
            Some(op) => format!("sysroot_call({:?})", op.kind),
            None => format!("call(body_{callee_def_id})"),
        };
        StepOutcome::Stepped { summary }
    }
}

/// Evaluate body `body_id` with Profile v1 defaults up to `fuel` steps.
pub fn eval_body(program: &Program, body_id: usize, args: &[Val], fuel: usize) -> StepTrace {
    let config = EvalConfig::profile_v1();
    eval_body_with_config(program, body_id, args, fuel, &config)
}

/// Evaluate body `body_id` selecting the profile automatically from
/// `program.mir_profile_version` (`1` -> Profile v1, `2` -> Profile v2).
pub fn eval_body_auto(program: &Program, body_id: usize, args: &[Val], fuel: usize) -> StepTrace {
    match EvalConfig::for_program(program, None) {
        Ok(config) => eval_body_with_config(program, body_id, args, fuel, &config),
        Err(err) => StepTrace {
            body_id,
            identity: program.bodies.get(body_id).map(|b| b.identity.clone()).unwrap_or_default(),
            steps_executed: 0,
            fuel_limit: fuel,
            outcome: Outcome::Fault(err),
            events: Vec::new(),
            final_state: None,
            x86_features: X86Features::EMPTY,
        },
    }
}

/// Evaluate body matching `identity` with automatic profile selection.
pub fn eval_body_by_identity(
    program: &Program,
    identity: &str,
    args: &[Val],
    fuel: usize,
) -> Result<StepTrace, FaultDetail> {
    let Some(body_id) = program.bodies.iter().position(|b| b.identity == identity) else {
        return Err(FaultDetail::unsupported(format!("no body with identity '{identity}' found")));
    };
    Ok(eval_body_auto(program, body_id, args, fuel))
}

/// Evaluate `body_id` with explicit [`EvalConfig`] and empty caller memory.
pub fn eval_body_with_config(
    program: &Program,
    body_id: usize,
    args: &[Val],
    fuel: usize,
    config: &EvalConfig,
) -> StepTrace {
    eval_body_with_caller_mem(program, body_id, args, CallerMemory::default(), fuel, config)
}

/// Evaluate `body_id` with an explicit [`Query`] (`args` + `caller_mem`) and
/// [`EvalConfig`].
pub fn eval_body_with_query(
    program: &Program,
    body_id: usize,
    query: &Query,
    fuel: usize,
    config: &EvalConfig,
) -> StepTrace {
    eval_body_with_caller_mem(program, body_id, &query.args, query.caller_mem.clone(), fuel, config)
}

/// Evaluate `body_id` with explicit initial `caller_mem` and [`EvalConfig`].
pub fn eval_body_with_caller_mem(
    program: &Program,
    body_id: usize,
    args: &[Val],
    caller_mem: CallerMemory,
    fuel: usize,
    config: &EvalConfig,
) -> StepTrace {
    let identity = program.bodies.get(body_id).map(|b| b.identity.clone()).unwrap_or_default();
    let mut state =
        match MachineState::init_with_caller_mem(program, body_id, args, caller_mem, config) {
            Ok(s) => s,
            Err(err) => {
                return StepTrace {
                    body_id,
                    identity,
                    steps_executed: 0,
                    fuel_limit: fuel,
                    outcome: Outcome::Fault(err),
                    events: Vec::new(),
                    final_state: None,
                    x86_features: config.x86_features,
                };
            }
        };
    let mut events = Vec::new();
    for step_idx in 0..fuel {
        let active = &state.frames[state.frames.len() - 1];
        let def_id = active.def_id;
        let block_idx = active.block_idx;
        let stmt_idx = active.stmt_idx;
        let outcome = match state.step(program, config) {
            // The claim about a call covers the memory that its caller goes on
            // with (`Trusted.MirSemantics.LeavesCallersSafeV2`).
            StepOutcome::Done(out)
                if !leaves_caller_safe(
                    program.bodies[body_id].param_tys().unwrap_or_default(),
                    &state.caller_mem,
                    &out,
                ) =>
            {
                StepOutcome::Fault(FaultDetail::unsupported(
                    "the call leaves a reference in caller memory that the caller cannot use",
                ))
            }
            outcome => outcome,
        };
        match outcome {
            StepOutcome::Stepped { summary } => {
                if config.record_events {
                    events.push(StepEvent {
                        step: step_idx,
                        def_id,
                        block_idx,
                        stmt_idx,
                        kind: summary,
                        fault: None,
                    });
                }
            }
            StepOutcome::Done(out) => {
                if config.record_events {
                    events.push(StepEvent {
                        step: step_idx,
                        def_id,
                        block_idx,
                        stmt_idx,
                        kind: "terminal".into(),
                        fault: None,
                    });
                }
                return StepTrace {
                    body_id,
                    identity,
                    steps_executed: step_idx + 1,
                    fuel_limit: fuel,
                    outcome: Outcome::Returned(out),
                    events,
                    final_state: Some(state),
                    x86_features: config.x86_features,
                };
            }
            StepOutcome::Aborted { caller_mem } => {
                if config.record_events {
                    events.push(StepEvent {
                        step: step_idx,
                        def_id,
                        block_idx,
                        stmt_idx,
                        kind: "abort".into(),
                        fault: None,
                    });
                }
                return StepTrace {
                    body_id,
                    identity,
                    steps_executed: step_idx + 1,
                    fuel_limit: fuel,
                    outcome: Outcome::Aborted { caller_mem },
                    events,
                    final_state: Some(state),
                    x86_features: config.x86_features,
                };
            }
            StepOutcome::Fault(err) => {
                if config.record_events {
                    events.push(StepEvent {
                        step: step_idx,
                        def_id,
                        block_idx,
                        stmt_idx,
                        kind: "fault".into(),
                        fault: Some(err.clone()),
                    });
                }
                return StepTrace {
                    body_id,
                    identity,
                    steps_executed: step_idx + 1,
                    fuel_limit: fuel,
                    outcome: Outcome::Fault(err),
                    events,
                    final_state: Some(state),
                    x86_features: config.x86_features,
                };
            }
        }
    }
    StepTrace {
        body_id,
        identity,
        steps_executed: fuel,
        fuel_limit: fuel,
        outcome: Outcome::OutOfFuel,
        events,
        final_state: Some(state),
        x86_features: config.x86_features,
    }
}

#[derive(Clone, Copy)]
struct MoveView<'a> {
    locals: &'a BTreeSet<u32>,
    bytes: &'a BTreeSet<(u64, u64)>,
}

struct MoveTracker<'a> {
    locals: &'a mut BTreeSet<u32>,
    bytes: &'a mut MoveDeinitBytes,
}

enum ReadSlotVal {
    Init(Val),
    Uninit(UbClass),
}

fn mark_move_deinit_span(move_deinit_bytes: &mut MoveDeinitBytes, place: MemPlace, size: u64) {
    if size == 0 {
        return;
    }
    let set = Arc::make_mut(move_deinit_bytes);
    set.extend(
        (0..size)
            .filter_map(|off| place.offset.checked_add(off))
            .map(|addr| (place.alloc_id, addr)),
    );
}

fn clear_move_deinit_span(move_deinit_bytes: &mut MoveDeinitBytes, place: MemPlace, size: u64) {
    if size == 0 {
        return;
    }
    let end_incl = place.offset.saturating_add(size - 1);
    clear_move_deinit_range(move_deinit_bytes, place.alloc_id, place.offset, end_incl);
}

fn clear_move_deinit_alloc(move_deinit_bytes: &mut MoveDeinitBytes, alloc_id: u64) {
    clear_move_deinit_range(move_deinit_bytes, alloc_id, 0, u64::MAX);
}

fn clear_move_deinit_range(
    move_deinit_bytes: &mut MoveDeinitBytes,
    alloc_id: u64,
    first: u64,
    last: u64,
) {
    let to_remove: Vec<(u64, u64)> =
        move_deinit_bytes.range((alloc_id, first)..=(alloc_id, last)).copied().collect();
    if !to_remove.is_empty() {
        let set = Arc::make_mut(move_deinit_bytes);
        for key in to_remove {
            set.remove(&key);
        }
    }
}

impl MoveView<'_> {
    fn uninit_local(self, local: u32) -> UbClass {
        uninit_class(self.locals, local)
    }

    fn has_deinit_in_span(self, place: MemPlace, size: u64) -> bool {
        if size == 0 {
            return false;
        }
        let end_incl = place.offset.saturating_add(size - 1);
        self.bytes
            .range((place.alloc_id, place.offset)..=(place.alloc_id, end_incl))
            .next()
            .is_some()
    }

    fn uninit_deref(self, place: MemPlace, size: u64) -> UbClass {
        if self.has_deinit_in_span(place, size) {
            UbClass::MoveDeinitLocalRead
        } else {
            UbClass::UninitMemoryRead
        }
    }

    fn uninit_indirect_local(
        self,
        local: u32,
        place: MemPlace,
        ty: &Ty,
        enable_profile_v2: bool,
    ) -> UbClass {
        let byte_moved = layout_of_ty(ty, enable_profile_v2)
            .is_some_and(|lay| self.has_deinit_in_span(place, lay.size));
        if byte_moved || self.locals.contains(&local) {
            UbClass::MoveDeinitLocalRead
        } else {
            UbClass::UninitMemoryRead
        }
    }
}

impl MoveTracker<'_> {
    fn as_view(&self) -> MoveView<'_> {
        MoveView { locals: self.locals, bytes: self.bytes }
    }

    fn mark_local(&mut self, local: u32) {
        self.locals.insert(local);
    }

    fn clear_local(&mut self, local: u32) {
        self.locals.remove(&local);
    }

    fn mark_bytes_span(&mut self, place: MemPlace, size: u64) {
        mark_move_deinit_span(self.bytes, place, size);
    }

    fn clear_bytes_span(&mut self, place: MemPlace, size: u64) {
        clear_move_deinit_span(self.bytes, place, size);
    }

    fn copy_bytes_span(&mut self, src: MemPlace, dst: MemPlace, size: u64) {
        if size == 0 {
            return;
        }
        let src_end = src.offset.saturating_add(size - 1);
        let src_offsets: Vec<u64> = self
            .bytes
            .range((src.alloc_id, src.offset)..=(src.alloc_id, src_end))
            .map(|&(_, addr)| addr - src.offset)
            .collect();
        self.clear_bytes_span(dst, size);
        if !src_offsets.is_empty() {
            let set = Arc::make_mut(self.bytes);
            set.extend(
                src_offsets
                    .into_iter()
                    .filter_map(|rel| dst.offset.checked_add(rel))
                    .map(|addr| (dst.alloc_id, addr)),
            );
        }
    }
}

fn store_indirect_tracked(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    endian: TargetEndian,
    ty: &Ty,
    place: MemPlace,
    val: &Val,
    enable_profile_v2: bool,
) -> Result<(), FaultDetail> {
    store_indirect(mem, endian, ty, place, val, enable_profile_v2)?;
    if let Some(layout) = layout_of_ty(ty, enable_profile_v2) {
        moved.clear_bytes_span(place, layout.size);
    }
    Ok(())
}

fn deinit_indirect_tracked(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    ty: &Ty,
    place: MemPlace,
    enable_profile_v2: bool,
) -> Result<(), FaultDetail> {
    let Some(layout) = layout_of_ty(ty, enable_profile_v2) else {
        return Err(FaultDetail::unsupported("indirect local has no memory layout"));
    };
    let init_offsets: Vec<u64> = mem
        .find(place.alloc_id)
        .and_then(|alloc| {
            let start = usize::try_from(place.offset).ok()?;
            let size = usize::try_from(layout.size).ok()?;
            let slice = alloc.bytes.get(start..start.checked_add(size)?)?;
            Some(
                slice
                    .iter()
                    .enumerate()
                    .filter_map(|(i, b)| {
                        matches!(b, AllocByte::Init { .. })
                            .then(|| place.offset.checked_add(i as u64))
                            .flatten()
                    })
                    .collect(),
            )
        })
        .unwrap_or_default();
    deinit_indirect(mem, ty, place, enable_profile_v2)?;
    if !init_offsets.is_empty() {
        Arc::make_mut(moved.bytes)
            .extend(init_offsets.into_iter().map(|addr| (place.alloc_id, addr)));
    }
    Ok(())
}

fn uninit_class(moved_locals: &BTreeSet<u32>, local: u32) -> UbClass {
    if moved_locals.contains(&local) {
        UbClass::MoveDeinitLocalRead
    } else {
        UbClass::UninitLocalRead
    }
}

fn downgrade_conservative_ref_check(err: FaultDetail) -> FaultDetail {
    if err.kind == FaultKind::Undefined { FaultDetail::undefined(err.reason) } else { err }
}

fn live_uninit_slot(ty: &Ty) -> LocalSlot {
    match ty {
        Ty::Unit => LocalSlot::Immediate { val: Some(Val::Unit) },
        Ty::Enum(ety) if is_zst_enum_ty(ety) => {
            LocalSlot::Immediate { val: Some(Val::EnumVal { ty: ety.clone(), variant: 0 }) }
        }
        _ => LocalSlot::Immediate { val: None },
    }
}

fn has_storage_annotation(body: &Body, local_id: usize) -> bool {
    let target = u32::try_from(local_id).ok();
    body.blocks.iter().any(|bb| {
        bb.statements.iter().any(|stmt| match stmt {
            Statement::StorageLive { local } | Statement::StorageDead { local } => {
                target == Some(*local)
            }
            _ => false,
        })
    })
}

fn storage_annotations_in_bounds(body: &Body) -> bool {
    let num_locals = body.local_tys.len();
    body.blocks.iter().all(|bb| {
        bb.statements.iter().all(|stmt| match stmt {
            Statement::StorageLive { local } | Statement::StorageDead { local } => {
                (*local as usize) < num_locals
            }
            _ => true,
        })
    })
}

fn discriminant_types_valid(body: &Body) -> bool {
    body.blocks.iter().all(|bb| {
        bb.statements.iter().all(|stmt| {
            let Some((
                dst_local,
                dst_proj,
                Rvalue::Discriminant { place: Place { local: src_local, projection: src_proj } },
            )) = stmt.as_assign()
            else {
                return true;
            };
            if !dst_proj.is_empty() || !src_proj.is_empty() {
                return true;
            }
            let (Some(src_ty), Some(dst_ty)) =
                (body.local_tys.get(*src_local as usize), body.local_tys.get(dst_local as usize))
            else {
                return true;
            };
            match src_ty {
                Ty::Enum(ety) if enum_admitted(ety) => dst_ty.structural_eq(&Ty::Int(ety.discr())),
                Ty::Ordering => {
                    dst_ty.structural_eq(&Ty::Int(IntTy { width: IntWidth::I8, signed: true }))
                }
                // `discriminantTypesValidV2`.
                Ty::Option { .. } => {
                    dst_ty.structural_eq(&Ty::Int(IntTy { width: IntWidth::Isize, signed: true }))
                }
                _ => true,
            }
        })
    })
}

fn cast_types_valid(body: &Body) -> bool {
    body.blocks.iter().all(|bb| {
        bb.statements.iter().all(|stmt| {
            let Some((
                dst_local,
                dst_proj,
                Rvalue::Cast { cast_kind: CastKind::IntToInt, ty: cast_ty, .. },
            )) = stmt.as_assign()
            else {
                return true;
            };
            if !dst_proj.is_empty() {
                return true;
            }
            let Some(dst_ty) = body.local_tys.get(dst_local as usize) else {
                return true;
            };
            dst_ty.structural_eq(cast_ty)
        })
    })
}

const fn bin_op_left_homogeneous(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Add
            | BinOp::AddUnchecked
            | BinOp::Sub
            | BinOp::SubUnchecked
            | BinOp::Mul
            | BinOp::MulUnchecked
            | BinOp::Div
            | BinOp::Rem
            | BinOp::BitXor
            | BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::Offset
            | BinOp::Shl
            | BinOp::ShlUnchecked
            | BinOp::Shr
            | BinOp::ShrUnchecked
    )
}

const fn bin_op_right_homogeneous(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Add
            | BinOp::AddUnchecked
            | BinOp::AddWithOverflow
            | BinOp::Sub
            | BinOp::SubUnchecked
            | BinOp::SubWithOverflow
            | BinOp::Mul
            | BinOp::MulUnchecked
            | BinOp::MulWithOverflow
            | BinOp::Div
            | BinOp::Rem
            | BinOp::BitXor
            | BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::Cmp
    )
}

const fn un_op_homogeneous(op: UnOp) -> bool {
    matches!(op, UnOp::Not | UnOp::Neg)
}

fn local_operand_matches_ty(locals: &[Ty], opnd: &Operand, expected: &Ty) -> bool {
    match opnd.as_place() {
        Some((local, [], _)) => {
            locals.get(local as usize).is_none_or(|src_ty| src_ty.structural_eq(expected))
        }
        _ => true,
    }
}

fn operand_ty_opt<'a>(locals: &'a [Ty], opnd: &'a Operand) -> Option<&'a Ty> {
    match opnd {
        Operand::Constant { ty, .. } => Some(ty),
        _ => match opnd.as_place() {
            Some((local, [], _)) => locals.get(local as usize),
            _ => None,
        },
    }
}

fn assign_types_valid(body: &Body) -> bool {
    body.blocks.iter().all(|bb| {
        bb.statements.iter().all(|stmt| {
            let Some((dst_local, dst_proj, rv)) = stmt.as_assign() else {
                return true;
            };
            if !dst_proj.is_empty() {
                return true;
            }
            let Some(dst_ty) = body.local_tys.get(dst_local as usize) else {
                return true;
            };
            match rv {
                Rvalue::Use { operand, .. } => {
                    local_operand_matches_ty(&body.local_tys, operand, dst_ty)
                }
                Rvalue::Binary { op, left, right } => {
                    let lhs_ok = !bin_op_left_homogeneous(*op)
                        || local_operand_matches_ty(&body.local_tys, left, dst_ty);
                    let rhs_ok = !bin_op_right_homogeneous(*op)
                        || operand_ty_opt(&body.local_tys, left).is_none_or(|l_ty| {
                            local_operand_matches_ty(&body.local_tys, right, l_ty)
                        });
                    lhs_ok && rhs_ok
                }
                Rvalue::Unary { op, operand } => {
                    !un_op_homogeneous(*op)
                        || local_operand_matches_ty(&body.local_tys, operand, dst_ty)
                }
                _ => true,
            }
        })
    })
}

fn move_definitely_disjoint(
    args: &[Operand],
    dst_local: u32,
    dst_projection: &[ProjectionElem],
) -> bool {
    if !dst_projection.is_empty() {
        return false;
    }
    let mut seen = BTreeSet::new();
    for arg in args {
        if let Some((local, proj, true)) = arg.as_place()
            && (!proj.is_empty() || !seen.insert(local))
        {
            return false;
        }
    }
    seen.insert(dst_local)
}

fn local_is_indirect_v2(locals: &[LocalSlot], local: u32) -> bool {
    matches!(locals.get(local as usize), Some(LocalSlot::Indirect { .. }))
}

fn call_in_place_args_v2(locals: &[LocalSlot], args: &[Operand]) -> bool {
    let has_move = args.iter().any(|a| matches!(a.as_place(), Some((_, _, true))));
    args.iter().any(|a| match a.as_place() {
        Some((local, _, true)) => local_is_indirect_v2(locals, local),
        Some((local, _, false)) => has_move && local_is_indirect_v2(locals, local),
        None => false,
    })
}

/// Mirrors `Trusted.MirSemantics.coreCallOperandsAdmittedV2`.
fn core_call_operands_admitted_v2(
    locals: &[LocalSlot],
    op: &CoreCallOp,
    args: &[Operand],
    dst: &Place,
) -> bool {
    // The last operand holds a value that the call takes over: one with a heap
    // buffer must not stay in the caller too.
    let takes_last = |ty: &Ty| match args.last() {
        Some(Operand::Constant { .. }) => true,
        Some(arg) => arg.as_place().is_some_and(|(_, _, is_move)| is_move),
        None => false,
    } || !has_heap_handle_v2(ty);
    let disjoint = || {
        move_definitely_disjoint(args, dst.local, &dst.projection)
            && !local_is_indirect_v2(locals, dst.local)
    };
    // The first operand is a whole local that the call takes over.
    let takes_local = || matches!(args.first().and_then(|arg| arg.as_place()), Some((_, [], true)));
    match op {
        CoreCallOp::VecPushPath | CoreCallOp::VecExtendMove | CoreCallOp::DequeExtend => {
            disjoint() && matches!(args.last().and_then(|arg| arg.as_place()), Some((_, [], true)))
        }
        CoreCallOp::OptionExpect { inner } => {
            disjoint()
                && !call_in_place_args_v2(locals, args)
                && (!has_heap_handle_v2(inner) || takes_local())
        }
        CoreCallOp::RangeNext
        | CoreCallOp::SliceNext
        | CoreCallOp::Iterator { .. }
        | CoreCallOp::SliceCopyFromSlice { .. }
        | CoreCallOp::SliceSortByKey { .. }
        | CoreCallOp::OptionOrRange
        | CoreCallOp::SliceCopyWithin { .. }
        | CoreCallOp::SliceWindows
        | CoreCallOp::OptionGtWordRef
        | CoreCallOp::VecIsEmpty
        | CoreCallOp::VecClearWord
        | CoreCallOp::VecTakeWord
        | CoreCallOp::SliceFirstWord
        | CoreCallOp::SliceReverseWord
        | CoreCallOp::OptionEqWordRef
        | CoreCallOp::DequeLen
        | CoreCallOp::DequeReserve
        | CoreCallOp::DequePushFront
        | CoreCallOp::MemReplace { .. }
        | CoreCallOp::MemSwap { .. }
        | CoreCallOp::MaybeUninitWrite { .. }
        | CoreCallOp::OptionTake { .. }
        | CoreCallOp::BorrowKey
        | CoreCallOp::RangeKeyBound { .. }
        | CoreCallOp::RangeFullBound
        | CoreCallOp::BoundAsRef
        | CoreCallOp::BoundMapBytes
        | CoreCallOp::VecIndexFull
        | CoreCallOp::VecIndexRange
        | CoreCallOp::ArcAsBytes
        | CoreCallOp::ArcCloneBytes
        | CoreCallOp::StrToString
        | CoreCallOp::StringAsStr
        | CoreCallOp::CowAsBytes
        | CoreCallOp::CowClone
        | CoreCallOp::ArcServiceRef
        | CoreCallOp::VecIntoIterNext
        | CoreCallOp::VecIntoIterNextBack
        | CoreCallOp::SliceToVecBytes
        | CoreCallOp::SliceToVecUsize
        | CoreCallOp::SliceLastMut
        | CoreCallOp::IterChain
        | CoreCallOp::RangeIsEmpty
        | CoreCallOp::RangeLen
        | CoreCallOp::RangeClone
        | CoreCallOp::OptionVecAsDeref
        | CoreCallOp::OptionCloneVec
        | CoreCallOp::OptionMapToVec
        | CoreCallOp::VecPop
        | CoreCallOp::CowFromSlice
        | CoreCallOp::Vec {
            op: VecOp::MemTake { .. } | VecOp::Pop | VecOp::Remove | VecOp::SwapRemove,
        }
        | CoreCallOp::BtreeSet { op: BTreeSetOp::Insert { .. } } => {
            disjoint() && !matches!(op, CoreCallOp::MemReplace { ty } if !takes_last(ty))
        }
        CoreCallOp::ResultMapSome
        | CoreCallOp::CowFromVec
        | CoreCallOp::CowIdentity
        | CoreCallOp::CowIntoOwned
        | CoreCallOp::VecIntoIter
        | CoreCallOp::VecIntoIterRev
        | CoreCallOp::SliceMap
        | CoreCallOp::SliceTake
        | CoreCallOp::SliceTakeWhile
        | CoreCallOp::VecCollectOwned => disjoint() && takes_local(),
        CoreCallOp::TryBranchResult { ok, err } => {
            !(has_heap_handle_v2(ok) || has_heap_handle_v2(err)) || disjoint() && takes_local()
        }
        CoreCallOp::FromResidualResult { err, .. } => {
            !has_heap_handle_v2(err) || disjoint() && takes_local()
        }
        CoreCallOp::ManuallyDropNew { ty } | CoreCallOp::ManuallyDropIntoInner { ty } => {
            takes_last(ty)
        }
        CoreCallOp::PtrIsNull { .. }
        | CoreCallOp::PtrNull { .. }
        | CoreCallOp::PtrSliceFromRawParts { .. }
        | CoreCallOp::PtrIsAligned { .. }
        | CoreCallOp::PtrAlignOffset { .. }
        | CoreCallOp::PtrReadUnaligned { .. }
        | CoreCallOp::PtrWriteUnaligned { .. }
        | CoreCallOp::NeonLd1 { .. }
        | CoreCallOp::NeonSt1 { .. }
        | CoreCallOp::PtrCopyNonoverlapping { .. }
        | CoreCallOp::PtrCopyFromNonoverlapping { .. }
        | CoreCallOp::NonNullNewUnchecked { .. }
        | CoreCallOp::PtrCast { .. }
        | CoreCallOp::SliceAsPtr { .. }
        | CoreCallOp::SliceAsMutPtr { .. }
        | CoreCallOp::SliceFromRawParts { .. }
        | CoreCallOp::SliceFromRawPartsMut { .. }
        | CoreCallOp::OptionBorrow { .. }
        | CoreCallOp::OptionFallback { use_default: false }
        | CoreCallOp::MaybeUninitAsPtr { .. }
        | CoreCallOp::MaybeUninitAsMutPtr { .. }
        | CoreCallOp::MaybeUninitAssumeInitRead { .. }
        | CoreCallOp::MaybeUninitAssumeInitRef { .. }
        | CoreCallOp::MaybeUninitAssumeInitMut { .. }
        | CoreCallOp::PtrRead { .. }
        | CoreCallOp::PtrWrite { .. }
        | CoreCallOp::PtrCopy { .. }
        | CoreCallOp::PtrCopyFrom { .. }
        | CoreCallOp::PtrSwap { .. }
        | CoreCallOp::PtrOffset { .. }
        | CoreCallOp::PtrSub { .. }
        | CoreCallOp::PtrWrappingOffset { .. }
        | CoreCallOp::PtrWrappingAdd { .. }
        | CoreCallOp::PtrWrappingSub { .. }
        | CoreCallOp::PtrByteOffset { .. }
        | CoreCallOp::PtrByteAdd { .. }
        | CoreCallOp::PtrByteSub { .. }
        | CoreCallOp::PtrWrappingByteOffset { .. }
        | CoreCallOp::PtrWrappingByteAdd { .. }
        | CoreCallOp::PtrWrappingByteSub { .. } => {
            disjoint() && !call_in_place_args_v2(locals, args)
        }
        CoreCallOp::X86 { op } if op.accesses_memory() => {
            move_definitely_disjoint(args, dst.local, &dst.projection)
                && !call_in_place_args_v2(locals, args)
                && !local_is_indirect_v2(locals, dst.local)
        }
        _ => true,
    }
}

fn call_args_match_body(body_locals: &[Ty], args: &[Operand], param_tys: &[Ty]) -> bool {
    if args.len() != param_tys.len() {
        return false;
    }
    for (opnd, param_ty) in args.iter().zip(param_tys.iter()) {
        let ok = match opnd {
            Operand::Constant { ty, lit } => {
                ty.structural_eq(param_ty) && eval_const_lit(ty, lit).is_ok()
            }
            _ => match opnd.as_place() {
                Some((local, [], _)) => body_locals
                    .get(local as usize)
                    .is_some_and(|arg_ty| arg_ty.structural_eq(param_ty)),
                _ => false,
            },
        };
        if !ok {
            return false;
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn call_target_admitted(
    body: &Body,
    bb: &Block,
    callee_body: &Body,
    args: &[Operand],
    dst_local: u32,
    dst_projection: &[ProjectionElem],
    target: Option<u32>,
    unwind: UnwindAction,
) -> bool {
    if bb.cleanup || matches!(unwind, UnwindAction::Cleanup { .. }) {
        return false;
    }
    if let Some(tgt) = target
        && (tgt as usize) >= body.blocks.len()
    {
        return false;
    }
    if !dst_projection.is_empty() || !move_definitely_disjoint(args, dst_local, dst_projection) {
        return false;
    }
    if args.len() != callee_body.arg_count || callee_body.arg_count >= callee_body.local_tys.len() {
        return false;
    }
    let (Some(dst_ty), Some(ret_ty)) =
        (body.local_tys.get(dst_local as usize), callee_body.local_tys.first())
    else {
        return false;
    };
    if !is_supported_v1_local_ty(dst_ty) || !dst_ty.structural_eq(ret_ty) {
        return false;
    }
    let Some(param_tys) = callee_body.param_tys() else {
        return false;
    };
    call_args_match_body(&body.local_tys, args, param_tys)
}

fn calls_admitted(program: &Program, body: &Body) -> bool {
    body.blocks.iter().all(|bb| match &bb.terminator {
        Terminator::Call { callee, args, dst_local, dst_projection, target, unwind } => {
            let Some(callee_body) = program.bodies.get(*callee as usize) else {
                return false;
            };
            !callee_body.is_unsafe
                && build_covers_x86(program, body, callee_body.target_feature)
                && call_target_admitted(
                    body,
                    bb,
                    callee_body,
                    args,
                    *dst_local,
                    dst_projection,
                    *target,
                    *unwind,
                )
        }
        Terminator::SysrootCall { op, args, dst_local, dst_projection, target, unwind } => {
            call_target_admitted(
                body,
                bb,
                &sysroot_num_body(*op),
                args,
                *dst_local,
                dst_projection,
                *target,
                *unwind,
            )
        }
        Terminator::CallNe { .. } | Terminator::CallVia { .. } => false,
        _ => true,
    })
}

fn body_has_any_call(body: &Body) -> bool {
    body.blocks.iter().any(|bb| {
        matches!(
            bb.terminator,
            Terminator::Call { .. }
                | Terminator::SysrootCall { .. }
                | Terminator::CallNe { .. }
                | Terminator::CallVia { .. }
        )
    })
}

fn single_body_static_admitted_v1(program: &Program, body: &Body) -> bool {
    program.pointer_width_bits == 64
        && program.mir_profile_version == 1
        && !body.identity.is_empty()
        && !body.blocks.is_empty()
        && body.arg_count < body.local_tys.len()
        && storage_annotations_in_bounds(body)
        && discriminant_types_valid(body)
        && cast_types_valid(body)
        && body.local_tys.iter().all(is_supported_v1_local_ty)
        && calls_admitted(program, body)
}

/// Validate single-body static admission invariants (`BodyStaticAdmitted` /
/// `BodyStaticAdmittedV2` without cross-body call-graph checks).
pub fn validate_body_entry(body: &Body, config: &EvalConfig) -> Result<(), FaultDetail> {
    if body.identity.is_empty() {
        return Err(FaultDetail::unsupported("MIR body identity is empty"));
    }
    if config.enable_profile_v2() && body.is_external {
        return Err(FaultDetail::unsupported("Profile v2 cannot run a signature-only body"));
    }
    if body.blocks.is_empty() {
        return Err(FaultDetail::unsupported("MIR body has no basic blocks"));
    }
    if body.arg_count >= body.local_tys.len() {
        return Err(FaultDetail::unsupported("MIR body arg_count exceeds local_tys length"));
    }
    if !storage_annotations_in_bounds(body) {
        return Err(FaultDetail::unsupported("storage annotation local id out of bounds"));
    }
    if !discriminant_types_valid(body) {
        return Err(FaultDetail::unsupported("discriminant assignment destination type invalid"));
    }
    if !cast_types_valid(body) {
        return Err(FaultDetail::unsupported("cast assignment destination type invalid"));
    }
    if config.enable_profile_v2() && !assert_condition_types_valid(body) {
        return Err(FaultDetail::unsupported("Assert condition is not `bool`"));
    }
    if config.enable_profile_v2() && body_mixes_refs_and_raw_ptrs_v2(body) {
        return Err(FaultDetail::unsupported(
            "Profile v2 refuses bodies mixing reference and raw-pointer locals",
        ));
    }
    if config.enable_profile_v2() && body_returns_nested_ref_v2(body) {
        return Err(FaultDetail::unsupported(
            "Profile v2 refuses a return type that holds a reference to a place holding references",
        ));
    }
    if config.enable_profile_v2() && body_takes_ptr_in_cell_v2(body) {
        return Err(FaultDetail::unsupported(
            "Profile v2 refuses a parameter with a reference or a heap buffer in a cell",
        ));
    }
    if config.enable_profile_v2() && !body_fake_address_of_valid_v2(body) {
        return Err(FaultDetail::unsupported(
            "Profile v2 refuses Rvalue::FakeAddressOf outside metadata-only temporaries",
        ));
    }
    if config.enable_profile_v2() && !body_iterator_uses_valid_v2(body) {
        return Err(FaultDetail::unsupported(
            "Profile v2 refuses a use of the private state of an iterator, and a \
             `vec::IntoIter` or `vec::Drain` as an argument or result",
        ));
    }
    let admitted = if config.enable_profile_v2() {
        admission_v2::locals_admitted(body)
    } else {
        body.local_tys.iter().all(is_supported_v1_local_ty)
    };
    if !admitted {
        return Err(FaultDetail::unsupported("body contains unsupported local variable type"));
    }
    if config.enable_profile_v2() && !body.local_tys.iter().all(is_rec_ty_well_formed) {
        return Err(FaultDetail::unsupported("body contains an ill-formed recursive type"));
    }
    Ok(())
}

/// Validate full program-aware static admission for `body` inside `program`,
/// including Profile v1 `callsAdmitted` and `allCallBodiesStaticAdmitted`, and
/// Profile v2 `targetCallsAdmittedV2`.
pub fn validate_body_in_program(
    program: &Program,
    body: &Body,
    config: &EvalConfig,
) -> Result<(), FaultDetail> {
    with_target_layout(program.target.layout(), || validate_body_for_target(program, body, config))
}

fn validate_body_for_target(
    program: &Program,
    body: &Body,
    config: &EvalConfig,
) -> Result<(), FaultDetail> {
    validate_body_entry(body, config)?;
    if config.is_strict_profile_v1() {
        if !calls_admitted(program, body) {
            return Err(FaultDetail::unsupported(
                "Profile v1 call terminator fails static admission (missing/unsafe callee, \
                 mismatched signature, aliasing move, or cleanup unwind)",
            ));
        }
        if body_has_any_call(body)
            && (!assign_types_valid(body)
                || !program
                    .bodies
                    .iter()
                    .all(|b| single_body_static_admitted_v1(program, b) && assign_types_valid(b)))
        {
            return Err(FaultDetail::unsupported(
                "calling program fails transitive Profile v1 body static admission",
            ));
        }
    } else {
        check_reachable_targets_v2(program, body)?;
    }
    Ok(())
}

fn init_locals(body: &Body, args: &[Val]) -> Vec<LocalSlot> {
    let mut locals = Vec::with_capacity(body.local_tys.len());
    for (idx, ty) in body.local_tys.iter().enumerate() {
        let slot = if idx == 0 {
            live_uninit_slot(ty)
        } else if idx <= body.arg_count {
            match args.get(idx - 1) {
                Some(v) => LocalSlot::Immediate { val: Some(v.clone()) },
                None => LocalSlot::Dead,
            }
        } else if has_storage_annotation(body, idx) {
            LocalSlot::Dead
        } else {
            live_uninit_slot(ty)
        };
        locals.push(slot);
    }
    locals
}

fn deallocate_local(
    mem: &mut MemoryState,
    move_deinit_bytes: &mut MoveDeinitBytes,
    old: &LocalSlot,
) -> Result<(), FaultDetail> {
    match old {
        LocalSlot::Indirect { place } => {
            mem.deallocate_stack(*place)?;
            clear_move_deinit_alloc(move_deinit_bytes, place.alloc_id);
            Ok(())
        }
        LocalSlot::Dead
        | LocalSlot::Immediate { .. }
        | LocalSlot::PartialTuple { .. }
        | LocalSlot::MovedEnum { .. } => Ok(()),
    }
}

fn tuple_field_tys(ty: &Ty) -> Option<Vec<Ty>> {
    if let Some(ity) = ty.as_overflow_pair() {
        Some(vec![Ty::Int(ity), Ty::Bool])
    } else if let Ty::Tuple { fields } = ty {
        Some(fields.clone())
    } else {
        None
    }
}

// =============================================================================
// Profile v1 Expression & Place Helpers (`Step/V1Core.lean`)
// =============================================================================

fn eval_operand_to_slot_v1<F>(
    body_locals: &[Ty],
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    ty_ok: F,
    opnd: &Operand,
    endian: TargetEndian,
) -> Result<(Ty, ReadSlotVal), FaultDetail>
where
    F: Fn(&Ty) -> bool,
{
    match opnd {
        Operand::Constant { ty, lit } => {
            let val = eval_const_lit(ty, lit)?;
            Ok((ty.clone(), ReadSlotVal::Init(val)))
        }
        _ => {
            let Some((local, projection, is_move)) = opnd.as_place() else {
                return Err(FaultDetail::unsupported("unexpected operand variant"));
            };
            let idx = local as usize;
            let (Some(base_ty), Some(slot)) = (body_locals.get(idx), locals.get(idx).cloned())
            else {
                return Err(FaultDetail::unsupported("operand local out of bounds"));
            };
            match slot {
                LocalSlot::Dead => Err(FaultDetail::undefined_classified(
                    UbClass::DeadLocalAccess,
                    if is_move { "Move from dead local" } else { "Copy from dead local" },
                )),
                LocalSlot::PartialTuple { .. } | LocalSlot::MovedEnum { .. } => {
                    Err(FaultDetail::unsupported("partially moved tuple unsupported in Profile v1"))
                }
                LocalSlot::Immediate { val } => {
                    if !projection.is_empty() {
                        return Err(FaultDetail::unsupported(
                            "projected operand unsupported in Profile v1",
                        ));
                    }
                    let slot_val = match val {
                        Some(v) => {
                            if is_move {
                                let next_slot = live_uninit_slot(base_ty);
                                if matches!(next_slot, LocalSlot::Immediate { val: None }) {
                                    moved.mark_local(local);
                                }
                                locals[idx] = next_slot;
                            }
                            ReadSlotVal::Init(v)
                        }
                        None => {
                            let class = moved.as_view().uninit_local(local);
                            if is_move {
                                locals[idx] = live_uninit_slot(base_ty);
                            }
                            ReadSlotVal::Uninit(class)
                        }
                    };
                    Ok((base_ty.clone(), slot_val))
                }
                LocalSlot::Indirect { place } => {
                    if !projection.is_empty() {
                        return Err(FaultDetail::unsupported(
                            "projected operand unsupported in Profile v1",
                        ));
                    }
                    if !ty_ok(base_ty) {
                        return Err(FaultDetail::unsupported(
                            "operand type rejected before indirect load",
                        ));
                    }
                    let val = load_indirect(mem, endian, base_ty, place, false)?;
                    let slot_val = match val {
                        Some(v) => {
                            if is_move {
                                deinit_indirect_tracked(mem, moved, base_ty, place, false)?;
                                if layout_of_ty(base_ty, false).is_some_and(|l| l.size > 0) {
                                    moved.mark_local(local);
                                }
                            }
                            ReadSlotVal::Init(v)
                        }
                        None => {
                            let class =
                                moved.as_view().uninit_indirect_local(local, place, base_ty, false);
                            if is_move {
                                deinit_indirect(mem, base_ty, place, false)?;
                            }
                            ReadSlotVal::Uninit(class)
                        }
                    };
                    Ok((base_ty.clone(), slot_val))
                }
            }
        }
    }
}

fn eval_primitive_operand_v1(
    body_locals: &[Ty],
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    opnd: &Operand,
    endian: TargetEndian,
) -> Result<Val, FaultDetail> {
    let (ty, slot_val) = eval_operand_to_slot_v1(
        body_locals,
        locals,
        moved,
        mem,
        is_primitive_readable_ty,
        opnd,
        endian,
    )?;
    if !is_primitive_readable_ty(&ty) {
        return Err(FaultDetail::unsupported("non-primitive operand type"));
    }
    match slot_val {
        ReadSlotVal::Init(v) => Ok(v),
        ReadSlotVal::Uninit(class) => {
            Err(FaultDetail::undefined_classified(class, "reading uninitialized primitive operand"))
        }
    }
}

fn eval_rvalue_v1(
    body_locals: &[Ty],
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    dst_ty: &Ty,
    rvalue: &Rvalue,
    endian: TargetEndian,
) -> Result<Val, FaultDetail> {
    match rvalue {
        Rvalue::Use { operand, with_retag } => {
            if *with_retag && !dst_ty.is_retag_noop() {
                return Err(FaultDetail::unsupported(
                    "retagging Use rvalue on reference-bearing type is unsupported",
                ));
            }
            let (src_ty, slot_val) = eval_operand_to_slot_v1(
                body_locals,
                locals,
                moved,
                mem,
                |src_ty| src_ty.structural_eq(dst_ty),
                operand,
                endian,
            )?;
            if !src_ty.structural_eq(dst_ty) {
                return Err(FaultDetail::unsupported(
                    "Use operand type disagrees with destination type",
                ));
            }
            match slot_val {
                ReadSlotVal::Init(v) => Ok(v),
                ReadSlotVal::Uninit(class) => {
                    Err(FaultDetail::undefined_classified(class, "Use reading uninitialized value"))
                }
            }
        }
        Rvalue::Binary { op, left, right } => {
            let l_val = eval_primitive_operand_v1(body_locals, locals, moved, mem, left, endian)?;
            let r_val = eval_primitive_operand_v1(body_locals, locals, moved, mem, right, endian)?;
            eval_bin_op(*op, &l_val, &r_val)
        }
        Rvalue::Unary { op, operand } => {
            let val = eval_primitive_operand_v1(body_locals, locals, moved, mem, operand, endian)?;
            eval_un_op(*op, &val)
        }
        Rvalue::Cast { cast_kind: CastKind::IntToInt, operand, ty } => {
            if !dst_ty.structural_eq(ty) {
                return Err(FaultDetail::unsupported("cast assignment destination type invalid"));
            }
            let (src_ty, slot_val) = eval_operand_to_slot_v1(
                body_locals,
                locals,
                moved,
                mem,
                is_int_like_ty,
                operand,
                endian,
            )?;
            if !is_int_like_ty(&src_ty) {
                return Err(FaultDetail::unsupported("cast source is not integer-like"));
            }
            let ReadSlotVal::Init(v) = slot_val else {
                let ReadSlotVal::Uninit(class) = slot_val else { unreachable!() };
                return Err(FaultDetail::undefined_classified(
                    class,
                    "Cast reading uninitialized operand",
                ));
            };
            eval_int_to_int_cast(CastKind::IntToInt, &v, ty)
        }
        Rvalue::Discriminant { place } => eval_discriminant_rvalue(
            body_locals,
            locals,
            moved.as_view(),
            mem,
            place.local,
            &place.projection,
            dst_ty,
            endian,
            false,
        ),
        _ => Err(FaultDetail::unsupported("unmodeled Profile v1 MIR rvalue")),
    }
}

fn write_place_v1(
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    dst_local_id: u32,
    dst_ty: &Ty,
    val: Val,
    endian: TargetEndian,
) -> Result<(), FaultDetail> {
    if !check_val(&val, dst_ty, false) {
        return Err(FaultDetail::unsupported("assigned value disagrees with destination type"));
    }
    let Some(slot) = locals.get_mut(dst_local_id as usize) else {
        return Err(FaultDetail::unsupported("destination local id out of bounds"));
    };
    match slot {
        LocalSlot::Dead => Err(FaultDetail::undefined_classified(
            UbClass::DeadLocalAccess,
            "write to dead destination local",
        )),
        LocalSlot::Immediate { .. } => {
            *slot = LocalSlot::Immediate { val: Some(val) };
            moved.clear_local(dst_local_id);
            Ok(())
        }
        LocalSlot::Indirect { place } => {
            store_indirect_tracked(mem, moved, endian, dst_ty, *place, &val, false)?;
            moved.clear_local(dst_local_id);
            Ok(())
        }
        LocalSlot::PartialTuple { .. } | LocalSlot::MovedEnum { .. } => {
            Err(FaultDetail::unsupported("partially moved tuple destination in Profile v1"))
        }
    }
}

// =============================================================================
// Profile v2 Expression, Place, & CoreCall Helpers
// (`Step/{PlacesV2,RvaluesV2,AssignV2,CoreDispatchV2}.lean`)
// =============================================================================

#[derive(Clone, Debug)]
enum PlaceDestV2 {
    Local(u32),
    /// Projection into an immediate local. The rvalue may still move the local
    /// into memory before the write.
    LocalProj {
        local_id: u32,
        base_ty: Ty,
        projs: Vec<ProjectionElem>,
    },
    /// Projection into a local that lives in memory; `place` is the leaf.
    IndirectProj {
        leaf_ty: Ty,
        place: MemPlace,
    },
    Deref {
        pointee: Ty,
        lay: LayoutData,
        pv: PtrVal,
    },
    DerefProjected {
        pt_lay: LayoutData,
        leaf_ty: Ty,
        sub_off: u64,
        pv: PtrVal,
    },
    DerefSlice {
        leaf_ty: Ty,
        alloc_id: u64,
        offset: u64,
    },
}

/// Bounds-checked index offset for `ProjectionElem::ConstantIndex`, matching
/// `Trusted.MirSemantics.constantIndexOffset` (`Step/PlacesV2.lean`).
fn constant_index_offset(
    len: u64,
    offset: u64,
    min_length: u64,
    from_end: bool,
) -> Result<u64, FaultDetail> {
    if len < min_length {
        return Err(FaultDetail::undefined_classified(
            UbClass::OutOfBoundsMemoryAccess,
            "constant index min_length exceeds length",
        ));
    }
    if from_end {
        if offset == 0 || offset > len {
            Err(FaultDetail::undefined_classified(
                UbClass::OutOfBoundsMemoryAccess,
                "constant index from_end out of bounds",
            ))
        } else {
            Ok(len - offset)
        }
    } else if offset >= len {
        Err(FaultDetail::undefined_classified(
            UbClass::OutOfBoundsMemoryAccess,
            "constant index out of bounds",
        ))
    } else {
        Ok(offset)
    }
}

/// Bounds-checked `(start_idx, sub_len)` for `ProjectionElem::Subslice`,
/// matching `Trusted.MirSemantics.subsliceRange` (`Step/PlacesV2.lean`).
fn subslice_range(len: u64, from: u64, to: u64, from_end: bool) -> Result<(u64, u64), FaultDetail> {
    if from_end {
        let Some(sum) = from.checked_add(to) else {
            return Err(FaultDetail::undefined_classified(
                UbClass::OutOfBoundsMemoryAccess,
                "subslice from_end sum overflow",
            ));
        };
        if sum > len {
            Err(FaultDetail::undefined_classified(
                UbClass::OutOfBoundsMemoryAccess,
                "subslice from_end out of bounds",
            ))
        } else {
            Ok((from, len - sum))
        }
    } else if from > to || to > len {
        Err(FaultDetail::undefined_classified(
            UbClass::OutOfBoundsMemoryAccess,
            "subslice out of bounds",
        ))
    } else {
        Ok((from, to - from))
    }
}

/// Step a dereferenced slice wide pointer `(ptr, len)` along a chain of
/// `Subslice` projections, matching `Trusted.MirSemantics.sliceSubslicePtrV2`.
fn slice_subslice_ptr_v2(
    mem: &MemoryState,
    elem_ty: &Ty,
    ptr: PtrVal,
    len: u64,
    projs: &[ProjectionElem],
) -> Result<(PtrVal, u64), FaultDetail> {
    let mut cur_ptr = ptr;
    let mut cur_len = len;
    for elem in projs {
        let ProjectionElem::Subslice { from, to, from_end } = elem else {
            return Err(FaultDetail::unsupported(
                "unsupported non-Subslice projection in slice subslice chain",
            ));
        };
        let Some(elem_lay) = layout_of_array_elem_v2(elem_ty) else {
            return Err(FaultDetail::unsupported("slice element has no Profile v2 layout"));
        };
        let (start_idx, sub_len) = subslice_range(cur_len, *from, *to, *from_end)?;
        cur_ptr = ptr_add_in_mem(mem, elem_lay.size, cur_ptr, start_idx)?;
        cur_len = sub_len;
    }
    Ok((cur_ptr, cur_len))
}

/// Read the `usize` index local of `ProjectionElem::Index`, matching
/// `Trusted.MirSemantics.readIndexLocalV2` (`Step/PlacesV2.lean`).
fn read_index_local_v2(
    body_locals: &[Ty],
    locals: &[LocalSlot],
    moved: MoveView<'_>,
    mem: &MemoryState,
    local_id: u32,
    endian: TargetEndian,
) -> Result<u64, FaultDetail> {
    let idx = local_id as usize;
    let (Some(ty), Some(slot)) = (body_locals.get(idx), locals.get(idx)) else {
        return Err(FaultDetail::unsupported("Index projection local out of bounds"));
    };
    if !ty.is_usize() {
        return Err(FaultDetail::unsupported("Index projection local must have type usize"));
    }
    match slot {
        LocalSlot::Dead => Err(FaultDetail::undefined_classified(
            UbClass::DeadLocalAccess,
            "Index projection local is storage-dead",
        )),
        LocalSlot::PartialTuple { .. } | LocalSlot::MovedEnum { .. } => {
            Err(FaultDetail::undefined_classified(
                UbClass::MoveDeinitLocalRead,
                "Index projection local is partially moved",
            ))
        }
        LocalSlot::Immediate { val: None } => Err(FaultDetail::undefined_classified(
            moved.uninit_local(local_id),
            "Index projection local is uninitialized",
        )),
        LocalSlot::Immediate { val: Some(Val::Scalar(sv)) }
            if sv.width == IntWidth::Isize && !sv.signed =>
        {
            Ok(sv.truncated_bits() as u64)
        }
        LocalSlot::Indirect { place } => match load_indirect(mem, endian, ty, *place, true)? {
            Some(Val::Scalar(sv)) if sv.width == IntWidth::Isize && !sv.signed => {
                Ok(sv.truncated_bits() as u64)
            }
            None => Err(FaultDetail::undefined_classified(
                moved.uninit_indirect_local(local_id, *place, ty, true),
                "Index projection indirect local is uninitialized",
            )),
            Some(_) => Err(FaultDetail::unsupported("Index projection local does not hold usize")),
        },
        _ => Err(FaultDetail::unsupported("Index projection local does not hold usize")),
    }
}

/// Replace every `ProjectionElem::Index { local }` with the equivalent
/// `ConstantIndex { offset: i, min_length: i + 1, from_end: false }`, matching
/// `Trusted.MirSemantics.resolveIndexProjsV2` (`Step/PlacesV2.lean`).
fn resolve_index_projs_v2(
    body_locals: &[Ty],
    locals: &[LocalSlot],
    moved: MoveView<'_>,
    mem: &MemoryState,
    projs: &[ProjectionElem],
    endian: TargetEndian,
) -> Result<Vec<ProjectionElem>, FaultDetail> {
    let mut out = Vec::with_capacity(projs.len());
    for elem in projs {
        match elem {
            ProjectionElem::Index { local } => {
                let i = read_index_local_v2(body_locals, locals, moved, mem, *local, endian)?;
                let Some(min_length) = i.checked_add(1) else {
                    return Err(FaultDetail::undefined_classified(
                        UbClass::OutOfBoundsMemoryAccess,
                        "slice/array index usize::MAX out of bounds",
                    ));
                };
                out.push(ProjectionElem::ConstantIndex { offset: i, min_length, from_end: false });
            }
            other => out.push(other.clone()),
        }
    }
    Ok(out)
}

/// Type of field `field_idx` of a tuple, struct, union, or `usize` range,
/// provided that it is the type `f_ty` recorded in the projection.
fn field_ty_v2(ty: &Ty, field_idx: u32, f_ty: &Ty) -> Option<Ty> {
    let idx = field_idx as usize;
    let field = match unfolded(ty).as_ref() {
        Ty::Struct(sty) => sty.fields.get(idx).cloned(),
        Ty::Union(uty) => uty.fields.get(idx).cloned(),
        Ty::RangeTo { elem } | Ty::RangeFrom { elem } if elem.is_usize() && idx == 0 => {
            Some(elem.as_ref().clone())
        }
        Ty::Range { elem } if elem.is_usize() && idx < 2 => Some(elem.as_ref().clone()),
        other => tuple_field_tys(other)?.get(idx).cloned(),
    }?;
    field.structural_eq(f_ty).then_some(field)
}

/// Byte offset of field `field_idx` of type `field_ty` in a value of type `ty`
/// that has a memory layout.
///
/// `None` also covers a field that its struct does not align, such as one of a
/// `repr(packed)` struct. Lean accesses those at a lower alignment
/// (`underAlignedPlaceAlignV2`); this evaluator refuses them.
fn field_offset_v2(ty: &Ty, field_idx: u32, field_ty: &Ty) -> Option<u64> {
    match unfolded(ty).as_ref() {
        // Every field of a union starts where the union does.
        union @ Ty::Union(_) => (is_data_ty_v2(union)).then_some(0),
        Ty::Struct(sty) => {
            let off = u64::try_from(*sty.layout.field_offsets.get(field_idx as usize)?).ok()?;
            let align_log2 = layout_of_ty(field_ty, true)?.align_log2;
            (align_log2 <= sty.layout.align_log2 && offset_is_aligned(off, align_log2))
                .then_some(off)
        }
        Ty::RangeTo { .. } | Ty::RangeFrom { .. } | Ty::Range { .. } => {
            Some(TargetLayout::current().words(u64::from(field_idx)).size)
        }
        _ => {
            let ity = ty.as_overflow_pair()?;
            Some(if field_idx == 0 { 0 } else { int_layout(ity.width).size })
        }
    }
}

/// Step a static `Ty` along `Field`, `ConstantIndex`, `Index`, and `Subslice`
/// projections, matching `Trusted.MirSemantics.stepProjectedTyV2`
/// (`Step/PlacesV2.lean`).
fn step_projected_ty_v2(ty: &Ty, projs: &[ProjectionElem]) -> Option<Ty> {
    let mut cur = ty.clone();
    for elem in projs {
        match elem {
            ProjectionElem::Field { field_idx, ty: f_ty } => {
                cur = field_ty_v2(&cur, *field_idx, f_ty)?;
            }
            ProjectionElem::ConstantIndex { .. } | ProjectionElem::Index { .. } => {
                let Ty::Array { elem, .. } = cur else {
                    return None;
                };
                cur = *elem;
            }
            ProjectionElem::Subslice { from, to, from_end } => {
                let Ty::Array { elem, len } = cur else {
                    return None;
                };
                let (_, sub_len) = subslice_range(len, *from, *to, *from_end).ok()?;
                cur = Ty::Array { elem, len: sub_len };
            }
            _ => return None,
        }
    }
    Some(cur)
}

/// Check a resolved projection of an immediate destination and return its leaf
/// type, matching `Trusted.MirSemantics.validatePlaceProjV2`
/// (`Step/AssignV2.lean`).
fn validate_place_proj_v2(ty: &Ty, projs: &[ProjectionElem]) -> Result<Ty, FaultDetail> {
    let mut cur = ty.clone();
    for elem in projs {
        let next = match (elem, &cur) {
            (ProjectionElem::Field { field_idx, ty: f_ty }, _) => {
                field_ty_v2(&cur, *field_idx, f_ty)
            }
            (
                ProjectionElem::ConstantIndex { offset, min_length, from_end },
                Ty::Array { elem, len },
            ) => {
                constant_index_offset(*len, *offset, *min_length, *from_end)?;
                Some(elem.as_ref().clone())
            }
            (ProjectionElem::Subslice { from, to, from_end }, Ty::Array { elem, len }) => {
                let (_, sub_len) = subslice_range(*len, *from, *to, *from_end)?;
                Some(Ty::Array { elem: elem.clone(), len: sub_len })
            }
            _ => None,
        };
        cur = next.ok_or_else(|| {
            FaultDetail::unsupported("unsupported destination place projection in Profile v2")
        })?;
    }
    Ok(cur)
}

/// Replace the part of `val` that `projs` selects, matching
/// `Trusted.MirSemantics.updateValAtProjV2` (`Step/AssignV2.lean`).
fn update_val_at_proj_v2(
    ty: &Ty,
    val: &mut Val,
    projs: &[ProjectionElem],
    new: Val,
    endian: TargetEndian,
) -> Result<(), FaultDetail> {
    let unsupported = || FaultDetail::unsupported("unsupported write into a projected value");
    match projs {
        [] => {
            if !check_val(&new, ty, true) {
                return Err(FaultDetail::unsupported(
                    "assigned value disagrees with the projected type",
                ));
            }
            *val = new;
            Ok(())
        }
        [ProjectionElem::Field { field_idx, ty: f_ty }, rest @ ..] => {
            if let (Ty::Union(_), Val::Bytes(bytes)) = (ty, &mut *val) {
                let (part_ty, offset) = project_memory_layout_v2(ty, projs)?;
                return write_union_part_v2(ty, bytes, offset, &part_ty, &new, endian);
            }
            let field_ty = field_ty_v2(ty, *field_idx, f_ty).ok_or_else(unsupported)?;
            if let Val::Tuple(vs) = val {
                let field = vs.get_mut(*field_idx as usize).ok_or_else(unsupported)?;
                return update_val_at_proj_v2(&field_ty, field, rest, new, endian);
            }
            let bound = match (val, field_idx) {
                (Val::RangeTo(end), 0) => end,
                (Val::RangeFrom(start), 0) => start,
                (Val::Range { start, .. }, 0) => start,
                (Val::Range { end, .. }, 1) => end,
                _ => return Err(unsupported()),
            };
            let mut field = Val::usize_val(*bound);
            update_val_at_proj_v2(&field_ty, &mut field, rest, new, endian)?;
            let Val::Scalar(sv) = field else { return Err(unsupported()) };
            *bound = sv.truncated_bits() as u64;
            Ok(())
        }
        [ProjectionElem::ConstantIndex { offset, min_length, from_end }, rest @ ..] => {
            let (Ty::Array { elem, len }, Val::Array(vs)) = (ty, val) else {
                return Err(unsupported());
            };
            if vs.len() as u64 != *len {
                return Err(unsupported());
            }
            let idx = constant_index_offset(*len, *offset, *min_length, *from_end)?;
            update_val_at_proj_v2(elem, &mut vs[idx as usize], rest, new, endian)
        }
        [ProjectionElem::Subslice { from, to, from_end }, rest @ ..] => {
            let (Ty::Array { elem, len }, Val::Array(vs)) = (ty, val) else {
                return Err(unsupported());
            };
            if vs.len() as u64 != *len {
                return Err(unsupported());
            }
            let (start, sub_len) = subslice_range(*len, *from, *to, *from_end)?;
            let range = start as usize..(start + sub_len) as usize;
            let sub_ty = Ty::Array { elem: elem.clone(), len: sub_len };
            let mut sub = Val::Array(vs[range.clone()].to_vec());
            update_val_at_proj_v2(&sub_ty, &mut sub, rest, new, endian)?;
            let Val::Array(sub) = sub else { return Err(unsupported()) };
            vs.splice(range, sub);
            Ok(())
        }
        _ => Err(unsupported()),
    }
}

/// Value of the field of type `field_ty` in the bytes of a union of type `ty`
/// (`projectOneElemV2`'s `.union_` arm).
fn union_field_v2(
    ty: &Ty,
    bytes: &[AllocByte],
    field_ty: &Ty,
    endian: TargetEndian,
) -> Result<Val, FaultDetail> {
    let field = layout_of_ty(field_ty, true)
        .filter(|_| is_data_ty_v2(ty) && !has_provenance(bytes))
        .and_then(|lay| bytes.get(..usize::try_from(lay.size).ok()?))
        .ok_or_else(|| FaultDetail::unsupported("unmodeled read of a union field"))?;
    decode_val(endian, field_ty, field, true)?.ok_or_else(|| {
        FaultDetail::undefined_classified(
            UbClass::UninitMemoryRead,
            "read of an uninitialized union field",
        )
    })
}

/// Write `val` to the part of type `part_ty` at `offset` in the bytes of a
/// union of type `ty` (`updateValAtProjV2`'s `.union_` arm). The other bytes
/// keep their values.
///
/// Every union value has the length of its type and no provenance, because
/// `decode_val_v2` and `check_val` refuse others. As in the model, this is
/// checked again.
fn write_union_part_v2(
    ty: &Ty,
    bytes: &mut [AllocByte],
    offset: u64,
    part_ty: &Ty,
    val: &Val,
    endian: TargetEndian,
) -> Result<(), FaultDetail> {
    let ok = layout_of_ty(ty, true).is_some_and(|lay| lay.size == bytes.len() as u64)
        && !has_provenance(bytes)
        && check_val(val, part_ty, true);
    let new = ok
        .then(|| encode_val(endian, part_ty, val, true))
        .transpose()?
        .filter(|new| !has_provenance(new))
        .ok_or_else(|| FaultDetail::unsupported("unmodeled write to a union field"))?;
    let start = usize::try_from(offset).ok();
    start
        .and_then(|start| bytes.get_mut(start..)?.get_mut(..new.len()))
        .ok_or_else(|| FaultDetail::unsupported("union field is larger than its union"))?
        .clone_from_slice(&new);
    Ok(())
}

/// Step the static `Ty` of an unsized slice pointee `[T]` along leading
/// `Subslice` / element projections and trailing projections, matching
/// `Trusted.MirSemantics.sliceProjectedTyV2` (`Step/PlacesV2.lean`).
fn slice_projected_ty_v2(ty: &Ty, projs: &[ProjectionElem]) -> Option<Ty> {
    let Ty::Slice { elem } = ty else {
        return None;
    };
    let mut rest = projs;
    while let [ProjectionElem::Subslice { .. }, tail @ ..] = rest {
        rest = tail;
    }
    match rest {
        [ProjectionElem::Index { .. } | ProjectionElem::ConstantIndex { .. }, tail @ ..] => {
            step_projected_ty_v2(elem, tail)
        }
        _ => None,
    }
}

/// Project a memory-backed `Ty` along `Field`, `ConstantIndex`, and `Subslice`
/// projections, matching `Trusted.MirSemantics.projectMemoryLayoutV2`
/// (`Step/PlacesV2.lean#projectMemoryLayoutV2`).
fn project_memory_layout_v2(
    base_ty: &Ty,
    projs: &[ProjectionElem],
) -> Result<(Ty, u64), FaultDetail> {
    let mut cur_ty = base_ty.clone();
    let mut off = 0u64;
    for elem in projs {
        match elem {
            ProjectionElem::Field { field_idx, ty: f_ty } => {
                let field = field_ty_v2(&cur_ty, *field_idx, f_ty).and_then(|field_ty| {
                    let sub_off = field_offset_v2(&cur_ty, *field_idx, &field_ty)?;
                    Some((field_ty, sub_off))
                });
                let Some((field_ty, sub_off)) = field else {
                    return Err(FaultDetail::unsupported(
                        "unsupported field projection of a memory place in Profile v2",
                    ));
                };
                off = off.checked_add(sub_off).ok_or_else(|| {
                    FaultDetail::undefined_classified(
                        UbClass::OutOfBoundsMemoryAccess,
                        "projected field byte offset overflow",
                    )
                })?;
                cur_ty = field_ty;
            }
            ProjectionElem::ConstantIndex { offset, min_length, from_end } => {
                let Ty::Array { elem, len } = &cur_ty else {
                    return Err(FaultDetail::unsupported(
                        "unsupported chained projection after Deref in Profile v2",
                    ));
                };
                let Some(elem_lay) = layout_of_array_elem_v2(elem) else {
                    return Err(FaultDetail::unsupported("array element has no Profile v2 layout"));
                };
                let idx = constant_index_offset(*len, *offset, *min_length, *from_end)?;
                let delta = idx.checked_mul(elem_lay.size).ok_or_else(|| {
                    FaultDetail::undefined_classified(
                        UbClass::OutOfBoundsMemoryAccess,
                        "array element byte offset overflow",
                    )
                })?;
                off = off.checked_add(delta).ok_or_else(|| {
                    FaultDetail::undefined_classified(
                        UbClass::OutOfBoundsMemoryAccess,
                        "array element byte offset overflow",
                    )
                })?;
                cur_ty = (**elem).clone();
            }
            ProjectionElem::Subslice { from, to, from_end } => {
                let Ty::Array { elem, len } = &cur_ty else {
                    return Err(FaultDetail::unsupported(
                        "unsupported chained projection after Deref in Profile v2",
                    ));
                };
                let Some(elem_lay) = layout_of_array_elem_v2(elem) else {
                    return Err(FaultDetail::unsupported("array element has no Profile v2 layout"));
                };
                let (start_idx, sub_len) = subslice_range(*len, *from, *to, *from_end)?;
                let delta = start_idx.checked_mul(elem_lay.size).ok_or_else(|| {
                    FaultDetail::undefined_classified(
                        UbClass::OutOfBoundsMemoryAccess,
                        "array subslice byte offset overflow",
                    )
                })?;
                off = off.checked_add(delta).ok_or_else(|| {
                    FaultDetail::undefined_classified(
                        UbClass::OutOfBoundsMemoryAccess,
                        "array subslice byte offset overflow",
                    )
                })?;
                cur_ty = Ty::Array { elem: elem.clone(), len: sub_len };
            }
            _ => {
                return Err(FaultDetail::unsupported(
                    "unsupported chained projection after Deref in Profile v2",
                ));
            }
        }
    }
    Ok((cur_ty, off))
}

/// Resolve the element place `(*p)[i].rest` of a slice `[elem]` addressed by
/// `(ptr, len)` after `resolve_index_projs_v2`, matching
/// `Trusted.MirSemantics.sliceElemAddrV2` (`Step/PlacesV2.lean`).
fn slice_elem_addr_v2(
    mem: &MemoryState,
    elem_ty: &Ty,
    ptr: PtrVal,
    len: u64,
    rest: &[ProjectionElem],
) -> Result<(Ty, u64, u64), FaultDetail> {
    let mut cur_ptr = ptr;
    let mut cur_len = len;
    let mut cur_rest = rest;
    while let [ProjectionElem::Subslice { from, to, from_end }, tail @ ..] = cur_rest {
        let Some(elem_lay) = layout_of_array_elem_v2(elem_ty) else {
            return Err(FaultDetail::unsupported("slice element has no Profile v2 layout"));
        };
        let (start_idx, sub_len) = subslice_range(cur_len, *from, *to, *from_end)?;
        cur_ptr = ptr_add_in_mem(mem, elem_lay.size, cur_ptr, start_idx)?;
        cur_len = sub_len;
        cur_rest = tail;
    }
    let [ProjectionElem::ConstantIndex { offset, min_length, from_end }, tail @ ..] = cur_rest
    else {
        return Err(FaultDetail::unsupported(
            "unsupported chained projection after Deref in Profile v2",
        ));
    };
    let Some(elem_lay) = layout_of_array_elem_v2(elem_ty) else {
        return Err(FaultDetail::unsupported("slice element has no Profile v2 layout"));
    };
    let idx = constant_index_offset(cur_len, *offset, *min_length, *from_end)?;
    let (leaf_ty, sub_off) = project_memory_layout_v2(elem_ty, tail)?;
    let Some(aid) = cur_ptr.alloc_id else {
        return Err(FaultDetail::unsupported(
            "provenance-free slice element projection unsupported",
        ));
    };
    let Some(alloc) = mem.find(aid) else {
        return Err(FaultDetail::undefined_classified(
            UbClass::DanglingOrUnknownAllocAccess,
            "slice element projection on unknown allocation",
        ));
    };
    let elem_delta = idx.checked_mul(elem_lay.size).ok_or_else(|| {
        FaultDetail::undefined_classified(
            UbClass::OutOfBoundsMemoryAccess,
            "slice element byte offset overflow",
        )
    })?;
    let elem_off = cur_ptr.offset_bytes.checked_add(elem_delta).ok_or_else(|| {
        FaultDetail::undefined_classified(
            UbClass::OutOfBoundsMemoryAccess,
            "slice element byte offset overflow",
        )
    })?;
    if !alloc.live {
        return Err(FaultDetail::undefined_classified(
            UbClass::DanglingOrUnknownAllocAccess,
            "slice element projection on dangling allocation",
        ));
    }
    if !MemoryState::is_in_bounds(alloc, elem_off, elem_lay.size) {
        return Err(FaultDetail::undefined_classified(
            UbClass::OutOfBoundsMemoryAccess,
            "slice element projection out of allocation bounds",
        ));
    }
    if !MemoryState::is_aligned(alloc, elem_off, elem_lay.align_log2) {
        let class = if elem_lay.align_log2 > alloc.align_log2 {
            UbClass::SymbolicAllocAlignment
        } else {
            UbClass::MisalignedMemoryAccess
        };
        return Err(FaultDetail::undefined_classified(
            class,
            "misaligned slice element projection",
        ));
    }
    let leaf_off = elem_off.checked_add(sub_off).ok_or_else(|| {
        FaultDetail::undefined_classified(
            UbClass::OutOfBoundsMemoryAccess,
            "slice element leaf offset overflow",
        )
    })?;
    Ok((leaf_ty, aid, leaf_off))
}

fn read_ptr_slot_v2(
    base_ty: &Ty,
    local: u32,
    slot: &LocalSlot,
    moved: MoveView<'_>,
    mem: &MemoryState,
    endian: TargetEndian,
    context: &str,
) -> Result<Val, FaultDetail> {
    match slot {
        LocalSlot::Dead => Err(FaultDetail::undefined_classified(
            UbClass::DeadLocalAccess,
            format!("{context} pointer local is storage-dead"),
        )),
        LocalSlot::PartialTuple { .. } | LocalSlot::MovedEnum { .. } => {
            Err(FaultDetail::undefined_classified(
                UbClass::MoveDeinitLocalRead,
                format!("{context} pointer local is partially moved"),
            ))
        }
        LocalSlot::Immediate { val } => val.clone().ok_or_else(|| {
            FaultDetail::undefined_classified(
                moved.uninit_local(local),
                format!("{context} pointer local is uninitialized"),
            )
        }),
        LocalSlot::Indirect { place } => load_indirect(mem, endian, base_ty, *place, true)?
            .ok_or_else(|| {
                FaultDetail::undefined_classified(
                    moved.uninit_indirect_local(local, *place, base_ty, true),
                    format!("{context} pointer local is uninitialized"),
                )
            }),
    }
}

/// Static type of a destination place
/// (`Trusted.MirSemantics.placeStaticTyV2`).
fn place_static_ty_v2(body_locals: &[Ty], local: u32, projection: &[ProjectionElem]) -> Option<Ty> {
    let base = body_locals.get(local as usize)?;
    match projection {
        [] => Some(base.clone()),
        [ProjectionElem::Deref, rest @ ..] => match base {
            Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. } => {
                if rest.is_empty() {
                    (!pointee.is_unsized()).then(|| (**pointee).clone())
                } else if pointee.is_unsized() {
                    slice_projected_ty_v2(pointee, rest)
                } else {
                    step_projected_ty_v2(pointee, rest)
                }
            }
            _ => None,
        },
        projs => step_projected_ty_v2(base, projs),
    }
}

#[allow(clippy::too_many_arguments)]
fn resolve_place_dest_v2(
    body_locals: &[Ty],
    locals: &[LocalSlot],
    moved: MoveView<'_>,
    mem: &MemoryState,
    local: u32,
    projection: &[ProjectionElem],
    dst_ty: &Ty,
    endian: TargetEndian,
) -> Result<PlaceDestV2, FaultDetail> {
    match projection {
        [] => Ok(PlaceDestV2::Local(local)),
        [ProjectionElem::Deref] => {
            let (Some(ptr_ty), Some(slot)) =
                (body_locals.get(local as usize), locals.get(local as usize))
            else {
                return Err(FaultDetail::unsupported("deref destination local out of bounds"));
            };
            if matches!(slot, LocalSlot::Dead) {
                return Err(FaultDetail::undefined_classified(
                    UbClass::DeadLocalAccess,
                    "deref destination pointer local is storage-dead",
                ));
            }
            let (ptr_mut, pointee) = match ptr_ty {
                Ty::Ref { mutability, pointee } | Ty::RawPtr { mutability, pointee } => {
                    (*mutability, pointee.as_ref())
                }
                _ => {
                    return Err(FaultDetail::unsupported(
                        "deref destination requires pointer or reference local",
                    ));
                }
            };
            if pointee.is_unsized() || !pointee.structural_eq(dst_ty) {
                return Err(FaultDetail::unsupported(
                    "deref destination pointee type mismatch or unsized",
                ));
            }
            if ptr_mut != Mutability::Mut {
                return Err(FaultDetail::undefined(
                    "store through shared reference or *const pointer",
                ));
            }
            let Some(lay) = layout_of_ty(pointee, true) else {
                return Err(FaultDetail::unsupported("deref destination pointee has no layout"));
            };
            let ptr_val =
                read_ptr_slot_v2(ptr_ty, local, slot, moved, mem, endian, "deref destination")?;
            match ptr_val {
                Val::Ptr(pv) => Ok(PlaceDestV2::Deref { pointee: pointee.clone(), lay, pv }),
                _ => Err(FaultDetail::unsupported("deref destination slot does not hold thin ptr")),
            }
        }
        [ProjectionElem::Deref, rest @ ..] => {
            let (Some(ptr_ty), Some(slot)) =
                (body_locals.get(local as usize), locals.get(local as usize))
            else {
                return Err(FaultDetail::unsupported("deref destination local out of bounds"));
            };
            if matches!(slot, LocalSlot::Dead) {
                return Err(FaultDetail::undefined_classified(
                    UbClass::DeadLocalAccess,
                    "deref destination pointer local is storage-dead",
                ));
            }
            let (ptr_mut, pointee) = match ptr_ty {
                Ty::Ref { mutability, pointee } | Ty::RawPtr { mutability, pointee } => {
                    (*mutability, pointee.as_ref())
                }
                _ => {
                    return Err(FaultDetail::unsupported(
                        "deref destination requires pointer or reference local",
                    ));
                }
            };
            let resolved_rest =
                resolve_index_projs_v2(body_locals, locals, moved, mem, rest, endian)?;
            if ptr_mut != Mutability::Mut {
                return Err(FaultDetail::undefined(
                    "store through shared reference or *const pointer",
                ));
            }
            if pointee.is_unsized() {
                let Ty::Slice { elem } = pointee else {
                    return Err(FaultDetail::unsupported(
                        "unsupported chained projection after Deref in Profile v2",
                    ));
                };
                let ptr_val =
                    read_ptr_slot_v2(ptr_ty, local, slot, moved, mem, endian, "deref destination")?;
                let Val::SlicePtr { ptr, len } = ptr_val else {
                    return Err(FaultDetail::unsupported(
                        "deref slice destination slot does not hold slice pointer",
                    ));
                };
                let (leaf_ty, alloc_id, offset) =
                    slice_elem_addr_v2(mem, elem, ptr, len, &resolved_rest)?;
                if !leaf_ty.structural_eq(dst_ty) {
                    return Err(FaultDetail::unsupported(
                        "deref slice destination leaf type mismatch",
                    ));
                }
                Ok(PlaceDestV2::DerefSlice { leaf_ty, alloc_id, offset })
            } else {
                let Some(pt_lay) = layout_of_array_elem_v2(pointee) else {
                    return Err(FaultDetail::unsupported(
                        "deref destination pointee has no layout",
                    ));
                };
                let (leaf_ty, sub_off) = project_memory_layout_v2(pointee, &resolved_rest)?;
                if !leaf_ty.structural_eq(dst_ty) {
                    return Err(FaultDetail::unsupported(
                        "deref projected destination leaf type mismatch",
                    ));
                }
                let ptr_val =
                    read_ptr_slot_v2(ptr_ty, local, slot, moved, mem, endian, "deref destination")?;
                let Val::Ptr(pv) = ptr_val else {
                    return Err(FaultDetail::unsupported(
                        "deref destination slot does not hold thin ptr",
                    ));
                };
                Ok(PlaceDestV2::DerefProjected { pt_lay, leaf_ty, sub_off, pv })
            }
        }
        projs => {
            let projs = resolve_index_projs_v2(body_locals, locals, moved, mem, projs, endian)?;
            let (Some(base_ty), Some(slot)) =
                (body_locals.get(local as usize), locals.get(local as usize))
            else {
                return Err(FaultDetail::unsupported("destination local out of bounds"));
            };
            let (leaf_ty, dest) = match slot {
                LocalSlot::Dead => {
                    return Err(FaultDetail::undefined_classified(
                        UbClass::DeadLocalAccess,
                        "projected write to dead destination local",
                    ));
                }
                LocalSlot::PartialTuple { .. } | LocalSlot::MovedEnum { .. } => {
                    return Err(FaultDetail::unsupported(
                        "projected write to a partially moved local",
                    ));
                }
                LocalSlot::Immediate { .. } => {
                    let leaf_ty = validate_place_proj_v2(base_ty, &projs)?;
                    let base_ty = base_ty.clone();
                    (leaf_ty, PlaceDestV2::LocalProj { local_id: local, base_ty, projs })
                }
                LocalSlot::Indirect { place } => {
                    let (leaf_ty, sub_off) = project_memory_layout_v2(base_ty, &projs)?;
                    let place = project_place_v2(*place, sub_off)?;
                    (leaf_ty.clone(), PlaceDestV2::IndirectProj { leaf_ty, place })
                }
            };
            if !leaf_ty.structural_eq(dst_ty) {
                return Err(FaultDetail::unsupported("projected destination leaf type mismatch"));
            }
            Ok(dest)
        }
    }
}

fn project_place_v2(place: MemPlace, sub_off: u64) -> Result<MemPlace, FaultDetail> {
    let offset = place.offset.checked_add(sub_off).ok_or_else(|| {
        FaultDetail::undefined_classified(
            UbClass::OutOfBoundsMemoryAccess,
            "projected place offset overflow",
        )
    })?;
    Ok(MemPlace { alloc_id: place.alloc_id, offset })
}

/// Type and byte offset of the leaf that `projs` selects in the `pointee` that
/// `ptr` points to. A pointer without provenance leads to no bytes from which
/// to read the variant of an enum, so a `Downcast` through one is refused.
fn project_pointee_v2(
    mem: &MemoryState,
    endian: TargetEndian,
    pointee: &Ty,
    ptr: PtrVal,
    projs: &[ProjectionElem],
) -> Result<(Ty, u64), FaultDetail> {
    let Some(alloc_id) = ptr.alloc_id else {
        return project_memory_layout_v2(pointee, projs);
    };
    let base = MemPlace { alloc_id, offset: ptr.offset_bytes };
    let (leaf_ty, leaf) = project_memory_place_v2(mem, endian, pointee, base, projs)?;
    Ok((leaf_ty, leaf.offset - base.offset))
}

fn write_place_dest_v2(
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    dest: &PlaceDestV2,
    dst_ty: &Ty,
    val: Val,
    endian: TargetEndian,
) -> Result<(), FaultDetail> {
    if !check_val(&val, dst_ty, true) {
        return Err(FaultDetail::unsupported(
            "assigned value disagrees with Profile v2 destination type",
        ));
    }
    match dest {
        PlaceDestV2::Local(local_id) => {
            let Some(slot) = locals.get_mut(*local_id as usize) else {
                return Err(FaultDetail::unsupported("destination local id out of bounds"));
            };
            match slot {
                LocalSlot::Dead => Err(FaultDetail::undefined_classified(
                    UbClass::DeadLocalAccess,
                    "write to dead destination local",
                )),
                LocalSlot::Immediate { .. }
                | LocalSlot::PartialTuple { .. }
                | LocalSlot::MovedEnum { .. } => {
                    *slot = LocalSlot::Immediate { val: Some(val) };
                    moved.clear_local(*local_id);
                    Ok(())
                }
                LocalSlot::Indirect { place } => {
                    store_indirect_tracked(mem, moved, endian, dst_ty, *place, &val, true)?;
                    moved.clear_local(*local_id);
                    Ok(())
                }
            }
        }
        PlaceDestV2::LocalProj { local_id, base_ty, projs } => {
            match locals.get_mut(*local_id as usize) {
                None => Err(FaultDetail::unsupported("destination local id out of bounds")),
                Some(LocalSlot::Dead) => Err(FaultDetail::undefined_classified(
                    UbClass::DeadLocalAccess,
                    "projected write to dead destination local",
                )),
                Some(LocalSlot::Immediate { val: Some(old) }) => {
                    update_val_at_proj_v2(base_ty, old, projs, val, endian)
                }
                // The first write to a union initializes one field.
                Some(LocalSlot::Immediate { val: slot @ None })
                    if matches!((base_ty, projs.as_slice()), (Ty::Union(_), [_])) =>
                {
                    let size =
                        layout_of_ty(base_ty, true).map(|lay| lay.size).ok_or_else(|| {
                            FaultDetail::unsupported("union local has no Profile v2 layout")
                        })?;
                    let mut union = Val::Bytes(vec![AllocByte::Uninit; size as usize]);
                    update_val_at_proj_v2(base_ty, &mut union, projs, val, endian)?;
                    *slot = Some(union);
                    moved.clear_local(*local_id);
                    Ok(())
                }
                Some(
                    LocalSlot::Immediate { val: None }
                    | LocalSlot::PartialTuple { .. }
                    | LocalSlot::MovedEnum { .. },
                ) => Err(FaultDetail::unsupported(
                    "projected write to an uninitialized or partially moved local",
                )),
                Some(LocalSlot::Indirect { place }) => {
                    let (leaf_ty, sub_off) = project_memory_layout_v2(base_ty, projs)?;
                    let leaf = project_place_v2(*place, sub_off)?;
                    store_indirect_tracked(mem, moved, endian, &leaf_ty, leaf, &val, true)
                }
            }
        }
        PlaceDestV2::IndirectProj { leaf_ty, place } => {
            store_indirect_tracked(mem, moved, endian, leaf_ty, *place, &val, true)
        }
        PlaceDestV2::Deref { pointee, lay, pv } => match pv.alloc_id {
            None => {
                if pv.offset_bytes == 0 {
                    let class = if lay.size == 0 {
                        UbClass::ZstNullRawPtrDeref
                    } else {
                        UbClass::NullOrNoProvPtrAccess
                    };
                    return Err(FaultDetail::undefined_classified(
                        class,
                        "write through null pointer",
                    ));
                }
                if lay.size > 0 {
                    return Err(FaultDetail::undefined_classified(
                        UbClass::NullOrNoProvPtrAccess,
                        "non-zero-sized write through provenance-free pointer",
                    ));
                }
                if !offset_is_aligned(pv.offset_bytes, lay.align_log2) {
                    return Err(FaultDetail::undefined_classified(
                        UbClass::MisalignedMemoryAccess,
                        "misaligned zero-sized write through provenance-free pointer",
                    ));
                }
                let encoded = encode_val(endian, pointee, &val, true)?;
                if encoded.is_empty() {
                    Ok(())
                } else {
                    Err(FaultDetail::unsupported("zero-sized pointee encoded non-empty bytes"))
                }
            }
            Some(aid) => {
                let Some(alloc) = mem.find(aid) else {
                    return Err(span_fault(
                        None,
                        pv.offset_bytes,
                        lay.size,
                        UbClass::DanglingOrUnknownAllocAccess,
                        "write through pointer to unknown allocation",
                    ));
                };
                if lay.size > 0 {
                    if !alloc.live {
                        return Err(FaultDetail::undefined_classified(
                            UbClass::DanglingOrUnknownAllocAccess,
                            "write through dangling pointer",
                        ));
                    }
                    if alloc.mutability != Mutability::Mut {
                        return Err(FaultDetail::undefined_classified(
                            UbClass::WriteToReadOnlyMemory,
                            "write through pointer to immutable allocation",
                        ));
                    }
                }
                store_indirect_tracked(
                    mem,
                    moved,
                    endian,
                    pointee,
                    MemPlace { alloc_id: aid, offset: pv.offset_bytes },
                    &val,
                    true,
                )
            }
        },
        PlaceDestV2::DerefProjected { pt_lay, leaf_ty, sub_off, pv } => match pv.alloc_id {
            None => {
                if pv.offset_bytes == 0 {
                    let class = if pt_lay.size == 0 {
                        UbClass::ZstNullRawPtrDeref
                    } else {
                        UbClass::NullOrNoProvPtrAccess
                    };
                    return Err(FaultDetail::undefined_classified(
                        class,
                        "projected write through null pointer",
                    ));
                }
                if pt_lay.size > 0 {
                    return Err(FaultDetail::undefined_classified(
                        UbClass::NullOrNoProvPtrAccess,
                        "projected write through provenance-free pointer",
                    ));
                }
                if !offset_is_aligned(pv.offset_bytes, pt_lay.align_log2) {
                    return Err(FaultDetail::undefined_classified(
                        UbClass::MisalignedMemoryAccess,
                        "misaligned projected write through provenance-free pointer",
                    ));
                }
                let encoded = encode_val(endian, leaf_ty, &val, true)?;
                if encoded.is_empty() {
                    Ok(())
                } else {
                    Err(FaultDetail::unsupported("zero-sized pointee encoded non-empty bytes"))
                }
            }
            Some(aid) => {
                let Some(alloc) = mem.find(aid) else {
                    return Err(span_fault(
                        None,
                        pv.offset_bytes,
                        pt_lay.size,
                        UbClass::DanglingOrUnknownAllocAccess,
                        "projected write through pointer to unknown allocation",
                    ));
                };
                if !alloc.live {
                    return Err(span_fault(
                        Some(alloc),
                        pv.offset_bytes,
                        pt_lay.size,
                        UbClass::DanglingOrUnknownAllocAccess,
                        "projected write through dangling pointer",
                    ));
                }
                if !MemoryState::is_in_bounds(alloc, pv.offset_bytes, pt_lay.size) {
                    return Err(span_fault(
                        Some(alloc),
                        pv.offset_bytes,
                        pt_lay.size,
                        UbClass::OutOfBoundsMemoryAccess,
                        "projected write base pointer out of allocation bounds",
                    ));
                }
                if !MemoryState::is_aligned(alloc, pv.offset_bytes, pt_lay.align_log2) {
                    let class = if pt_lay.align_log2 > alloc.align_log2 {
                        UbClass::SymbolicAllocAlignment
                    } else {
                        UbClass::MisalignedMemoryAccess
                    };
                    return Err(FaultDetail::undefined_classified(
                        class,
                        "misaligned projected write base pointer",
                    ));
                }
                let leaf_off = pv.offset_bytes.checked_add(*sub_off).ok_or_else(|| {
                    FaultDetail::undefined_classified(
                        UbClass::OutOfBoundsMemoryAccess,
                        "projected write leaf offset overflow",
                    )
                })?;
                store_indirect_tracked(
                    mem,
                    moved,
                    endian,
                    leaf_ty,
                    MemPlace { alloc_id: aid, offset: leaf_off },
                    &val,
                    true,
                )
            }
        },
        PlaceDestV2::DerefSlice { leaf_ty, alloc_id, offset } => {
            let Some(alloc) = mem.find(*alloc_id) else {
                return Err(FaultDetail::undefined_classified(
                    UbClass::DanglingOrUnknownAllocAccess,
                    "slice element write to unknown allocation",
                ));
            };
            if !alloc.live {
                return Err(FaultDetail::undefined_classified(
                    UbClass::DanglingOrUnknownAllocAccess,
                    "slice element write to dangling allocation",
                ));
            }
            store_indirect_tracked(
                mem,
                moved,
                endian,
                leaf_ty,
                MemPlace { alloc_id: *alloc_id, offset: *offset },
                &val,
                true,
            )
        }
    }
}

pub(crate) fn layout_of_array_elem_v2(ty: &Ty) -> Option<LayoutData> {
    match ty {
        Ty::Array { elem, len } => {
            let elem_lay = layout_of_array_elem_v2(elem)?;
            Some(LayoutData {
                size: len.checked_mul(elem_lay.size)?,
                align_log2: elem_lay.align_log2,
            })
        }
        other => layout_of_ty(other, true),
    }
}

fn eval_ptr_offset_v2(
    mem: &MemoryState,
    elem_size: u64,
    ptr: PtrVal,
    count_val: &Val,
) -> Result<Val, FaultDetail> {
    let Val::Scalar(sv) = *count_val else {
        return Err(FaultDetail::unsupported("pointer offset count must be scalar"));
    };
    if sv.width != IntWidth::Isize {
        return Err(FaultDetail::unsupported("pointer offset count must be isize or usize"));
    }
    if !sv.signed {
        let count = sv.truncated_bits() as u64;
        return ptr_add_in_mem(mem, elem_size, ptr, count).map(Val::Ptr);
    }
    let signed_count = sv.to_signed_i128();
    if signed_count >= 0 {
        return ptr_add_in_mem(mem, elem_size, ptr, signed_count as u64).map(Val::Ptr);
    }
    let abs_count = signed_count.unsigned_abs();
    let delta = abs_count * u128::from(elem_size);
    if delta >= u128::from(TargetLayout::current().isize_max_bytes()) {
        return Err(FaultDetail::undefined_classified(
            UbClass::PtrOffsetOverflowOrOob,
            "negative pointer offset delta exceeds isize::MAX",
        ));
    }
    match ptr.alloc_id {
        None => Err(FaultDetail::undefined_classified(
            UbClass::PtrOffsetOverflowOrOob,
            "negative pointer offset on provenance-free pointer",
        )),
        Some(aid) => {
            let Some(alloc) = mem.find(aid) else {
                return Err(span_fault(
                    None,
                    ptr.offset_bytes,
                    delta as u64,
                    UbClass::PtrOffsetOverflowOrOob,
                    "negative pointer offset into unknown allocation",
                ));
            };
            let off = u128::from(ptr.offset_bytes);
            if !alloc.live || off > alloc.bytes.len() as u128 || delta > off {
                return Err(span_fault(
                    Some(alloc),
                    ptr.offset_bytes,
                    delta as u64,
                    UbClass::PtrOffsetOverflowOrOob,
                    "negative pointer offset out of bounds or on dead allocation",
                ));
            }
            Ok(Val::Ptr(PtrVal { offset_bytes: ptr.offset_bytes - (delta as u64), ..ptr }))
        }
    }
}

fn promote_local_to_memory(
    body_locals: &[Ty],
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    local_id: u32,
    endian: TargetEndian,
) -> Result<(Ty, MemPlace), FaultDetail> {
    let idx = local_id as usize;
    let (Some(local_ty), Some(slot)) = (body_locals.get(idx), locals.get(idx).cloned()) else {
        return Err(FaultDetail::unsupported("address-taken local out of bounds"));
    };
    match slot {
        LocalSlot::Dead => Err(FaultDetail::undefined_classified(
            UbClass::DeadLocalAccess,
            "taking address of storage-dead local",
        )),
        LocalSlot::Indirect { place } => {
            if local_ty.is_unsized() {
                Err(FaultDetail::unsupported("cannot promote unsized local"))
            } else {
                Ok((local_ty.clone(), place))
            }
        }
        LocalSlot::Immediate { val } => {
            let Some(lay) = layout_of_ty(local_ty, true) else {
                return Err(FaultDetail::unsupported(
                    "address-taken local has no Profile v2 layout",
                ));
            };
            let place = mem.try_allocate_stack(lay)?;
            if let Some(v) = val {
                store_indirect_tracked(mem, moved, endian, local_ty, place, &v, true)?;
            } else if moved.locals.contains(&local_id) {
                moved.mark_bytes_span(place, lay.size);
            }
            locals[idx] = LocalSlot::Indirect { place };
            Ok((local_ty.clone(), place))
        }
        LocalSlot::PartialTuple { .. } | LocalSlot::MovedEnum { .. } => {
            Err(FaultDetail::unsupported("cannot take address of partially moved local"))
        }
    }
}

/// Project a value along resolved projections, matching
/// `Trusted.MirSemantics.projectValFieldV2` (`Step/PlacesV2.lean`).
fn project_val_field_v2(
    ty: &Ty,
    val: &Val,
    projection: &[ProjectionElem],
    endian: TargetEndian,
) -> Result<(Ty, Val), FaultDetail> {
    match projection {
        [] => Ok((ty.clone(), val.clone())),
        [ProjectionElem::Downcast { variant_idx }, rest @ ..] => {
            let [ProjectionElem::Field { field_idx, ty: f_ty }, tail @ ..] = rest else {
                return Err(FaultDetail::unsupported(
                    "Downcast must be followed by a field of the variant",
                ));
            };
            match (unfolded(ty).as_ref(), val) {
                (Ty::Option { elem: inner }, Val::OptionVal(opt)) => {
                    if *variant_idx != 1 || *field_idx != 0 || !inner.structural_eq(f_ty) {
                        return Err(FaultDetail::unsupported(
                            "Option payload projection type mismatch",
                        ));
                    }
                    let Some(payload) = opt else {
                        let class = if **inner == Ty::Unit {
                            UbClass::ZstOptionNonePayloadRead
                        } else {
                            UbClass::InactiveOptionPayloadRead
                        };
                        return Err(FaultDetail::undefined_classified(
                            class,
                            "Option payload projection on None",
                        ));
                    };
                    project_val_field_v2(inner, payload, tail, endian)
                }
                (Ty::AdtEnum(aty), Val::AdtVal { variant, payload }) => {
                    let Some(payload_ty) = aty.variants.get(*variant_idx as usize) else {
                        return Err(FaultDetail::unsupported("Downcast variant out of bounds"));
                    };
                    if *variant_idx != *variant as u64 {
                        return Err(FaultDetail::undefined("Downcast to an inactive enum variant"));
                    }
                    project_val_field_v2(payload_ty, payload, rest, endian)
                }
                _ => Err(FaultDetail::unsupported("Downcast of a value that is not an enum")),
            }
        }
        [ProjectionElem::Field { field_idx, ty: f_ty }, rest @ ..] => {
            let Some(field_ty) = field_ty_v2(ty, *field_idx, f_ty) else {
                return Err(FaultDetail::unsupported("field projection type mismatch"));
            };
            let range_field;
            let field = match (val, field_idx) {
                (Val::Bytes(bytes), _) if matches!(ty, Ty::Union(_)) => {
                    let field = union_field_v2(ty, bytes, &field_ty, endian)?;
                    return project_val_field_v2(&field_ty, &field, rest, endian);
                }
                (Val::Tuple(vs), _) => vs.get(*field_idx as usize),
                (Val::RangeTo(bound), 0)
                | (Val::RangeFrom(bound), 0)
                | (Val::Range { start: bound, .. }, 0)
                | (Val::Range { end: bound, .. }, 1) => {
                    range_field = Val::usize_val(*bound);
                    Some(&range_field)
                }
                _ => None,
            };
            let Some(field) = field else {
                return Err(FaultDetail::unsupported("field projection of an unmodeled value"));
            };
            project_val_field_v2(&field_ty, field, rest, endian)
        }
        [ProjectionElem::ConstantIndex { offset, min_length, from_end }, rest @ ..] => {
            let (Ty::Array { elem, len }, Val::Array(vs)) = (ty, val) else {
                return Err(FaultDetail::unsupported("index projection of a non-array value"));
            };
            if vs.len() as u64 != *len {
                return Err(FaultDetail::unsupported("array value length mismatch"));
            }
            let idx = constant_index_offset(*len, *offset, *min_length, *from_end)?;
            project_val_field_v2(elem, &vs[idx as usize], rest, endian)
        }
        [ProjectionElem::Subslice { from, to, from_end }, rest @ ..] => {
            let (Ty::Array { elem, len }, Val::Array(vs)) = (ty, val) else {
                return Err(FaultDetail::unsupported("subslice projection of a non-array value"));
            };
            if vs.len() as u64 != *len {
                return Err(FaultDetail::unsupported("array value length mismatch"));
            }
            let (start, sub_len) = subslice_range(*len, *from, *to, *from_end)?;
            let sub = Val::Array(vs[start as usize..(start + sub_len) as usize].to_vec());
            let sub_ty = Ty::Array { elem: elem.clone(), len: sub_len };
            project_val_field_v2(&sub_ty, &sub, rest, endian)
        }
        _ => Err(FaultDetail::unsupported("unsupported nested projection element")),
    }
}

/// The variant that `projs` downcasts an enum of type `ty` to, if they select
/// the only field of that variant.
fn only_field_variant_v2(ty: &Ty, projs: &[ProjectionElem]) -> Option<u32> {
    let [ProjectionElem::Downcast { variant_idx }, ProjectionElem::Field { field_idx: 0, .. }] =
        projs
    else {
        return None;
    };
    let only_field = match unfolded(ty).as_ref() {
        Ty::Option { .. } => *variant_idx == 1,
        Ty::AdtEnum(aty) => matches!(
            aty.variants.get(usize::try_from(*variant_idx).ok()?),
            Some(Ty::Struct(sty)) if sty.fields.len() == 1
        ),
        _ => false,
    };
    u32::try_from(*variant_idx).ok().filter(|_| only_field)
}

/// Move from an active, addressable payload while keeping the tag and
/// siblings readable. The only handle-free case is the complete range
/// from an option that a previous borrow placed on the stack.
fn stored_variant_move_v2(ty: &Ty, slot: &LocalSlot, projection: &[ProjectionElem]) -> bool {
    let (
        Ty::AdtEnum(adt),
        [
            ProjectionElem::Downcast { variant_idx },
            ProjectionElem::Field { field_idx, .. },
            rest @ ..,
        ],
    ) = (ty, projection)
    else {
        return false;
    };
    let stored_range = matches!(slot, LocalSlot::Indirect { .. })
        && *variant_idx == 1
        && *field_idx == 0
        && rest.is_empty()
        && matches!(adt.variants.as_slice(), [Ty::Struct(empty), Ty::Struct(some)]
            if empty.fields.is_empty()
                && matches!(some.fields.as_slice(), [Ty::Range { elem }] if elem.is_usize()));
    rest.iter().all(|p| matches!(p, ProjectionElem::Field { .. } | ProjectionElem::Downcast { .. }))
        && is_owned_data_ty_v2(ty)
        && (has_heap_handle_v2(ty) || stored_range)
        && layout_of_ty(ty, true).is_some()
}

fn tuple_slot_fields(slot: &LocalSlot) -> Option<Vec<Option<Val>>> {
    match slot {
        LocalSlot::Immediate { val: Some(Val::Tuple(vs)) } => {
            Some(vs.iter().cloned().map(Some).collect())
        }
        LocalSlot::PartialTuple { fields } => Some(fields.clone()),
        _ => None,
    }
}

/// Move a projected place out of a local that is not a tuple of slots,
/// matching `Trusted.MirSemantics.moveLocalPlaceV2`: the local goes to memory
/// and the leaf bytes become uninitialized, except that a field of an enum
/// variant stays in place, since it may hold the enum's tag.
#[allow(clippy::too_many_arguments)]
fn move_local_place_v2(
    body_locals: &[Ty],
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    local: u32,
    projection: &[ProjectionElem],
    endian: TargetEndian,
) -> Result<(Ty, ReadSlotVal), FaultDetail> {
    let (local_ty, place) =
        promote_local_to_memory(body_locals, locals, moved, mem, local, endian)?;
    let (leaf_ty, leaf) = project_memory_place_v2(mem, endian, &local_ty, place, projection)?;
    let Some(val) = load_indirect(mem, endian, &leaf_ty, leaf, true)? else {
        return Err(FaultDetail::undefined_classified(
            moved.as_view().uninit_indirect_local(local, leaf, &leaf_ty, true),
            "field move from uninitialized memory",
        ));
    };
    if !projs_have_downcast(projection) {
        deinit_indirect_tracked(mem, moved, &leaf_ty, leaf, true)?;
    }
    Ok((leaf_ty, ReadSlotVal::Init(val)))
}

/// A tuple field inside the `Some` payload of an `Option` local
/// (`Trusted.MirSemantics.optionTupleFieldV2`): `((x as Some).0).idx`, or
/// `(((x as Some).0).0).idx` for the item `((&a, &b), &c)` of a three-way zip.
struct OptionTupleField<'a> {
    payload: &'a Ty,
    nested: bool,
    idx: usize,
    f_ty: &'a Ty,
}

fn option_tuple_field_v2(projection: &[ProjectionElem]) -> Option<OptionTupleField<'_>> {
    let [
        ProjectionElem::Downcast { variant_idx: 1 },
        ProjectionElem::Field { field_idx: 0, ty: payload @ Ty::Tuple { fields } },
        rest @ ..,
    ] = projection
    else {
        return None;
    };
    match rest {
        [ProjectionElem::Field { field_idx, ty }] => {
            Some(OptionTupleField { payload, nested: false, idx: *field_idx as usize, f_ty: ty })
        }
        [
            ProjectionElem::Field { field_idx: 0, ty: pair_ty },
            ProjectionElem::Field { field_idx, ty },
        ] => {
            let [pair @ Ty::Tuple { fields: pair_fields }, Ty::Ref { .. }] = fields.as_slice()
            else {
                return None;
            };
            let is_ref_pair = matches!(pair_fields.as_slice(), [Ty::Ref { .. }, Ty::Ref { .. }]);
            (is_ref_pair && pair.structural_eq(pair_ty)).then_some(OptionTupleField {
                payload,
                nested: true,
                idx: *field_idx as usize,
                f_ty: ty,
            })
        }
        _ => None,
    }
}

/// Read or move a tuple field out of a `Some` payload, matching
/// `Trusted.MirSemantics.readOptionTupleFieldV2`.
///
/// Moving out of the nested pair splits it, so that slot holds four fields:
/// the moved-out pair (`None`), the second item, and the two halves.
fn read_option_tuple_field_v2(
    locals: &mut [LocalSlot],
    moved: MoveView<'_>,
    is_move: bool,
    local: u32,
    base_ty: &Ty,
    field: &OptionTupleField<'_>,
) -> Result<(Ty, ReadSlotVal), FaultDetail> {
    let part_tys = match (base_ty, field.payload) {
        (Ty::Option { elem }, Ty::Tuple { fields }) if elem.structural_eq(field.payload) => fields,
        _ => {
            return Err(FaultDetail::unsupported("Option tuple field projection type mismatch"));
        }
    };
    let slot = &locals[local as usize];
    let mut fields: Vec<Option<Val>> = match slot {
        LocalSlot::Immediate { val: Some(Val::OptionVal(Some(payload))) } => {
            match payload.as_ref() {
                Val::Tuple(vs) => vs.iter().cloned().map(Some).collect(),
                _ => return Err(FaultDetail::unsupported("Option payload is not a tuple")),
            }
        }
        LocalSlot::PartialTuple { fields } => fields.clone(),
        LocalSlot::Immediate { val: Some(_) } => {
            return Err(FaultDetail::undefined_classified(
                UbClass::InactiveOptionPayloadRead,
                "Option tuple field projection on None",
            ));
        }
        _ => {
            return Err(FaultDetail::undefined_classified(
                moved.uninit_local(local),
                "Option tuple field projection on uninitialized local",
            ));
        }
    };
    let (field_tys, pos) = if field.nested {
        let Some(Ty::Tuple { fields: pair_tys }) = part_tys.first() else {
            return Err(FaultDetail::unsupported("nested Option payload is not a pair"));
        };
        match fields.as_mut_slice() {
            [Some(Val::Tuple(pair)), second] if pair.len() == 2 => {
                let second = second.take();
                let mut split = vec![None, second];
                split.extend(pair.drain(..).map(Some));
                fields = split;
            }
            [None, _, _, _] => {}
            _ => {
                return Err(FaultDetail::undefined_classified(
                    UbClass::MoveDeinitLocalRead,
                    "nested Option tuple field was moved",
                ));
            }
        }
        (pair_tys, field.idx + 2)
    } else {
        (part_tys, field.idx)
    };
    let Some(field_ty) = field_tys.get(field.idx).filter(|ty| ty.structural_eq(field.f_ty)) else {
        return Err(FaultDetail::unsupported("Option tuple field projection type mismatch"));
    };
    let Some(Some(val)) = fields.get(pos).cloned() else {
        return Err(FaultDetail::undefined_classified(
            UbClass::MoveDeinitLocalRead,
            "Option tuple field was already moved",
        ));
    };
    let field_ty = field_ty.clone();
    if is_move {
        fields[pos] = None;
        locals[local as usize] = LocalSlot::PartialTuple { fields };
    }
    Ok((field_ty, ReadSlotVal::Init(val)))
}

/// Copy a projected leaf out of a local (`readPlaceV2`'s copy arms for
/// projections that do not start at a pointer).
#[allow(clippy::too_many_arguments)]
fn copy_projected_local_v2(
    body_locals: &[Ty],
    locals: &[LocalSlot],
    moved: MoveView<'_>,
    mem: &MemoryState,
    local: u32,
    base_ty: &Ty,
    slot: &LocalSlot,
    projection: &[ProjectionElem],
    endian: TargetEndian,
) -> Result<(Ty, ReadSlotVal), FaultDetail> {
    let projs = resolve_index_projs_v2(body_locals, locals, moved, mem, projection, endian)?;
    match slot {
        LocalSlot::Dead => Err(FaultDetail::undefined_classified(
            UbClass::DeadLocalAccess,
            "projected copy from dead local",
        )),
        LocalSlot::Immediate { val: None } | LocalSlot::MovedEnum { .. } => {
            Err(FaultDetail::undefined_classified(
                moved.uninit_local(local),
                "projected copy from uninitialized local",
            ))
        }
        LocalSlot::Immediate { val: Some(v) } => {
            match project_val_field_v2(base_ty, v, &projs, endian) {
                Ok((leaf_ty, leaf)) => Ok((leaf_ty, ReadSlotVal::Init(leaf))),
                Err(err) => read_union_part_v2(base_ty, v, &projs, err, endian),
            }
        }
        LocalSlot::Indirect { place } => {
            let (leaf_ty, leaf) = project_memory_place_v2(mem, endian, base_ty, *place, &projs)?;
            let val = match load_indirect(mem, endian, &leaf_ty, leaf, true)? {
                Some(v) => ReadSlotVal::Init(v),
                None => {
                    ReadSlotVal::Uninit(moved.uninit_indirect_local(local, leaf, &leaf_ty, true))
                }
            };
            Ok((leaf_ty, val))
        }
        LocalSlot::PartialTuple { .. } => Err(FaultDetail::unsupported(
            "nested projection of a partially moved tuple is unsupported",
        )),
    }
}

/// The byte offset from a pointer to a slice of `len` elements to the place
/// `projs` in it, matching `Trusted.MirSemantics.slicePlaceOffsetV2`.
fn slice_place_offset_v2(
    elem_ty: &Ty,
    len: u64,
    projs: &[ProjectionElem],
) -> Result<u64, FaultDetail> {
    let overflow = || {
        FaultDetail::undefined_classified(
            UbClass::PtrOffsetOverflowOrOob,
            "slice place byte offset overflow",
        )
    };
    let (idx, rest_off) = match projs {
        [] => return Ok(0),
        [ProjectionElem::Subslice { from, to, from_end }, rest @ ..] => {
            let (start_idx, sub_len) = subslice_range(len, *from, *to, *from_end)?;
            (start_idx, slice_place_offset_v2(elem_ty, sub_len, rest)?)
        }
        [ProjectionElem::ConstantIndex { offset, min_length, from_end }, rest @ ..] => {
            let idx = constant_index_offset(len, *offset, *min_length, *from_end)?;
            (idx, project_memory_layout_v2(elem_ty, rest)?.1)
        }
        _ => {
            return Err(FaultDetail::unsupported("unsupported projection of a slice in a mention"));
        }
    };
    let Some(elem_lay) = layout_of_array_elem_v2(elem_ty) else {
        return Err(FaultDetail::unsupported("slice element has no Profile v2 layout"));
    };
    idx.checked_mul(elem_lay.size).and_then(|off| off.checked_add(rest_off)).ok_or_else(overflow)
}

/// Check what Rust checks when it only evaluates a place: the pointer that the
/// place dereferences, each index, and the offset from that pointer.
fn eval_mentioned_place_v2(
    body_locals: &[Ty],
    locals: &[LocalSlot],
    moved: MoveView<'_>,
    mem: &MemoryState,
    local: u32,
    projection: &[ProjectionElem],
    endian: TargetEndian,
) -> Result<(), FaultDetail> {
    let idx = local as usize;
    let (Some(base_ty), Some(slot)) = (body_locals.get(idx), locals.get(idx)) else {
        return Err(FaultDetail::unsupported("mentioned local out of bounds"));
    };
    let projs = resolve_index_projs_v2(body_locals, locals, moved, mem, projection, endian)?;
    let [ProjectionElem::Deref, rest @ ..] = projs.as_slice() else {
        return project_memory_layout_v2(base_ty, &projs).map(|_| ());
    };
    // A moved pointer has no value here, but Rust still has it.
    let no_pointer = || FaultDetail::unsupported("mention through a pointer without a value");
    let ptr = match slot {
        LocalSlot::Dead => {
            return Err(FaultDetail::undefined_classified(
                UbClass::DeadLocalAccess,
                "mention of `*p` reads a dead local",
            ));
        }
        LocalSlot::Immediate { val } => val.clone().ok_or_else(no_pointer)?,
        LocalSlot::Indirect { place } => load_indirect(mem, endian, base_ty, *place, true)
            .map_err(|err| FaultDetail::unsupported(err.reason))?
            .ok_or_else(no_pointer)?,
        LocalSlot::PartialTuple { .. } | LocalSlot::MovedEnum { .. } => {
            return Err(FaultDetail::unsupported("mention through a local without a pointer"));
        }
    };
    let (ptr, off) = match (base_ty, ptr) {
        (Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. }, Val::SlicePtr { ptr, len }) => {
            let Ty::Slice { elem } = pointee.as_ref() else {
                return Err(FaultDetail::unsupported("mention through a wide pointer"));
            };
            (ptr, slice_place_offset_v2(elem, len, rest)?)
        }
        (Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. }, Val::Ptr(ptr)) => {
            (ptr, project_memory_layout_v2(pointee, rest)?.1)
        }
        _ => return Err(FaultDetail::unsupported("mention through a local without a pointer")),
    };
    if off != 0 {
        ptr_add_in_mem(mem, 1, ptr, off)?;
    }
    Ok(())
}

/// The fault of a `PlaceMention` of a place that cannot be read because of
/// `fault`, matching `Trusted.MirSemantics.placeMentionFaultV2`. Rust reads
/// nothing from the place. So there is no verdict about a place that is only
/// dangling or misaligned, or that only holds no valid value.
fn place_mention_fault_v2(
    body_locals: &[Ty],
    locals: &[LocalSlot],
    moved: MoveView<'_>,
    mem: &MemoryState,
    (local, projection): (u32, &[ProjectionElem]),
    endian: TargetEndian,
    fault: FaultDetail,
) -> FaultDetail {
    if fault.kind == FaultKind::Unsupported {
        return fault;
    }
    match eval_mentioned_place_v2(body_locals, locals, moved, mem, local, projection, endian) {
        Err(place_fault) if place_fault.kind == FaultKind::Undefined => place_fault,
        _ => FaultDetail::unsupported(format!(
            "PlaceMention of a place that cannot be read: {}",
            fault.reason
        )),
    }
}

/// The fault of an assignment of `rvalue` to a `dst_ty` because of `fault`,
/// matching `Trusted.MirSemantics.assignFaultV2`. `rustc` copies even a moved
/// pointer into a temporary to mention a place behind it, and Rust still has
/// that pointer. So there is no verdict about a copy of a pointer that is no
/// longer in its place, or through a local that no longer has one.
#[allow(clippy::too_many_arguments)]
fn assign_fault_v2(
    body_locals: &[Ty],
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    dst_ty: &Ty,
    rvalue: &Rvalue,
    endian: TargetEndian,
    fault: FaultDetail,
) -> FaultDetail {
    let (
        Ty::Ref { .. } | Ty::RawPtr { .. } | Ty::Box { .. },
        Rvalue::Use { operand, .. } | Rvalue::Cast { cast_kind: CastKind::BoxAsRef, operand, .. },
    ) = (dst_ty, rvalue)
    else {
        return fault;
    };
    let Some((local, projection, false)) = operand.as_place() else {
        return fault;
    };
    let idx = local as usize;
    let (Some(base_ty), Some(slot)) = (body_locals.get(idx), locals.get(idx)) else {
        return fault;
    };
    let has_no_value = match (slot, projection) {
        (LocalSlot::Immediate { val: None } | LocalSlot::MovedEnum { .. }, _) => true,
        (LocalSlot::PartialTuple { fields }, [ProjectionElem::Field { field_idx, .. }, ..]) => {
            matches!(fields.get(*field_idx as usize), Some(None))
        }
        (LocalSlot::Indirect { place }, [ProjectionElem::Deref, ..]) => {
            matches!(load_indirect(mem, endian, base_ty, *place, true), Ok(None))
        }
        (LocalSlot::Indirect { .. }, _) => matches!(
            read_place_v2(body_locals, locals, moved, mem, false, local, projection, endian),
            Ok((_, ReadSlotVal::Uninit(_)))
        ),
        _ => false,
    };
    if has_no_value {
        FaultDetail::unsupported(format!("copy of a moved pointer: {}", fault.reason))
    } else {
        fault
    }
}

#[allow(clippy::too_many_arguments)]
fn read_place_v2(
    body_locals: &[Ty],
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    is_move: bool,
    local: u32,
    projection: &[ProjectionElem],
    endian: TargetEndian,
) -> Result<(Ty, ReadSlotVal), FaultDetail> {
    let idx = local as usize;
    let (Some(base_ty), Some(slot)) = (body_locals.get(idx), locals.get(idx).cloned()) else {
        return Err(FaultDetail::unsupported("operand local out of bounds"));
    };
    if matches!(slot, LocalSlot::Dead) {
        return Err(FaultDetail::undefined_classified(
            UbClass::DeadLocalAccess,
            if is_move { "Move from dead local" } else { "Copy from dead local" },
        ));
    }
    match projection {
        [] => {
            if !admission_v2::readable_local(base_ty, is_move) {
                return Err(FaultDetail::unsupported("local type outside Profile v2 fragment"));
            }
            match slot {
                LocalSlot::Dead => unreachable!("checked above"),
                LocalSlot::PartialTuple { .. } | LocalSlot::MovedEnum { .. } => {
                    Err(FaultDetail::undefined_classified(
                        UbClass::MoveDeinitLocalRead,
                        "reading a partially moved local as a whole",
                    ))
                }
                LocalSlot::Immediate { val } => {
                    let slot_val = match val {
                        Some(v) => {
                            if is_move {
                                let next_slot = live_uninit_slot(base_ty);
                                if matches!(next_slot, LocalSlot::Immediate { val: None }) {
                                    moved.mark_local(local);
                                }
                                locals[idx] = next_slot;
                            }
                            ReadSlotVal::Init(v)
                        }
                        None => {
                            let class = moved.as_view().uninit_local(local);
                            if is_move {
                                locals[idx] = live_uninit_slot(base_ty);
                            }
                            ReadSlotVal::Uninit(class)
                        }
                    };
                    Ok((base_ty.clone(), slot_val))
                }
                LocalSlot::Indirect { place } => {
                    let val = load_indirect(mem, endian, base_ty, place, true)?;
                    let slot_val = match val {
                        Some(v) => {
                            if is_move {
                                deinit_indirect_tracked(mem, moved, base_ty, place, true)?;
                                if layout_of_ty(base_ty, true).is_some_and(|l| l.size > 0) {
                                    moved.mark_local(local);
                                }
                            }
                            ReadSlotVal::Init(v)
                        }
                        None => {
                            let class =
                                moved.as_view().uninit_indirect_local(local, place, base_ty, true);
                            if is_move {
                                deinit_indirect(mem, base_ty, place, true)?;
                            }
                            ReadSlotVal::Uninit(class)
                        }
                    };
                    Ok((base_ty.clone(), slot_val))
                }
            }
        }
        [ProjectionElem::Deref] => {
            if is_move {
                return Err(FaultDetail::unsupported(
                    "Move through dereference projection is unsupported in Profile v2",
                ));
            }
            let pointee = match base_ty {
                Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. } => pointee.as_ref(),
                _ => {
                    return Err(FaultDetail::unsupported(
                        "deref projection requires reference or raw pointer local",
                    ));
                }
            };
            if pointee.is_unsized() {
                return Err(FaultDetail::unsupported(
                    "deref load of unsized pointee is unsupported in Profile v2",
                ));
            }
            let Some(lay) = layout_of_ty(pointee, true) else {
                return Err(FaultDetail::unsupported("deref pointee has no Profile v2 layout"));
            };
            let ptr_val = match slot {
                LocalSlot::Dead => unreachable!("checked above"),
                LocalSlot::PartialTuple { .. } | LocalSlot::MovedEnum { .. } => {
                    return Err(FaultDetail::undefined_classified(
                        UbClass::MoveDeinitLocalRead,
                        "dereferencing partially moved slot",
                    ));
                }
                LocalSlot::Immediate { val } => val.ok_or_else(|| {
                    FaultDetail::undefined_classified(
                        moved.as_view().uninit_local(local),
                        "dereferencing uninitialized pointer local",
                    )
                })?,
                LocalSlot::Indirect { place } => load_indirect(mem, endian, base_ty, place, true)?
                    .ok_or_else(|| {
                        FaultDetail::undefined_classified(
                            moved.as_view().uninit_indirect_local(local, place, base_ty, true),
                            "dereferencing uninitialized pointer local",
                        )
                    })?,
            };
            let Val::Ptr(pv) = ptr_val else {
                return Err(FaultDetail::unsupported(
                    "deref operand local does not hold thin pointer",
                ));
            };
            match pv.alloc_id {
                None => {
                    if pv.offset_bytes == 0 {
                        let class = if lay.size == 0 {
                            UbClass::ZstNullRawPtrDeref
                        } else {
                            UbClass::NullOrNoProvPtrAccess
                        };
                        return Err(FaultDetail::undefined_classified(
                            class,
                            "dereferencing null pointer",
                        ));
                    }
                    if lay.size > 0 {
                        return Err(FaultDetail::undefined_classified(
                            UbClass::NullOrNoProvPtrAccess,
                            "non-zero-sized deref of provenance-free pointer",
                        ));
                    }
                    if !offset_is_aligned(pv.offset_bytes, lay.align_log2) {
                        return Err(FaultDetail::undefined_classified(
                            UbClass::MisalignedMemoryAccess,
                            "misaligned zero-sized deref of provenance-free pointer",
                        ));
                    }
                    let slot_val = match crate::memory::decode_val(endian, pointee, &[], true)? {
                        Some(v) => ReadSlotVal::Init(v),
                        None => ReadSlotVal::Uninit(UbClass::UninitMemoryRead),
                    };
                    Ok((pointee.clone(), slot_val))
                }
                Some(aid) => {
                    let mp = MemPlace { alloc_id: aid, offset: pv.offset_bytes };
                    let slot_val = match load_indirect(mem, endian, pointee, mp, true)? {
                        Some(v) => {
                            if matches!(pointee, Ty::Ref { .. }) {
                                ref_or_refs_valid(mem, endian, pointee, &v)?;
                            }
                            ReadSlotVal::Init(v)
                        }
                        None => ReadSlotVal::Uninit(moved.as_view().uninit_deref(mp, lay.size)),
                    };
                    Ok((pointee.clone(), slot_val))
                }
            }
        }
        [ProjectionElem::Deref, rest @ ..] => {
            if is_move {
                return Err(FaultDetail::unsupported(
                    "Move through Deref is unsupported in Profile v2",
                ));
            }
            let (is_ref, pointee) = match base_ty {
                Ty::Ref { pointee, .. } => (true, pointee.as_ref()),
                Ty::RawPtr { pointee, .. } => (false, pointee.as_ref()),
                _ => {
                    return Err(FaultDetail::unsupported(
                        "deref requires reference or raw pointer local",
                    ));
                }
            };
            let resolved_rest =
                resolve_index_projs_v2(body_locals, locals, moved.as_view(), mem, rest, endian)?;
            let ptr_val = read_ptr_slot_v2(
                base_ty,
                local,
                &slot,
                moved.as_view(),
                mem,
                endian,
                "deref operand",
            )?;
            if pointee.is_unsized() {
                let Ty::Slice { elem } = pointee else {
                    return Err(FaultDetail::unsupported(
                        "unsupported chained projection after Deref in Profile v2",
                    ));
                };
                let Val::SlicePtr { ptr, len } = ptr_val else {
                    return Err(FaultDetail::unsupported(
                        "deref slice operand local does not hold slice pointer",
                    ));
                };
                let (leaf_ty, aid, off) = slice_elem_addr_v2(mem, elem, ptr, len, &resolved_rest)?;
                let Some(leaf_lay) = layout_of_ty(&leaf_ty, true) else {
                    return Err(FaultDetail::unsupported(
                        "projected slice leaf has no Profile v2 layout",
                    ));
                };
                let mp = MemPlace { alloc_id: aid, offset: off };
                let slot_val = match load_indirect(mem, endian, &leaf_ty, mp, true)? {
                    Some(v) => ReadSlotVal::Init(v),
                    None => ReadSlotVal::Uninit(moved.as_view().uninit_deref(mp, leaf_lay.size)),
                };
                Ok((leaf_ty, slot_val))
            } else {
                let Some(pt_lay) = layout_of_array_elem_v2(pointee) else {
                    return Err(FaultDetail::unsupported("deref pointee has no Profile v2 layout"));
                };
                let Val::Ptr(pv) = ptr_val else {
                    return Err(FaultDetail::unsupported(
                        "deref operand local does not hold thin pointer",
                    ));
                };
                let (leaf_ty, sub_off) =
                    project_pointee_v2(mem, endian, pointee, pv, &resolved_rest)?;
                let Some(leaf_lay) = layout_of_ty(&leaf_ty, true) else {
                    return Err(FaultDetail::unsupported(
                        "projected deref leaf has no Profile v2 layout",
                    ));
                };
                match pv.alloc_id {
                    None => {
                        let Some(addr) = pv.offset_bytes.checked_add(sub_off) else {
                            return Err(FaultDetail::undefined_classified(
                                UbClass::OutOfBoundsMemoryAccess,
                                "projected deref address overflow",
                            ));
                        };
                        if !offset_is_aligned(pv.offset_bytes, pt_lay.align_log2) {
                            return Err(FaultDetail::undefined_classified(
                                UbClass::MisalignedMemoryAccess,
                                "misaligned projected deref of provenance-free pointer",
                            ));
                        }
                        if is_ref && (pv.offset_bytes == 0 || pt_lay.size > 0) {
                            return Err(FaultDetail::undefined_classified(
                                UbClass::NullOrNoProvPtrAccess,
                                "projected deref of invalid provenance-free reference",
                            ));
                        }
                        if sub_off > 0 || addr == 0 || leaf_lay.size > 0 {
                            let class = if addr == 0 && leaf_lay.size == 0 {
                                UbClass::ZstNullRawPtrDeref
                            } else {
                                UbClass::NullOrNoProvPtrAccess
                            };
                            return Err(FaultDetail::undefined_classified(
                                class,
                                "projected deref of provenance-free pointer",
                            ));
                        }
                        let slot_val = match crate::memory::decode_val(endian, &leaf_ty, &[], true)?
                        {
                            Some(v) => ReadSlotVal::Init(v),
                            None => ReadSlotVal::Uninit(UbClass::UninitMemoryRead),
                        };
                        Ok((leaf_ty, slot_val))
                    }
                    Some(aid) => {
                        let Some(alloc) = mem.find(aid) else {
                            return Err(span_fault(
                                None,
                                pv.offset_bytes,
                                pt_lay.size,
                                UbClass::DanglingOrUnknownAllocAccess,
                                "projected deref of unknown allocation",
                            ));
                        };
                        if !MemoryState::is_aligned(alloc, pv.offset_bytes, pt_lay.align_log2) {
                            let class = if pt_lay.align_log2 > alloc.align_log2 {
                                UbClass::SymbolicAllocAlignment
                            } else {
                                UbClass::MisalignedMemoryAccess
                            };
                            return Err(FaultDetail::undefined_classified(
                                class,
                                "misaligned base pointer in projected deref",
                            ));
                        }
                        if is_ref {
                            if !alloc.live {
                                return Err(span_fault(
                                    Some(alloc),
                                    pv.offset_bytes,
                                    pt_lay.size,
                                    UbClass::DanglingOrUnknownAllocAccess,
                                    "projected deref of dangling reference",
                                ));
                            }
                            if !MemoryState::is_in_bounds(alloc, pv.offset_bytes, pt_lay.size) {
                                return Err(span_fault(
                                    Some(alloc),
                                    pv.offset_bytes,
                                    pt_lay.size,
                                    UbClass::OutOfBoundsMemoryAccess,
                                    "projected deref base reference out of bounds",
                                ));
                            }
                        } else {
                            if (leaf_lay.size > 0 || sub_off > 0) && !alloc.live {
                                return Err(FaultDetail::undefined_classified(
                                    UbClass::DanglingOrUnknownAllocAccess,
                                    "projected deref of dangling raw pointer",
                                ));
                            }
                            if sub_off > 0
                                && sub_off.checked_add(leaf_lay.size).is_none_or(|span| {
                                    !MemoryState::is_in_bounds(alloc, pv.offset_bytes, span)
                                })
                            {
                                return Err(FaultDetail::undefined_classified(
                                    UbClass::OutOfBoundsMemoryAccess,
                                    "projected raw pointer offset out of bounds",
                                ));
                            }
                        }
                        let leaf_off = pv.offset_bytes.checked_add(sub_off).ok_or_else(|| {
                            FaultDetail::undefined_classified(
                                UbClass::OutOfBoundsMemoryAccess,
                                "projected deref leaf offset overflow",
                            )
                        })?;
                        let mp = MemPlace { alloc_id: aid, offset: leaf_off };
                        let slot_val = match load_indirect(mem, endian, &leaf_ty, mp, true)? {
                            Some(v) => ReadSlotVal::Init(v),
                            None => {
                                ReadSlotVal::Uninit(moved.as_view().uninit_deref(mp, leaf_lay.size))
                            }
                        };
                        Ok((leaf_ty, slot_val))
                    }
                }
            }
        }
        [ProjectionElem::Field { field_idx, ty: f_ty }, rest @ ..] => {
            let fidx = *field_idx as usize;
            if is_move {
                if matches!(slot, LocalSlot::Immediate { val: None } | LocalSlot::MovedEnum { .. })
                {
                    return Err(FaultDetail::undefined_classified(
                        moved.as_view().uninit_local(local),
                        "field move from uninitialized local",
                    ));
                }
                let (Some(ts), Some(mut fs)) = (tuple_field_tys(base_ty), tuple_slot_fields(&slot))
                else {
                    return move_local_place_v2(
                        body_locals,
                        locals,
                        moved,
                        mem,
                        local,
                        projection,
                        endian,
                    );
                };
                // `moveTuplePathV2` leaves the slot as it is when the path
                // goes through an enum payload, and refuses other nesting.
                let through_downcast = projs_have_downcast(rest)
                    && rest.iter().all(|elem| {
                        matches!(
                            elem,
                            ProjectionElem::Field { .. } | ProjectionElem::Downcast { .. }
                        )
                    });
                if !rest.is_empty() && !through_downcast {
                    return Err(FaultDetail::unsupported(
                        "nested field move is unsupported in Profile v2",
                    ));
                }
                let (Some(elem_ty), Some(field_opt)) = (ts.get(fidx), fs.get(fidx)) else {
                    return Err(FaultDetail::unsupported("tuple field index out of bounds"));
                };
                let Some(elem_val) = field_opt.clone() else {
                    return Err(FaultDetail::undefined_classified(
                        UbClass::MoveDeinitLocalRead,
                        "moving already-moved tuple field",
                    ));
                };
                if !elem_ty.structural_eq(f_ty) {
                    return Err(FaultDetail::unsupported("tuple field move type mismatch"));
                }
                if !rest.is_empty() {
                    let (leaf_ty, leaf) = project_val_field_v2(elem_ty, &elem_val, rest, endian)?;
                    return Ok((leaf_ty, ReadSlotVal::Init(leaf)));
                }
                let moved_val = match live_uninit_slot(elem_ty) {
                    LocalSlot::Immediate { val } => val,
                    _ => None,
                };
                fs[fidx] = moved_val;
                if fs.iter().all(Option::is_none) {
                    locals[idx] = LocalSlot::Immediate { val: None };
                    moved.mark_local(local);
                } else {
                    locals[idx] = LocalSlot::PartialTuple { fields: fs };
                }
                return Ok((elem_ty.clone(), ReadSlotVal::Init(elem_val)));
            }
            let (LocalSlot::PartialTuple { fields }, []) = (&slot, rest) else {
                return copy_projected_local_v2(
                    body_locals,
                    locals,
                    moved.as_view(),
                    mem,
                    local,
                    base_ty,
                    &slot,
                    projection,
                    endian,
                );
            };
            let Some(ts) = tuple_field_tys(base_ty) else {
                return Err(FaultDetail::unsupported(
                    "partial tuple slot requires tuple local type",
                ));
            };
            let (Some(elem_ty), Some(field_opt)) = (ts.get(fidx), fields.get(fidx)) else {
                return Err(FaultDetail::unsupported("tuple field index out of bounds"));
            };
            let Some(elem_val) = field_opt.clone() else {
                return Err(FaultDetail::undefined_classified(
                    UbClass::MoveDeinitLocalRead,
                    "copying already-moved tuple field",
                ));
            };
            if !elem_ty.structural_eq(f_ty) {
                return Err(FaultDetail::unsupported("tuple field copy type mismatch"));
            }
            Ok((elem_ty.clone(), ReadSlotVal::Init(elem_val)))
        }
        [
            ProjectionElem::Downcast { .. }
            | ProjectionElem::ConstantIndex { .. }
            | ProjectionElem::Subslice { .. }
            | ProjectionElem::Index { .. },
            ..,
        ] => {
            if let Some(field) = option_tuple_field_v2(projection) {
                return read_option_tuple_field_v2(
                    locals,
                    moved.as_view(),
                    is_move,
                    local,
                    base_ty,
                    &field,
                );
            }
            // Moving the only field of a variant out of a local that was never
            // borrowed leaves the discriminant readable. Any other move out of
            // a variant leaves the enum in memory.
            let moved_variant = is_move
                .then(|| only_field_variant_v2(base_ty, projection))
                .flatten()
                .filter(|_| !matches!(slot, LocalSlot::Indirect { .. }));
            if is_move && moved_variant.is_none() {
                if stored_variant_move_v2(base_ty, &slot, projection) {
                    return move_local_place_v2(
                        body_locals,
                        locals,
                        moved,
                        mem,
                        local,
                        projection,
                        endian,
                    );
                }
                let is_field = |elem: &ProjectionElem| {
                    matches!(elem, ProjectionElem::Field { .. } | ProjectionElem::Downcast { .. })
                };
                if !projection.iter().all(is_field) {
                    return Err(FaultDetail::unsupported("Move out of an array element"));
                }
                // `Trusted.MirSemantics.moveVariantFieldV2`
                return move_local_place_v2(
                    body_locals,
                    locals,
                    moved,
                    mem,
                    local,
                    projection,
                    endian,
                )
                .map_err(|err| FaultDetail::unsupported(err.reason));
            }
            let read = copy_projected_local_v2(
                body_locals,
                locals,
                moved.as_view(),
                mem,
                local,
                base_ty,
                &slot,
                projection,
                endian,
            )?;
            if let Some(variant) = moved_variant {
                locals[idx] = LocalSlot::MovedEnum { variant };
                moved.mark_local(local);
            }
            Ok(read)
        }
        [ProjectionElem::Unsupported, ..] => {
            Err(FaultDetail::unsupported("unsupported place projection element"))
        }
    }
}

fn eval_operand_to_slot_v2(
    body_locals: &[Ty],
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    opnd: &Operand,
    endian: TargetEndian,
) -> Result<(Ty, ReadSlotVal), FaultDetail> {
    match opnd {
        Operand::Constant { ty, lit } => {
            let val = eval_const_v2(mem, endian, ty, lit)?;
            Ok((ty.clone(), ReadSlotVal::Init(val)))
        }
        _ => {
            let Some((local, projection, is_move)) = opnd.as_place() else {
                return Err(FaultDetail::unsupported("unexpected operand variant"));
            };
            read_place_v2(body_locals, locals, moved, mem, is_move, local, projection, endian)
        }
    }
}

/// Value of a constant operand in Profile v2 (`evalOperandToSlotV2`'s
/// `.constant` arm).
fn eval_const_v2(
    mem: &mut MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    lit: &ConstLit,
) -> Result<Val, FaultDetail> {
    let decode = |bytes: &[AllocByte]| {
        crate::memory::decode_val(endian, ty, bytes, true)?.ok_or_else(|| {
            FaultDetail::undefined_classified(
                UbClass::UninitMemoryRead,
                "constant has uninitialized bytes",
            )
        })
    };
    match lit {
        ConstLit::ZeroSized if matches!(ty, Ty::Struct(_) | Ty::Union(_) | Ty::AdtEnum(_)) => {
            decode(&[])
        }
        ConstLit::ZeroSized if matches!(ty, Ty::FnDef { .. }) => Ok(Val::Unit),
        ConstLit::Scalar { bits } if matches!(ty, Ty::NonZero(_) | Ty::Float { .. }) => {
            let width = match ty {
                Ty::Float { width } => width.bits_width(),
                Ty::NonZero(ity) => ity.width,
                _ => unreachable!("checked by the guard"),
            };
            if *bits & width.mask() != *bits {
                return Err(FaultDetail::unsupported("scalar constant exceeds its type"));
            }
            let signed = matches!(ty, Ty::NonZero(IntTy { signed: true, .. }));
            let val = Val::Scalar(ScalarVal::new(width, signed, *bits));
            if check_val(&val, ty, true) {
                Ok(val)
            } else {
                Err(FaultDetail::undefined("zero constant of a NonZero type"))
            }
        }
        ConstLit::Scalar { bits } if matches!(ty, Ty::FnPtr { .. }) => match u64::try_from(*bits) {
            Ok(0) => Err(FaultDetail::undefined("null function pointer constant")),
            Ok(addr) if addr <= TargetLayout::current().usize_max() => Ok(Val::usize_val(addr)),
            _ => Err(FaultDetail::unsupported("scalar constant exceeds its type")),
        },
        ConstLit::FnPtr { callee } if matches!(ty, Ty::FnPtr { .. }) => fn_ptr_val(*callee),
        ConstLit::RodataBytes { bytes } => {
            let bytes = rodata_alloc_bytes(bytes);
            if !is_data_ty_v2(ty) && !rodata_variant_is_data_v2(endian, ty, &bytes) {
                return Err(FaultDetail::unsupported("rodata constant of a non-data type"));
            }
            decode(&bytes)
        }
        ConstLit::RodataRef { bytes, align_log2, offset_bytes, slice_len } => {
            eval_rodata_ref_const_v2(mem, endian, ty, bytes, *align_log2, *offset_bytes, *slice_len)
        }
        ConstLit::Scalar { .. } | ConstLit::ZeroSized | ConstLit::FnPtr { .. } => {
            eval_const_lit(ty, lit)
        }
    }
}

/// The function pointer to body `callee`. Its address is no number, so it has
/// the provenance of no allocation. The target's pointers must hold it.
fn fn_ptr_val(callee: usize) -> Result<Val, FaultDetail> {
    (callee as u64)
        .checked_add(1)
        .filter(|addr| *addr <= TargetLayout::current().usize_max())
        .map(|addr| {
            Val::Ptr(PtrVal { alloc_id: Some(0), offset_bytes: addr, width: IntWidth::Isize })
        })
        .ok_or_else(|| FaultDetail::unsupported("function address exceeds the target's pointers"))
}

/// Whether `bytes` hold a variant without a heap handle of an enum that may own
/// heap memory, such as `None::<Vec<u8>>`
/// (`Trusted.MirSemantics.rodataAdtVariantDataOkV2`).
fn rodata_variant_is_data_v2(endian: TargetEndian, ty: &Ty, bytes: &[AllocByte]) -> bool {
    let whole = unfolded(ty);
    let (Ty::AdtEnum(aty), true) = (whole.as_ref(), is_owned_data_ty_v2(ty)) else {
        return false;
    };
    layout_of_ty(ty, true).is_some_and(|lay| lay.size == bytes.len() as u64)
        && matches!(
            decode_variant(endian, ty, bytes),
            Ok(Some(variant)) if aty.variants.get(variant).is_some_and(|payload| {
                is_owned_data_ty_v2(payload) && !has_heap_handle_v2(payload)
            })
        )
}

fn rodata_alloc_bytes(bytes: &[RodataByte]) -> Vec<AllocByte> {
    bytes
        .iter()
        .map(|b| match b {
            RodataByte::Uninit => AllocByte::Uninit,
            RodataByte::Init { byte } => AllocByte::Init { byte: *byte, prov: None },
        })
        .collect()
}

/// Allocate the read-only bytes behind a reference or raw-pointer constant and
/// check the reference, matching `Trusted.MirSemantics.evalRodataRefConstV2`.
///
/// Only an empty slice or array may be behind `&mut`. A `&str` whose
/// initialized bytes are not UTF-8 fails closed with `Unsupported`
/// (`strSliceUtf8InMem`).
fn eval_rodata_ref_const_v2(
    mem: &mut MemoryState,
    endian: TargetEndian,
    ty: &Ty,
    bytes: &[RodataByte],
    align_log2: u32,
    offset_bytes: u64,
    slice_len: Option<u64>,
) -> Result<Val, FaultDetail> {
    let target = TargetLayout::current();
    if bytes.len() as u64 >= target.isize_max_bytes()
        || align_log2 > 29
        || offset_bytes.max(slice_len.unwrap_or(0)) > target.usize_max()
    {
        return Err(FaultDetail::unsupported("rodata reference constant out of range"));
    }
    let (mutability, pointee, is_ref) = match ty {
        Ty::Ref { mutability, pointee } => (*mutability, pointee.as_ref(), true),
        Ty::RawPtr { mutability, pointee } => (*mutability, pointee.as_ref(), false),
        _ => return Err(FaultDetail::unsupported("rodata reference constant of another type")),
    };
    let supported = match (pointee, slice_len) {
        (Ty::Slice { .. }, Some(_)) => true,
        (Ty::Str, Some(_)) => is_ref,
        (Ty::Slice { .. } | Ty::Str, None) | (_, Some(_)) => false,
        (_, None) => {
            let pointee_bytes = || {
                let size = usize::try_from(layout_of_ty(pointee, true)?.size).ok()?;
                bytes.get(usize::try_from(offset_bytes).ok()?..)?.get(..size)
            };
            is_data_ty_v2(pointee)
                || is_ref
                    && pointee_bytes().is_some_and(|bytes| {
                        rodata_variant_is_data_v2(endian, pointee, &rodata_alloc_bytes(bytes))
                    })
        }
    };
    let empty = matches!((pointee, slice_len), (Ty::Slice { .. }, Some(0)))
        || matches!(pointee, Ty::Array { len: 0, .. });
    if !supported || mutability == Mutability::Mut && !(is_ref && empty) {
        return Err(FaultDetail::unsupported("unsupported rodata reference constant"));
    }
    let alloc_id = mem.try_allocate_rodata(rodata_alloc_bytes(bytes), align_log2)?;
    let ptr = PtrVal { alloc_id: Some(alloc_id), offset_bytes, width: IntWidth::Isize };
    let val = match slice_len {
        Some(len) => Val::SlicePtr { ptr, len },
        None => Val::Ptr(ptr),
    };
    if is_ref {
        ref_valid_in_mem(mem, endian, mutability, pointee, &val)?;
    }
    if let (Ty::Str, Some(len)) = (pointee, slice_len)
        && !str_slice_utf8_in_mem(mem, ptr, len)
    {
        return Err(FaultDetail::unsupported("`&str` rodata constant is not valid UTF-8"));
    }
    Ok(val)
}

/// Validate the evaluated operand of `CoreCallOp::PanicAbort`, matching
/// `Trusted.MirSemantics.validatePanicAbortArgs`: one live, initialized shared
/// `&str` holding valid UTF-8.
fn validate_panic_abort_args(
    mem: &MemoryState,
    args: &[(Ty, Val)],
    endian: TargetEndian,
) -> Result<(), FaultDetail> {
    let [(Ty::Ref { mutability: Mutability::Shared, pointee }, val @ Val::SlicePtr { ptr, len })] =
        args
    else {
        return Err(FaultDetail::unsupported("panicAbort expects one shared `&str` operand"));
    };
    if **pointee != Ty::Str || ptr.width != IntWidth::Isize {
        return Err(FaultDetail::unsupported("panicAbort expects one shared `&str` operand"));
    }
    ref_valid_in_mem(mem, endian, Mutability::Shared, &Ty::Str, val)?;
    if !str_slice_utf8_in_mem(mem, *ptr, *len) {
        return Err(FaultDetail::unsupported("panicAbort message is not valid UTF-8"));
    }
    Ok(())
}

fn eval_primitive_operand_v2(
    body_locals: &[Ty],
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    opnd: &Operand,
    endian: TargetEndian,
) -> Result<Val, FaultDetail> {
    let (ty, slot_val) = eval_operand_to_slot_v2(body_locals, locals, moved, mem, opnd, endian)?;
    if !is_primitive_readable_ty(&ty) {
        return Err(FaultDetail::unsupported("non-primitive operand type"));
    }
    match slot_val {
        ReadSlotVal::Init(v) => Ok(v),
        ReadSlotVal::Uninit(class) => {
            Err(FaultDetail::undefined_classified(class, "reading uninitialized primitive operand"))
        }
    }
}

fn eval_arg_operands_v2(
    body_locals: &[Ty],
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    args: &[Operand],
    endian: TargetEndian,
) -> Result<Vec<(Ty, Val)>, FaultDetail> {
    let mut out = Vec::with_capacity(args.len());
    for opnd in args {
        let (ty, slot_val) =
            eval_operand_to_slot_v2(body_locals, locals, moved, mem, opnd, endian)?;
        let ReadSlotVal::Init(v) = slot_val else {
            let ReadSlotVal::Uninit(class) = slot_val else { unreachable!() };
            return Err(FaultDetail::undefined_classified(
                class,
                "reading uninitialized argument operand",
            ));
        };
        out.push((ty, v));
    }
    Ok(out)
}

fn eval_ptr_to_ptr_cast_v2(src_ty: &Ty, src_val: Val, cast_ty: &Ty) -> Result<Val, FaultDetail> {
    let Ty::RawPtr { mutability: cast_mut, pointee: cast_pt } = cast_ty else {
        return Err(FaultDetail::unsupported("PtrToPtr target must be raw pointer"));
    };
    if src_ty.is_const_raw_ptr() && *cast_mut == Mutability::Mut {
        return Err(FaultDetail::unsupported(
            "Profile v2 refuses *const T -> *mut T pointer casts",
        ));
    }
    match (src_ty, src_val) {
        (Ty::RawPtr { pointee: src_pt, .. }, Val::Ptr(p)) => {
            if src_pt.is_unsized() || cast_pt.is_unsized() {
                Err(FaultDetail::unsupported("thin PtrToPtr cast requires sized pointees"))
            } else {
                Ok(Val::Ptr(p))
            }
        }
        (Ty::RawPtr { pointee: src_pt, .. }, Val::SlicePtr { ptr, len }) => {
            match (src_pt.as_ref(), cast_pt.as_ref()) {
                (Ty::Slice { elem: src_elem }, Ty::Slice { elem: cast_elem }) => {
                    if src_elem.is_unsized() || cast_elem.is_unsized() {
                        Err(FaultDetail::unsupported(
                            "wide PtrToPtr cast requires sized slice element types",
                        ))
                    } else {
                        Ok(Val::SlicePtr { ptr, len })
                    }
                }
                (Ty::Slice { elem: src_elem }, Ty::Str) => {
                    if src_elem.is_unsized() {
                        Err(FaultDetail::unsupported(
                            "wide PtrToPtr cast requires sized slice element type",
                        ))
                    } else {
                        Ok(Val::SlicePtr { ptr, len })
                    }
                }
                (Ty::Str, Ty::Slice { elem: cast_elem }) => {
                    if cast_elem.is_unsized() {
                        Err(FaultDetail::unsupported(
                            "wide PtrToPtr cast requires sized slice element type",
                        ))
                    } else {
                        Ok(Val::SlicePtr { ptr, len })
                    }
                }
                (Ty::Str, Ty::Str) => Ok(Val::SlicePtr { ptr, len }),
                (Ty::Slice { .. } | Ty::Str, _) => {
                    if cast_pt.is_unsized() {
                        Err(FaultDetail::unsupported(
                            "wide-to-thin PtrToPtr cast requires sized target pointee",
                        ))
                    } else {
                        Ok(Val::Ptr(ptr))
                    }
                }
                _ => Err(FaultDetail::unsupported(
                    "wide PtrToPtr cast requires slice or str pointer source",
                )),
            }
        }
        _ => Err(FaultDetail::unsupported("PtrToPtr requires raw pointer source")),
    }
}

/// Address of a projection into a local, which moves to memory first
/// (`Trusted.MirSemantics.placeAddrV2`'s arm for places that do not start at
/// a pointer).
fn projected_local_addr_v2(
    body_locals: &[Ty],
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    local: u32,
    projection: &[ProjectionElem],
    endian: TargetEndian,
) -> Result<(Ty, PtrVal), FaultDetail> {
    let projs =
        resolve_index_projs_v2(body_locals, locals, moved.as_view(), mem, projection, endian)?;
    let (local_ty, place) =
        promote_local_to_memory(body_locals, locals, moved, mem, local, endian)?;
    let (leaf_ty, leaf) = project_memory_place_v2(mem, endian, &local_ty, place, &projs)?;
    let ptr =
        PtrVal { alloc_id: Some(leaf.alloc_id), offset_bytes: leaf.offset, width: IntWidth::Isize };
    Ok((leaf_ty, ptr))
}

/// Type and address of `place` if it is in memory already. The place itself
/// is not read, unlike the pointer and the enums on the way to it.
fn place_in_memory_v2(
    body_locals: &[Ty],
    locals: &[LocalSlot],
    moved: MoveView<'_>,
    mem: &MemoryState,
    place: &Place,
    endian: TargetEndian,
) -> Result<Option<(Ty, MemPlace)>, FaultDetail> {
    let idx = place.local as usize;
    let (Some(base_ty), Some(slot)) = (body_locals.get(idx), locals.get(idx)) else {
        return Err(FaultDetail::unsupported("place local out of bounds"));
    };
    let projs = resolve_index_projs_v2(body_locals, locals, moved, mem, &place.projection, endian)?;
    let ([ProjectionElem::Deref, rest @ ..], Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. }) =
        (projs.as_slice(), base_ty)
    else {
        let LocalSlot::Indirect { place: base } = slot else { return Ok(None) };
        return project_memory_place_v2(mem, endian, base_ty, *base, &projs).map(Some);
    };
    match (read_ptr_slot_v2(base_ty, place.local, slot, moved, mem, endian, "place")?, &**pointee) {
        (Val::SlicePtr { ptr, len }, Ty::Slice { elem }) => {
            let (ty, alloc_id, offset) = slice_elem_addr_v2(mem, elem, ptr, len, rest)?;
            Ok(Some((ty, MemPlace { alloc_id, offset })))
        }
        (Val::Ptr(PtrVal { alloc_id: None, .. }), _) => Ok(None),
        (Val::Ptr(PtrVal { alloc_id: Some(alloc_id), offset_bytes, .. }), pointee) => {
            let base = MemPlace { alloc_id, offset: offset_bytes };
            let lay = layout_of_ty(pointee, true)
                .ok_or_else(|| FaultDetail::unsupported("pointee has no Profile v2 layout"))?;
            mem.read_bytes(base, lay.size, lay.align_log2)?;
            project_memory_place_v2(mem, endian, pointee, base, rest).map(Some)
        }
        _ => Err(FaultDetail::unsupported("place behind an unmodeled pointer")),
    }
}

/// `&*location` for a `&core::panic::Location` in a local, which is the same
/// handle (`reborrowPanicLocation`).
fn reborrow_panic_location(
    body_locals: &[Ty],
    locals: &[LocalSlot],
    mutability: Mutability,
    local: u32,
) -> Result<Val, FaultDetail> {
    let local = local as usize;
    if mutability != Mutability::Shared || body_locals.get(local) != Some(&Ty::OpaquePanicLocation)
    {
        return Err(FaultDetail::unsupported("reborrow of a place that is no panic location"));
    }
    match locals.get(local) {
        Some(LocalSlot::Immediate { val: Some(location) }) => Ok(location.clone()),
        Some(LocalSlot::Indirect { .. }) => {
            Err(FaultDetail::unsupported("panic location in memory"))
        }
        _ => Err(FaultDetail::undefined("reborrow of an uninitialized panic location")),
    }
}

/// `Rvalue::Cast` with `CastKind::Unsize`, matching `evalRvalueV2`'s
/// `.cast .unsize` arm: `[T; N]` to `[T]`, and to a trait object.
fn eval_unsize_cast_v2(
    mem: &MemoryState,
    endian: TargetEndian,
    src_ty: &Ty,
    src_val: &Val,
    cast_ty: &Ty,
) -> Result<Val, FaultDetail> {
    let unsupported = || FaultDetail::unsupported("unsupported Unsize cast in Profile v2");
    // Capture casts a boxed error only to its own type.
    if (src_ty, cast_ty) == (&Ty::OpaqueBoxedError, &Ty::OpaqueBoxedError) {
        return Ok(src_val.clone());
    }
    let (src_mut, src_pt, dst_mut, dst_pt, is_ref) = match (src_ty, cast_ty) {
        (
            Ty::Ref { mutability: src_mut, pointee: src_pt },
            Ty::Ref { mutability: dst_mut, pointee: dst_pt },
        ) => (*src_mut, src_pt.as_ref(), *dst_mut, dst_pt.as_ref(), true),
        (
            Ty::RawPtr { mutability: src_mut, pointee: src_pt },
            Ty::RawPtr { mutability: dst_mut, pointee: dst_pt },
        ) => (*src_mut, src_pt.as_ref(), *dst_mut, dst_pt.as_ref(), false),
        _ => return Err(unsupported()),
    };
    if matches!(dst_pt, Ty::DynTrait { .. }) {
        return unsize_to_dyn_v2(mem, endian, src_ty, src_val, cast_ty);
    }
    let (Ty::Array { elem, len }, Ty::Slice { elem: dst_elem }, Val::Ptr(ptr)) =
        (src_pt, dst_pt, src_val)
    else {
        return Err(unsupported());
    };
    if !elem.structural_eq(dst_elem) || *len > TargetLayout::current().usize_max() {
        return Err(unsupported());
    }
    if src_mut == Mutability::Shared && dst_mut == Mutability::Mut {
        return Err(FaultDetail::undefined("mutable Unsize cast of a shared pointer"));
    }
    let slice = Val::SlicePtr { ptr: *ptr, len: *len };
    if is_ref {
        ref_valid_in_mem(mem, endian, src_mut, src_pt, src_val)?;
        ref_valid_in_mem(mem, endian, dst_mut, dst_pt, &slice)?;
    }
    Ok(slice)
}

/// Evaluate the fields of a struct or payload-enum aggregate, matching the
/// `typedArgsMatchV2` and `checkValV2List` guards of `evalRvalueV2`.
fn eval_struct_fields_v2(
    body_locals: &[Ty],
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    field_tys: &[Ty],
    fields: &[Operand],
    endian: TargetEndian,
) -> Result<Val, FaultDetail> {
    let typed_vals = eval_arg_operands_v2(body_locals, locals, moved, mem, fields, endian)?;
    if typed_vals.len() != field_tys.len()
        || typed_vals
            .iter()
            .zip(field_tys)
            .any(|((ty, v), field_ty)| !ty.structural_eq(field_ty) || !check_val(v, field_ty, true))
    {
        return Err(FaultDetail::unsupported("aggregate field values disagree with field types"));
    }
    Ok(Val::Tuple(typed_vals.into_iter().map(|(_, v)| v).collect()))
}

/// Read a `usize` bound of a range aggregate.
fn eval_range_bound_v2(
    body_locals: &[Ty],
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    bound: &Operand,
    endian: TargetEndian,
) -> Result<u64, FaultDetail> {
    match eval_operand_to_slot_v2(body_locals, locals, moved, mem, bound, endian)? {
        (_, ReadSlotVal::Uninit(class)) => Err(FaultDetail::undefined_classified(
            class,
            "range aggregate reading uninitialized bound",
        )),
        (ty, ReadSlotVal::Init(Val::Scalar(sv))) if ty.is_usize() => Ok(sv.truncated_bits() as u64),
        _ => Err(FaultDetail::unsupported("range aggregate bound must be usize")),
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_ref_rvalue_v2(
    body_locals: &[Ty],
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    dst_ty: &Ty,
    req_mut: Mutability,
    place: &Place,
    endian: TargetEndian,
) -> Result<Val, FaultDetail> {
    if req_mut == Mutability::Mut
        && body_locals
            .get(place.local as usize)
            .is_some_and(|ty| projs_downcast_mut_unsafe_v2(ty, &place.projection))
    {
        return Err(FaultDetail::unsupported(
            "mutable borrow through which a store could change an enum's variant",
        ));
    }
    match place.projection.as_slice() {
        [] => {
            let (local_ty, mplace) =
                promote_local_to_memory(body_locals, locals, moved, mem, place.local, endian)?;
            let expected = Ty::Ref { mutability: req_mut, pointee: Box::new(local_ty.clone()) };
            if !dst_ty.structural_eq(&expected) {
                return Err(FaultDetail::unsupported(
                    "Ref destination type disagrees with borrowed local type",
                ));
            }
            let rv = Val::Ptr(PtrVal {
                alloc_id: Some(mplace.alloc_id),
                offset_bytes: mplace.offset,
                width: IntWidth::Isize,
            });
            ref_valid_in_mem(mem, endian, req_mut, &local_ty, &rv)?;
            Ok(rv)
        }
        [ProjectionElem::Deref] => {
            let idx = place.local as usize;
            let (Some(base_ty), Some(slot)) = (body_locals.get(idx), locals.get(idx)) else {
                return Err(FaultDetail::unsupported("reborrow local out of bounds"));
            };
            if matches!(slot, LocalSlot::Dead) {
                return Err(FaultDetail::undefined_classified(
                    UbClass::DeadLocalAccess,
                    "reborrowing dead reference local",
                ));
            }
            let Ty::Ref { mutability: src_mut, pointee } = base_ty else {
                return Err(FaultDetail::unsupported(
                    "Profile v2 Ref(&*x) only supports reborrowing reference locals",
                ));
            };
            if *src_mut == Mutability::Shared && req_mut == Mutability::Mut {
                return Err(FaultDetail::undefined("mutable reborrow through shared reference"));
            }
            let expected = Ty::Ref { mutability: req_mut, pointee: pointee.clone() };
            if !dst_ty.structural_eq(&expected) {
                return Err(FaultDetail::unsupported(
                    "reborrow destination type disagrees with reference pointee",
                ));
            }
            let v = match slot {
                LocalSlot::Dead => unreachable!("checked above"),
                LocalSlot::PartialTuple { .. } | LocalSlot::MovedEnum { .. } => {
                    return Err(FaultDetail::undefined_classified(
                        UbClass::MoveDeinitLocalRead,
                        "reborrowing partially moved slot",
                    ));
                }
                LocalSlot::Immediate { val } => val.clone().ok_or_else(|| {
                    FaultDetail::undefined_classified(
                        moved.as_view().uninit_local(place.local),
                        "reborrowing uninitialized reference local",
                    )
                })?,
                LocalSlot::Indirect { place: mp } => {
                    load_indirect(mem, endian, base_ty, *mp, true)?.ok_or_else(|| {
                        FaultDetail::undefined_classified(
                            moved.as_view().uninit_indirect_local(place.local, *mp, base_ty, true),
                            "reborrowing uninitialized reference local",
                        )
                    })?
                }
            };
            ref_valid_in_mem(mem, endian, req_mut, pointee, &v)?;
            Ok(v)
        }
        [ProjectionElem::Deref, rest @ ..] => {
            let idx = place.local as usize;
            let (Some(base_ty), Some(slot)) = (body_locals.get(idx), locals.get(idx)) else {
                return Err(FaultDetail::unsupported("reborrow local out of bounds"));
            };
            if matches!(slot, LocalSlot::Dead) {
                return Err(FaultDetail::undefined_classified(
                    UbClass::DeadLocalAccess,
                    "reborrowing dead reference local",
                ));
            }
            let Ty::Ref { mutability: src_mut, pointee } = base_ty else {
                return Err(FaultDetail::unsupported(
                    "Profile v2 Ref(&*x) only supports reborrowing reference locals",
                ));
            };
            let check_reborrow = || {
                if *src_mut == Mutability::Shared && req_mut == Mutability::Mut {
                    return Err(FaultDetail::undefined(
                        "mutable reborrow through shared reference",
                    ));
                }
                Ok(())
            };
            let resolved_rest =
                resolve_index_projs_v2(body_locals, locals, moved.as_view(), mem, rest, endian)?;
            let ptr_val =
                read_ptr_slot_v2(base_ty, place.local, slot, moved.as_view(), mem, endian, "Ref")?;
            let (leaf_ty, aid, off) = if pointee.is_unsized() {
                let Ty::Slice { elem } = pointee.as_ref() else {
                    return Err(FaultDetail::unsupported(
                        "unsupported Ref place projection in Profile v2",
                    ));
                };
                let Val::SlicePtr { ptr, len } = ptr_val else {
                    return Err(FaultDetail::unsupported(
                        "Ref slice reborrow local does not hold slice pointer",
                    ));
                };
                if !resolved_rest.is_empty()
                    && resolved_rest.iter().all(|e| matches!(e, ProjectionElem::Subslice { .. }))
                {
                    check_reborrow()?;
                    let expected = Ty::Ref { mutability: req_mut, pointee: pointee.clone() };
                    if !dst_ty.structural_eq(&expected) {
                        return Err(FaultDetail::unsupported(
                            "reborrow destination type disagrees with projected slice subslice",
                        ));
                    }
                    let (new_ptr, new_len) =
                        slice_subslice_ptr_v2(mem, elem, ptr, len, &resolved_rest)?;
                    let rv = Val::SlicePtr { ptr: new_ptr, len: new_len };
                    ref_valid_in_mem(mem, endian, req_mut, pointee, &rv)?;
                    return Ok(rv);
                }
                slice_elem_addr_v2(mem, elem, ptr, len, &resolved_rest)?
            } else {
                let Some(pt_lay) = layout_of_array_elem_v2(pointee) else {
                    return Err(FaultDetail::unsupported("Ref pointee has no Profile v2 layout"));
                };
                let Val::Ptr(pv) = ptr_val else {
                    return Err(FaultDetail::unsupported(
                        "Ref reborrow local does not hold thin pointer",
                    ));
                };
                let (leaf_ty, sub_off) =
                    project_pointee_v2(mem, endian, pointee, pv, &resolved_rest)?;
                let Some(aid) = pv.alloc_id else {
                    return Err(FaultDetail::unsupported(
                        "Ref through provenance-free pointer is unsupported",
                    ));
                };
                let Some(alloc) = mem.find(aid) else {
                    return Err(span_fault(
                        None,
                        pv.offset_bytes,
                        pt_lay.size,
                        UbClass::DanglingOrUnknownAllocAccess,
                        "Ref through pointer to unknown allocation",
                    ));
                };
                if !alloc.live {
                    return Err(span_fault(
                        Some(alloc),
                        pv.offset_bytes,
                        pt_lay.size,
                        UbClass::DanglingOrUnknownAllocAccess,
                        "Ref through dangling pointer",
                    ));
                }
                if !MemoryState::is_in_bounds(alloc, pv.offset_bytes, pt_lay.size) {
                    return Err(span_fault(
                        Some(alloc),
                        pv.offset_bytes,
                        pt_lay.size,
                        UbClass::OutOfBoundsMemoryAccess,
                        "Ref base pointer out of allocation bounds",
                    ));
                }
                if !MemoryState::is_aligned(alloc, pv.offset_bytes, pt_lay.align_log2) {
                    let class = if pt_lay.align_log2 > alloc.align_log2 {
                        UbClass::SymbolicAllocAlignment
                    } else {
                        UbClass::MisalignedMemoryAccess
                    };
                    return Err(FaultDetail::undefined_classified(
                        class,
                        "misaligned base pointer in Ref projection",
                    ));
                }
                let off = pv.offset_bytes.checked_add(sub_off).ok_or_else(|| {
                    FaultDetail::undefined_classified(
                        UbClass::OutOfBoundsMemoryAccess,
                        "Ref leaf offset overflow",
                    )
                })?;
                (leaf_ty, aid, off)
            };
            check_reborrow()?;
            let expected = Ty::Ref { mutability: req_mut, pointee: Box::new(leaf_ty.clone()) };
            if !dst_ty.structural_eq(&expected) {
                return Err(FaultDetail::unsupported(
                    "reborrow destination type disagrees with projected reference pointee",
                ));
            }
            let rv =
                Val::Ptr(PtrVal { alloc_id: Some(aid), offset_bytes: off, width: IntWidth::Isize });
            ref_valid_in_mem(mem, endian, req_mut, &leaf_ty, &rv)?;
            Ok(rv)
        }
        projs => {
            let (leaf_ty, ptr) = projected_local_addr_v2(
                body_locals,
                locals,
                moved,
                mem,
                place.local,
                projs,
                endian,
            )?;
            let expected = Ty::Ref { mutability: req_mut, pointee: Box::new(leaf_ty.clone()) };
            if !dst_ty.structural_eq(&expected) {
                return Err(FaultDetail::unsupported(
                    "Ref destination type disagrees with projected place type",
                ));
            }
            let rv = Val::Ptr(ptr);
            ref_valid_in_mem(mem, endian, req_mut, &leaf_ty, &rv)?;
            Ok(rv)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_address_of_rvalue_v2(
    body_locals: &[Ty],
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    dst_ty: &Ty,
    req_mut: Mutability,
    place: &Place,
    endian: TargetEndian,
) -> Result<Val, FaultDetail> {
    if req_mut == Mutability::Mut
        && body_locals
            .get(place.local as usize)
            .is_some_and(|ty| projs_downcast_non_option_v2(ty, &place.projection))
    {
        return Err(FaultDetail::unsupported("mutable raw borrow of a field of an enum variant"));
    }
    match place.projection.as_slice() {
        [] => {
            let idx = place.local as usize;
            if let Some(base_ty) = body_locals.get(idx)
                && (base_ty.has_raw_ptr_v2() || base_ty.has_ref_v2())
            {
                return Err(FaultDetail::unsupported(
                    "AddressOf on pointer-, reference-, or heap-handle-bearing local is \
                     unsupported in Profile v2",
                ));
            }
            let (local_ty, mplace) =
                promote_local_to_memory(body_locals, locals, moved, mem, place.local, endian)?;
            let expected = Ty::RawPtr { mutability: req_mut, pointee: Box::new(local_ty) };
            if !dst_ty.structural_eq(&expected) {
                return Err(FaultDetail::unsupported(
                    "AddressOf destination type disagrees with borrowed local type",
                ));
            }
            Ok(Val::Ptr(PtrVal {
                alloc_id: Some(mplace.alloc_id),
                offset_bytes: mplace.offset,
                width: IntWidth::Isize,
            }))
        }
        [ProjectionElem::Deref] => {
            let idx = place.local as usize;
            let (Some(base_ty), Some(slot)) = (body_locals.get(idx), locals.get(idx)) else {
                return Err(FaultDetail::unsupported("AddressOf local out of bounds"));
            };
            if matches!(slot, LocalSlot::Dead) {
                return Err(FaultDetail::undefined_classified(
                    UbClass::DeadLocalAccess,
                    "AddressOf on dead raw pointer local",
                ));
            }
            let Ty::RawPtr { mutability: src_mut, pointee } = base_ty else {
                return Err(FaultDetail::unsupported(
                    "Profile v2 AddressOf(&raw *p) only supports raw pointer locals",
                ));
            };
            if *src_mut == Mutability::Shared && req_mut == Mutability::Mut {
                return Err(FaultDetail::undefined("mutable raw reborrow through *const pointer"));
            }
            let expected = Ty::RawPtr { mutability: req_mut, pointee: pointee.clone() };
            if !dst_ty.structural_eq(&expected) {
                return Err(FaultDetail::unsupported(
                    "AddressOf destination type disagrees with raw pointer pointee",
                ));
            }
            match slot {
                LocalSlot::Dead => unreachable!("checked above"),
                LocalSlot::PartialTuple { .. } | LocalSlot::MovedEnum { .. } => {
                    Err(FaultDetail::undefined_classified(
                        UbClass::MoveDeinitLocalRead,
                        "AddressOf on partially moved slot",
                    ))
                }
                LocalSlot::Immediate { val } => val.clone().ok_or_else(|| {
                    FaultDetail::undefined_classified(
                        moved.as_view().uninit_local(place.local),
                        "AddressOf on uninitialized raw pointer local",
                    )
                }),
                LocalSlot::Indirect { place: mp } => {
                    load_indirect(mem, endian, base_ty, *mp, true)?.ok_or_else(|| {
                        FaultDetail::undefined_classified(
                            moved.as_view().uninit_indirect_local(place.local, *mp, base_ty, true),
                            "AddressOf on uninitialized raw pointer local",
                        )
                    })
                }
            }
        }
        [ProjectionElem::Deref, rest @ ..] => {
            let idx = place.local as usize;
            let (Some(base_ty), Some(slot)) = (body_locals.get(idx), locals.get(idx)) else {
                return Err(FaultDetail::unsupported("AddressOf local out of bounds"));
            };
            if matches!(slot, LocalSlot::Dead) {
                return Err(FaultDetail::undefined_classified(
                    UbClass::DeadLocalAccess,
                    "AddressOf on dead raw pointer local",
                ));
            }
            let Ty::RawPtr { mutability: src_mut, pointee } = base_ty else {
                return Err(FaultDetail::unsupported(
                    "Profile v2 AddressOf(&raw *p) only supports raw pointer locals",
                ));
            };
            if pointee.has_raw_ptr_v2() || pointee.has_ref_v2() {
                return Err(FaultDetail::unsupported(
                    "AddressOf through raw pointer to pointer-, reference-, or \
                     heap-handle-bearing pointee is unsupported in Profile v2",
                ));
            }
            let check_reborrow = || {
                if *src_mut == Mutability::Shared && req_mut == Mutability::Mut {
                    return Err(FaultDetail::undefined(
                        "mutable raw reborrow through *const pointer",
                    ));
                }
                Ok(())
            };
            let resolved_rest =
                resolve_index_projs_v2(body_locals, locals, moved.as_view(), mem, rest, endian)?;
            let ptr_val = read_ptr_slot_v2(
                base_ty,
                place.local,
                slot,
                moved.as_view(),
                mem,
                endian,
                "AddressOf",
            )?;
            let (leaf_ty, aid, off) = if pointee.is_unsized() {
                let Ty::Slice { elem } = pointee.as_ref() else {
                    return Err(FaultDetail::unsupported(
                        "unsupported AddressOf place projection in Profile v2",
                    ));
                };
                let Val::SlicePtr { ptr, len } = ptr_val else {
                    return Err(FaultDetail::unsupported(
                        "AddressOf slice reborrow local does not hold slice pointer",
                    ));
                };
                if !resolved_rest.is_empty()
                    && resolved_rest.iter().all(|e| matches!(e, ProjectionElem::Subslice { .. }))
                {
                    check_reborrow()?;
                    let expected = Ty::RawPtr { mutability: req_mut, pointee: pointee.clone() };
                    if !dst_ty.structural_eq(&expected) {
                        return Err(FaultDetail::unsupported(
                            "AddressOf destination type disagrees with projected slice subslice",
                        ));
                    }
                    let (new_ptr, new_len) =
                        slice_subslice_ptr_v2(mem, elem, ptr, len, &resolved_rest)?;
                    return Ok(Val::SlicePtr { ptr: new_ptr, len: new_len });
                }
                slice_elem_addr_v2(mem, elem, ptr, len, &resolved_rest)?
            } else {
                let Some(pt_lay) = layout_of_array_elem_v2(pointee) else {
                    return Err(FaultDetail::unsupported(
                        "AddressOf pointee has no Profile v2 layout",
                    ));
                };
                let Val::Ptr(pv) = ptr_val else {
                    return Err(FaultDetail::unsupported(
                        "AddressOf local does not hold thin pointer",
                    ));
                };
                let (leaf_ty, sub_off) =
                    project_pointee_v2(mem, endian, pointee, pv, &resolved_rest)?;
                let Some(aid) = pv.alloc_id else {
                    return Err(FaultDetail::unsupported(
                        "AddressOf through provenance-free pointer is unsupported",
                    ));
                };
                let Some(alloc) = mem.find(aid) else {
                    return Err(span_fault(
                        None,
                        pv.offset_bytes,
                        pt_lay.size,
                        UbClass::DanglingOrUnknownAllocAccess,
                        "AddressOf through pointer to unknown allocation",
                    ));
                };
                if !alloc.live {
                    return Err(span_fault(
                        Some(alloc),
                        pv.offset_bytes,
                        pt_lay.size,
                        UbClass::DanglingOrUnknownAllocAccess,
                        "AddressOf through dangling pointer",
                    ));
                }
                if !MemoryState::is_in_bounds(alloc, pv.offset_bytes, pt_lay.size) {
                    return Err(span_fault(
                        Some(alloc),
                        pv.offset_bytes,
                        pt_lay.size,
                        UbClass::OutOfBoundsMemoryAccess,
                        "AddressOf base pointer out of allocation bounds",
                    ));
                }
                if !MemoryState::is_aligned(alloc, pv.offset_bytes, pt_lay.align_log2) {
                    let class = if pt_lay.align_log2 > alloc.align_log2 {
                        UbClass::SymbolicAllocAlignment
                    } else {
                        UbClass::MisalignedMemoryAccess
                    };
                    return Err(FaultDetail::undefined_classified(
                        class,
                        "misaligned base pointer in AddressOf projection",
                    ));
                }
                let off = pv.offset_bytes.checked_add(sub_off).ok_or_else(|| {
                    FaultDetail::undefined_classified(
                        UbClass::OutOfBoundsMemoryAccess,
                        "AddressOf leaf offset overflow",
                    )
                })?;
                (leaf_ty, aid, off)
            };
            check_reborrow()?;
            let expected = Ty::RawPtr { mutability: req_mut, pointee: Box::new(leaf_ty) };
            if !dst_ty.structural_eq(&expected) {
                return Err(FaultDetail::unsupported(
                    "AddressOf destination type disagrees with projected raw pointer pointee",
                ));
            }
            Ok(Val::Ptr(PtrVal { alloc_id: Some(aid), offset_bytes: off, width: IntWidth::Isize }))
        }
        projs => {
            if body_locals
                .get(place.local as usize)
                .is_none_or(|ty| ty.has_raw_ptr_v2() || ty.has_ref_v2())
            {
                return Err(FaultDetail::unsupported(
                    "AddressOf of part of a local that holds pointers is unsupported",
                ));
            }
            let (leaf_ty, ptr) = projected_local_addr_v2(
                body_locals,
                locals,
                moved,
                mem,
                place.local,
                projs,
                endian,
            )?;
            let expected = Ty::RawPtr { mutability: req_mut, pointee: Box::new(leaf_ty) };
            if !dst_ty.structural_eq(&expected) {
                return Err(FaultDetail::unsupported(
                    "AddressOf destination type disagrees with projected place type",
                ));
            }
            Ok(Val::Ptr(ptr))
        }
    }
}

fn eval_fake_address_of_rvalue_v2(
    body_locals: &[Ty],
    locals: &[LocalSlot],
    moved: &MoveTracker<'_>,
    mem: &MemoryState,
    dst_ty: &Ty,
    place: &Place,
    endian: TargetEndian,
) -> Result<Val, FaultDetail> {
    match place.projection.as_slice() {
        [ProjectionElem::Deref] => {
            let idx = place.local as usize;
            let (Some(base_ty), Some(slot)) = (body_locals.get(idx), locals.get(idx)) else {
                return Err(FaultDetail::unsupported("FakeAddressOf local out of bounds"));
            };
            if matches!(slot, LocalSlot::Dead) {
                return Err(FaultDetail::undefined_classified(
                    UbClass::DeadLocalAccess,
                    "FakeAddressOf on dead local",
                ));
            }
            let read_slot = || -> Result<Val, FaultDetail> {
                match slot {
                    LocalSlot::Dead => unreachable!("checked above"),
                    LocalSlot::PartialTuple { .. } | LocalSlot::MovedEnum { .. } => {
                        Err(FaultDetail::undefined_classified(
                            UbClass::MoveDeinitLocalRead,
                            "FakeAddressOf on partially moved slot",
                        ))
                    }
                    LocalSlot::Immediate { val } => val.clone().ok_or_else(|| {
                        FaultDetail::undefined_classified(
                            moved.as_view().uninit_local(place.local),
                            "FakeAddressOf on uninitialized local",
                        )
                    }),
                    LocalSlot::Indirect { place: mp } => {
                        load_indirect(mem, endian, base_ty, *mp, true)?.ok_or_else(|| {
                            FaultDetail::undefined_classified(
                                moved.as_view().uninit_indirect_local(
                                    place.local,
                                    *mp,
                                    base_ty,
                                    true,
                                ),
                                "FakeAddressOf on uninitialized local",
                            )
                        })
                    }
                }
            };
            match base_ty {
                Ty::Ref { mutability: src_mut, pointee } => {
                    let expected =
                        Ty::RawPtr { mutability: Mutability::Shared, pointee: pointee.clone() };
                    if pointee.as_overflow_pair().is_some() || !dst_ty.structural_eq(&expected) {
                        return Err(FaultDetail::unsupported(
                            "FakeAddressOf destination type disagrees with reference pointee",
                        ));
                    }
                    let val = read_slot()?;
                    ref_valid_in_mem(mem, endian, *src_mut, pointee, &val)
                        .map_err(downgrade_conservative_ref_check)?;
                    Ok(val)
                }
                Ty::RawPtr { pointee, .. } => {
                    let expected =
                        Ty::RawPtr { mutability: Mutability::Shared, pointee: pointee.clone() };
                    if pointee.as_overflow_pair().is_some() || !dst_ty.structural_eq(&expected) {
                        return Err(FaultDetail::unsupported(
                            "FakeAddressOf destination type disagrees with raw pointer pointee",
                        ));
                    }
                    read_slot()
                }
                _ => Err(FaultDetail::unsupported(
                    "Profile v2 FakeAddressOf(&raw const (fake) *p) requires reference or raw pointer local",
                )),
            }
        }
        _ => Err(FaultDetail::unsupported(
            "unsupported FakeAddressOf place projection in Profile v2",
        )),
    }
}

fn eval_rvalue_v2(
    body_locals: &[Ty],
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    dst_ty: &Ty,
    rvalue: &Rvalue,
    endian: TargetEndian,
) -> Result<Val, FaultDetail> {
    match rvalue {
        Rvalue::Use { operand, with_retag } => {
            if *with_retag && !dst_ty.is_retag_noop() {
                return Err(FaultDetail::unsupported(
                    "retagging Use rvalue on reference-bearing type requires UseRetag",
                ));
            }
            let (src_ty, slot_val) =
                eval_operand_to_slot_v2(body_locals, locals, moved, mem, operand, endian)?;
            if !src_ty.structural_eq(dst_ty) {
                return Err(FaultDetail::unsupported(
                    "Use operand type disagrees with destination type",
                ));
            }
            match slot_val {
                ReadSlotVal::Init(v) => Ok(v),
                ReadSlotVal::Uninit(class) => {
                    Err(FaultDetail::undefined_classified(class, "Use reading uninitialized value"))
                }
            }
        }
        Rvalue::UseRetag { operand } => {
            let (src_ty, slot_val) =
                eval_operand_to_slot_v2(body_locals, locals, moved, mem, operand, endian)?;
            if !src_ty.structural_eq(dst_ty) {
                return Err(FaultDetail::unsupported(
                    "UseRetag operand type disagrees with destination type",
                ));
            }
            let ReadSlotVal::Init(v) = slot_val else {
                let ReadSlotVal::Uninit(class) = slot_val else { unreachable!() };
                return Err(FaultDetail::undefined_classified(
                    class,
                    "UseRetag reading uninitialized value",
                ));
            };
            ref_or_refs_valid(mem, endian, &src_ty, &v)?;
            Ok(v)
        }
        Rvalue::Binary { op: BinOp::Offset, left, right } => {
            let (lhs_ty, lhs_slot) =
                eval_operand_to_slot_v2(body_locals, locals, moved, mem, left, endian)?;
            let ReadSlotVal::Init(lhs_val) = lhs_slot else {
                let ReadSlotVal::Uninit(class) = lhs_slot else { unreachable!() };
                return Err(FaultDetail::undefined_classified(
                    class,
                    "Offset reading uninitialized pointer",
                ));
            };
            let Val::Ptr(p) = lhs_val else {
                return Err(FaultDetail::unsupported("Offset requires thin raw pointer operand"));
            };
            let Ty::RawPtr { pointee, .. } = &lhs_ty else {
                return Err(FaultDetail::unsupported("Offset requires raw pointer operand type"));
            };
            if pointee.is_unsized() || !dst_ty.structural_eq(&lhs_ty) {
                return Err(FaultDetail::unsupported(
                    "Offset requires sized pointee and matching destination type",
                ));
            }
            let Some(lay) = layout_of_ty(pointee, true) else {
                return Err(FaultDetail::unsupported("Offset pointee has no Profile v2 layout"));
            };
            let (rhs_ty, rhs_slot) =
                eval_operand_to_slot_v2(body_locals, locals, moved, mem, right, endian)?;
            let ReadSlotVal::Init(rhs_val) = rhs_slot else {
                let ReadSlotVal::Uninit(class) = rhs_slot else { unreachable!() };
                return Err(FaultDetail::undefined_classified(
                    class,
                    "Offset reading uninitialized count",
                ));
            };
            if !matches!(rhs_ty, Ty::Int(IntTy { width: IntWidth::Isize, .. })) {
                return Err(FaultDetail::unsupported(
                    "Offset count operand must be isize or usize",
                ));
            }
            eval_ptr_offset_v2(mem, lay.size, p, &rhs_val)
        }
        Rvalue::Binary { op, left, right } => {
            let init = |(ty, val)| match val {
                ReadSlotVal::Init(val) => Ok((ty, val)),
                ReadSlotVal::Uninit(class) => Err(FaultDetail::undefined_classified(
                    class,
                    "binary operator reading an uninitialized operand",
                )),
            };
            let (l_ty, l_val) =
                init(eval_operand_to_slot_v2(body_locals, locals, moved, mem, left, endian)?)?;
            let (r_ty, r_val) =
                init(eval_operand_to_slot_v2(body_locals, locals, moved, mem, right, endian)?)?;
            match (&l_ty, &r_ty) {
                (Ty::Float { width: l }, Ty::Float { width: r }) if l == r => {
                    eval_float_cmp(*op, *l, &l_val, &r_val)
                }
                (Ty::FnPtr { id: l }, Ty::FnPtr { id: r }) if l == r => {
                    eval_bin_op(*op, &l_val, &r_val)
                }
                _ if is_primitive_readable_ty(&l_ty) && is_primitive_readable_ty(&r_ty) => {
                    eval_bin_op(*op, &l_val, &r_val)
                }
                _ => Err(FaultDetail::unsupported("binary operator on unmodeled operand types")),
            }
        }
        Rvalue::Unary { op: UnOp::PtrMetadata, operand } => {
            let (src_ty, slot_val) =
                eval_operand_to_slot_v2(body_locals, locals, moved, mem, operand, endian)?;
            let ReadSlotVal::Init(val) = slot_val else {
                let ReadSlotVal::Uninit(class) = slot_val else { unreachable!() };
                return Err(FaultDetail::undefined_classified(
                    class,
                    "PtrMetadata reading uninitialized pointer",
                ));
            };
            match (&src_ty, &val) {
                (Ty::Ref { mutability, pointee }, Val::SlicePtr { len, .. })
                    if matches!(pointee.as_ref(), Ty::Slice { .. }) =>
                {
                    if !dst_ty.is_usize() {
                        return Err(FaultDetail::unsupported(
                            "slice PtrMetadata destination must be usize",
                        ));
                    }
                    ref_valid_in_mem(mem, endian, *mutability, pointee, &val)
                        .map_err(downgrade_conservative_ref_check)?;
                    Ok(Val::usize_val(*len))
                }
                (Ty::RawPtr { pointee, .. }, Val::SlicePtr { len, .. })
                    if matches!(pointee.as_ref(), Ty::Slice { .. } | Ty::Str) =>
                {
                    if !dst_ty.is_usize() {
                        return Err(FaultDetail::unsupported(
                            "slice PtrMetadata destination must be usize",
                        ));
                    }
                    Ok(Val::usize_val(*len))
                }
                (Ty::Ref { mutability, pointee }, Val::SlicePtr { len, .. })
                    if **pointee == Ty::Str =>
                {
                    if !dst_ty.is_usize() {
                        return Err(FaultDetail::unsupported(
                            "str PtrMetadata destination must be usize",
                        ));
                    }
                    ref_valid_in_mem(mem, endian, *mutability, pointee, &val)
                        .map_err(downgrade_conservative_ref_check)?;
                    Ok(Val::usize_val(*len))
                }
                (
                    Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. },
                    Val::DynPtr { vtable, .. },
                ) => {
                    let Ty::DynTrait { trait_id } = pointee.as_ref() else {
                        return Err(FaultDetail::unsupported("unsupported PtrMetadata operand"));
                    };
                    if !dst_ty.structural_eq(&Ty::DynMetadata { trait_id: *trait_id }) {
                        return Err(FaultDetail::unsupported(
                            "trait object PtrMetadata destination must be its DynMetadata",
                        ));
                    }
                    if let Ty::Ref { mutability, .. } = &src_ty {
                        ref_valid_in_mem(mem, endian, *mutability, pointee, &val)
                            .map_err(downgrade_conservative_ref_check)?;
                    }
                    if mem.vtable(*vtable).is_none_or(|vt| vt.trait_id != *trait_id) {
                        return Err(FaultDetail::undefined(
                            "trait object with a vtable of another trait",
                        ));
                    }
                    Ok(Val::DynMeta(*vtable))
                }
                (Ty::Ref { mutability, pointee }, Val::Ptr(_)) => {
                    if pointee.is_unsized() || *dst_ty != Ty::Unit {
                        return Err(FaultDetail::unsupported(
                            "thin PtrMetadata requires sized pointee and unit destination",
                        ));
                    }
                    ref_valid_in_mem(mem, endian, *mutability, pointee, &val)
                        .map_err(downgrade_conservative_ref_check)?;
                    Ok(Val::Unit)
                }
                (Ty::RawPtr { pointee, .. }, Val::Ptr(_)) => {
                    if pointee.is_unsized() || *dst_ty != Ty::Unit {
                        return Err(FaultDetail::unsupported(
                            "thin PtrMetadata requires sized pointee and unit destination",
                        ));
                    }
                    Ok(Val::Unit)
                }
                _ => Err(FaultDetail::unsupported("unsupported PtrMetadata operand")),
            }
        }
        Rvalue::Unary { op, operand } => {
            match eval_operand_to_slot_v2(body_locals, locals, moved, mem, operand, endian)? {
                (Ty::Float { width }, ReadSlotVal::Init(val)) if *op == UnOp::Neg => {
                    eval_float_neg(width, &val)
                }
                (ty, ReadSlotVal::Init(val)) if is_primitive_readable_ty(&ty) => {
                    eval_un_op(*op, &val)
                }
                (_, ReadSlotVal::Uninit(class)) => Err(FaultDetail::undefined_classified(
                    class,
                    "unary operator reading an uninitialized operand",
                )),
                _ => Err(FaultDetail::unsupported("unary operator on an unmodeled operand type")),
            }
        }
        Rvalue::Cast { cast_kind: CastKind::IntToInt, operand, ty } => {
            let (src_ty, slot_val) =
                eval_operand_to_slot_v2(body_locals, locals, moved, mem, operand, endian)?;
            if !is_int_like_ty(&src_ty) || !dst_ty.structural_eq(ty) {
                return Err(FaultDetail::unsupported("invalid IntToInt cast types"));
            }
            let ReadSlotVal::Init(v) = slot_val else {
                let ReadSlotVal::Uninit(class) = slot_val else { unreachable!() };
                return Err(FaultDetail::undefined_classified(
                    class,
                    "IntToInt reading uninitialized operand",
                ));
            };
            eval_int_to_int_cast(CastKind::IntToInt, &v, ty)
        }
        Rvalue::Cast { cast_kind: CastKind::PtrToPtr, operand, ty } => {
            if !dst_ty.structural_eq(ty) {
                return Err(FaultDetail::unsupported("PtrToPtr destination type mismatch"));
            }
            let (src_ty, slot_val) =
                eval_operand_to_slot_v2(body_locals, locals, moved, mem, operand, endian)?;
            let ReadSlotVal::Init(v) = slot_val else {
                let ReadSlotVal::Uninit(class) = slot_val else { unreachable!() };
                return Err(FaultDetail::undefined_classified(
                    class,
                    "PtrToPtr reading uninitialized pointer",
                ));
            };
            eval_ptr_to_ptr_cast_v2(&src_ty, v, ty)
        }
        Rvalue::Cast { cast_kind: CastKind::IntToPtr, operand, ty } => {
            if !dst_ty.structural_eq(ty) {
                return Err(FaultDetail::unsupported("IntToPtr destination type mismatch"));
            }
            let Ty::RawPtr { mutability: cast_mut, pointee } = ty else {
                return Err(FaultDetail::unsupported("IntToPtr target must be raw pointer"));
            };
            if pointee.is_unsized() {
                return Err(FaultDetail::unsupported("IntToPtr target must be sized"));
            }
            let (src_ty, slot_val) =
                eval_operand_to_slot_v2(body_locals, locals, moved, mem, operand, endian)?;
            let addr: u64 = match (src_ty, slot_val) {
                (ty_src, ReadSlotVal::Init(Val::Scalar(sv))) if ty_src.is_usize() => {
                    sv.truncated_bits() as u64
                }
                (Ty::Int(_), ReadSlotVal::Init(Val::Scalar(sv))) => {
                    let usize_ty =
                        Ty::Int(crate::ir::IntTy { width: IntWidth::Isize, signed: false });
                    let Val::Scalar(usv) =
                        eval_int_to_int_cast(CastKind::IntToInt, &Val::Scalar(sv), &usize_ty)?
                    else {
                        return Err(FaultDetail::unsupported("IntToPtr usize conversion failed"));
                    };
                    usv.truncated_bits() as u64
                }
                (_, ReadSlotVal::Uninit(class)) => {
                    return Err(FaultDetail::undefined_classified(
                        class,
                        "IntToPtr reading uninitialized address",
                    ));
                }
                _ => return Err(FaultDetail::unsupported("IntToPtr requires integer operand")),
            };
            match mem.find_exposed_alloc_at(addr) {
                None if mem.is_exposed_addr(addr) => Err(FaultDetail::unsupported(
                    "IntToPtr of the address of an allocation that is dead by now",
                )),
                None => Ok(Val::Ptr(PtrVal {
                    alloc_id: None,
                    offset_bytes: addr,
                    width: IntWidth::Isize,
                })),
                Some((aid, off, exp_mut)) => {
                    if *cast_mut == Mutability::Mut && exp_mut == Mutability::Shared {
                        Err(FaultDetail::unsupported(
                            "IntToPtr cannot upgrade shared-exposed allocation to *mut",
                        ))
                    } else {
                        Ok(Val::Ptr(PtrVal {
                            alloc_id: Some(aid),
                            offset_bytes: off,
                            width: IntWidth::Isize,
                        }))
                    }
                }
            }
        }
        Rvalue::Cast { cast_kind: CastKind::PtrToInt, operand, ty } => {
            if !dst_ty.structural_eq(ty) {
                return Err(FaultDetail::unsupported("PtrToInt destination type mismatch"));
            }
            let Ty::Int(dst_int) = ty else {
                return Err(FaultDetail::unsupported("PtrToInt target must be integer"));
            };
            let (src_ty, slot_val) =
                eval_operand_to_slot_v2(body_locals, locals, moved, mem, operand, endian)?;
            let ReadSlotVal::Init(src_val) = slot_val else {
                let ReadSlotVal::Uninit(class) = slot_val else { unreachable!() };
                return Err(FaultDetail::undefined_classified(
                    class,
                    "PtrToInt reading uninitialized pointer",
                ));
            };
            let (Ty::RawPtr { mutability: src_mut, pointee }, Val::Ptr(p)) = (src_ty, src_val)
            else {
                return Err(FaultDetail::unsupported("PtrToInt requires thin raw pointer"));
            };
            if pointee.is_unsized() {
                return Err(FaultDetail::unsupported("PtrToInt source must be sized"));
            }
            let addr64: u64 = match p.alloc_id {
                None if p.offset_bytes < crate::memory::ALLOC_BASE_ADDR_STRIDE => p.offset_bytes,
                None => {
                    return Err(FaultDetail::unsupported(
                        "PtrToInt of a number that could be the address of an allocation",
                    ));
                }
                Some(aid) => {
                    let in_bounds = mem.find(aid).is_some_and(|a| {
                        a.live
                            && crate::memory::alloc_addr_representable(a)
                            && p.offset_bytes <= a.bytes.len() as u64
                    });
                    if !in_bounds {
                        return Err(FaultDetail::unsupported(
                            "PtrToInt needs a pointer into a live allocation with an address",
                        ));
                    }
                    mem.mark_alloc_exposed(aid, src_mut);
                    crate::memory::alloc_base_addr(aid).wrapping_add(p.offset_bytes)
                }
            };
            Ok(Val::Scalar(ScalarVal::new(dst_int.width, dst_int.signed, addr64 as u128)))
        }
        Rvalue::Discriminant { place } if place.projection.is_empty() => eval_discriminant_rvalue(
            body_locals,
            locals,
            moved.as_view(),
            mem,
            place.local,
            &place.projection,
            dst_ty,
            endian,
            true,
        ),
        // An enum in memory or in a union whose payload was moved out or is
        // invalid still has a tag (`readProjMemDiscriminantV2`).
        Rvalue::Discriminant { place } => {
            let whole = read_place_v2(
                body_locals,
                locals,
                moved,
                mem,
                false,
                place.local,
                &place.projection,
                endian,
            );
            if let Ok((src_ty, ReadSlotVal::Init(val))) = &whole {
                return discriminant_of_val_v2(src_ty, dst_ty, Some(val), None);
            }
            let view = moved.as_view();
            let base = place.local as usize;
            let tag = match place_in_memory_v2(body_locals, locals, view, mem, place, endian)? {
                Some((src_ty, leaf)) => {
                    let class = UbClass::UninitMemoryRead;
                    Some(mem_discriminant_v2(mem, endian, &src_ty, dst_ty, leaf, class)?)
                }
                None => match (body_locals.get(base), locals.get(base)) {
                    (Some(ty), Some(LocalSlot::Immediate { val: Some(val) })) => {
                        let projs = &place.projection;
                        let projs =
                            resolve_index_projs_v2(body_locals, locals, view, mem, projs, endian)?;
                        union_discriminant_v2(ty, val, &projs, dst_ty, endian)?
                    }
                    _ => None,
                },
            };
            match (tag, whole) {
                (Some(tag), _) => Ok(tag),
                (None, Err(err)) => Err(err),
                (None, Ok((src_ty, ReadSlotVal::Uninit(class)))) => {
                    discriminant_of_val_v2(&src_ty, dst_ty, None, Some(class))
                }
                (None, Ok((_, ReadSlotVal::Init(_)))) => unreachable!("returned above"),
            }
        }
        Rvalue::Ref { mutability, place }
            if *dst_ty == Ty::OpaquePanicLocation
                && place.projection == [ProjectionElem::Deref] =>
        {
            reborrow_panic_location(body_locals, locals, *mutability, place.local)
        }
        Rvalue::Ref { mutability, place } => {
            eval_ref_rvalue_v2(body_locals, locals, moved, mem, dst_ty, *mutability, place, endian)
        }
        Rvalue::AddressOf { mutability, place } => eval_address_of_rvalue_v2(
            body_locals,
            locals,
            moved,
            mem,
            dst_ty,
            *mutability,
            place,
            endian,
        ),
        Rvalue::FakeAddressOf { place } => {
            eval_fake_address_of_rvalue_v2(body_locals, locals, moved, mem, dst_ty, place, endian)
        }
        Rvalue::AggregateTuple { fields } => {
            if fields.is_empty() && *dst_ty == Ty::Unit {
                return Ok(Val::Unit);
            }
            let Some(field_tys) = tuple_field_tys(dst_ty) else {
                return Err(FaultDetail::unsupported(
                    "AggregateTuple requires tuple destination type",
                ));
            };
            let typed_vals = eval_arg_operands_v2(body_locals, locals, moved, mem, fields, endian)?;
            let vs: Vec<Val> = typed_vals.into_iter().map(|(_, v)| v).collect();
            if !check_args_match(&vs, &field_tys, true) {
                return Err(FaultDetail::unsupported(
                    "AggregateTuple field values disagree with destination tuple types",
                ));
            }
            Ok(Val::Tuple(vs))
        }
        Rvalue::AggregateArray { elem_ty, elems } => {
            let Ty::Array { elem, len } = dst_ty else {
                return Err(FaultDetail::unsupported(
                    "AggregateArray requires an array destination",
                ));
            };
            if !elem_ty.structural_eq(elem) || elems.len() as u64 != *len {
                return Err(FaultDetail::unsupported(
                    "AggregateArray disagrees with its destination type",
                ));
            }
            let typed_vals = eval_arg_operands_v2(body_locals, locals, moved, mem, elems, endian)?;
            let vs: Vec<Val> = typed_vals.into_iter().map(|(_, v)| v).collect();
            if !vs.iter().all(|v| check_val(v, elem, true)) {
                return Err(FaultDetail::unsupported(
                    "AggregateArray element disagrees with the element type",
                ));
            }
            Ok(Val::Array(vs))
        }
        Rvalue::Repeat { operand, elem_ty, count } => {
            let Ty::Array { elem, len } = dst_ty else {
                return Err(FaultDetail::unsupported("Repeat requires an array destination"));
            };
            if !elem_ty.structural_eq(elem) || count != len {
                return Err(FaultDetail::unsupported("Repeat disagrees with its destination type"));
            }
            let (op_ty, slot_val) =
                eval_operand_to_slot_v2(body_locals, locals, moved, mem, operand, endian)?;
            if !op_ty.structural_eq(elem_ty) {
                return Err(FaultDetail::unsupported("Repeat operand type mismatch"));
            }
            let val = match slot_val {
                ReadSlotVal::Init(v) => v,
                ReadSlotVal::Uninit(class) => {
                    return Err(FaultDetail::undefined_classified(
                        class,
                        "Repeat reading uninitialized operand",
                    ));
                }
            };
            if !check_val(&val, elem_ty, true) {
                return Err(FaultDetail::unsupported("Repeat operand disagrees with its type"));
            }
            repeat_val_v2(val, *count)
        }
        Rvalue::AggregateStruct { ty, fields } => {
            let whole = unfolded(ty);
            let Ty::Struct(sty) = whole.as_ref() else {
                return Err(FaultDetail::unsupported("AggregateStruct requires a struct type"));
            };
            if !dst_ty.structural_eq(ty) {
                return Err(FaultDetail::unsupported(
                    "AggregateStruct disagrees with its destination type",
                ));
            }
            eval_struct_fields_v2(body_locals, locals, moved, mem, &sty.fields, fields, endian)
        }
        Rvalue::AggregateAdtEnum { ty, variant_idx, fields } => match unfolded(ty).as_ref() {
            Ty::AdtEnum(aty) if layout_of_ty(ty, true).is_some() => {
                let Some(Ty::Struct(sty)) = aty.variants.get(*variant_idx) else {
                    return Err(FaultDetail::unsupported("enum aggregate variant out of bounds"));
                };
                if !dst_ty.structural_eq(ty) {
                    return Err(FaultDetail::unsupported(
                        "enum aggregate disagrees with its destination type",
                    ));
                }
                let payload = eval_struct_fields_v2(
                    body_locals,
                    locals,
                    moved,
                    mem,
                    &sty.fields,
                    fields,
                    endian,
                )?;
                Ok(Val::AdtVal { variant: *variant_idx, payload: Box::new(payload) })
            }
            // `evalFieldlessEnumAggregateV2`.
            Ty::Enum(ety)
                if fields.is_empty()
                    && dst_ty.structural_eq(ty)
                    && enum_admitted(ety)
                    && *variant_idx < ety.discriminants.len() =>
            {
                Ok(Val::EnumVal { ty: ety.clone(), variant: *variant_idx })
            }
            _ => Err(FaultDetail::unsupported("unsupported enum aggregate")),
        },
        Rvalue::AggregateOrdering { tag_bits } => {
            if *dst_ty != Ty::Ordering {
                return Err(FaultDetail::unsupported("Ordering aggregate destination mismatch"));
            }
            OrderingVal::from_tag_bits(u128::from(*tag_bits))
                .map(Val::Ordering)
                .ok_or_else(|| FaultDetail::unsupported("invalid Ordering aggregate tag"))
        }
        Rvalue::Aggregate { aggregate_kind: AggregateKind::Tuple, fields } => {
            if fields.is_empty() && *dst_ty == Ty::Unit {
                return Ok(Val::Unit);
            }
            let Some(field_tys) = tuple_field_tys(dst_ty) else {
                return Err(FaultDetail::unsupported(
                    "Aggregate(Tuple) requires tuple destination type",
                ));
            };
            let typed_vals = eval_arg_operands_v2(body_locals, locals, moved, mem, fields, endian)?;
            let vs: Vec<Val> = typed_vals.into_iter().map(|(_, v)| v).collect();
            if !check_args_match(&vs, &field_tys, true) {
                return Err(FaultDetail::unsupported(
                    "Aggregate(Tuple) field values disagree with destination tuple types",
                ));
            }
            Ok(Val::Tuple(vs))
        }
        Rvalue::AggregateRangeTo { elem_ty, end } => {
            if !elem_ty.is_usize() || !matches!(dst_ty, Ty::RangeTo { elem } if elem.is_usize()) {
                return Err(FaultDetail::unsupported(
                    "AggregateRangeTo requires usize element and RangeTo<usize> destination",
                ));
            }
            eval_range_bound_v2(body_locals, locals, moved, mem, end, endian).map(Val::RangeTo)
        }
        Rvalue::AggregateRangeFrom { elem_ty, start } => {
            if !elem_ty.is_usize() || !matches!(dst_ty, Ty::RangeFrom { elem } if elem.is_usize()) {
                return Err(FaultDetail::unsupported(
                    "AggregateRangeFrom requires usize element and RangeFrom<usize> destination",
                ));
            }
            eval_range_bound_v2(body_locals, locals, moved, mem, start, endian).map(Val::RangeFrom)
        }
        Rvalue::AggregateRange { elem_ty, start, end } => {
            if !elem_ty.is_usize() || !matches!(dst_ty, Ty::Range { elem } if elem.is_usize()) {
                return Err(FaultDetail::unsupported(
                    "AggregateRange requires usize element and Range<usize> destination",
                ));
            }
            let start = eval_range_bound_v2(body_locals, locals, moved, mem, start, endian)?;
            let end = eval_range_bound_v2(body_locals, locals, moved, mem, end, endian)?;
            Ok(Val::Range { start, end })
        }
        Rvalue::AggregateOption { variant_idx, inner_ty, payload } => {
            let expected = Ty::Option { elem: Box::new(inner_ty.clone()) };
            if !dst_ty.structural_eq(&expected) {
                return Err(FaultDetail::unsupported(
                    "AggregateOption requires Option<inner_ty> destination",
                ));
            }
            match (variant_idx, payload) {
                (0, None) => Ok(Val::OptionVal(None)),
                (1, Some(op)) => {
                    let (p_ty, slot_val) =
                        eval_operand_to_slot_v2(body_locals, locals, moved, mem, op, endian)?;
                    let ReadSlotVal::Init(p_val) = slot_val else {
                        let ReadSlotVal::Uninit(class) = slot_val else { unreachable!() };
                        return Err(FaultDetail::undefined_classified(
                            class,
                            "AggregateOption reading uninitialized payload",
                        ));
                    };
                    if !p_ty.structural_eq(inner_ty) || !check_val(&p_val, inner_ty, true) {
                        return Err(FaultDetail::unsupported(
                            "AggregateOption payload disagrees with inner_ty",
                        ));
                    }
                    Ok(Val::OptionVal(Some(Box::new(p_val))))
                }
                _ => Err(FaultDetail::unsupported("invalid AggregateOption variant/payload")),
            }
        }
        Rvalue::Cast { cast_kind: CastKind::Unsize, operand, ty } => {
            if !dst_ty.structural_eq(ty) {
                return Err(FaultDetail::unsupported("Unsize destination type mismatch"));
            }
            let (src_ty, slot_val) =
                eval_operand_to_slot_v2(body_locals, locals, moved, mem, operand, endian)?;
            match slot_val {
                ReadSlotVal::Init(v) => eval_unsize_cast_v2(mem, endian, &src_ty, &v, ty),
                ReadSlotVal::Uninit(class) => Err(FaultDetail::undefined_classified(
                    class,
                    "Unsize reading uninitialized pointer",
                )),
            }
        }
        Rvalue::Cast {
            cast_kind:
                cast_kind @ (CastKind::Transmute | CastKind::BoxAsRef | CastKind::UnsafeFnPointer),
            operand,
            ty,
        } => {
            if !dst_ty.structural_eq(ty) {
                return Err(FaultDetail::unsupported("cast destination type mismatch"));
            }
            let (src_ty, val) =
                eval_init_operand_v2(body_locals, locals, moved, mem, operand, endian)?;
            match (cast_kind, &src_ty, ty) {
                (CastKind::Transmute, _, _) => transmute_v2(mem, endian, &src_ty, &val, ty),
                (CastKind::BoxAsRef, _, _) => box_as_ref_v2(mem, endian, &src_ty, &val, ty),
                (_, Ty::FnPtr { .. }, Ty::FnPtr { .. }) if check_val(&val, ty, true) => Ok(val),
                _ => Err(FaultDetail::unsupported("UnsafeFnPointer cast of another type")),
            }
        }
        Rvalue::ReifyFnPtr { callee, operand, ty } => {
            if !dst_ty.structural_eq(ty) || !matches!(ty, Ty::FnPtr { .. }) {
                return Err(FaultDetail::unsupported("ReifyFnPtr destination type mismatch"));
            }
            match eval_init_operand_v2(body_locals, locals, moved, mem, operand, endian)? {
                (Ty::FnDef { .. }, Val::Unit) => fn_ptr_val(*callee),
                _ => Err(FaultDetail::unsupported("ReifyFnPtr of a value that is not a function")),
            }
        }
        Rvalue::AggregateUnion { union_ty: ty, field_idx, val } => {
            if !dst_ty.structural_eq(ty) {
                return Err(FaultDetail::unsupported("union aggregate destination mismatch"));
            }
            let (val_ty, val) = eval_init_operand_v2(body_locals, locals, moved, mem, val, endian)?;
            union_from_field_v2(ty, *field_idx, &val_ty, &val, endian)
        }
        Rvalue::AggregateRawPtr { pointee_ty, mutability, data_ptr, meta } => {
            let expected =
                Ty::RawPtr { mutability: *mutability, pointee: Box::new(pointee_ty.clone()) };
            if !dst_ty.structural_eq(&expected) {
                return Err(FaultDetail::unsupported("raw pointer aggregate destination mismatch"));
            }
            let (data_ty, data) =
                eval_init_operand_v2(body_locals, locals, moved, mem, data_ptr, endian)?;
            let (meta_ty, meta) =
                eval_init_operand_v2(body_locals, locals, moved, mem, meta, endian)?;
            raw_ptr_from_parts_v2(pointee_ty, *mutability, (&data_ty, &data), (&meta_ty, &meta))
        }
        Rvalue::Cast { cast_kind: CastKind::BoxAsRawPtr | CastKind::Unsupported, .. }
        | Rvalue::Aggregate { .. }
        | Rvalue::Unsupported => Err(FaultDetail::unsupported("unmodeled Profile v2 MIR rvalue")),
    }
}

/// Type and value of an operand that must be initialized.
fn eval_init_operand_v2(
    body_locals: &[Ty],
    locals: &mut [LocalSlot],
    moved: &mut MoveTracker<'_>,
    mem: &mut MemoryState,
    operand: &Operand,
    endian: TargetEndian,
) -> Result<(Ty, Val), FaultDetail> {
    match eval_operand_to_slot_v2(body_locals, locals, moved, mem, operand, endian)? {
        (ty, ReadSlotVal::Init(val)) => Ok((ty, val)),
        (_, ReadSlotVal::Uninit(class)) => {
            Err(FaultDetail::undefined_classified(class, "rvalue reading an uninitialized operand"))
        }
    }
}

/// `count` copies of `val`, or `Unsupported` if they would exceed the node
/// budget that also bounds decoded values.
fn repeat_val_v2(val: Val, count: u64) -> Result<Val, FaultDetail> {
    crate::memory::check_host_val_nodes(val_nodes(&val).saturating_mul(count))?;
    let count = usize::try_from(count)
        .map_err(|_| FaultDetail::unsupported("Repeat count exceeds the host address space"))?;
    Ok(Val::Array(vec![val; count]))
}

fn val_nodes(val: &Val) -> u64 {
    let children = match val {
        Val::Tuple(vs) | Val::Array(vs) => vs.iter().map(val_nodes).fold(0, u64::saturating_add),
        Val::AdtVal { payload, .. } | Val::OptionVal(Some(payload)) => val_nodes(payload),
        _ => 0,
    };
    children.saturating_add(1)
}

/// Why no body of sequential Profile v2 makes some of the calls in the schema.
const TREE_BORROWS_ONLY_MSG: &str = "only Tree Borrows captures contain this call";

/// Non-fault outcome of a returning `CoreCallOp` in Profile v2, matching
/// `Trusted.MirSemantics.CoreCallOutcome` (`.ok` vs `.panicked`).
enum CoreCallValue {
    Returned(Val),
    Panicked(&'static str),
}

fn exec_core_call_op(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    body: &Body,
    op: &CoreCallOp,
    args: &[(Ty, Val)],
    dst_ty: &Ty,
    config: &EvalConfig,
) -> Result<CoreCallValue, FaultDetail> {
    let endian = config.endian;
    match (op, args) {
        (CoreCallOp::X86Detect { feature }, []) => {
            if *dst_ty != Ty::Bool {
                return Err(FaultDetail::unsupported("feature detection destination must be bool"));
            }
            Ok(CoreCallValue::Returned(Val::Bool(config.x86_features.contains(*feature))))
        }
        (CoreCallOp::SliceIter, [(Ty::Ref { mutability: Mutability::Shared, pointee }, _)])
            if matches!(pointee.as_ref(), Ty::Struct(_)) =>
        {
            heap_v2::exec_heap_op_v2(mem, moved, op, args, dst_ty, endian)
        }
        (CoreCallOp::SliceIter, [(Ty::Ref { mutability: Mutability::Shared, pointee }, _)])
            if matches!(pointee.as_ref(), Ty::Vec { .. })
                && crate::value::is_record_cursor(dst_ty) =>
        {
            let Ty::Struct(s) = dst_ty else {
                return Err(FaultDetail::unsupported("expected an iterator"));
            };
            let CoreCallValue::Returned(v) = heap_v2::exec_heap_op_v2(
                mem,
                moved,
                &CoreCallOp::VecDeref,
                args,
                &s.fields[0],
                endian,
            )?
            else {
                return Err(FaultDetail::unsupported("invalid vector loan"));
            };
            slices_v2::exec_slice_op_v2(mem, moved, op, &[(s.fields[0].clone(), v)], dst_ty, endian)
        }
        (
            CoreCallOp::SliceIndexRange { .. }
            | CoreCallOp::SliceIndexRangeFrom { .. }
            | CoreCallOp::SliceIndexRangeTo { .. }
            | CoreCallOp::SliceGetUncheckedRangeTo
            | CoreCallOp::SliceGetUncheckedRangeFrom
            | CoreCallOp::SliceGetUncheckedRange
            | CoreCallOp::SliceIsEmpty { .. }
            | CoreCallOp::SliceLastMut
            | CoreCallOp::SliceFirstWord
            | CoreCallOp::SliceReverseWord
            | CoreCallOp::RangeIsEmpty
            | CoreCallOp::RangeLen
            | CoreCallOp::RangeClone
            | CoreCallOp::SliceLast { .. }
            | CoreCallOp::SliceGet { .. }
            | CoreCallOp::SliceGetRange { .. }
            | CoreCallOp::SliceSplitAt { .. }
            | CoreCallOp::SliceFirstChunk { .. }
            | CoreCallOp::SliceLastChunk { .. }
            | CoreCallOp::SliceAsChunks { .. }
            | CoreCallOp::SliceAsChunksMut { .. }
            | CoreCallOp::ArrayTryFromSlice { .. }
            | CoreCallOp::ArrayRefTryFromSlice { .. }
            | CoreCallOp::SliceCopyWithin { .. }
            | CoreCallOp::SliceCopyFromSlice { .. }
            | CoreCallOp::SliceSortByKey { .. }
            | CoreCallOp::SliceAsPtr { .. }
            | CoreCallOp::SliceAsMutPtr { .. }
            | CoreCallOp::RangeInclusiveNew
            | CoreCallOp::RangeRev
            | CoreCallOp::RangeIntoIter
            | CoreCallOp::RangeNext
            | CoreCallOp::SliceIter
            | CoreCallOp::SliceIntoIter
            | CoreCallOp::SliceEnumerate
            | CoreCallOp::SliceZip
            | CoreCallOp::SliceChunksExact
            | CoreCallOp::SliceTake
            | CoreCallOp::SliceTakeWhile
            | CoreCallOp::SliceWindows
            | CoreCallOp::SliceNext,
            _,
        ) => slices_v2::exec_slice_op_v2(mem, moved, op, args, dst_ty, endian),
        (CoreCallOp::Iterator { op }, _) => {
            iterators_v2::exec_iterator_op_v2(mem, moved, *op, args, dst_ty, endian)
        }
        (CoreCallOp::SliceGetUncheckedIndex, _) => {
            library_ops_v2::exec_get_unchecked_index(mem, args, dst_ty, endian)
        }
        (CoreCallOp::Slice { op }, _) => {
            library_ops_v2::exec_slice(mem, moved, op, args, dst_ty, endian)
        }
        (CoreCallOp::Structural { op }, _) => {
            library_ops_v2::exec_structural(mem, moved, op, args, dst_ty, endian)
        }
        (CoreCallOp::Vec { op }, _) => {
            vec_ops_v2::exec_vec_op(mem, moved, op, args, dst_ty, endian)
        }
        (CoreCallOp::BtreeSet { op }, _) => {
            vec_ops_v2::exec_btree_set_op(mem, moved, op, args, dst_ty, endian)
        }
        (
            CoreCallOp::IntToLeBytes { .. }
            | CoreCallOp::IntToBeBytes { .. }
            | CoreCallOp::IntToNeBytes { .. }
            | CoreCallOp::IntFromLeBytes { .. }
            | CoreCallOp::IntFromBeBytes { .. }
            | CoreCallOp::IntFromNeBytes { .. }
            | CoreCallOp::IntFrom { .. }
            | CoreCallOp::IntTryFrom { .. }
            | CoreCallOp::NumRotateLeft(_)
            | CoreCallOp::NumRotateRight(_)
            | CoreCallOp::NumSwapBytes(_)
            | CoreCallOp::MemSizeOf { .. }
            | CoreCallOp::OptionUnwrap { .. }
            | CoreCallOp::ResultUnwrap { .. }
            | CoreCallOp::PtrCast { .. },
            _,
        ) => values_v2::exec_value_op_v2(mem, op, args, dst_ty, endian),
        (
            CoreCallOp::NumIsMultipleOf(_)
            | CoreCallOp::NumNextMultipleOf(_)
            | CoreCallOp::NumDivCeil(_)
            | CoreCallOp::NumMidpoint(_)
            | CoreCallOp::NumCheckedShl(_)
            | CoreCallOp::NumSaturatingAdd(_)
            | CoreCallOp::NumSaturatingSub(_)
            | CoreCallOp::NumSaturatingMul(_)
            | CoreCallOp::NumWrappingShl(_)
            | CoreCallOp::NumWrappingShr(_)
            | CoreCallOp::NumLeadingZeros(_)
            | CoreCallOp::NumCountOnes(_)
            | CoreCallOp::NumTrailingZeros(_)
            | CoreCallOp::NumCountZeros(_)
            | CoreCallOp::NumReverseBits(_)
            | CoreCallOp::NumToLe(_)
            | CoreCallOp::NumFromLe(_)
            | CoreCallOp::NumToBe(_)
            | CoreCallOp::NumFromBe(_)
            | CoreCallOp::NumNextPowerOfTwo(_)
            | CoreCallOp::NumIsPowerOfTwo(_)
            | CoreCallOp::NumOverflowingAdd(_)
            | CoreCallOp::NumOverflowingSub(_)
            | CoreCallOp::NumOverflowingMul(_)
            | CoreCallOp::NonZeroGet(_)
            | CoreCallOp::NonZeroNew(_)
            | CoreCallOp::NonZeroNewUnchecked(_)
            | CoreCallOp::CmpMin(_)
            | CoreCallOp::CmpMax(_)
            | CoreCallOp::CmpClamp(_),
            _,
        ) => num_v2::exec_num_op_v2(op, args, dst_ty, endian),
        (
            CoreCallOp::ByteSliceCmp { .. }
            | CoreCallOp::OrderingTest { .. }
            | CoreCallOp::OrderingEq { .. }
            | CoreCallOp::SliceAsRefBytes
            | CoreCallOp::ArrayAsSlice
            | CoreCallOp::BorrowKey
            | CoreCallOp::RangeKeyBound { .. }
            | CoreCallOp::RangeFullBound
            | CoreCallOp::BoundAsRef
            | CoreCallOp::BoundMapBytes
            | CoreCallOp::VecIndexFull
            | CoreCallOp::StrToString
            | CoreCallOp::StringAsStr
            | CoreCallOp::CowAsBytes
            | CoreCallOp::CowClone
            | CoreCallOp::CowFromSlice
            | CoreCallOp::CowFromVec
            | CoreCallOp::CowIdentity
            | CoreCallOp::SliceToVecBytes
            | CoreCallOp::SliceToVecUsize
            | CoreCallOp::OptionVecAsDeref
            | CoreCallOp::OptionCloneVec
            | CoreCallOp::OptionMapToVec
            | CoreCallOp::VecIntoIter
            | CoreCallOp::VecIntoIterNext
            | CoreCallOp::VecIntoIterNextBack
            | CoreCallOp::VecIntoIterRev
            | CoreCallOp::SliceMap
            | CoreCallOp::IterChain
            | CoreCallOp::VecCollectOwned
            | CoreCallOp::ArcServiceRef
            | CoreCallOp::CowIntoOwned,
            _,
        ) => bytes_v2::exec_byte_op_v2(mem, moved, op, args, dst_ty, endian),
        (
            CoreCallOp::OptionExpect { .. }
            | CoreCallOp::OptionFallback { .. }
            | CoreCallOp::OptionOrRange
            | CoreCallOp::OptionBorrow { .. }
            | CoreCallOp::OptionEqWordRef
            | CoreCallOp::OptionGtWordRef
            | CoreCallOp::ResultMapSome
            | CoreCallOp::BoolThenSome
            | CoreCallOp::OptionIsSome { .. }
            | CoreCallOp::OptionIsNone { .. }
            | CoreCallOp::OptionTake { .. }
            | CoreCallOp::ResultIsOk { .. }
            | CoreCallOp::ResultIsErr { .. }
            | CoreCallOp::TryBranchOption { .. }
            | CoreCallOp::TryBranchResult { .. }
            | CoreCallOp::FromResidualOption { .. }
            | CoreCallOp::FromResidualResult { .. }
            | CoreCallOp::DefaultVal { .. },
            _,
        ) => options_v2::exec_option_op_v2(mem, moved, op, args, dst_ty, endian),
        (
            CoreCallOp::MemReplace { .. }
            | CoreCallOp::MemSwap { .. }
            | CoreCallOp::MemZeroed { .. }
            | CoreCallOp::MemSizeOfVal { .. }
            | CoreCallOp::MemAlignOfVal { .. }
            | CoreCallOp::StrAsBytes
            | CoreCallOp::ArrayEq { .. }
            | CoreCallOp::PartialEqNe { .. }
            | CoreCallOp::UnitPartialEq { .. }
            | CoreCallOp::RefIntPartialEq { .. }
            | CoreCallOp::RefIntOrdCmp { .. }
            | CoreCallOp::ScalarClone { .. }
            | CoreCallOp::ManuallyDropNew { .. }
            | CoreCallOp::ManuallyDropIntoInner { .. }
            | CoreCallOp::ManuallyDropDeref { .. }
            | CoreCallOp::MaybeUninitUninit { .. }
            | CoreCallOp::MaybeUninitNew { .. }
            | CoreCallOp::MaybeUninitZeroed { .. }
            | CoreCallOp::MaybeUninitWrite { .. }
            | CoreCallOp::MaybeUninitAssumeInit { .. }
            | CoreCallOp::MaybeUninitAssumeInitRead { .. }
            | CoreCallOp::MaybeUninitAssumeInitRef { .. }
            | CoreCallOp::MaybeUninitAssumeInitMut { .. }
            | CoreCallOp::UnsafeCellNew { .. }
            | CoreCallOp::UnsafeCellRawGet { .. }
            | CoreCallOp::UnsafeCellGetMut { .. }
            | CoreCallOp::UnsafeCellIntoInner { .. }
            | CoreCallOp::AtomicNew { .. }
            | CoreCallOp::AtomicGetMut { .. }
            | CoreCallOp::AtomicIntoInner { .. }
            | CoreCallOp::SpinLoop,
            _,
        ) => cells_v2::exec_cell_op_v2(mem, moved, op, args, dst_ty, endian),
        (
            CoreCallOp::PtrOffset { .. }
            | CoreCallOp::PtrSub { .. }
            | CoreCallOp::PtrWrappingOffset { .. }
            | CoreCallOp::PtrWrappingAdd { .. }
            | CoreCallOp::PtrWrappingSub { .. }
            | CoreCallOp::PtrByteOffset { .. }
            | CoreCallOp::PtrByteAdd { .. }
            | CoreCallOp::PtrByteSub { .. }
            | CoreCallOp::PtrWrappingByteOffset { .. }
            | CoreCallOp::PtrWrappingByteAdd { .. }
            | CoreCallOp::PtrWrappingByteSub { .. }
            | CoreCallOp::PtrNull { .. }
            | CoreCallOp::PtrSliceFromRawParts { .. }
            | CoreCallOp::PtrRead { .. }
            | CoreCallOp::PtrWrite { .. }
            | CoreCallOp::PtrCopy { .. }
            | CoreCallOp::PtrCopyFrom { .. }
            | CoreCallOp::PtrSwap { .. }
            | CoreCallOp::NonNullNewUnchecked { .. },
            _,
        ) => pointers_v2::exec_pointer_op_v2(mem, moved, op, args, dst_ty, endian),
        (
            CoreCallOp::VecNew { .. }
            | CoreCallOp::VecWithCapacity { .. }
            | CoreCallOp::VecLen
            | CoreCallOp::VecIsEmpty
            | CoreCallOp::VecClearWord
            | CoreCallOp::VecTakeWord
            | CoreCallOp::VecPop
            | CoreCallOp::VecPush
            | CoreCallOp::VecPushPath
            | CoreCallOp::VecResize
            | CoreCallOp::VecExtendMove
            | CoreCallOp::DequeLen
            | CoreCallOp::DequeReserve
            | CoreCallOp::DequePushFront
            | CoreCallOp::DequeExtend
            | CoreCallOp::VecExtendFromSlice
            | CoreCallOp::VecIndex
            | CoreCallOp::VecIndexRange
            | CoreCallOp::VecIndexMut
            | CoreCallOp::VecDeref
            | CoreCallOp::VecDerefMut
            | CoreCallOp::VecReserve
            | CoreCallOp::BoxFromVec
            | CoreCallOp::BoxDeref
            | CoreCallOp::BoxDerefMut
            | CoreCallOp::BoxClone
            | CoreCallOp::BoxNew { .. },
            _,
        ) => heap_v2::exec_heap_op_v2(mem, moved, op, args, dst_ty, endian),
        (CoreCallOp::FmtWriteStr, _) => {
            cells_v2::exec_fmt_write_str(mem, args, dst_ty, endian).map(CoreCallValue::Returned)
        }
        (CoreCallOp::NeonDetect, _) => {
            Err(FaultDetail::unsupported("a NEON detector call has no modeled answer"))
        }
        // The load and store are unaligned ones through the cast pointer, as
        // in `Trusted.MirSemantics.neonPtrCastV2`.
        (CoreCallOp::NeonLd1 { ty }, [ptr]) => {
            let read =
                CoreCallOp::PtrReadUnaligned { mutability: Mutability::Shared, ty: ty.clone() };
            let args = [simd_v2::neon_ptr_cast(Mutability::Shared, ty, ptr)?];
            exec_core_call_op(mem, moved, body, &read, &args, dst_ty, config)
        }
        (CoreCallOp::NeonSt1 { ty }, [ptr, val]) => {
            let write = CoreCallOp::PtrWriteUnaligned { ty: ty.clone() };
            let args = [simd_v2::neon_ptr_cast(Mutability::Mut, ty, ptr)?, val.clone()];
            exec_core_call_op(mem, moved, body, &write, &args, dst_ty, config)
        }
        (CoreCallOp::X86 { op }, _) => x86_ops_v2::exec_x86_op_v2(mem, moved, op, args, dst_ty),
        // Keep register dispatch and the target check on the same list.
        _ if admission_v2::is_neon_core_call(op) => simd_v2::exec_neon(op, args, dst_ty, endian),
        (
            CoreCallOp::SimdSplat { .. }
            | CoreCallOp::SimdAdd { .. }
            | CoreCallOp::SimdSub { .. }
            | CoreCallOp::SimdMul { .. }
            | CoreCallOp::SimdAnd { .. }
            | CoreCallOp::SimdOr { .. }
            | CoreCallOp::SimdXor { .. }
            | CoreCallOp::SimdDiv { .. }
            | CoreCallOp::SimdRem { .. }
            | CoreCallOp::SimdShl { .. }
            | CoreCallOp::SimdShr { .. }
            | CoreCallOp::SimdEq { .. }
            | CoreCallOp::SimdNe { .. }
            | CoreCallOp::SimdLt { .. }
            | CoreCallOp::SimdLe { .. }
            | CoreCallOp::SimdGt { .. }
            | CoreCallOp::SimdGe { .. }
            | CoreCallOp::SimdFromArray { .. }
            | CoreCallOp::SimdToArray { .. }
            | CoreCallOp::X86Set1Epi32 { .. }
            | CoreCallOp::X86SetEpi64 { .. }
            | CoreCallOp::X86MulEpu32 { .. }
            | CoreCallOp::X86ShuffleEpi32 { .. }
            | CoreCallOp::X86SrliEpi64 { .. }
            | CoreCallOp::X86SlliEpi64 { .. },
            _,
        ) => simd_v2::exec_simd_op_v2(op, args, dst_ty),
        (
            CoreCallOp::SliceLen,
            [(Ty::Ref { mutability, pointee }, val @ Val::SlicePtr { len, .. })],
        ) if matches!(pointee.as_ref(), Ty::Slice { .. }) => {
            if !dst_ty.is_usize() {
                return Err(FaultDetail::unsupported("SliceLen destination must be usize"));
            }
            ref_valid_in_mem(mem, endian, *mutability, pointee, val)
                .map_err(downgrade_conservative_ref_check)?;
            Ok(CoreCallValue::Returned(Val::usize_val(*len)))
        }
        (CoreCallOp::SliceLen, [(Ty::RawPtr { pointee, .. }, Val::SlicePtr { len, .. })]) if matches!(pointee.as_ref(), Ty::Slice { elem } if is_supported_pointee_v2(elem)) =>
        {
            if !dst_ty.is_usize() {
                return Err(FaultDetail::unsupported("SliceLen destination must be usize"));
            }
            Ok(CoreCallValue::Returned(Val::usize_val(*len)))
        }
        (
            CoreCallOp::PtrAdd { mutability, pointee },
            [
                (Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }, Val::Ptr(p)),
                (count_ty, Val::Scalar(count_sv)),
            ],
        ) if count_ty.is_usize() => {
            let expected_dst =
                Ty::RawPtr { mutability: *mutability, pointee: Box::new(pointee.clone()) };
            if arg_mut != mutability
                || !arg_pt.structural_eq(pointee)
                || !dst_ty.structural_eq(&expected_dst)
                || pointee.is_unsized()
            {
                return Err(FaultDetail::unsupported(
                    "PtrAdd argument or destination type mismatch",
                ));
            }
            let Some(lay) = layout_of_ty(pointee, true) else {
                return Err(FaultDetail::unsupported("PtrAdd pointee has no Profile v2 layout"));
            };
            let count = count_sv.truncated_bits() as u64;
            ptr_add_in_mem(mem, lay.size, *p, count)
                .map(|ptr| CoreCallValue::Returned(Val::Ptr(ptr)))
        }
        (
            CoreCallOp::PtrIsNull { mutability, pointee },
            [(Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }, arg_v)],
        ) => {
            if arg_mut != mutability
                || !arg_pt.structural_eq(pointee)
                || *dst_ty != Ty::Bool
                || !is_supported_v2_local_ty(&Ty::RawPtr {
                    mutability: *mutability,
                    pointee: Box::new(pointee.clone()),
                })
            {
                return Err(FaultDetail::unsupported(
                    "PtrIsNull argument or destination type mismatch",
                ));
            }
            let ptr = match (pointee.is_unsized(), arg_v) {
                (false, Val::Ptr(p)) => *p,
                (true, Val::SlicePtr { ptr, .. }) if matches!(pointee, Ty::Slice { .. }) => *ptr,
                _ => {
                    return Err(FaultDetail::unsupported(
                        "PtrIsNull argument value shape mismatch",
                    ));
                }
            };
            if ptr.width != IntWidth::Isize {
                return Err(FaultDetail::unsupported("PtrIsNull pointer width must be isize"));
            }
            match ptr.alloc_id {
                None => Ok(CoreCallValue::Returned(Val::Bool(ptr.offset_bytes == 0))),
                Some(aid) => {
                    let Some(alloc_len) = mem.alloc_byte_len(aid) else {
                        return Err(FaultDetail::unsupported(
                            "PtrIsNull on unknown allocation cannot be determined statically",
                        ));
                    };
                    if ptr.offset_bytes <= alloc_len {
                        Ok(CoreCallValue::Returned(Val::Bool(false)))
                    } else {
                        Err(FaultDetail::unsupported(
                            "PtrIsNull on out-of-bounds provenance pointer cannot be determined \
                             statically",
                        ))
                    }
                }
            }
        }
        (
            CoreCallOp::PtrIsAligned { mutability, pointee },
            [(Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }, Val::Ptr(p))],
        ) => {
            if arg_mut != mutability
                || !arg_pt.structural_eq(pointee)
                || *dst_ty != Ty::Bool
                || pointee.is_unsized()
                || pointee.as_overflow_pair().is_some()
                || !is_supported_pointee_v2(pointee)
                || p.width != IntWidth::Isize
            {
                return Err(FaultDetail::unsupported(
                    "PtrIsAligned argument or destination type mismatch",
                ));
            }
            let Some(lay) = layout_of_ty(pointee, true) else {
                return Err(FaultDetail::unsupported(
                    "PtrIsAligned pointee has no Profile v2 layout",
                ));
            };
            if lay.align_log2 == 0 {
                return Ok(CoreCallValue::Returned(Val::Bool(true)));
            }
            let align = 1u64 << lay.align_log2;
            match p.alloc_id {
                None => Ok(CoreCallValue::Returned(Val::Bool(p.offset_bytes % align == 0))),
                Some(aid) => {
                    let Some(alloc) = mem.find(aid) else {
                        return Err(FaultDetail::unsupported(
                            "PtrIsAligned on unknown allocation cannot be determined statically",
                        ));
                    };
                    if alloc.align_log2 < lay.align_log2 {
                        return Err(FaultDetail::unsupported(
                            "PtrIsAligned allocation alignment bound is smaller than pointee alignment",
                        ));
                    }
                    Ok(CoreCallValue::Returned(Val::Bool(p.offset_bytes % align == 0)))
                }
            }
        }
        // `execPtrAlignOffsetOutcome`. The model knows the address only up to
        // the alignment of the allocation, so the call may give any offset
        // that fits it or `usize::MAX`. The evaluator follows the choice 0.
        (
            CoreCallOp::PtrAlignOffset { mutability, pointee },
            [(Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }, Val::Ptr(p)), (align_ty, Val::Scalar(align))],
        ) => {
            let word = Ty::Int(IntTy::USIZE);
            if arg_mut != mutability
                || !arg_pt.structural_eq(pointee)
                || *align_ty != word
                || *dst_ty != word
                || pointee.is_unsized()
                || pointee.as_overflow_pair().is_some()
                || !is_supported_pointee_v2(pointee)
                || p.width != IntWidth::Isize
            {
                return Err(FaultDetail::unsupported(
                    "PtrAlignOffset argument or destination type mismatch",
                ));
            }
            if layout_of_ty(pointee, true).is_none() {
                return Err(FaultDetail::unsupported(
                    "PtrAlignOffset pointee has no Profile v2 layout",
                ));
            }
            let align = align.bits as u64;
            if !align.is_power_of_two() {
                return Ok(CoreCallValue::Panicked(
                    "align_offset: align is not a power-of-two",
                ));
            }
            let known = match p.alloc_id {
                None => align,
                Some(aid) => {
                    mem.find(aid).map_or(1, |alloc| align.min(1 << alloc.align_log2.min(63)))
                }
            };
            let offset = if p.offset_bytes % known == 0 { 0 } else { u64::MAX };
            Ok(CoreCallValue::Returned(Val::usize_val(offset)))
        }
        (
            CoreCallOp::PtrReadUnaligned { mutability, ty },
            [(Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }, Val::Ptr(p))],
        ) => {
            if arg_mut != mutability
                || !arg_pt.structural_eq(ty)
                || !dst_ty.structural_eq(ty)
                || ty.is_unsized()
                || ty.as_overflow_pair().is_some()
                || !is_supported_pointee_v2(ty)
                || p.width != IntWidth::Isize
            {
                return Err(FaultDetail::unsupported(
                    "PtrReadUnaligned argument or destination type mismatch",
                ));
            }
            let Some(lay) = layout_of_ty(ty, true) else {
                return Err(FaultDetail::unsupported(
                    "PtrReadUnaligned pointee has no Profile v2 layout",
                ));
            };
            let bytes = match p.alloc_id {
                None => {
                    if p.offset_bytes == 0 {
                        let class = if lay.size == 0 {
                            UbClass::ZstNullRawPtrDeref
                        } else {
                            UbClass::NullOrNoProvPtrAccess
                        };
                        return Err(FaultDetail::undefined_classified(
                            class,
                            "read_unaligned through null pointer",
                        ));
                    }
                    if lay.size != 0 {
                        return Err(FaultDetail::undefined_classified(
                            UbClass::NullOrNoProvPtrAccess,
                            "non-ZST read_unaligned through provenance-free pointer",
                        ));
                    }
                    Vec::new()
                }
                Some(aid) => {
                    if lay.size == 0 {
                        let Some(alloc_len) = mem.alloc_byte_len(aid) else {
                            return Err(FaultDetail::unsupported(
                                "PtrReadUnaligned ZST on unknown allocation cannot be determined \
                                 statically",
                            ));
                        };
                        if p.offset_bytes > alloc_len {
                            return Err(FaultDetail::unsupported(
                                "PtrReadUnaligned ZST on out-of-bounds provenance pointer cannot \
                                 be determined statically",
                            ));
                        }
                    }
                    mem.read_bytes(MemPlace { alloc_id: aid, offset: p.offset_bytes }, lay.size, 0)?
                }
            };
            // The one provenance strip that Lean admits: a read of an integer
            // or of integer lanes in a body that accesses a single array
            // (`integerArrayRead` of `ptrReadUnaligned`, `arrayBody` of
            // `neonLd1`).
            let strips_provenance = || {
                *mutability == Mutability::Shared
                    && (matches!(ty, Ty::Int(_)) || simd_int_elem(ty).is_some())
                    && single_array_access_v2(body)
            };
            if bytes.iter().any(|b| matches!(b, AllocByte::Init { prov: Some(_), .. }))
                && !strips_provenance()
            {
                return Err(FaultDetail::unsupported(
                    "PtrReadUnaligned cannot read provenance-bearing pointer bytes as a \
                     non-pointer value under CTFE OFFSET_IS_ADDR = false",
                ));
            }
            match decode_val(endian, ty, &bytes, true)? {
                Some(v) => Ok(CoreCallValue::Returned(v)),
                None => {
                    let class = match p.alloc_id {
                        Some(aid) if lay.size > 0 => moved.as_view().uninit_deref(
                            MemPlace { alloc_id: aid, offset: p.offset_bytes },
                            lay.size,
                        ),
                        _ => UbClass::InvalidMemoryValue,
                    };
                    Err(FaultDetail::undefined_classified(
                        class,
                        "read_unaligned from uninitialized or invalid bytes",
                    ))
                }
            }
        }
        (
            CoreCallOp::PtrWriteUnaligned { ty },
            [
                (Ty::RawPtr { mutability: Mutability::Mut, pointee: arg_pt }, Val::Ptr(p)),
                (val_ty, val),
            ],
        ) => {
            if !arg_pt.structural_eq(ty)
                || !val_ty.structural_eq(ty)
                || *dst_ty != Ty::Unit
                || ty.is_unsized()
                || ty.as_overflow_pair().is_some()
                || !is_supported_pointee_v2(ty)
                || p.width != IntWidth::Isize
                || !check_val(val, ty, true)
            {
                return Err(FaultDetail::unsupported(
                    "PtrWriteUnaligned argument or destination type mismatch",
                ));
            }
            let Some(lay) = layout_of_ty(ty, true) else {
                return Err(FaultDetail::unsupported(
                    "PtrWriteUnaligned pointee has no Profile v2 layout",
                ));
            };
            let bytes = encode_val(endian, ty, val, true)?;
            match p.alloc_id {
                None => {
                    if p.offset_bytes == 0 {
                        let class = if lay.size == 0 {
                            UbClass::ZstNullRawPtrDeref
                        } else {
                            UbClass::NullOrNoProvPtrAccess
                        };
                        return Err(FaultDetail::undefined_classified(
                            class,
                            "write_unaligned through null pointer",
                        ));
                    }
                    if lay.size != 0 {
                        return Err(FaultDetail::undefined_classified(
                            UbClass::NullOrNoProvPtrAccess,
                            "non-ZST write_unaligned through provenance-free pointer",
                        ));
                    }
                }
                Some(aid) => {
                    if lay.size == 0 {
                        let Some(alloc_len) = mem.alloc_byte_len(aid) else {
                            return Err(FaultDetail::unsupported(
                                "PtrWriteUnaligned ZST on unknown allocation cannot be determined \
                                 statically",
                            ));
                        };
                        if p.offset_bytes > alloc_len {
                            return Err(FaultDetail::unsupported(
                                "PtrWriteUnaligned ZST on out-of-bounds provenance pointer cannot \
                                 be determined statically",
                            ));
                        }
                    }
                    let place = MemPlace { alloc_id: aid, offset: p.offset_bytes };
                    mem.write_bytes(place, 0, &bytes)?;
                    moved.clear_bytes_span(place, bytes.len() as u64);
                }
            }
            Ok(CoreCallValue::Returned(Val::Unit))
        }
        (
            CoreCallOp::PtrCopyNonoverlapping { src_mutability, elem },
            [
                (Ty::RawPtr { mutability: s_mut, pointee: s_pt }, Val::Ptr(src_ptr)),
                (Ty::RawPtr { mutability: Mutability::Mut, pointee: d_pt }, Val::Ptr(dst_ptr)),
                (count_ty, Val::Scalar(count_sv)),
            ],
        ) if count_ty.is_usize() => {
            if s_mut != src_mutability
                || !s_pt.structural_eq(elem)
                || !d_pt.structural_eq(elem)
                || *dst_ty != Ty::Unit
                || count_sv.width != IntWidth::Isize
                || count_sv.signed
                || !count_sv.wf()
            {
                return Err(FaultDetail::unsupported(
                    "PtrCopyNonoverlapping argument or destination type mismatch",
                ));
            }
            exec_ptr_copy_nonoverlapping(
                mem,
                moved,
                elem,
                *src_ptr,
                *dst_ptr,
                count_sv.truncated_bits() as u64,
            )?;
            Ok(CoreCallValue::Returned(Val::Unit))
        }
        (
            CoreCallOp::PtrCopyFromNonoverlapping { elem },
            [
                (Ty::RawPtr { mutability: Mutability::Mut, pointee: d_pt }, Val::Ptr(dst_ptr)),
                (Ty::RawPtr { mutability: Mutability::Shared, pointee: s_pt }, Val::Ptr(src_ptr)),
                (count_ty, Val::Scalar(count_sv)),
            ],
        ) if count_ty.is_usize() => {
            if !d_pt.structural_eq(elem)
                || !s_pt.structural_eq(elem)
                || *dst_ty != Ty::Unit
                || count_sv.width != IntWidth::Isize
                || count_sv.signed
                || !count_sv.wf()
            {
                return Err(FaultDetail::unsupported(
                    "PtrCopyFromNonoverlapping argument or destination type mismatch",
                ));
            }
            exec_ptr_copy_nonoverlapping(
                mem,
                moved,
                elem,
                *src_ptr,
                *dst_ptr,
                count_sv.truncated_bits() as u64,
            )?;
            Ok(CoreCallValue::Returned(Val::Unit))
        }
        (CoreCallOp::UsizeUncheckedSub, [(l_ty, Val::Scalar(l_sv)), (r_ty, Val::Scalar(r_sv))])
            if l_ty.is_usize() && r_ty.is_usize() =>
        {
            if !dst_ty.is_usize() {
                return Err(FaultDetail::unsupported(
                    "UsizeUncheckedSub destination must be usize",
                ));
            }
            let l = l_sv.truncated_bits() as u64;
            let r = r_sv.truncated_bits() as u64;
            if r > l {
                Err(FaultDetail::undefined_classified(
                    UbClass::UncheckedArithOverflow,
                    "usize::unchecked_sub underflow",
                ))
            } else {
                Ok(CoreCallValue::Returned(Val::usize_val(l - r)))
            }
        }
        (
            CoreCallOp::NumCheckedAdd(ity)
            | CoreCallOp::NumCheckedSub(ity)
            | CoreCallOp::NumCheckedMul(ity),
            [(Ty::Int(l_ity), l_val @ Val::Scalar(_)), (Ty::Int(r_ity), r_val @ Val::Scalar(_))],
        ) => {
            let expected = Ty::Option { elem: Box::new(Ty::Int(*ity)) };
            if l_ity != ity || r_ity != ity || !dst_ty.structural_eq(&expected) {
                return Err(FaultDetail::unsupported(
                    "checked arithmetic argument or destination type mismatch",
                ));
            }
            // `execCheckedArith`: the overflowing result decides `None`.
            let op = match op {
                CoreCallOp::NumCheckedAdd(_) => BinOp::AddWithOverflow,
                CoreCallOp::NumCheckedSub(_) => BinOp::SubWithOverflow,
                _ => BinOp::MulWithOverflow,
            };
            match eval_bin_op(op, l_val, r_val)? {
                Val::Tuple(pair) => match pair.as_slice() {
                    [_, Val::Bool(true)] => Ok(CoreCallValue::Returned(Val::OptionVal(None))),
                    [res @ Val::Scalar(_), Val::Bool(false)] => {
                        Ok(CoreCallValue::Returned(Val::OptionVal(Some(Box::new(res.clone())))))
                    }
                    _ => Err(FaultDetail::unsupported("malformed overflow pair")),
                },
                _ => Err(FaultDetail::unsupported("malformed overflow pair")),
            }
        }
        (
            CoreCallOp::CellNew { .. }
            | CoreCallOp::CellAsPtr { .. }
            | CoreCallOp::CellGet { .. }
            | CoreCallOp::CellSet { .. }
            | CoreCallOp::CellReplace { .. }
            | CoreCallOp::CellGetMut { .. }
            | CoreCallOp::CellIntoInner { .. },
            _,
        ) => Err(FaultDetail::unsupported("`Cell` operations belong to Profile v3")),
        (CoreCallOp::ArcAsBytes | CoreCallOp::ArcCloneBytes, _) => {
            Err(FaultDetail::unsupported(TREE_BORROWS_ONLY_MSG))
        }
        (
            CoreCallOp::AtomicLoad { .. }
            | CoreCallOp::AtomicStore { .. }
            | CoreCallOp::AtomicSwap { .. }
            | CoreCallOp::AtomicCompareExchange { .. }
            | CoreCallOp::AtomicCompareExchangeWeak { .. }
            | CoreCallOp::AtomicFetchAdd { .. }
            | CoreCallOp::AtomicFetchSub { .. }
            | CoreCallOp::AtomicFetchAnd { .. }
            | CoreCallOp::AtomicFetchOr { .. }
            | CoreCallOp::AtomicFetchXor { .. }
            | CoreCallOp::AtomicFetchMax { .. }
            | CoreCallOp::AtomicFetchMin { .. }
            | CoreCallOp::AtomicFence
            | CoreCallOp::AtomicCompilerFence,
            _,
        ) => {
            Err(FaultDetail::unsupported("ordered atomic accesses belong to the concurrent model"))
        }
        // Admission refuses a body with both kinds of pointers, except the
        // closed one of `single_array_access_v2`.
        (
            CoreCallOp::MaybeUninitAsPtr { .. }
            | CoreCallOp::MaybeUninitAsMutPtr { .. }
            | CoreCallOp::UnsafeCellGet { .. }
            | CoreCallOp::AtomicAsPtr { .. }
            | CoreCallOp::SliceFromRawParts { .. }
            | CoreCallOp::SliceFromRawPartsMut { .. }
            | CoreCallOp::VecAsPtr { .. },
            _,
        ) => Err(FaultDetail::unsupported("references and raw pointers mix only in Profile v3")),
        _ => Err(FaultDetail::unsupported(format!(
            "no rule for {op:?} with these argument and result types"
        ))),
    }
}

/// Mirrors `Trusted.MirSemantics.checkZeroByteCopyPtr`: checks alignment for
/// provenance-free pointers (accepting null when the copied byte count is zero,
/// matching upstream `core::ptr::copy_nonoverlapping` at
/// `library/core/src/ptr/mod.rs:457-461,530-545`), and fails closed with
/// `Unsupported` on unknown/out-of-bounds provenance pointers.
fn check_zero_byte_copy_ptr(
    mem: &mut MemoryState,
    is_mut: bool,
    align_log2: u32,
    ptr: PtrVal,
) -> Result<(), FaultDetail> {
    match ptr.alloc_id {
        None => {
            if !offset_is_aligned(ptr.offset_bytes, align_log2) {
                return Err(FaultDetail::undefined_classified(
                    UbClass::MisalignedMemoryAccess,
                    "misaligned provenance-free pointer in zero-byte copy_nonoverlapping",
                ));
            }
            Ok(())
        }
        Some(aid) => {
            let Some(alloc_len) = mem.alloc_byte_len(aid) else {
                return Err(FaultDetail::unsupported(
                    "zero-byte copy_nonoverlapping on unknown allocation cannot be determined \
                     statically",
                ));
            };
            if ptr.offset_bytes > alloc_len {
                return Err(FaultDetail::unsupported(
                    "zero-byte copy_nonoverlapping on out-of-bounds provenance pointer cannot be \
                     determined statically",
                ));
            }
            let place = MemPlace { alloc_id: aid, offset: ptr.offset_bytes };
            if is_mut {
                mem.write_bytes(place, align_log2, &[])
            } else {
                mem.read_bytes(place, 0, align_log2).map(|_| ())
            }
        }
    }
}

fn exec_ptr_copy_nonoverlapping(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    elem: &Ty,
    src_ptr: PtrVal,
    dst_ptr: PtrVal,
    count: u64,
) -> Result<(), FaultDetail> {
    exec_ptr_copy(mem, moved, elem, src_ptr, dst_ptr, count, false)
}

// Both memory and move marks are snapshotted before writing. Only the
// safe copy_within adapter may request an overlapping transfer.
fn exec_ptr_copy(
    mem: &mut MemoryState,
    moved: &mut MoveTracker<'_>,
    elem: &Ty,
    src_ptr: PtrVal,
    dst_ptr: PtrVal,
    count: u64,
    overlap_allowed: bool,
) -> Result<(), FaultDetail> {
    if elem.is_unsized()
        || elem.as_overflow_pair().is_some()
        || !is_supported_pointee_v2(elem)
        || src_ptr.width != IntWidth::Isize
        || dst_ptr.width != IntWidth::Isize
    {
        return Err(FaultDetail::unsupported(
            "copy_nonoverlapping element type or pointer width mismatch",
        ));
    }
    let Some(lay) = layout_of_ty(elem, true) else {
        return Err(FaultDetail::unsupported(
            "copy_nonoverlapping element has no Profile v2 layout",
        ));
    };
    let total_bytes = u128::from(count) * u128::from(lay.size);
    if total_bytes >= u128::from(TargetLayout::current().isize_max_bytes()) {
        return Err(FaultDetail::undefined_classified(
            UbClass::OutOfBoundsMemoryAccess,
            "copy_nonoverlapping byte length exceeds isize::MAX",
        ));
    }
    let total_u64 = total_bytes as u64;
    if total_u64 == 0 {
        check_zero_byte_copy_ptr(mem, false, lay.align_log2, src_ptr)?;
        check_zero_byte_copy_ptr(mem, true, lay.align_log2, dst_ptr)?;
        return Ok(());
    }
    let (Some(s_aid), Some(d_aid)) = (src_ptr.alloc_id, dst_ptr.alloc_id) else {
        return Err(FaultDetail::undefined_classified(
            UbClass::NullOrNoProvPtrAccess,
            "provenance-free pointer in non-zero copy_nonoverlapping",
        ));
    };
    let s_off = src_ptr.offset_bytes;
    let d_off = dst_ptr.offset_bytes;
    let s_off_u128 = u128::from(s_off);
    let d_off_u128 = u128::from(d_off);
    let total_u128 = u128::from(total_u64);
    if !overlap_allowed
        && s_aid == d_aid
        && !(s_off_u128 + total_u128 <= d_off_u128 || d_off_u128 + total_u128 <= s_off_u128)
    {
        return Err(FaultDetail::undefined_classified(
            UbClass::OverlappingMemoryCopy,
            "copy_nonoverlapping source and destination ranges overlap",
        ));
    }
    let src_place = MemPlace { alloc_id: s_aid, offset: s_off };
    let dst_place = MemPlace { alloc_id: d_aid, offset: d_off };
    let bytes = mem.read_bytes(src_place, total_u64, lay.align_log2)?;
    if bytes.iter().any(|b| matches!(b, AllocByte::Init { prov: Some(_), .. })) {
        return Err(FaultDetail::unsupported(
            "copy_nonoverlapping cannot copy provenance-bearing bytes",
        ));
    }
    mem.write_bytes(dst_place, lay.align_log2, &bytes)?;
    moved.copy_bytes_span(src_place, dst_place, total_u64);
    Ok(())
}

// =============================================================================
// Shared Discriminant & SwitchInt Helpers
// =============================================================================

/// Discriminant of a Profile v2 enum value of type `src_ty`, or the
/// `Undefined` fault for reading an uninitialized one.
fn discriminant_of_val_v2(
    src_ty: &Ty,
    dst_ty: &Ty,
    val: Option<&Val>,
    uninit_class: Option<UbClass>,
) -> Result<Val, FaultDetail> {
    let discr = match src_ty {
        Ty::Enum(ety) => Some(IntTy { width: ety.discr_width, signed: ety.discr_signed }),
        Ty::Ordering => Some(IntTy { width: IntWidth::I8, signed: true }),
        _ => None,
    };
    if discr.is_some_and(|discr| !dst_ty.structural_eq(&Ty::Int(discr))) {
        return Err(FaultDetail::unsupported("Discriminant destination type mismatch"));
    }
    let Some(val) = val else {
        return Err(FaultDetail::undefined_classified(
            uninit_class.unwrap_or(UbClass::UninitMemoryRead),
            "Discriminant read on uninitialized enum",
        ));
    };
    match (src_ty, val) {
        (Ty::Enum(ety), _) => eval_discriminant_of_val(ety, Some(val), UbClass::UninitMemoryRead),
        (Ty::Ordering, _) => {
            eval_ordering_discriminant_of_val(Some(val), UbClass::UninitMemoryRead)
        }
        (_, Val::OptionVal(payload)) => {
            variant_discriminant_v2(src_ty, dst_ty, usize::from(payload.is_some()))
        }
        (_, Val::AdtVal { variant, .. }) => variant_discriminant_v2(src_ty, dst_ty, *variant),
        _ => Err(FaultDetail::unsupported("mismatched enum value in Discriminant")),
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_discriminant_rvalue(
    body_locals: &[Ty],
    locals: &[LocalSlot],
    moved: MoveView<'_>,
    mem: &MemoryState,
    local: u32,
    projection: &[ProjectionElem],
    dst_ty: &Ty,
    endian: TargetEndian,
    enable_profile_v2: bool,
) -> Result<Val, FaultDetail> {
    let idx = local as usize;
    let (Some(src_ty), Some(slot)) = (body_locals.get(idx), locals.get(idx)) else {
        return Err(FaultDetail::unsupported("Discriminant local out of bounds"));
    };
    let (opt_val, class) = match slot {
        LocalSlot::Dead => {
            return Err(FaultDetail::undefined_classified(
                UbClass::DeadLocalAccess,
                "Discriminant read on dead local",
            ));
        }
        LocalSlot::Immediate { val } => {
            if !projection.is_empty() {
                return Err(FaultDetail::unsupported(
                    "projected Discriminant rvalue is unsupported",
                ));
            }
            (val.clone(), moved.uninit_local(local))
        }
        LocalSlot::PartialTuple { .. } => {
            return Err(FaultDetail::unsupported(
                "Discriminant read on partially moved tuple is unsupported",
            ));
        }
        LocalSlot::MovedEnum { variant } => {
            return variant_discriminant_v2(src_ty, dst_ty, *variant as usize);
        }
        LocalSlot::Indirect { place } => {
            if !projection.is_empty() {
                return Err(FaultDetail::unsupported(
                    "projected Discriminant rvalue is unsupported",
                ));
            }
            let class = moved.uninit_indirect_local(local, *place, src_ty, enable_profile_v2);
            if enable_profile_v2 {
                return mem_discriminant_v2(mem, endian, src_ty, dst_ty, *place, class);
            }
            if !matches!(src_ty, Ty::Enum(_) | Ty::Ordering) {
                return Err(FaultDetail::unsupported(
                    "Discriminant rvalue requires fieldless enum or Ordering local",
                ));
            }
            (load_indirect(mem, endian, src_ty, *place, enable_profile_v2)?, class)
        }
    };
    match src_ty {
        Ty::Enum(ety) => eval_discriminant_of_val(ety, opt_val.as_ref(), class),
        Ty::Ordering => eval_ordering_discriminant_of_val(opt_val.as_ref(), class),
        Ty::Option { .. } | Ty::AdtEnum(_) | Ty::RecAdt { .. } if enable_profile_v2 => {
            discriminant_of_val_v2(src_ty, dst_ty, opt_val.as_ref(), Some(class))
        }
        _ => Err(FaultDetail::unsupported(
            "Discriminant rvalue requires fieldless enum or Ordering local",
        )),
    }
}

fn eval_discriminant_of_val(
    ety: &crate::ir::EnumTy,
    opt_val: Option<&Val>,
    uninit_cls: UbClass,
) -> Result<Val, FaultDetail> {
    if !enum_admitted(ety) {
        return Err(FaultDetail::unsupported("unadmitted enum type in Discriminant"));
    }
    match (&ety.tag_repr, opt_val) {
        (crate::ir::EnumTagRepr::ZeroSized, None) => {
            let Some(&disc) = ety.discriminants.first() else {
                return Err(FaultDetail::unsupported("empty ZST enum discriminants"));
            };
            Ok(Val::Scalar(ScalarVal::new(ety.discr_width, ety.discr_signed, disc)))
        }
        (crate::ir::EnumTagRepr::ZeroSized, Some(Val::EnumVal { ty: ety2, variant }))
            if ety == ety2 && *variant == 0 =>
        {
            let Some(&disc) = ety.discriminants.first() else {
                return Err(FaultDetail::unsupported("empty ZST enum discriminants"));
            };
            Ok(Val::Scalar(ScalarVal::new(ety.discr_width, ety.discr_signed, disc)))
        }
        (crate::ir::EnumTagRepr::Scalar(_), None) => Err(FaultDetail::undefined_classified(
            uninit_cls,
            "Discriminant read on uninitialized scalar-tagged enum",
        )),
        (crate::ir::EnumTagRepr::Scalar(_), Some(Val::EnumVal { ty: ety2, variant }))
            if ety == ety2 =>
        {
            let Some(&disc) = ety.discriminants.get(*variant) else {
                return Err(FaultDetail::unsupported("enum variant index out of bounds"));
            };
            Ok(Val::Scalar(ScalarVal::new(ety.discr_width, ety.discr_signed, disc)))
        }
        _ => Err(FaultDetail::unsupported("mismatched enum value in Discriminant")),
    }
}

fn eval_ordering_discriminant_of_val(
    opt_val: Option<&Val>,
    uninit_cls: UbClass,
) -> Result<Val, FaultDetail> {
    match opt_val {
        None => Err(FaultDetail::undefined_classified(
            uninit_cls,
            "Discriminant read on uninitialized Ordering",
        )),
        Some(Val::Ordering(ord)) => {
            Ok(Val::Scalar(ScalarVal::new(IntWidth::I8, true, ord.tag_bits())))
        }
        Some(_) => Err(FaultDetail::unsupported("non-Ordering value in Ordering Discriminant")),
    }
}

fn eval_switch_target(
    discr_val: &Val,
    otherwise: u32,
    targets: &[(u128, u32)],
) -> Result<u32, FaultDetail> {
    match discr_val {
        Val::Scalar(sv) => eval_scalar_switch(sv.width, sv.bits, otherwise, targets),
        Val::Bool(b) => eval_bool_switch(*b, otherwise, targets),
        Val::Char(c) => eval_char_switch(*c, otherwise, targets),
        _ => {
            if targets.is_empty() {
                Ok(otherwise)
            } else {
                Err(FaultDetail::unsupported("non-empty SwitchInt targets on non-scalar primitive"))
            }
        }
    }
}

fn eval_scalar_switch(
    w: IntWidth,
    discr_bits: u128,
    otherwise: u32,
    targets: &[(u128, u32)],
) -> Result<u32, FaultDetail> {
    let mask = w.mask();
    let truncated_discr = discr_bits & mask;
    for &(case_bits, target) in targets {
        if (case_bits & mask) != case_bits {
            return Err(FaultDetail::unsupported("SwitchInt case value exceeds operand width"));
        }
        if truncated_discr == case_bits {
            return Ok(target);
        }
    }
    Ok(otherwise)
}

fn eval_bool_switch(
    discr: bool,
    otherwise: u32,
    targets: &[(u128, u32)],
) -> Result<u32, FaultDetail> {
    for &(case_bits, target) in targets {
        if case_bits > 255 {
            return Err(FaultDetail::unsupported("bool SwitchInt case value exceeds 8 bits"));
        }
        if case_bits == 0 {
            if !discr {
                return Ok(target);
            }
        } else if case_bits == 1 {
            if discr {
                return Ok(target);
            }
        } else {
            return Err(FaultDetail::undefined_classified(
                UbClass::SyntheticInvalidConstOrSwitch,
                "invalid boolean bit pattern in SwitchInt case",
            ));
        }
    }
    Ok(otherwise)
}

fn eval_char_switch(
    discr: char,
    otherwise: u32,
    targets: &[(u128, u32)],
) -> Result<u32, FaultDetail> {
    let discr_u32 = u32::from(discr);
    for &(case_bits, target) in targets {
        if case_bits > u128::from(u32::MAX) {
            return Err(FaultDetail::unsupported("char SwitchInt case value exceeds 32 bits"));
        }
        if !is_unicode_scalar(case_bits) {
            return Err(FaultDetail::undefined_classified(
                UbClass::SyntheticInvalidConstOrSwitch,
                "invalid char scalar in SwitchInt case",
            ));
        }
        if case_bits as u32 == discr_u32 {
            return Ok(target);
        }
    }
    Ok(otherwise)
}

/// Helper checking whether `outcome` is an [`Outcome::Fault`] with
/// [`FaultKind::Undefined`].
pub const fn is_undefined_fault(outcome: &Outcome) -> bool {
    matches!(outcome, Outcome::Fault(FaultDetail { kind: FaultKind::Undefined, .. }))
}

#[cfg(test)]
mod place_projection_tests {
    use super::*;
    use crate::{StructLayout, UnionTy, memory::Allocation};

    /// A counted iterator in `build_replacement_leaves` borrows its ranges.
    /// Check the cursor writes and the stride of the returned references.
    #[test]
    fn enumerated_ranges_advance_by_two_words() {
        use crate::ir::{StructLayout, StructTy};
        let word = Ty::Int(IntTy::USIZE);
        let range = Ty::Range { elem: Box::new(word.clone()) };
        let shared = |t| Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(t) };
        let ranges = shared(Ty::Slice { elem: Box::new(range.clone()) });
        let cursor = Ty::Struct(StructTy {
            lean_id: Some((1 << 32) + 316),
            layout: StructLayout { id: 316, size: 24, align_log2: 3, field_offsets: vec![0, 16] },
            fields: vec![ranges, word.clone()],
        });
        let input = Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(cursor.clone()) };
        let output = Ty::Option { elem: Box::new(Ty::Tuple { fields: vec![word, shared(range)] }) };
        let ptr = |id, offset| PtrVal {
            alloc_id: Some(id),
            offset_bytes: offset,
            width: IntWidth::Isize,
        };
        let data = Allocation {
            alloc_id: 1,
            align_log2: 3,
            mutability: Mutability::Shared,
            bytes: vec![AllocByte::Init { byte: 0, prov: None }; 32],
            live: true,
        };
        let mut mem = MemoryState::new(2, vec![data]);
        let slot = mem.try_allocate_stack(layout_of_ty(&cursor, true).unwrap()).unwrap();
        let value = Val::Tuple(vec![Val::SlicePtr { ptr: ptr(1, 0), len: 2 }, Val::usize_val(0)]);
        let endian = TargetEndian::Little;
        store_indirect(&mut mem, endian, &cursor, slot, &value, true).unwrap();
        let args = [(input, Val::Ptr(ptr(slot.alloc_id, 0)))];
        let mut moved =
            MoveTracker { locals: &mut BTreeSet::new(), bytes: &mut MoveDeinitBytes::default() };
        for i in 0..=2 {
            let CoreCallValue::Returned(v) = slices_v2::exec_slice_op_v2(
                &mut mem,
                &mut moved,
                &CoreCallOp::SliceNext,
                &args,
                &output,
                endian,
            )
            .unwrap() else {
                panic!("unexpected range iterator panic")
            };
            let item = (i < 2)
                .then(|| Box::new(Val::Tuple(vec![Val::usize_val(i), Val::Ptr(ptr(1, 16 * i))])));
            assert_eq!(v, Val::OptionVal(item));
        }
    }

    #[test]
    fn subslice_range_and_projection_parity() {
        assert_eq!(subslice_range(5, 1, 1, true), Ok((1, 3)));
        assert_eq!(subslice_range(2, 1, 1, true), Ok((1, 0)));
        assert_eq!(subslice_range(5, 1, 4, false), Ok((1, 3)));
        assert_eq!(subslice_range(3, 3, 3, false), Ok((3, 0)));
        assert!(matches!(
            subslice_range(1, 1, 1, true),
            Err(FaultDetail { kind: FaultKind::Undefined, .. })
        ));
        assert!(matches!(
            subslice_range(5, 4, 2, false),
            Err(FaultDetail { kind: FaultKind::Undefined, .. })
        ));
        assert!(matches!(
            subslice_range(5, 1, 6, false),
            Err(FaultDetail { kind: FaultKind::Undefined, .. })
        ));

        let u16_ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
        let arr5 = Ty::Array { elem: Box::new(u16_ty.clone()), len: 5 };
        let arr3 = Ty::Array { elem: Box::new(u16_ty.clone()), len: 3 };
        assert_eq!(
            project_memory_layout_v2(
                &arr5,
                &[ProjectionElem::Subslice { from: 1, to: 4, from_end: false }],
            ),
            Ok((arr3, 2))
        );
        assert_eq!(
            project_memory_layout_v2(
                &arr5,
                &[
                    ProjectionElem::Subslice { from: 1, to: 4, from_end: false },
                    ProjectionElem::ConstantIndex { offset: 2, min_length: 3, from_end: false },
                ],
            ),
            Ok((u16_ty.clone(), 6))
        );

        let mut mem = MemoryState::empty();
        let alloc_id = mem
            .try_allocate_rodata(vec![AllocByte::Init { byte: 0, prov: None }; 10], 1)
            .expect("allocate slice rodata");
        let base_ptr = PtrVal { alloc_id: Some(alloc_id), offset_bytes: 0, width: IntWidth::Isize };
        assert_eq!(
            slice_subslice_ptr_v2(
                &mem,
                &u16_ty,
                base_ptr,
                5,
                &[ProjectionElem::Subslice { from: 1, to: 1, from_end: true }],
            ),
            Ok((PtrVal { alloc_id: Some(alloc_id), offset_bytes: 2, width: IntWidth::Isize }, 3))
        );
        assert_eq!(
            slice_elem_addr_v2(
                &mem,
                &u16_ty,
                base_ptr,
                5,
                &[
                    ProjectionElem::Subslice { from: 1, to: 1, from_end: true },
                    ProjectionElem::ConstantIndex { offset: 2, min_length: 3, from_end: false },
                ],
            ),
            Ok((u16_ty, alloc_id, 6))
        );
    }

    /// No program has a union value like the last three.
    #[test]
    fn a_write_to_a_part_of_a_union_needs_all_bytes_and_no_pointer() {
        let [u8_ty, u16_ty] =
            [IntWidth::I8, IntWidth::I16].map(|width| Ty::Int(IntTy { width, signed: false }));
        let layout = StructLayout { id: 1, size: 2, align_log2: 1, field_offsets: vec![0, 0] };
        let ty = Ty::Union(UnionTy { layout, fields: vec![u8_ty.clone(), u16_ty] });
        let write = |mut bytes: Vec<AllocByte>| {
            write_union_part_v2(&ty, &mut bytes, 0, &u8_ty, &Val::u8(7), TargetEndian::Little)
                .map(|()| bytes)
        };
        let byte = |byte| AllocByte::Init { byte, prov: None };
        assert_eq!(write(vec![byte(1), byte(2)]), Ok(vec![byte(7), byte(2)]));
        let pointer = AllocByte::Init { byte: 2, prov: Some(1) };
        for bytes in [vec![byte(1)], vec![byte(1); 3], vec![byte(1), pointer]] {
            assert!(matches!(write(bytes), Err(FaultDetail { kind: FaultKind::Unsupported, .. })));
        }
    }

    #[test]
    fn aggregate_deref_ptr_clobber_fails_closed_while_pre_write_order_succeeds() {
        let u32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
        let ptr_u32 =
            Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(u32_ty.clone()) };
        let ovf_u32 = Ty::OverflowPair(IntTy { width: IntWidth::I32, signed: false });
        let ptr_bool = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(Ty::Bool) };
        let mem = MemoryState::new(
            3,
            vec![
                Allocation {
                    alloc_id: 1,
                    align_log2: 2,
                    mutability: Mutability::Mut,
                    bytes: vec![AllocByte::Init { byte: 1, prov: None }; 4],
                    live: true,
                },
                Allocation {
                    alloc_id: 2,
                    align_log2: 3,
                    mutability: Mutability::Mut,
                    bytes: vec![AllocByte::Init { byte: 0, prov: Some(1) }; 8],
                    live: true,
                },
            ],
        );
        let body_locals = vec![Ty::Unit, u32_ty, ptr_bool, ptr_u32];
        let locals = vec![
            LocalSlot::Immediate { val: None },
            LocalSlot::Immediate { val: Some(Val::u32(7)) },
            LocalSlot::Indirect { place: MemPlace { alloc_id: 2, offset: 0 } },
            LocalSlot::Indirect { place: MemPlace { alloc_id: 2, offset: 0 } },
        ];
        let dest = PlaceDestV2::Deref {
            pointee: ovf_u32.clone(),
            lay: LayoutData { size: 8, align_log2: 2 },
            pv: PtrVal { alloc_id: Some(2), offset_bytes: 0, width: IntWidth::Isize },
        };
        let clobber_rv = Rvalue::AggregateTuple {
            fields: vec![
                Operand::Copy { local: 1, projection: Vec::new() },
                Operand::Copy { local: 2, projection: vec![ProjectionElem::Deref] },
            ],
        };
        let err = check_assign_copy_hazard_v2(
            &body_locals,
            &locals,
            &mem,
            &dest,
            &ovf_u32,
            &clobber_rv,
            TargetEndian::Little,
        )
        .unwrap_err();
        assert_eq!(err.kind, FaultKind::Unsupported);

        // Positive control: when `_2` lives in a disjoint allocation (or is
        // read before its storage is overwritten), the hazard check passes.
        let safe_locals = vec![
            LocalSlot::Immediate { val: None },
            LocalSlot::Immediate { val: Some(Val::u32(7)) },
            LocalSlot::Immediate {
                val: Some(Val::Ptr(PtrVal {
                    alloc_id: Some(1),
                    offset_bytes: 0,
                    width: IntWidth::Isize,
                })),
            },
            LocalSlot::Indirect { place: MemPlace { alloc_id: 2, offset: 0 } },
        ];
        assert!(
            check_assign_copy_hazard_v2(
                &body_locals,
                &safe_locals,
                &mem,
                &dest,
                &ovf_u32,
                &clobber_rv,
                TargetEndian::Little,
            )
            .is_ok()
        );
    }

    #[test]
    fn deref_field_projection_matches_lean_memory_layout() {
        let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
        let u32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
        let ovf_u32 = Ty::OverflowPair(IntTy { width: IntWidth::I32, signed: false });
        let range_to = Ty::RangeTo { elem: Box::new(usize_ty.clone()) };
        let range = Ty::Range { elem: Box::new(usize_ty.clone()) };

        // `project_memory_layout_v2` matches Lean `projectMemoryLayoutV2`:
        // `OverflowPair` fields 0/1, `RangeTo` field 0, and `Range` fields 0/1
        // succeed.
        assert_eq!(
            project_memory_layout_v2(
                &ovf_u32,
                &[ProjectionElem::Field { field_idx: 0, ty: u32_ty.clone() }],
            ),
            Ok((u32_ty.clone(), 0))
        );
        assert_eq!(
            project_memory_layout_v2(
                &ovf_u32,
                &[ProjectionElem::Field { field_idx: 1, ty: Ty::Bool }],
            ),
            Ok((Ty::Bool, 4))
        );
        assert_eq!(
            project_memory_layout_v2(
                &range_to,
                &[ProjectionElem::Field { field_idx: 0, ty: usize_ty.clone() }],
            ),
            Ok((usize_ty.clone(), 0))
        );
        for (field_idx, expected) in [(0, Some(0)), (1, Some(8)), (2, None)] {
            let field = ProjectionElem::Field { field_idx, ty: usize_ty.clone() };
            match (project_memory_layout_v2(&range, &[field]), expected) {
                (Ok(leaf), Some(offset)) => assert_eq!(leaf, (usize_ty.clone(), offset)),
                (Err(f), None) => assert_eq!(f.kind, FaultKind::Unsupported),
                (got, _) => panic!("Range field {field_idx}: {got:?}"),
            }
        }

        // Direct `read_place_v2` on `(*p).1` (`OverflowPair` overflow flag).
        let mut bytes: Vec<AllocByte> = 7u32
            .to_le_bytes()
            .into_iter()
            .map(|byte| AllocByte::Init { byte, prov: None })
            .collect();
        bytes.push(AllocByte::Init { byte: 1, prov: None });
        bytes.extend([AllocByte::Uninit; 3]);
        let mut mem = MemoryState::new(
            2,
            vec![Allocation {
                alloc_id: 1,
                align_log2: 2,
                mutability: Mutability::Mut,
                bytes,
                live: true,
            }],
        );
        let body_locals =
            vec![Ty::Bool, Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(ovf_u32) }];
        let mut locals = vec![
            LocalSlot::Immediate { val: None },
            LocalSlot::Immediate {
                val: Some(Val::Ptr(PtrVal {
                    alloc_id: Some(1),
                    offset_bytes: 0,
                    width: IntWidth::Isize,
                })),
            },
        ];
        let mut moved_locals = BTreeSet::new();
        let mut moved_bytes = MoveDeinitBytes::default();
        let mut moved = MoveTracker { locals: &mut moved_locals, bytes: &mut moved_bytes };
        let (ty, val) = read_place_v2(
            &body_locals,
            &mut locals,
            &mut moved,
            &mut mem,
            false,
            1,
            &[ProjectionElem::Deref, ProjectionElem::Field { field_idx: 1, ty: Ty::Bool }],
            TargetEndian::Little,
        )
        .unwrap();
        assert_eq!(ty, Ty::Bool);
        assert!(matches!(val, ReadSlotVal::Init(Val::Bool(true))));
    }

    #[test]
    fn chained_deref_ref_leaf_matches_lean_without_eager_ref_check() {
        // `readDerefProjectedV2` and `readDerefSliceV2` (`Step/PlacesV2.lean`)
        // return `loadIndirectV2`'s result directly without running
        // `refsValidInMem` on a projected reference leaf.
        let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
        let ref_u8 = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(u8_ty) };
        let dangling_ptr = PtrVal { alloc_id: Some(99), offset_bytes: 0, width: IntWidth::Isize };
        let dangling_bytes =
            encode_val(TargetEndian::Little, &ref_u8, &Val::Ptr(dangling_ptr), true).unwrap();

        let arr_ty = Ty::Array { elem: Box::new(ref_u8.clone()), len: 1 };
        let slice_ty = Ty::Slice { elem: Box::new(ref_u8.clone()) };
        let mut mem = MemoryState::new(
            3,
            vec![Allocation {
                alloc_id: 1,
                align_log2: 3,
                mutability: Mutability::Shared,
                bytes: dangling_bytes,
                live: true,
            }],
        );
        let body_locals = vec![
            ref_u8.clone(),
            Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(arr_ty) },
            Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(slice_ty) },
        ];
        let mut locals = vec![
            LocalSlot::Immediate { val: None },
            LocalSlot::Immediate {
                val: Some(Val::Ptr(PtrVal {
                    alloc_id: Some(1),
                    offset_bytes: 0,
                    width: IntWidth::Isize,
                })),
            },
            LocalSlot::Immediate {
                val: Some(Val::SlicePtr {
                    ptr: PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::Isize },
                    len: 1,
                }),
            },
        ];
        let mut moved_locals = BTreeSet::new();
        let mut moved_bytes = MoveDeinitBytes::default();
        let mut moved = MoveTracker { locals: &mut moved_locals, bytes: &mut moved_bytes };
        let proj = [
            ProjectionElem::Deref,
            ProjectionElem::ConstantIndex { offset: 0, min_length: 1, from_end: false },
        ];
        for local_id in [1u32, 2u32] {
            let (ty, val) = read_place_v2(
                &body_locals,
                &mut locals,
                &mut moved,
                &mut mem,
                false,
                local_id,
                &proj,
                TargetEndian::Little,
            )
            .expect("chained Deref read of dangling Ref leaf must not eagerly fault UB");
            assert_eq!(ty, ref_u8);
            assert!(matches!(val, ReadSlotVal::Init(Val::Ptr(p)) if p == dangling_ptr));
        }
    }

    #[test]
    fn slice_of_array_chained_deref_read_and_write_matches_lean() {
        // `sliceElemAddrV2` uses array-aware `layoutOfTyV2`, so chained
        // `(*s)[i][j]` reads and writes on `&mut [[u8; 4]]` succeed.
        let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
        let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
        let arr4_ty = Ty::Array { elem: Box::new(u8_ty.clone()), len: 4 };
        let slice_arr4_ty = Ty::Slice { elem: Box::new(arr4_ty) };
        let mut mem = MemoryState::new(
            2,
            vec![Allocation {
                alloc_id: 1,
                align_log2: 0,
                mutability: Mutability::Mut,
                bytes: (10u8..18u8).map(|byte| AllocByte::Init { byte, prov: None }).collect(),
                live: true,
            }],
        );
        let body_locals = vec![
            u8_ty.clone(),
            Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(slice_arr4_ty) },
            usize_ty.clone(),
            usize_ty,
        ];
        let mut locals = vec![
            LocalSlot::Immediate { val: None },
            LocalSlot::Immediate {
                val: Some(Val::SlicePtr {
                    ptr: PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::Isize },
                    len: 2,
                }),
            },
            LocalSlot::Immediate {
                val: Some(Val::Scalar(ScalarVal::new(IntWidth::Isize, false, 1))),
            },
            LocalSlot::Immediate {
                val: Some(Val::Scalar(ScalarVal::new(IntWidth::Isize, false, 2))),
            },
        ];
        let mut moved_locals = BTreeSet::new();
        let mut moved_bytes = MoveDeinitBytes::default();
        let mut moved = MoveTracker { locals: &mut moved_locals, bytes: &mut moved_bytes };
        let proj = [
            ProjectionElem::Deref,
            ProjectionElem::Index { local: 2 },
            ProjectionElem::Index { local: 3 },
        ];
        let (ty, val) = read_place_v2(
            &body_locals,
            &mut locals,
            &mut moved,
            &mut mem,
            false,
            1,
            &proj,
            TargetEndian::Little,
        )
        .expect("reading (*s)[1][2] on &mut [[u8; 4]] must succeed");
        assert_eq!(ty, u8_ty);
        assert!(matches!(val, ReadSlotVal::Init(Val::Scalar(sv)) if sv.truncated_bits() == 16));

        let dest = resolve_place_dest_v2(
            &body_locals,
            &locals,
            moved.as_view(),
            &mem,
            1,
            &proj,
            &u8_ty,
            TargetEndian::Little,
        )
        .expect("resolving (*s)[1][2] write dest on &mut [[u8; 4]] must succeed");
        write_place_dest_v2(
            &mut locals,
            &mut moved,
            &mut mem,
            &dest,
            &u8_ty,
            Val::Scalar(ScalarVal::new(IntWidth::I8, false, 0xAB)),
            TargetEndian::Little,
        )
        .expect("writing (*s)[1][2] on &mut [[u8; 4]] must succeed");
        assert_eq!(mem.allocations[0].bytes[6], AllocByte::Init { byte: 0xAB, prov: None });
    }
}

#[cfg(test)]
mod ptr_and_slice_core_call_tests {
    use super::*;
    use crate::memory::Allocation;

    fn call_core_op(
        mem: &mut MemoryState,
        op: &CoreCallOp,
        args: &[(Ty, Val)],
        dst_ty: &Ty,
        endian: TargetEndian,
    ) -> Result<CoreCallValue, FaultDetail> {
        let mut locals = BTreeSet::new();
        let mut bytes = MoveDeinitBytes::default();
        let mut moved = MoveTracker { locals: &mut locals, bytes: &mut bytes };
        let config = EvalConfig::profile_v2(endian);
        exec_core_call_op(mem, &mut moved, &Body::default(), op, args, dst_ty, &config)
    }

    #[test]
    fn core_calls_check_cursor_moves_and_in_place_operands() {
        let direct = LocalSlot::Immediate { val: None };
        let indirect = LocalSlot::Indirect { place: MemPlace { alloc_id: 1, offset: 0 } };
        let locals = [direct.clone(), direct, indirect];
        let admit = |op: &CoreCallOp, args: &[Operand], dst| {
            core_call_operands_admitted_v2(&locals, op, args, &Place::local(dst))
        };
        let mv = |local| Operand::Move { local, projection: vec![] };
        let cp = |local| Operand::Copy { local, projection: vec![] };
        for op in [CoreCallOp::SliceTake, CoreCallOp::SliceTakeWhile] {
            assert!(admit(&op, &[mv(1), cp(2)], 0));
            assert!(!admit(&op, &[cp(1), cp(2)], 0));
        }
        for op in [
            CoreCallOp::SliceCopyWithin { elem: Ty::Int(IntTy::U8) },
            CoreCallOp::SliceWindows,
            CoreCallOp::VecIndexRange,
            CoreCallOp::BoundMapBytes,
            CoreCallOp::ArcAsBytes,
            CoreCallOp::ArcCloneBytes,
        ] {
            assert!(admit(&op, &[mv(1)], 0));
            assert!(!admit(&op, &[mv(1)], 1));
            assert!(!admit(&op, &[mv(1)], 2));
        }
        let borrow =
            CoreCallOp::OptionBorrow { mutability: Mutability::Shared, inner: Ty::Int(IntTy::U8) };
        assert!(admit(&borrow, &[mv(1)], 0));
        assert!(!admit(&borrow, &[mv(2)], 0));
        let fallback = CoreCallOp::OptionFallback { use_default: false };
        assert!(admit(&fallback, &[mv(1), cp(1)], 0));
        assert!(!admit(&fallback, &[mv(1), cp(2)], 0));
        assert!(!admit(&fallback, &[mv(1), cp(1)], 1));
    }

    #[test]
    fn copy_nonoverlapping_near_u64_max_offset_faults_without_overflow_panic() {
        let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
        let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
        let raw_const_u8 =
            Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(u8_ty.clone()) };
        let raw_mut_u8 =
            Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(u8_ty.clone()) };
        let mut mem = MemoryState::new(
            2,
            vec![Allocation {
                alloc_id: 1,
                align_log2: 0,
                mutability: Mutability::Mut,
                bytes: vec![AllocByte::Init { byte: 7, prov: None }; 4],
                live: true,
            }],
        );
        let p_max = PtrVal { alloc_id: Some(1), offset_bytes: u64::MAX, width: IntWidth::Isize };
        let p_zero = PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::Isize };

        let overlap = call_core_op(
            &mut mem,
            &CoreCallOp::PtrCopyNonoverlapping {
                src_mutability: Mutability::Shared,
                elem: u8_ty.clone(),
            },
            &[
                (raw_const_u8.clone(), Val::Ptr(p_max)),
                (raw_mut_u8.clone(), Val::Ptr(p_max)),
                (usize_ty.clone(), Val::Scalar(ScalarVal::new(IntWidth::Isize, false, 1))),
            ],
            &Ty::Unit,
            TargetEndian::Little,
        );
        assert!(matches!(
            overlap,
            Err(FaultDetail {
                kind: FaultKind::Undefined,
                ub_class: Some(UbClass::OverlappingMemoryCopy),
                ..
            })
        ));

        let oob = call_core_op(
            &mut mem,
            &CoreCallOp::PtrCopyNonoverlapping { src_mutability: Mutability::Shared, elem: u8_ty },
            &[
                (raw_const_u8, Val::Ptr(p_max)),
                (raw_mut_u8, Val::Ptr(p_zero)),
                (usize_ty, Val::Scalar(ScalarVal::new(IntWidth::Isize, false, 1))),
            ],
            &Ty::Unit,
            TargetEndian::Little,
        );
        assert!(matches!(
            oob,
            Err(FaultDetail {
                kind: FaultKind::Undefined,
                ub_class: Some(UbClass::OutOfBoundsMemoryAccess),
                ..
            })
        ));
    }

    #[test]
    fn ptr_is_null_fails_closed_for_oob_or_unknown_provenance_pointers() {
        let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
        let raw_const_u8 =
            Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(u8_ty.clone()) };
        let mut mem = MemoryState::new(
            2,
            vec![Allocation {
                alloc_id: 1,
                align_log2: 0,
                mutability: Mutability::Shared,
                bytes: vec![AllocByte::Init { byte: 1, prov: None }; 4],
                live: true,
            }],
        );
        let op = CoreCallOp::PtrIsNull { mutability: Mutability::Shared, pointee: u8_ty };
        let check = |mem: &mut MemoryState, ptr: PtrVal| {
            call_core_op(
                mem,
                &op,
                &[(raw_const_u8.clone(), Val::Ptr(ptr))],
                &Ty::Bool,
                TargetEndian::Little,
            )
        };

        assert!(matches!(
            check(&mut mem, PtrVal { alloc_id: None, offset_bytes: 0, width: IntWidth::Isize }),
            Ok(CoreCallValue::Returned(Val::Bool(true)))
        ));
        assert!(matches!(
            check(&mut mem, PtrVal { alloc_id: None, offset_bytes: 4, width: IntWidth::Isize }),
            Ok(CoreCallValue::Returned(Val::Bool(false)))
        ));
        assert!(matches!(
            check(&mut mem, PtrVal { alloc_id: Some(1), offset_bytes: 4, width: IntWidth::Isize }),
            Ok(CoreCallValue::Returned(Val::Bool(false)))
        ));
        assert!(matches!(
            check(&mut mem, PtrVal { alloc_id: Some(1), offset_bytes: 5, width: IntWidth::Isize }),
            Err(FaultDetail { kind: FaultKind::Unsupported, .. })
        ));
        assert!(matches!(
            check(&mut mem, PtrVal { alloc_id: Some(99), offset_bytes: 0, width: IntWidth::Isize }),
            Err(FaultDetail { kind: FaultKind::Unsupported, .. })
        ));
        let mut dead_mem = MemoryState::new(
            2,
            vec![Allocation {
                alloc_id: 2,
                align_log2: 0,
                mutability: Mutability::Mut,
                bytes: vec![AllocByte::Init { byte: 1, prov: None }; 4],
                live: true,
            }],
        );
        dead_mem.deallocate_stack(MemPlace { alloc_id: 2, offset: 0 }).unwrap();
        assert!(matches!(
            check(
                &mut dead_mem,
                PtrVal { alloc_id: Some(2), offset_bytes: 2, width: IntWidth::Isize }
            ),
            Ok(CoreCallValue::Returned(Val::Bool(false)))
        ));

        // Zero-size provenance accesses mirror `PtrIsNull`: one-past-end
        // succeeds, while out-of-bounds or unknown provenance fails closed
        // with `FaultKind::Unsupported`.
        let mut rw_mem = MemoryState::new(
            2,
            vec![Allocation {
                alloc_id: 1,
                align_log2: 0,
                mutability: Mutability::Mut,
                bytes: vec![AllocByte::Init { byte: 1, prov: None }; 4],
                live: true,
            }],
        );
        let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
        let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
        let raw_const_u8 =
            Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(u8_ty.clone()) };
        let raw_mut_u8 =
            Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(u8_ty.clone()) };
        let raw_const_unit =
            Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(Ty::Unit) };
        let raw_mut_unit = Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(Ty::Unit) };
        let p_end = PtrVal { alloc_id: Some(1), offset_bytes: 4, width: IntWidth::Isize };
        let p_oob = PtrVal { alloc_id: Some(1), offset_bytes: 5, width: IntWidth::Isize };
        let p_unk = PtrVal { alloc_id: Some(99), offset_bytes: 0, width: IntWidth::Isize };

        assert!(matches!(
            call_core_op(
                &mut rw_mem,
                &CoreCallOp::PtrCopyNonoverlapping {
                    src_mutability: Mutability::Shared,
                    elem: u8_ty.clone(),
                },
                &[
                    (raw_const_u8.clone(), Val::Ptr(p_end)),
                    (raw_mut_u8.clone(), Val::Ptr(p_end)),
                    (usize_ty.clone(), Val::Scalar(ScalarVal::new(IntWidth::Isize, false, 0))),
                ],
                &Ty::Unit,
                TargetEndian::Little,
            ),
            Ok(CoreCallValue::Returned(Val::Unit))
        ));
        assert!(matches!(
            call_core_op(
                &mut rw_mem,
                &CoreCallOp::PtrCopyNonoverlapping {
                    src_mutability: Mutability::Shared,
                    elem: u8_ty,
                },
                &[
                    (raw_const_u8, Val::Ptr(p_oob)),
                    (raw_mut_u8, Val::Ptr(p_end)),
                    (usize_ty, Val::Scalar(ScalarVal::new(IntWidth::Isize, false, 0))),
                ],
                &Ty::Unit,
                TargetEndian::Little,
            ),
            Err(FaultDetail { kind: FaultKind::Unsupported, .. })
        ));
        assert!(matches!(
            call_core_op(
                &mut rw_mem,
                &CoreCallOp::PtrReadUnaligned { mutability: Mutability::Shared, ty: Ty::Unit },
                &[(raw_const_unit.clone(), Val::Ptr(p_end))],
                &Ty::Unit,
                TargetEndian::Little,
            ),
            Ok(CoreCallValue::Returned(Val::Unit))
        ));
        assert!(matches!(
            call_core_op(
                &mut rw_mem,
                &CoreCallOp::PtrReadUnaligned { mutability: Mutability::Shared, ty: Ty::Unit },
                &[(raw_const_unit, Val::Ptr(p_oob))],
                &Ty::Unit,
                TargetEndian::Little,
            ),
            Err(FaultDetail { kind: FaultKind::Unsupported, .. })
        ));
        assert!(matches!(
            call_core_op(
                &mut rw_mem,
                &CoreCallOp::PtrWriteUnaligned { ty: Ty::Unit },
                &[(raw_mut_unit.clone(), Val::Ptr(p_end)), (Ty::Unit, Val::Unit)],
                &Ty::Unit,
                TargetEndian::Little,
            ),
            Ok(CoreCallValue::Returned(Val::Unit))
        ));
        assert!(matches!(
            call_core_op(
                &mut rw_mem,
                &CoreCallOp::PtrWriteUnaligned { ty: Ty::Unit },
                &[(raw_mut_unit.clone(), Val::Ptr(p_unk)), (Ty::Unit, Val::Unit)],
                &Ty::Unit,
                TargetEndian::Little,
            ),
            Err(FaultDetail { kind: FaultKind::Unsupported, .. })
        ));

        // Verify UbClass classification on provenance-free raw-pointer faults:
        // zero-size null -> ZstNullRawPtrDeref, non-zero no-prov ->
        // NullOrNoProvPtrAccess, misaligned zero-byte copy ->
        // MisalignedMemoryAccess.
        let p_null = PtrVal { alloc_id: None, offset_bytes: 0, width: IntWidth::Isize };
        let p_noprov = PtrVal { alloc_id: None, offset_bytes: 1, width: IntWidth::Isize };
        let u32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
        let raw_const_u32 =
            Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(u32_ty.clone()) };
        let raw_mut_u32 =
            Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(u32_ty.clone()) };
        let raw_const_unit =
            Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(Ty::Unit) };
        let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });

        assert!(matches!(
            call_core_op(
                &mut rw_mem,
                &CoreCallOp::PtrReadUnaligned { mutability: Mutability::Shared, ty: Ty::Unit },
                &[(raw_const_unit, Val::Ptr(p_null))],
                &Ty::Unit,
                TargetEndian::Little,
            ),
            Err(FaultDetail {
                kind: FaultKind::Undefined,
                ub_class: Some(UbClass::ZstNullRawPtrDeref),
                ..
            })
        ));
        assert!(matches!(
            call_core_op(
                &mut rw_mem,
                &CoreCallOp::PtrWriteUnaligned { ty: Ty::Unit },
                &[(raw_mut_unit, Val::Ptr(p_null)), (Ty::Unit, Val::Unit)],
                &Ty::Unit,
                TargetEndian::Little,
            ),
            Err(FaultDetail {
                kind: FaultKind::Undefined,
                ub_class: Some(UbClass::ZstNullRawPtrDeref),
                ..
            })
        ));
        assert!(matches!(
            call_core_op(
                &mut rw_mem,
                &CoreCallOp::PtrReadUnaligned {
                    mutability: Mutability::Shared,
                    ty: u32_ty.clone(),
                },
                &[(raw_const_u32.clone(), Val::Ptr(p_noprov))],
                &u32_ty,
                TargetEndian::Little,
            ),
            Err(FaultDetail {
                kind: FaultKind::Undefined,
                ub_class: Some(UbClass::NullOrNoProvPtrAccess),
                ..
            })
        ));
        // Zero-count copy_nonoverlapping through an aligned null pointer is
        // defined upstream (`core::ptr::copy_nonoverlapping`), whereas a
        // misaligned provenance-free pointer still faults
        // `MisalignedMemoryAccess`.
        assert!(matches!(
            call_core_op(
                &mut rw_mem,
                &CoreCallOp::PtrCopyNonoverlapping {
                    src_mutability: Mutability::Shared,
                    elem: u32_ty.clone(),
                },
                &[
                    (raw_const_u32.clone(), Val::Ptr(p_null)),
                    (raw_mut_u32.clone(), Val::Ptr(p_null)),
                    (usize_ty.clone(), Val::Scalar(ScalarVal::new(IntWidth::Isize, false, 0))),
                ],
                &Ty::Unit,
                TargetEndian::Little,
            ),
            Ok(CoreCallValue::Returned(Val::Unit))
        ));
        assert!(matches!(
            call_core_op(
                &mut rw_mem,
                &CoreCallOp::PtrCopyNonoverlapping {
                    src_mutability: Mutability::Shared,
                    elem: u32_ty.clone(),
                },
                &[
                    (raw_const_u32.clone(), Val::Ptr(p_noprov)),
                    (raw_mut_u32.clone(), Val::Ptr(p_end)),
                    (usize_ty.clone(), Val::Scalar(ScalarVal::new(IntWidth::Isize, false, 0))),
                ],
                &Ty::Unit,
                TargetEndian::Little,
            ),
            Err(FaultDetail {
                kind: FaultKind::Undefined,
                ub_class: Some(UbClass::MisalignedMemoryAccess),
                ..
            })
        ));
        assert!(matches!(
            call_core_op(
                &mut rw_mem,
                &CoreCallOp::PtrCopyNonoverlapping {
                    src_mutability: Mutability::Shared,
                    elem: u32_ty,
                },
                &[
                    (raw_const_u32, Val::Ptr(p_noprov)),
                    (raw_mut_u32, Val::Ptr(p_end)),
                    (usize_ty, Val::Scalar(ScalarVal::new(IntWidth::Isize, false, 1))),
                ],
                &Ty::Unit,
                TargetEndian::Little,
            ),
            Err(FaultDetail {
                kind: FaultKind::Undefined,
                ub_class: Some(UbClass::NullOrNoProvPtrAccess),
                ..
            })
        ));
    }
}
