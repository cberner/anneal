// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Direct translation of the admitted MIR syntax: the Profile v1 scalar
//! fragment plus the Profile v2 borrowed-slice and raw-pointer fragment
//! (references and raw pointers, `Deref`/`Field` place
//! projections, and the closed [`ir::CoreCallOp`] call table). Unsupported
//! variants remain errors; this adapter performs no control-flow or expression
//! simplification. Before the translation, [`expand`] replaces the calls of
//! some library functions without a contract by MIR that does the same, which
//! is the library's own wherever possible.

mod adapters;
mod atomic;
mod calls;
mod closures;
mod collections;
mod drops;
mod expand;
mod faulting;
mod fn_ptrs;
mod generics;
mod places;
mod report;
mod rvalues;
pub(crate) mod services;
mod tb_meta;
mod types;

#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet};

use rustc_abi::ExternAbi;
use rustc_middle::mir::{self, MirPhase, RuntimePhase};
use rustc_middle::ty::{self, TyCtxt, TypeVisitableExt, TypingEnv};
use rustc_span::def_id::LocalDefId;

use crate::ir;

pub(crate) use crate::mir_shared::{
    CoreRange, canonical_def_path, canonical_def_path_with_args, check_nested_mut_ref_copies,
    codegen_attrs, codegen_attrs_for_def, codegen_attrs_for_def_with_options, core_def_path,
    core_range, find_shadowed_impl_header_component, find_shadowed_local_def_in_args,
    instance_path, is_core_maybe_uninit_adt, is_core_range, is_uninstantiated_callable,
    item_identity, local_def_shadowed_external_crate, sysroot_core_crate,
};
pub(crate) use report::{Report, predicted_faulting_blocks};
pub(crate) use types::{BodyDynInfo, check_trait_def_flags};
pub use crate::mir_shared::{enum_id, struct_id};

pub(crate) use atomic::mentions_core_atomic;
pub(crate) use closures::{
    check_static_closure_def, closure_definition, is_closure_instance, with_closure_args,
};
pub(crate) use generics::{
    alpha_callable_owner_tag, alpha_normalized_def_paths, shadowed_external_crate_prefix,
    untrimmed_visible_def_path,
};
pub(crate) use calls::{PanicSequence, PanicStep, compute_panic_format_erasure};
pub(crate) use collections::btree_set_elem;
pub(crate) use drops::{UnwindMode, validate_dead_cleanup_blocks};
pub(crate) use fn_ptrs::{has_lifetime_to_choose, refuse_constant_of_other_sig};
pub(crate) use types::{
    enter_stub_scope, has_lease_drop_contract, has_snapshot_contract, ty_nested, with_aliasing_mode,
};
pub use types::ty;

use calls::{collect_block_callees, terminator};
use generics::{LocalCallTarget, instance_identity, instance_slot};
use places::{collect_mir_fake_ptr_metadata_locals, mentioned_locals, promote_box_as_ref};
use rvalues::{eval_required_consts, statement_with_fn_ptrs};

pub type Result<T> = std::result::Result<T, String>;

/// Resolve the item type in an observation without admitting it as an
/// executable call. This runs before an aliasing profile is entered.
/// Executable capture separately checks the profile and receiver.
pub(crate) fn observed_closure<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: ty::Ty<'tcx>,
) -> Result<ty::Instance<'tcx>> {
    match closures::closure_target(tcx, ty)? {
        LocalCallTarget::Instance(instance) => Ok(instance),
        _ => Err("expected a closure with an instantiated parent".into()),
    }
}

/// Target of a [`RawTerminator::LocalCallNe`] or
/// [`RawTerminator::LocalCallVia`]: either a non-generic crate-local
/// definition keyed in `body_indices` or a monomorphic instance slot in
/// [`ExtractedBody::instances`].
#[derive(Clone, Copy, Debug)]
pub(crate) enum CalleeRef {
    Local(LocalDefId),
    Instance(usize),
}

pub(super) struct FnPtrCollector<'a, 'tcx> {
    pub(super) instances: &'a mut Vec<ty::Instance<'tcx>>,
    pub(super) fn_ptr_refs: &'a mut Vec<CalleeRef>,
}

impl<'a, 'tcx> FnPtrCollector<'a, 'tcx> {
    pub(super) fn push_callee(&mut self, callee: CalleeRef) -> usize {
        let slot = self.fn_ptr_refs.len();
        self.fn_ptr_refs.push(callee);
        slot
    }
}

/// Synthetic external operations. Each requires its own explicit
/// selection. Access to a page alone never grants an ownership contract.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum SnapshotOp {
    Clone,
    Bytes,
    Drop,
    CloneOwner(u32),
    DropOwner(u32),
    ClearPath(u32),
    TruncatePath(u32),
    DropPath(u32),
    Service(services::Service),
}

impl SnapshotOp {
    pub(crate) const ALL: [Self; 3] = [Self::Clone, Self::Bytes, Self::Drop];
    // First four bytes of SHA-256 of the nominal key
    // "anneal:snapshot:v1:alloc::sync::Arc<[u8],Global>". Reject any
    // conflicting local struct id in the census.
    pub(crate) const ID: u32 = 0xe044_f5b7;

    pub(crate) fn owner(self) -> Option<LocalDefId> {
        match self {
            Self::CloneOwner(id) | Self::DropOwner(id) => Some(Self::local(id)),
            Self::Clone
            | Self::Bytes
            | Self::Drop
            | Self::ClearPath(_)
            | Self::TruncatePath(_)
            | Self::DropPath(_)
            | Self::Service(_) => None,
        }
    }

    pub(crate) fn local(i: u32) -> LocalDefId {
        LocalDefId { local_def_index: rustc_span::def_id::DefIndex::from_u32(i) }
    }

    pub(crate) fn path(self, tcx: TyCtxt<'_>) -> String {
        match self {
            Self::Service(s) => s.path(tcx),
            Self::Clone => "snapshot::<alloc::sync::Arc<[u8]>>::clone".into(),
            Self::Bytes => "snapshot::<alloc::sync::Arc<[u8]>>::bytes".into(),
            Self::Drop => "snapshot::<alloc::sync::Arc<[u8]>>::drop".into(),
            Self::CloneOwner(id) => {
                format!("shared::<{}>::clone", canonical_def_path(tcx, Self::local(id)))
            }
            Self::ClearPath(id) => {
                format!("path::<{}>::clear", canonical_def_path(tcx, Self::local(id)))
            }
            Self::TruncatePath(id) => {
                format!("path::<{}>::truncate", canonical_def_path(tcx, Self::local(id)))
            }
            Self::DropPath(id) => {
                format!("path::<{}>::drop", canonical_def_path(tcx, Self::local(id)))
            }
            Self::DropOwner(id) => {
                format!("shared::<{}>::drop", canonical_def_path(tcx, Self::local(id)))
            }
        }
    }

    pub(crate) fn owner_id(tcx: TyCtxt<'_>, def: LocalDefId) -> u32 {
        ir::synthetic_struct_id(&format!(
            "anneal:shared:v1:alloc::sync::Arc<{},Global>",
            canonical_def_path(tcx, def)
        ))
    }

    /// arc_ty checks this exact layout at every use.
    fn token() -> Result<ir::Ty> {
        ir::Ty::opaque_handle(Self::ID, 16, 3)
    }

    /// Vec uses the global allocator. Only a concrete, drop-free
    /// frame wrapper with one registered lease and one usize can use
    /// the external path operations. Dropping the lease itself may
    /// have effects, all covered by the contract at the call site.
    pub(super) fn frame_id<'tcx>(tcx: TyCtxt<'tcx>, raw: ty::Ty<'tcx>) -> Result<u32> {
        let env = TypingEnv::fully_monomorphized();
        let ty::Adt(adt, args) = *raw.kind() else { return Err("expected a frame".into()) };
        if !adt.did().is_local()
            || !args.is_empty()
            || !adt.is_struct()
            || adt.repr().packed()
            || adt.has_dtor(tcx)
            || !raw.is_freeze(tcx, env)
            || !raw.is_unpin(tcx, env)
            || !ty(tcx, raw)?.is_path_element()
        {
            return Err("invalid path frame".into());
        }
        let lease = adt.non_enum_variant().fields.iter().next().ok_or("empty frame")?;
        let token = tcx
            .try_normalize_erasing_regions(env, lease.ty(tcx, args))
            .map_err(|_| "unresolved path lease")?;
        if !matches!(*token.kind(), ty::Adt(def, _) if has_lease_drop_contract(def.did()))
            || !token.needs_drop(tcx, env)
            || !token.is_unpin(tcx, env)
            || !token.is_freeze(tcx, env)
        {
            return Err("path elements require a lease with an explicit drop contract".into());
        }
        Ok(adt.did().expect_local().local_def_index.as_u32())
    }

    pub(crate) fn external(
        self,
        tcx: TyCtxt<'_>,
        mode: ir::AliasingMode,
        vtables: Vec<ir::VTableDesc>,
    ) -> Result<ir::Body> {
        let token = match self.owner() {
            Some(def) => ir::Ty::opaque_handle(Self::owner_id(tcx, def), 8, 3)?,
            None => Self::token()?,
        };
        let shared = |ty| ir::Ty::Ref { mutability: ir::Mutability::Shared, pointee: Box::new(ty) };
        let tys = match self {
            Self::Service(s) => s.signature()?,
            Self::Clone | Self::CloneOwner(_) => vec![token.clone(), shared(token)],
            Self::Bytes => vec![
                shared(ir::Ty::Slice {
                    elem: Box::new(ir::Ty::Int(ir::IntTy {
                        width: ir::IntWidth::I8,
                        signed: false,
                    })),
                }),
                shared(token),
            ],
            Self::Drop | Self::DropOwner(_) => vec![ir::Ty::Unit, token],
            Self::ClearPath(id) | Self::TruncatePath(id) | Self::DropPath(id) => {
                let t = tcx
                    .try_normalize_erasing_regions(
                        TypingEnv::fully_monomorphized(),
                        tcx.type_of(Self::local(id)).instantiate_identity(),
                    )
                    .map_err(|_| "unresolved path frame")?;
                let elem = types::with_aliasing_mode(mode, || {
                    Self::frame_id(tcx, t)?;
                    ty(tcx, t)
                })?;
                let vec = ir::Ty::Vec { elem: Box::new(elem) };
                let param = if matches!(self, Self::DropPath(_)) {
                    vec
                } else {
                    ir::Ty::Ref { mutability: ir::Mutability::Mut, pointee: Box::new(vec) }
                };
                let mut tys = vec![ir::Ty::Unit, param];
                if matches!(self, Self::TruncatePath(_)) {
                    tys.push(ir::Ty::Int(ir::IntTy { width: ir::IntWidth::Isize, signed: false }));
                }
                tys
            }
        };
        ir::Body::try_new_external_stub_with_abi_mode_and_vtables(
            tys.len() - 1,
            false,
            tys,
            format!("rust-path-v1::{}", self.path(tcx)),
            ir::AbiKind::Rust,
            mode,
            vtables,
        )
    }
}

#[derive(Clone, Debug)]
pub(crate) enum RawTerminator {
    Resolved(ir::Terminator),
    SnapshotCall {
        op: SnapshotOp,
        args: Vec<ir::Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: ir::UnwindAction,
    },
    LocalCall {
        callee: LocalDefId,
        args: Vec<ir::Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: ir::UnwindAction,
    },
    /// A call of a monomorphic instance of a generic crate-local function,
    /// the body's `slot`-th entry of [`ExtractedBody::instances`], which
    /// capture extracts as its own body (transitive instantiation).
    InstanceCall {
        slot: usize,
        args: Vec<ir::Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: ir::UnwindAction,
    },
    /// The provided `PartialEq::ne`, executed as a call to the crate-local
    /// `eq` item or monomorphic instance `eq_callee`
    /// ([`calls::default_partial_eq_ne`]).
    LocalCallNe {
        eq_callee: CalleeRef,
        args: Vec<ir::Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: ir::UnwindAction,
    },
    /// Chain::next dispatches to exactly one of two static bodies.
    /// Both are resolved before the call can enter a Program.
    LocalChainNext {
        kept: CalleeRef,
        inserted: CalleeRef,
        args: Vec<ir::Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: ir::UnwindAction,
    },
    /// A sysroot call executed as its call of the crate-local `callee` item
    /// or monomorphic instance ([`ir::Terminator::CallVia`]).
    LocalCallVia {
        via: ir::CallVia,
        callee: CalleeRef,
        args: Vec<ir::Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: ir::UnwindAction,
    },
}

#[derive(Clone, Debug)]
pub(crate) struct ExtractedBody<'tcx> {
    arg_count: usize,
    is_unsafe: bool,
    target_feature: ir::X86Requirement,
    local_tys: Vec<ir::Ty>,
    blocks: Vec<(Vec<ir::Statement>, RawTerminator, bool)>,
    /// See [`Self::faulting_blocks`].
    faulting_blocks: Vec<bool>,
    /// What these blocks refer to.
    faulting_items: Vec<mir::MentionedItem<'tcx>>,
    /// See [`Self::faulting_reference`].
    faulting_reference: Option<String>,
    identity: String,
    is_external: bool,
    abi: ir::AbiKind,
    /// The functions and closures of the crate that this body calls, and those
    /// that it returns.
    local_callees: Vec<LocalDefId>,
    /// The distinct generic-function instances this body calls, indexed by
    /// [`RawTerminator::InstanceCall::slot`] and [`CalleeRef::Instance`].
    instances: Vec<ty::Instance<'tcx>>,
    /// Function-pointer callees referenced by `Rvalue::ReifyFnPtr` or
    /// `ConstLit::FnPtr`, indexed by their placeholder `callee` slot before
    /// resolution in [`Self::resolve_with_vtables`].
    fn_ptr_refs: Vec<CalleeRef>,
    callees: BTreeSet<String>,
    ffi_export: Option<crate::ffi_exports::ExtractedFfiExport>,
    aliasing_mode: ir::AliasingMode,
    runs_library_body: bool,
    tb_local_facts: Vec<(usize, ir::TbLocalFacts)>,
    tb_struct_field_facts: Vec<((u32, usize), ir::TbLocalFacts)>,
    tb_cell_vecs: bool,
}

impl<'tcx> ExtractedBody<'tcx> {
    pub(crate) fn is_external(&self) -> bool {
        self.is_external
    }

    /// For each MIR block, whether no fault-free run of the program enters it
    /// ([`faulting::blocks`]). Capture replaced such a block with an empty one
    /// that ends in [`ir::Terminator::Unsupported`], as for a panic-formatting
    /// tail that [`compute_panic_format_erasure`] erased. Capture keeps block
    /// indices, so a run that enters the MIR block faults with
    /// `.fault .unsupported` in `Trusted.MirSemantics`.
    pub(crate) fn faulting_blocks(&self) -> &[bool] {
        &self.faulting_blocks
    }

    /// The mentioned items that the check for excluded items may skip: those of
    /// the [`Self::faulting_blocks`]. If some runs lie outside of the verified
    /// claim, they can enter these blocks, so it may skip none.
    pub(crate) fn skipped_items(&self, runs_outside_claim: bool) -> &[mir::MentionedItem<'tcx>] {
        if runs_outside_claim {
            return &[];
        }
        &self.faulting_items
    }

    /// Why this body would be refused for referring to an excluded item, if a
    /// run could enter the [`Self::faulting_blocks`]. `None` if the body refers
    /// to no excluded item.
    pub(crate) fn faulting_reference(&self) -> Option<&str> {
        self.faulting_reference.as_deref()
    }

    pub(crate) fn set_faulting_reference(&mut self, reason: String) {
        self.faulting_reference = Some(reason);
    }

    pub(crate) fn local_callees(&self) -> &[LocalDefId] {
        &self.local_callees
    }

    pub(crate) fn snapshot_ops(&self) -> impl Iterator<Item = SnapshotOp> + '_ {
        self.blocks.iter().filter_map(|(_, term, _)| match term {
            RawTerminator::SnapshotCall { op, .. } => Some(*op),
            _ => None,
        })
    }

    pub(crate) fn instances(&self) -> &[ty::Instance<'tcx>] {
        &self.instances
    }

    /// Resolve calls to body indices: definition-keyed calls
    /// ([`RawTerminator::LocalCall`] and [`CalleeRef::Local`] targets of
    /// `LocalCallNe`/`LocalCallVia`) through `body_indices`, and instance
    /// calls ([`RawTerminator::InstanceCall`] and [`CalleeRef::Instance`])
    /// through `instance_indices`, the body index of each entry of
    /// [`Self::instances`].
    pub(crate) fn resolve(
        self,
        body_indices: &BTreeMap<u32, usize>,
        instance_indices: &[usize],
    ) -> Result<(ir::Body, Option<crate::ffi_exports::ExtractedFfiExport>)> {
        self.resolve_with_vtables(body_indices, instance_indices, Vec::new(), &BTreeMap::new())
    }

    pub(crate) fn resolve_with_vtables(
        self,
        body_indices: &BTreeMap<u32, usize>,
        instance_indices: &[usize],
        vtables: Vec<ir::VTableDesc>,
        snapshots: &BTreeMap<SnapshotOp, usize>,
    ) -> Result<(ir::Body, Option<crate::ffi_exports::ExtractedFfiExport>)> {
        if self.is_external {
            if !self.blocks.is_empty() {
                return Err("external stub body must not contain basic blocks".into());
            }
            let body = ir::Body::try_new_external_stub_with_abi_mode_and_vtables(
                self.arg_count,
                self.is_unsafe,
                self.local_tys,
                self.identity,
                self.abi,
                self.aliasing_mode,
                vtables,
            )?
            .with_tb_local_facts(self.tb_local_facts)?
            .with_tb_struct_field_facts(self.tb_struct_field_facts)?;
            return Ok((body, None));
        }
        let fn_ptr_body_indices = self
            .fn_ptr_refs
            .iter()
            .map(|&callee_ref| resolve_callee_ref(callee_ref, body_indices, instance_indices))
            .collect::<Result<Vec<_>>>()?;
        let blocks = self
            .blocks
            .into_iter()
            .map(|(mut statements, terminator, cleanup)| {
                for stmt in &mut statements {
                    stmt.try_visit_fn_ptr_callees_mut(&mut |slot| {
                        *slot = *fn_ptr_body_indices.get(*slot).ok_or_else(|| {
                            format!("resolved body index missing for fn-ptr slot {}", *slot)
                        })?;
                        Ok::<(), String>(())
                    })?;
                }
                let mut terminator = match terminator {
                    RawTerminator::Resolved(term) => term,
                    RawTerminator::LocalCall { callee, args, dst, target, unwind } => {
                        let key = callee.local_def_index.as_u32();
                        let body_index = *body_indices.get(&key).ok_or_else(|| {
                            format!("resolved body index missing for local callee {callee:?}")
                        })?;
                        ir::Terminator::Call { callee: body_index, args, dst, target, unwind }
                    }
                    RawTerminator::SnapshotCall { op, args, dst, target, unwind } => {
                        let callee = *snapshots
                            .get(&op)
                            .ok_or_else(|| format!("missing snapshot contract {op:?}"))?;
                        ir::Terminator::Call { callee, args, dst, target, unwind }
                    }
                    RawTerminator::InstanceCall { slot, args, dst, target, unwind } => {
                        let body_index = *instance_indices.get(slot).ok_or_else(|| {
                            format!("resolved body index missing for instance callee {slot}")
                        })?;
                        ir::Terminator::Call { callee: body_index, args, dst, target, unwind }
                    }
                    RawTerminator::LocalCallNe { eq_callee, args, dst, target, unwind } => {
                        let body_index =
                            resolve_callee_ref(eq_callee, body_indices, instance_indices)?;
                        ir::Terminator::CallNe { eq_callee: body_index, args, dst, target, unwind }
                    }
                    RawTerminator::LocalChainNext { kept, inserted, args, dst, target, unwind } => {
                        let resolve = |c| resolve_callee_ref(c, body_indices, instance_indices);
                        ir::Terminator::CallVia {
                            via: ir::CallVia::ChainNext { inserted: resolve(inserted)? },
                            callee: resolve(kept)?,
                            args,
                            dst,
                            target,
                            unwind,
                        }
                    }
                    RawTerminator::LocalCallVia { via, callee, args, dst, target, unwind } => {
                        let body_index =
                            resolve_callee_ref(callee, body_indices, instance_indices)?;
                        ir::Terminator::CallVia {
                            via,
                            callee: body_index,
                            args,
                            dst,
                            target,
                            unwind,
                        }
                    }
                };
                terminator.try_visit_fn_ptr_callees_mut(&mut |slot| {
                    *slot = *fn_ptr_body_indices.get(*slot).ok_or_else(|| {
                        format!("resolved body index missing for fn-ptr slot {}", *slot)
                    })?;
                    Ok::<(), String>(())
                })?;
                Ok(ir::Block {
                    statements,
                    terminator,
                    cleanup,
                })
            })
            .collect::<Result<Vec<_>>>()?;
        let mut body = ir::Body::try_new_with_callees_abi_mode_and_vtables(
            self.arg_count,
            self.is_unsafe,
            self.local_tys,
            blocks,
            self.identity,
            self.callees,
            self.abi,
            self.aliasing_mode,
            vtables,
        )?
        .with_tb_local_facts(self.tb_local_facts)?
        .with_tb_struct_field_facts(self.tb_struct_field_facts)?
        .with_tb_cell_vecs(self.tb_cell_vecs)?;
        body.check_iterator_parameters()?;
        body.target_feature = self.target_feature;
        body.runs_library_body = self.runs_library_body;
        Ok((body, self.ffi_export))
    }
}

fn resolve_callee_ref(
    callee: CalleeRef,
    body_indices: &BTreeMap<u32, usize>,
    instance_indices: &[usize],
) -> Result<usize> {
    match callee {
        CalleeRef::Local(local) => {
            let key = local.local_def_index.as_u32();
            body_indices
                .get(&key)
                .copied()
                .ok_or_else(|| format!("resolved body index missing for local callee {local:?}"))
        }
        CalleeRef::Instance(slot) => instance_indices
            .get(slot)
            .copied()
            .ok_or_else(|| format!("resolved body index missing for instance callee {slot}")),
    }
}

/// Refuse every foreign ABI on 32-bit x86. A function with one returns a float
/// in an x87 register, which changes a signaling NaN, while the model keeps
/// every bit:
///
/// > "Avoid returning floats in x87 registers on x86 as loading and storing
/// > from x87 registers will quiet signalling NaNs."
///
/// `rustc` does that in `compute_rust_abi_info`, for the Rust ABI alone. The
/// refusal does not look at the types, so it also covers functions that return
/// no float.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/callconv/x86.rs#L203-L210
fn check_foreign_abi(tcx: TyCtxt<'_>, abi: ExternAbi) -> Result<()> {
    if abi != ExternAbi::Rust && tcx.sess.target.arch == rustc_target::spec::Arch::X86 {
        return Err(format!(
            "ABI {abi:?} is unsupported on 32-bit x86: it returns floats in x87 registers, which \
             change signaling NaNs"
        ));
    }
    Ok(())
}

pub(crate) fn admitted_abi_kind<'tcx>(
    tcx: TyCtxt<'tcx>,
    signature: ty::FnSig<'tcx>,
    allow_foreign: bool,
) -> Result<ir::AbiKind> {
    if !allow_foreign {
        if signature.abi() != ExternAbi::Rust || signature.c_variadic() {
            return Err("only non-variadic Rust ABI functions are admitted".into());
        }
    } else if signature.c_variadic() {
        return Err("C-variadic functions are unsupported".into());
    }
    check_foreign_abi(tcx, signature.abi())?;
    match signature.abi() {
        ExternAbi::Rust => Ok(ir::AbiKind::Rust),
        ExternAbi::C { unwind: false } => Ok(ir::AbiKind::C { unwind: false }),
        ExternAbi::System { unwind: false }
            if tcx.sess.target.os == rustc_target::spec::Os::Linux =>
        {
            Ok(ir::AbiKind::System { unwind: false })
        }
        other => Err(format!(
            "ABI {other:?} is unsupported: only non-variadic Rust and \
             non-unwinding `extern \"C\"` / `extern \"system\"` (Linux) \
             functions are admitted"
        )),
    }
}

/// Validate a function-pointer calling convention (`ExternAbi`) for
/// reification, `UnsafeFnPointer` widening, pure `const` function pointers, and
/// `Terminator::CallIndirect`. Admits non-variadic `extern "Rust"`,
/// non-unwinding `extern "C"`, and Linux non-unwinding `extern "system"`;
/// refuses `c_variadic`, unwinding foreign ABIs (`C-unwind`, `system-unwind`),
/// and all exotic ABIs fail-closed.
pub(crate) fn admitted_fn_ptr_abi<'tcx>(
    tcx: TyCtxt<'tcx>,
    abi: ExternAbi,
    c_variadic: bool,
) -> Result<ir::AbiKind> {
    if c_variadic {
        return Err("C-variadic function pointers are unsupported".into());
    }
    check_foreign_abi(tcx, abi)?;
    match abi {
        ExternAbi::Rust => Ok(ir::AbiKind::Rust),
        ExternAbi::C { unwind: false } => Ok(ir::AbiKind::C { unwind: false }),
        ExternAbi::System { unwind: false }
            if tcx.sess.target.os == rustc_target::spec::Os::Linux =>
        {
            Ok(ir::AbiKind::System { unwind: false })
        }
        other => Err(format!(
            "fn-pointer ABI {other:?} is unsupported: only non-variadic Rust and \
             non-unwinding `extern \"C\"` / `extern \"system\"` (Linux) ABIs are admitted"
        )),
    }
}

/// Extract a signature-only stub body under default Profile v2 aliasing.
#[allow(dead_code)]
pub(crate) fn extract_stub_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    features: crate::capture::FeaturePolicy<'_>,
) -> Result<(ExtractedBody<'tcx>, BodyDynInfo<'tcx>)> {
    extract_stub_body_with_aliasing(tcx, def, features, ir::AliasingMode::NoAliasingV2)
}

/// Extract only the signature (`is_external = true`, `blocks = []`) of an
/// explicitly stubbed `Fn`, `AssocFn`, or `ForeignMod` `extern "Rust"`,
/// non-unwinding `extern "C"`, or Linux `extern "system"` function item under
/// `aliasing_mode`.
///
/// Fails closed on intrinsics, non-lifetime generics, unchecked predicates
/// ([`crate::mono::check_closed_definition_bounds`]), variadic or
/// unmodeled ABIs, unmodeled codegen attributes (admitting
/// `#[target_feature]`), and any parameter or return type outside the modeled
/// fragment.
pub(crate) fn extract_stub_body_with_aliasing<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    features: crate::capture::FeaturePolicy<'_>,
    aliasing_mode: ir::AliasingMode,
) -> Result<(ExtractedBody<'tcx>, BodyDynInfo<'tcx>)> {
    if let Some(intrinsic) = tcx.intrinsic(def) {
        return Err(format!(
            "intrinsic `{}` is unsupported: intrinsics cannot be stubbed",
            intrinsic.name
        ));
    }
    if !tcx.sess.opts.unstable_opts.mir_preserve_ub {
        return Err(
            "capture requires -Zmir-preserve-ub so PlaceMention and SwitchInt \
             UB checks survive Runtime(PostCleanup)"
                .into(),
        );
    }
    crate::capture::check_allowed_features(tcx, features)?;
    if tcx.features().ergonomic_clones() {
        return Err(
            "#![feature(ergonomic_clones)] is unsupported during capture: \
             post-capture optimize_use_clone can diverge from captured MIR"
                .into(),
        );
    }
    let mut cur_gen = Some(def.to_def_id());
    while let Some(did) = cur_gen {
        let gens = tcx.generics_of(did);
        for param in &gens.own_params {
            if !matches!(param.kind, ty::GenericParamDefKind::Lifetime) {
                return Err(
                    "generic functions require quantified instantiation obligations".into(),
                );
            }
        }
        cur_gen = gens.parent;
    }
    crate::mono::check_closed_definition_bounds(tcx, def.to_def_id())?;
    let bound_sig = tcx.fn_sig(def).instantiate_identity();
    let normalized_sig = tcx
        .try_normalize_erasing_regions(TypingEnv::fully_monomorphized(), bound_sig)
        .map_err(|_| "failed to normalize stubbed function signature".to_owned())?;
    // Instantiate late-bound lifetime parameters with `ReErased` before
    // querying `tcx.layout_of` inside `ty(...)`; calling `skip_binder()`
    // directly would leak escaping `ReBound` regions into `check_vec_layout`
    // / `verify_addressable_option_layout` and ICE.
    let signature = tcx.instantiate_bound_regions_with_erased(normalized_sig);
    if signature.has_non_region_param()
        || signature.has_non_region_infer()
        || signature.references_error()
    {
        return Err("stubbed function signature remains generic or erroneous".into());
    }
    let abi = admitted_abi_kind(tcx, signature, true)?;
    codegen_attrs_for_def_with_options(tcx, def.to_def_id(), false, true, false, false)?;
    let (ret_ty, local_tys) = types::with_aliasing_mode(aliasing_mode, || {
        let ret_ty = ty(tcx, signature.output())?;
        let mut local_tys = Vec::with_capacity(1 + signature.inputs().len());
        local_tys.push(ret_ty.clone());
        for &input in signature.inputs() {
            local_tys.push(ty(tcx, input)?);
        }
        Ok::<_, String>((ret_ty, local_tys))
    })?;
    let _ = ret_ty;
    let (tb_local_facts, tb_struct_field_facts) = tb_meta::extract_stub_tb_local_facts(
        tcx,
        TypingEnv::fully_monomorphized(),
        signature.output(),
        signature.inputs(),
        &local_tys,
        aliasing_mode,
    )?;
    let arg_count = signature.inputs().len();
    let identity = item_identity(tcx, def.to_def_id());
    let extracted = ExtractedBody {
        arg_count,
        is_unsafe: signature.safety().is_unsafe(),
        target_feature: ir::X86Requirement::new(),
        local_tys,
        blocks: Vec::new(),
        faulting_blocks: Vec::new(),
        faulting_items: Vec::new(),
        faulting_reference: None,
        identity,
        is_external: true,
        abi,
        local_callees: Vec::new(),
        instances: Vec::new(),
        fn_ptr_refs: Vec::new(),
        callees: BTreeSet::new(),
        ffi_export: None,
        aliasing_mode,
        runs_library_body: false,
        tb_local_facts,
        tb_struct_field_facts,
        tb_cell_vecs: false,
    };
    let _ = extracted.clone().resolve(&BTreeMap::new(), &[])?;
    let mut dyn_info = BodyDynInfo::default();
    types::collect_dyn_in_ty(tcx, signature.output(), &mut dyn_info.dyn_traits);
    for &input in signature.inputs() {
        types::collect_dyn_in_ty(tcx, input, &mut dyn_info.dyn_traits);
    }
    Ok((extracted, dyn_info))
}

/// Only the explicit drop-contract path uses a struct as the callee id.
/// Reconstruct the consuming signature from its lifetime-erased type.
pub(crate) fn extract_drop_stub(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
    aliasing_mode: ir::AliasingMode,
) -> Result<ExtractedBody<'_>> {
    let env = TypingEnv::fully_monomorphized();
    let raw = tcx.type_of(def).instantiate_identity();
    let t = tcx
        .try_normalize_erasing_regions(env, raw)
        .map_err(|_| "unnormalizable lease type".to_string())?;
    let handle = types::with_aliasing_mode(aliasing_mode, || ty(tcx, t))?;
    if !has_lease_drop_contract(def.to_def_id())
        || !matches!(&handle, ir::Ty::OpaqueHandle(layout) if layout.size() > 0)
        || !t.needs_drop(tcx, env)
        || (!t.is_freeze(tcx, env)
            && !(types::owned_service(def.to_def_id())
                && types::service_token(tcx, t).as_ref() == Some(&handle)))
        || !t.is_unpin(tcx, env)
        || !matches!(*t.kind(), ty::Adt(adt, _) if !adt.repr().packed() && adt.did() == def.to_def_id())
    {
        return Err("drop contract requires a movable, nonempty byte lease with drop glue".into());
    }
    let extracted = ExtractedBody {
        arg_count: 1,
        is_unsafe: false,
        target_feature: ir::X86Requirement::new(),
        local_tys: vec![ir::Ty::Unit, handle],
        blocks: Vec::new(),
        faulting_blocks: Vec::new(),
        faulting_items: Vec::new(),
        faulting_reference: None,
        identity: drop_stub_identity(tcx, def),
        runs_library_body: false,
        is_external: true,
        abi: ir::AbiKind::Rust,
        local_callees: Vec::new(),
        instances: Vec::new(),
        fn_ptr_refs: Vec::new(),
        callees: BTreeSet::new(),
        ffi_export: None,
        aliasing_mode,
        tb_local_facts: Vec::new(),
        tb_struct_field_facts: Vec::new(),
        tb_cell_vecs: false,
    };
    let _ = extracted.clone().resolve(&BTreeMap::new(), &[])?;
    Ok(extracted)
}

fn drop_stub_identity(tcx: TyCtxt<'_>, def: LocalDefId) -> String {
    format!("rust-path-v1::drop-glue::<{}>", canonical_def_path(tcx, def))
}

/// Translate the provider's exact body under `aliasing_mode`, evaluating all
/// `required_consts` compile-time obligations before admitting the body.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L265-L271
pub(crate) fn extract_body_with_aliasing<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    body: &mir::Body<'tcx>,
    features: crate::capture::FeaturePolicy<'_>,
    allow_foreign_exports: bool,
    aliasing_mode: ir::AliasingMode,
) -> Result<(ExtractedBody<'tcx>, BodyDynInfo<'tcx>)> {
    body_inner(
        tcx,
        def,
        None,
        body,
        TypingEnv::fully_monomorphized(),
        features,
        allow_foreign_exports,
        aliasing_mode,
    )
}

/// Translate an explicitly monomorphized body validated by [`crate::mono`]
/// under default Profile v2 aliasing.
#[allow(dead_code)]
pub(crate) fn extract_instantiated_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    resolved: &crate::mono::ResolvedMonoBody<'tcx>,
    features: crate::capture::FeaturePolicy<'_>,
    allow_foreign_exports: bool,
) -> Result<(ExtractedBody<'tcx>, BodyDynInfo<'tcx>)> {
    extract_instantiated_body_with_aliasing(
        tcx,
        resolved,
        features,
        allow_foreign_exports,
        ir::AliasingMode::NoAliasingV2,
    )
}

/// Translate an explicitly monomorphized body validated by [`crate::mono`]
/// under `aliasing_mode`.
pub(crate) fn extract_instantiated_body_with_aliasing<'tcx>(
    tcx: TyCtxt<'tcx>,
    resolved: &crate::mono::ResolvedMonoBody<'tcx>,
    features: crate::capture::FeaturePolicy<'_>,
    allow_foreign_exports: bool,
    aliasing_mode: ir::AliasingMode,
) -> Result<(ExtractedBody<'tcx>, BodyDynInfo<'tcx>)> {
    body_inner(
        tcx,
        resolved.resolved_local,
        Some(resolved.instance),
        &resolved.body,
        resolved.typing_env,
        features,
        allow_foreign_exports,
        aliasing_mode,
    )
}

fn body_inner<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    instance: Option<ty::Instance<'tcx>>,
    body: &mir::Body<'tcx>,
    typing_env: TypingEnv<'tcx>,
    features: crate::capture::FeaturePolicy<'_>,
    allow_foreign_exports: bool,
    aliasing_mode: ir::AliasingMode,
) -> Result<(ExtractedBody<'tcx>, BodyDynInfo<'tcx>)> {
    types::with_aliasing_mode(aliasing_mode, || {
        body_inner_in_mode(
            tcx,
            def,
            instance,
            body,
            typing_env,
            features,
            allow_foreign_exports,
            aliasing_mode,
        )
    })
}

// Keep the diagnostic pass and the ordinary translator in agreement on
// which local slots may use a private iterator representation. The latter
// also checks every use before it can publish the translated body.
fn local_decl_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    raw: ty::Ty<'tcx>,
    idx: usize,
    body: &mir::Body<'tcx>,
    used: bool,
) -> Result<ir::Ty> {
    let arg_count = body.arg_count;
    if idx == 2
        && arg_count == 2
        && let Some(t) =
            types::prefix_argument(tcx, raw, body.local_decls[mir::Local::from_usize(1)].ty)?
    {
        return Ok(t);
    }
    if (idx > arg_count && used
        || idx == 0 && calls::entry_map(tcx, raw).is_some()
        || idx == 1 && arg_count == 4 && calls::pair_map(tcx, raw).is_some())
        && !calls::ordinary_owned_iter(tcx, body, mir::Local::from_usize(idx))
        && let Some(iter) = calls::slice_iter_local(tcx, raw)?
    {
        // iteratorUsesValidFromV2 checks the factory even when selected
        // by itself, with no caller to check its argument count.
        if idx == 0
            && arg_count != 1
            && types::current_aliasing_mode() == ir::AliasingMode::TreeBorrowsV3
        {
            return Err("an entry map factory requires exactly one argument in Tree Borrows".into());
        }
        return Ok(iter);
    }
    if let Some(t) = types::fresh_local(tcx, body, idx) {
        return Ok(t);
    }
    ir::dead_local_ty(idx, arg_count, used, ty(tcx, raw))
        .or_else(|err| types::buffer_argument(tcx, body, idx).ok_or(err))
}

fn body_inner_in_mode<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    instance: Option<ty::Instance<'tcx>>,
    body: &mir::Body<'tcx>,
    typing_env: TypingEnv<'tcx>,
    features: crate::capture::FeaturePolicy<'_>,
    allow_foreign_exports: bool,
    aliasing_mode: ir::AliasingMode,
) -> Result<(ExtractedBody<'tcx>, BodyDynInfo<'tcx>)> {
    // Refuse intrinsics before reading the body: calls to an intrinsic need
    // not execute its fallback body. Once `#![feature(intrinsics)]` is
    // enabled, `intrinsic_raw` "Determines whether an item is an intrinsic"
    // from the `#[rustc_intrinsic]` attribute, even when the function has a
    // fallback body. Calls resolve to `ty::InstanceKind::Intrinsic(def_id)`,
    // and `LowerIntrinsics`, which runs before `Runtime(PostCleanup)`,
    // rewrites calls by intrinsic name in this crate and downstream: a call
    // to `unreachable` becomes `TerminatorKind::Unreachable` even when the
    // fallback body is a benign loop. A contract verified for the fallback
    // body therefore need not describe what callers execute.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/context.rs#L2667-L2673
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/util.rs#L1669-L1689
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_ty_utils/src/instance.rs#L35-L37
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/lib.rs#L649-L663
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/lower_intrinsics.rs#L17-L25
    if let Some(intrinsic) = tcx.intrinsic(def) {
        return Err(format!(
            "intrinsic `{}` is unsupported: calls need not execute its fallback body",
            intrinsic.name
        ));
    }
    // RUSTC-WORKAROUND(#4365): MIR UB checks survive only under this flag.
    // Defense in depth: `-Zmir-preserve-ub` disables `RemovePlaceMention` and
    // trivial `SwitchInt` read erasure before `Runtime(PostCleanup)`.
    if !tcx.sess.opts.unstable_opts.mir_preserve_ub {
        return Err(
            "capture requires -Zmir-preserve-ub so PlaceMention and SwitchInt \
             UB checks survive Runtime(PostCleanup)"
                .into(),
        );
    }
    // RUSTC-WORKAROUND(#4364): codegen rewrites `Use` calls after capture.
    // Defense in depth: re-enforce the closed positive `#![feature(...)]`
    // allowlist and explicitly refuse `#![feature(ergonomic_clones)]` before
    // per-body translation. Post-capture `optimize_use_clone` in
    // `rustc_codegen_ssa` ("Replace `clone` calls that come from `use`
    // statements with direct copies if possible", guarded by
    // `if tcx.features().ergonomic_clones()`) rewrites `CallSource::Use` calls
    // on `&T` (`T: Copy`) to bitwise copies after `Runtime(PostCleanup)`.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/mir/mod.rs#L217-L224
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/mir/mod.rs#L350-L407
    crate::capture::check_allowed_features(tcx, features)?;
    if tcx.features().ergonomic_clones() {
        return Err(
            "#![feature(ergonomic_clones)] is unsupported during capture: \
             post-capture optimize_use_clone can diverge from captured MIR"
                .into(),
        );
    }
    // The phase determines the meaning and allowed grammar of MIR. The
    // compiler's phase field records progress through "desugaring and
    // optimization". Refuse another phase instead of guessing how to normalize
    // it into the syntax modeled here.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L211-L216
    if body.phase != MirPhase::Runtime(RuntimePhase::PostCleanup) {
        return Err(format!("unexpected MIR phase: {:?}", body.phase));
    }
    // For injected bodies, "Everything that comes before this `MirPhase`
    // should be skipped." The phase alone cannot establish ordinary lowering.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L302-L309
    if body.injection_phase.is_some() {
        return Err("compiler-injected MIR is unsupported".into());
    }
    // An error-tainted body is not compiler approval. Coroutine state and
    // rust-call tuple spreading need entry/continuation rules absent from this
    // IR. `spread_arg` passes "its individual components at the LLVM level";
    // treating that as ordinary flat arguments would change the call contract.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L227-L257
    if body.tainted_by_errors.is_some() || body.coroutine.is_some() || body.spread_arg.is_some() {
        return Err("tainted, coroutine or spread-argument body is unsupported".into());
    }
    // Everything below describes the body in which some library calls are
    // replaced by the library's own MIR.
    let expansion = expand::expand_library_calls(tcx, typing_env, body);
    let body = &*expansion.body;
    eval_required_consts(tcx, typing_env, body)?;
    // Unrequested generic entry points would require quantified instantiation
    // obligations; compiler completion alone does not prove every future
    // instantiation. Explicit concrete instantiations are admitted only after
    // `mono::instantiate_body` resolves and validates concrete args and trait
    // obligations.
    // `Generics` describes "the formal type/lifetime parameters associated
    // with an item or method", optionally starting with `Self`, and `count`
    // is `self.parent_count + self.own_params.len()`. A method therefore also
    // counts its parent's parameters, including a trait's implicit `Self`.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/generics.rs#L112-L116
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/generics.rs#L153-L156
    let (signature, identity) = match instance {
        // A closure's MIR has an untupled signature. Use the same
        // arguments for the body, the environment and the call target.
        inst if tcx.def_kind(def) == rustc_hir::def::DefKind::Closure => (
            closures::closure_body_signature(tcx, def, body, typing_env, inst)?,
            match inst {
                Some(inst) => instance_identity(tcx, inst),
                None => item_identity(tcx, def.to_def_id()),
            },
        ),
        None => {
            // Admit uninstantiated bodies whose own and parent generics are
            // all `GenericParamDefKind::Lifetime` (of `Lifetime`, `Type`, and
            // `Const`) and whose predicates (`predicates_of` returns "the
            // (elaborated) *predicates* of the definition ... that must be
            // proven true at usage sites") are checked outlives bounds or
            // closed trait facts
            // ([`crate::mono::check_closed_definition_bounds`]). Walking
            // `parent` covers impl and trait parameters, including a trait's
            // implicit `Self` (a `Type` parameter). Lifetime parameters select
            // no runtime value or layout: [`ty`] ignores the region of
            // `ty::Ref`, so every instantiation of such a body captures to the
            // same IR. No outlives hypothesis is assumed by that IR.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/generics.rs#L12-L17
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/generics.rs#L112-L121
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/queries.rs#L416-L423
            let mut cur_gen = Some(def.to_def_id());
            while let Some(did) = cur_gen {
                let gens = tcx.generics_of(did);
                for param in &gens.own_params {
                    if !matches!(param.kind, ty::GenericParamDefKind::Lifetime) {
                        return Err(
                            "generic functions require quantified instantiation obligations".into(),
                        );
                    }
                }
                cur_gen = gens.parent;
            }
            crate::mono::check_closed_definition_bounds(tcx, def.to_def_id())?;
            // With only lifetime generics, every instantiation has the same
            // region-erased signature. Normalize projections and
            // instantiate late-bound regions with `ReErased` so signature types
            // forwarded to `ffi_exports::extract_export` never retain
            // unnormalized aliases or escaping `ReBound` regions.
            let bound_sig = tcx.fn_sig(def).instantiate_identity();
            let normalized_sig = tcx
                .try_normalize_erasing_regions(typing_env, bound_sig)
                .map_err(|_| "failed to normalize function signature".to_owned())?;
            let sig = tcx.instantiate_bound_regions_with_erased(normalized_sig);
            (sig, item_identity(tcx, def.to_def_id()))
        }
        Some(inst) => {
            let bound_sig = tcx.fn_sig(def).instantiate(tcx, inst.args);
            let normalized_sig = tcx
                .try_normalize_erasing_regions(typing_env, bound_sig)
                .map_err(|_| "failed to normalize instantiated function signature".to_owned())?;
            let sig = tcx.instantiate_bound_regions_with_erased(normalized_sig);
            if sig.has_non_region_param() || sig.has_non_region_infer() || sig.references_error() {
                return Err("instantiated function signature remains generic or erroneous".into());
            }
            (sig, instance_identity(tcx, inst))
        }
    };
    // Admit non-variadic `extern "Rust"`, `extern "C"` (`unwind: false`), and
    // Linux `extern "system"` (`unwind: false`, identical to `extern "C"` on
    // Linux). Keep C-variadic functions, every `unwind: true` ABI, and all
    // other calling conventions refused fail-closed.
    // `abi` returns the ABI "including the unwind flag", `c_variadic` answers
    // "Do the function arguments end with a C-style variadic argument?", and
    // `ExternAbi::Rust` is the native Rust ABI ("that's us!").
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/ty_kind.rs#L871-L890
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/ty_kind.rs#L929-L935
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/extern_abi.rs#L31-L32
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/abi_map.rs#L108-L117
    let abi = admitted_abi_kind(tcx, signature, allow_foreign_exports)?;
    closures::check_closure_escapes(tcx, def, instance, &expansion)?;
    if aliasing_mode != ir::AliasingMode::ConcurrentV2 {
        atomic::check_body(tcx, body)?;
    }
    // Codegen attributes can make calls execute another definition or add
    // entry and link-time obligations that the signature does not record.
    // Foreign-ABI export definitions additionally admit `#[no_mangle]` and
    // `#[export_name = ...]` (recorded in `ffi_exports.json`), while refusing
    // `#[track_caller]` (whose implicit caller-location ABI parameter C callers
    // do not supply) and keeping every other codegen attribute refused.
    let admit_feature = abi.is_rust() && instance.is_none()
        && aliasing_mode != ir::AliasingMode::ConcurrentV2
        && tcx.def_kind(def) == rustc_hir::def::DefKind::Fn;
    codegen_attrs_for_def_with_options(
        tcx, def.to_def_id(), abi.is_rust(), false, !abi.is_rust(), admit_feature,
    )?;
    let target_feature = crate::mir_shared::x86_requirement(tcx, def.to_def_id())?;
    // A cleanup block "lies on an unwind path", and "Unwind blocks must only
    // branch to other unwind blocks." On non-Rust ABIs (`!abi.is_rust()`),
    // refuse every cleanup block before translating locals (preserving
    // diagnostic precedence when a droppable local also has an unsupported
    // type). Under `-Cpanic=abort` for Rust-ABI bodies
    // (`PanicStrategy::Abort`), non-foreign Rust/sysroot calls, `Assert`s, and
    // `Drop`s cannot unwind, so after verifying that no normal edge enters any
    // cleanup block ([`drops::validate_dead_cleanup_blocks`]), cleanup blocks
    // are erased to empty `Terminator::Unsupported` (`cleanup: false`) blocks
    // while preserving all basic-block indices, and `UnwindAction::Cleanup(_)`
    // edges targeting them lower to `ir::UnwindAction::Unreachable`. Under
    // `-Cpanic=unwind` for Rust-ABI bodies (`PanicStrategy::Unwind`), validate
    // cleanup-boundary invariants ([`drops::validate_unwind_cleanup_blocks`])
    // and capture cleanup blocks, `UnwindAction::Cleanup`, `UnwindResume`, and
    // `UnwindTerminate` live into Profile v2.
    let elide_dead_cleanup_blocks =
        abi.is_rust() && tcx.sess.panic_strategy() == rustc_target::spec::PanicStrategy::Abort;
    let cleanup_blocks_owned = if elide_dead_cleanup_blocks {
        Some(drops::validate_dead_cleanup_blocks(&body.basic_blocks)?)
    } else if abi.is_rust() && tcx.sess.panic_strategy().unwinds() {
        Some(drops::validate_unwind_cleanup_blocks(&body.basic_blocks)?)
    } else {
        if let Some((id, _)) = body
            .basic_blocks
            .iter_enumerated()
            .find(|(_, block)| block.is_cleanup)
        {
            return Err(format!(
                "cleanup block {id:?} is unsupported: export has a local with drop glue; \
                 `Drop::drop` may unwind, so rustc emits cleanup blocks"
            ));
        }
        None
    };
    let unwind_mode = match (elide_dead_cleanup_blocks, cleanup_blocks_owned.as_deref()) {
        (true, Some(blocks)) => drops::UnwindMode::EraseDeadCleanup(blocks),
        (false, Some(blocks)) => drops::UnwindMode::LiveCleanup(blocks),
        _ => drops::UnwindMode::RefuseCleanup,
    };
    // Preserve all compiler local indices and block indices, including unused
    // locals and unreachable blocks. The compiler places arguments "Starting
    // at local 1" and block references index its basic-block vector. Filtering
    // or renumbering would change the subject and require a separate proof.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L207-L209
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L235-L251
    // A dead local whose type the model cannot express is kept with type `()`
    // ([`ir::dead_local_ty`]), so it does not refuse the body. For
    // unconditionally diverging panic-formatting tails and `-Cpanic=abort`
    // dead cleanup blocks ([`compute_panic_format_erasure`]), erased blocks
    // keep their indices as empty `Terminator::Unsupported` blocks and
    // erased-only locals keep their indices retyped to `()` (with remaining
    // live-block storage markers lowered to `Nop`), which is sound because
    // erased blocks fault `.unsupported` if reachable and erased locals have
    // no non-storage use outside them. Erased blocks leading to a panic that
    // `calls::panic_format` admits instead become `PanicAbort` blocks, some
    // after the steps of a `PanicSequence`, and the `!` locals they write keep
    // type `!`.
    let panic_erasure =
        compute_panic_format_erasure(tcx, typing_env, body, unwind_mode)?;
    check_nested_mut_ref_copies(tcx, body, &panic_erasure.erased_blocks)?;
    let mentioned = mentioned_locals(body, &panic_erasure);
    let mut local_tys = body
        .local_decls
        .iter_enumerated()
        .map(|(local, decl)| {
            let idx = local.as_usize();
            if panic_erasure.never_locals[idx] {
                Ok(ir::Ty::Never)
            } else if panic_erasure.erased_locals[idx] {
                Ok(ir::Ty::Unit)
            } else {
                local_decl_ty(tcx, decl.ty, idx, body, mentioned[idx])
                    .map_err(|error| expansion.at_local(local, error))
            }
        })
        .collect::<Result<Vec<_>>>()?;
    calls::check_iter_uses(tcx, typing_env, body, &local_tys)?;
    // Enforce the Profile v2 local type fragment before lowering statements so
    // disallowed local types (e.g. `&&T` or `*const &T`) report the type
    // boundary error rather than secondary statement errors inside the body.
    // The full mixed ref/raw-pointer check runs after promoting single-purpose
    // shared `Box<P>` deref temps to `BoxAsRef`. Only non-argument `*const P`
    // locals can be promoted. Check such a local here as the `&P` it may
    // be promoted to, since `&P` admits owned pointees (such as `[S]`
    // for a struct `S`) that `*const P` does not; `ir::Body::try_new`
    // re-checks every local after promotion, so an unpromoted one is still
    // refused. A raw pointer to a `Vec` or `Box` handle is never a promotion
    // candidate (the temporary points at the box's pointee), so it is
    // checked as itself.
    // `FakeForPtrMetadata` temporaries are pre-classified here, exempted from
    // the mixing check, and independently re-validated on the lowered
    // `ir::Body` in `ir::Body::try_new_with_callees`.
    let fake_meta_locals =
        collect_mir_fake_ptr_metadata_locals(body, &local_tys, &panic_erasure.erased_blocks);
    let promotable_view: Vec<ir::Ty> = local_tys
        .iter()
        .enumerate()
        .map(|(i, t)| match t {
            ir::Ty::RawPtr {
                mutability: ir::Mutability::Shared,
                pointee,
            } if i > body.arg_count
                && !matches!(&**pointee, ir::Ty::Vec { .. } | ir::Ty::Box { .. }) =>
            {
                ir::Ty::Ref {
                    mutability: ir::Mutability::Shared,
                    pointee: pointee.clone(),
                }
            }
            _ => t.clone(),
        })
        .collect();
    let check_fragment = |tys: &[ir::Ty]| match aliasing_mode {
        ir::AliasingMode::NoAliasingV2 | ir::AliasingMode::ConcurrentV2 => {
            ir::validate_local_ty_fragment(tys, aliasing_mode)
        }
        ir::AliasingMode::TreeBorrowsV3 => ir::validate_local_tb_fragment(tys),
    };
    check_fragment(&promotable_view).map_err(|error| {
        let refused =
            promotable_view.iter().position(|t| check_fragment(std::slice::from_ref(t)).is_err());
        match refused {
            Some(local) => expansion.at_local(mir::Local::from_usize(local), error),
            None => error,
        }
    })?;
    let mut local_callees = Vec::new();
    let mut seen_callees = BTreeSet::new();
    let mut callees = BTreeSet::new();
    // RUSTC-WORKAROUND(#4367): `Box` deref temporaries are promoted after
    // lowering, so only the unpromotable locals are checked here.
    let mut instances = Vec::new();
    let mut fn_ptr_refs = Vec::new();
    let unpromotable_tys: Vec<ir::Ty> = local_tys
        .iter()
        .enumerate()
        .map(|(i, t)| match t {
            ir::Ty::RawPtr {
                mutability: ir::Mutability::Shared,
                ..
            } if i > body.arg_count => ir::Ty::Unit,
            _ => t.clone(),
        })
        .collect();
    // Defer the mix check for a possible single-array store. Its mutable
    // raw temporaries cannot be classified until blocks are available.
    // Body construction always checks the complete lowered use chain.
    let possible_store = aliasing_mode == ir::AliasingMode::NoAliasingV2
        && body.arg_count == 2
        && matches!(local_tys.get(1),
            Some(ir::Ty::Ref { mutability: ir::Mutability::Mut, pointee })
                if matches!(&**pointee, ir::Ty::Array { .. }));
    if !possible_store {
        ir::validate_local_tys_for_mode(&unpromotable_tys, &fake_meta_locals, aliasing_mode)?;
    }
    let mut closure_temps = closures::ClosureTemps::new(local_tys.len(), body.basic_blocks.len());
    let mut blocks = body
        .basic_blocks
        .iter_enumerated()
        .map(|(id, block)| {
            let block_cleanup = if elide_dead_cleanup_blocks {
                false
            } else {
                block.is_cleanup
            };
            if panic_erasure.erased_blocks[id.as_usize()] {
                if let Some(sequence) = &panic_erasure.panic_sequences[id.as_usize()] {
                    let statements = sequence.statements(tcx, typing_env, &mut closure_temps)?;
                    let panic = RawTerminator::Resolved(sequence.panic.clone());
                    return Ok((statements, panic, block_cleanup));
                }
                let abort = panic_erasure.abort_terminators[id.as_usize()].clone();
                return Ok((
                    Vec::new(),
                    RawTerminator::Resolved(abort.unwrap_or(ir::Terminator::Unsupported)),
                    block_cleanup,
                ));
            }
            collect_block_callees(tcx, typing_env, body, block, &mut callees);
            let mut statements = block
                .statements
                .iter()
                .enumerate()
                .map(|(index, stmt)| {
                    if panic_erasure.is_erased_storage_stmt(&stmt.kind) {
                        return Ok(ir::Statement::Nop);
                    }
                    let mut fn_ptrs = FnPtrCollector {
                        instances: &mut instances,
                        fn_ptr_refs: &mut fn_ptr_refs,
                    };
                    statement_with_fn_ptrs(
                        tcx,
                        typing_env,
                        &body.local_decls,
                        &stmt.kind,
                        Some(&mut fn_ptrs),
                    )
                    .map_err(|error| expansion.at(id, &format!("statement {index}"), error))
                })
                .collect::<Result<Vec<_>>>()?;
            // The terminator "should generally ONLY be `None` during
            // construction"; a provided body without one is malformed.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L1327-L1335
            let term = block.terminator.as_ref().ok_or("missing terminator")?;
            let terminator = terminator(
                tcx,
                typing_env,
                body,
                id,
                block_cleanup,
                &term.kind,
                &mut instances,
                &mut fn_ptr_refs,
                unwind_mode,
                &mut closure_temps,
            )
            .map_err(|error| expansion.at_terminator(id, error))?;
            // Untupled closure arguments and elaborated drop preludes are
            // emitted before the lowered terminator (`ClosureTemps`).
            statements.extend(closure_temps.take_prelude());
            Ok((statements, terminator, block_cleanup))
        })
        .collect::<Result<Vec<_>>>()?;
    let (extra_tys, extra_raw_tys, extra_blocks) = closure_temps.into_parts();
    blocks.extend(extra_blocks);
    for (_, term, _) in &blocks {
        if let RawTerminator::SnapshotCall { op, .. } = term {
            callees.insert(format!("rust-path-v1::{}", op.path(tcx)));
        }
        let targets: &[CalleeRef] = match term {
            RawTerminator::LocalCall { callee, .. } => &[CalleeRef::Local(*callee)],
            RawTerminator::LocalCallNe { eq_callee, .. } => std::slice::from_ref(eq_callee),
            RawTerminator::LocalCallVia { callee, .. } => std::slice::from_ref(callee),
            RawTerminator::LocalChainNext { kept, inserted, .. } => &[*kept, *inserted],
            _ => &[],
        };
        for target in targets {
            let CalleeRef::Local(callee) = target else { continue };
            if !seen_callees.insert(callee.local_def_index.as_u32()) {
                continue;
            }
            local_callees.push(*callee);
            // A `CallNe`, `CallVia`, or synthesized user `Drop::drop` callee is
            // reached through a path that `collect_block_callees` does not see,
            // so record its identity here too: sharding orders bodies and
            // computes callee shards from `callees`. An uninstantiated callee's
            // identity is `item_identity`, as for a `Body`; monomorphic
            // `CalleeRef::Instance` targets come from `instances` below.
            callees.insert(if has_lease_drop_contract(callee.to_def_id()) {
                drop_stub_identity(tcx, *callee)
            } else {
                item_identity(tcx, callee.to_def_id())
            });
        }
    }
    local_tys.extend(extra_tys);
    promote_box_as_ref(body.arg_count, &mut local_tys, &mut blocks);
    let (tb_local_facts, tb_struct_field_facts) = tb_meta::extract_body_tb_local_facts(
        tcx,
        typing_env,
        body,
        &panic_erasure.erased_locals,
        &panic_erasure.never_locals,
        &local_tys,
        &extra_raw_tys,
        aliasing_mode,
    )?;
    let tb_cell_vecs = tb_meta::body_has_cell_vec(
        tcx,
        typing_env,
        body,
        &local_tys,
        &extra_raw_tys,
        aliasing_mode,
    )?;
    // fn_sig lowers ordinary declarations with "sig.header.safety()";
    // lower_fn_ty preserves it with ".set_safety(safety)". FnSig::safety
    // delegates to the getter documented as "Returns the safety mode."
    // hir::Safety::is_unsafe is "!self.is_safe()", with Unsafe/Safe mapped
    // to false/true by is_safe. Read declaration safety from that signature,
    // not from whether this scalar MIR happens to contain unsafe operations.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir_analysis/src/collect.rs#L1066-L1084
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir_analysis/src/hir_ty_lowering/mod.rs#L3434-L3458
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/ty_kind.rs#L882-L885
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/ty_kind.rs#L925-L927
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/hir.rs#L4610-L4621
    //
    // The model uses this bit to decide whether reviewed caller requirements
    // apply. `safe_target_features` records "Whether the function was
    // declared safe, but has target features". Such functions get the CPU
    // requirement alone. An actual unsafe fn retains both requirements.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/middle/codegen_fn_attrs.rs#L86-L87
    // The codegen gate excludes section attributes on all definitions and
    // excludes unsafe symbol attributes on Rust-ABI definitions; for opt-in
    // foreign-ABI definitions (`--allow-foreign-exports`), non-reserved
    // `#[no_mangle]`/`#[export_name]` bindings are recorded in
    // `ffi_exports.json` alongside the residual `ambient.symbol_binding`
    // obligation. Pointer-free syntax alone does not authorize treating an
    // unsafe declaration as an unrestricted safe entry point.
    let ffi_export = if !abi.is_rust() {
        Some(crate::ffi_exports::extract_export(
            tcx, def, instance, signature, &identity, abi, typing_env,
        )?)
    } else {
        None
    };
    for &callee_ref in &fn_ptr_refs {
        if let CalleeRef::Local(callee) = callee_ref
            && seen_callees.insert(callee.local_def_index.as_u32())
        {
            local_callees.push(callee);
            callees.insert(item_identity(tcx, callee.to_def_id()));
        }
    }
    // Whoever gets a closure or a function item from this body can call it,
    // although no captured body may do so. So what it runs belongs to the
    // function that returns it: otherwise the claim would not name it.
    for callee in closures::held_callables(tcx, typing_env, body.return_ty())? {
        match callee {
            LocalCallTarget::Def(callee) => {
                if seen_callees.insert(callee.local_def_index.as_u32()) {
                    local_callees.push(callee);
                    callees.insert(item_identity(tcx, callee.to_def_id()));
                }
            }
            LocalCallTarget::Instance(instance) => {
                instance_slot(&mut instances, instance);
            }
        }
    }
    // A generic callee is recorded under its instance identity
    // (`collect_local_callee_identities`), the identity its captured body
    // gets, so sharding sees the edge.
    for &instance in &instances {
        callees.insert(instance_identity(tcx, instance));
    }
    let faulting_blocks = faulting::blocks(
        body,
        |block| {
            let (statements, terminator, _) = &blocks[block];
            statements.is_empty()
                && matches!(terminator, RawTerminator::Resolved(ir::Terminator::Unsupported))
        },
        |block| {
            let (_, terminator, _) = &blocks[block];
            matches!(
                terminator,
                RawTerminator::Resolved(ir::Terminator::CoreCall {
                    op: ir::CoreCallOp::PanicAbort,
                    ..
                })
            )
        },
    );
    let faulting_items = faulting::mentioned_items(tcx, body, &faulting_blocks);
    let extracted = ExtractedBody {
        arg_count: body.arg_count,
        target_feature,
        is_unsafe: signature.safety().is_unsafe() && !tcx.codegen_fn_attrs(def).safe_target_features,
        local_tys,
        blocks,
        faulting_blocks,
        faulting_items,
        faulting_reference: None,
        identity,
        is_external: false,
        abi,
        local_callees,
        instances,
        fn_ptr_refs,
        callees,
        ffi_export,
        aliasing_mode,
        runs_library_body: expansion.runs_library_body(),
        tb_local_facts,
        tb_struct_field_facts,
        tb_cell_vecs,
    };
    // Run single-body structural and type validation immediately so an
    // unsupported body reports its diagnostic even before cross-body
    // resolution.
    let mut dummy_indices = BTreeMap::new();
    for callee in &extracted.local_callees {
        dummy_indices.insert(callee.local_def_index.as_u32(), 0);
    }
    let dummy_instance_indices = vec![0; extracted.instances.len()];
    let dummy_snapshots = extracted.snapshot_ops().map(|op| (op, 0)).collect();
    let _ = extracted.clone().resolve_with_vtables(
        &dummy_indices,
        &dummy_instance_indices,
        Vec::new(),
        &dummy_snapshots,
    )?;
    let dyn_info = types::collect_dyn_uses_from_body(
        tcx,
        typing_env,
        body,
        &mentioned,
        &panic_erasure.erased_blocks,
    );
    Ok((extracted, dyn_info))
}
