// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

mod field_view;
use std::{
    cell::{Cell, RefCell},
    collections::{HashMap, HashSet},
};

pub(super) use field_view::{
    buffer_argument, fresh_field, fresh_local, service, shared_service_field, unread,
};
use rustc_abi::{
    BackendRepr, FieldIdx, FieldsShape, HasDataLayout, Integer, Primitive, Size, TagEncoding,
    VariantIdx, Variants,
};
use rustc_ast::Mutability;
use rustc_hir as hir;
use rustc_middle::{
    mir,
    ty::{
        self, TyCtxt, TypeVisitableExt, TypingEnv,
        trait_def::{ImplRestrictionKind, TraitSpecializationKind},
    },
};
use rustc_span::def_id::DefId;
use sha2::{Digest, Sha256};

use super::{
    Result,
    atomic::{is_core_atomic, raw_ptr_pointee_ty},
    calls::{
        CoreRange, core_def_path, core_or_alloc_def_path, core_range, is_core_manually_drop_adt,
        is_core_maybe_uninit_adt, is_core_option, is_global_allocator, top_level_non_null_ty,
    },
    canonical_def_path,
    fn_ptrs::refuse_hidden_bounds,
    generics::{
        canonical_def_path_with_args, check_shadowed_def_id,
        find_shadowed_local_def_in_args_visited,
    },
    tb_meta::{is_sysroot_cell, is_sysroot_unsafe_cell},
};
use crate::{
    ctfe,
    ir::{self, IntTy, IntWidth},
    mir_shared::closures_by_path,
};

#[derive(Clone, Copy, Default)]
struct StubUses {
    borrowed: bool,
    size_query: bool,
    byte_reader: bool,
    byte_writer: bool,
    drop_glue: bool,
    snapshot: bool,
    shared_arg: bool,
    resolver: bool,
    release_queue: Option<DefId>,
    constructor: bool,
    cloned: bool,
}

thread_local! {
    // A borrowed occurrence requires one representation that is valid
    // in memory and when moved. A value-only signature can stay immediate.
    static SHARED_OWNERS: RefCell<HashSet<DefId>> = RefCell::new(HashSet::new());
    static STUB_HANDLES: RefCell<HashMap<DefId, StubUses>> = RefCell::new(HashMap::new());
    static STUB_GIVES_REFS: Cell<bool> = const { Cell::new(false) };
}

/// Local structs named by a stub signature in this capture only. Restrict
/// discovery to function signatures already accepted by the stub index.
/// Inspecting definition ids needs no layout queries under the binder.
pub(crate) fn enter_stub_scope(
    tcx: TyCtxt<'_>,
    stubs: impl Iterator<Item = DefId>,
    drop_glue: impl Iterator<Item = DefId>,
    snapshots: bool,
    owners: impl Iterator<Item = DefId>,
    mode: ir::AliasingMode,
) -> impl Drop {
    struct Restore(HashMap<DefId, StubUses>, HashSet<DefId>, bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            STUB_HANDLES.replace(std::mem::take(&mut self.0));
            SHARED_OWNERS.replace(std::mem::take(&mut self.1));
            STUB_GIVES_REFS.set(self.2);
        }
    }

    let stubs: Vec<_> = stubs.collect();
    let mut handles = HashMap::<DefId, StubUses>::new();
    // Concurrent calls require executable bodies. A stub signature cannot
    // make an otherwise unsupported struct opaque in that profile.
    if !matches!(mode, ir::AliasingMode::NoAliasingV2 | ir::AliasingMode::TreeBorrowsV3) {
        // No library body runs there, which is all that the flag is for.
        return Restore(
            STUB_HANDLES.replace(handles),
            SHARED_OWNERS.replace(HashSet::new()),
            STUB_GIVES_REFS.replace(true),
        );
    }
    let mut resolvers = Vec::new();
    for &def in &stubs {
        let sig = tcx.fn_sig(def).instantiate_identity().skip_binder();
        // A resolver is named by a shared service call returning a
        // checked lease through Result. Resolve the connection only
        // after indexing all byte readers and explicit drop selectors.
        if !sig.safety().is_unsafe()
            && sig.abi() == rustc_abi::ExternAbi::Rust
            && !sig.c_variadic()
            && let [arg, _, _] = sig.inputs()
            && let ty::Ref(_, receiver, Mutability::Not) = *arg.kind()
            && let ty::Adt(adt, args) = *receiver.kind()
            && adt.did().is_local()
            && adt.is_struct()
            && args.is_empty()
            && let ty::Adt(res, result) = *sig.output().kind()
            && core_def_path(tcx, res.did()).as_deref() == Some("core::result::Result")
            && let Some(ty::Adt(lease, _)) = result.types().next().map(|t| t.kind())
        {
            resolvers.push((adt.did(), lease.did()));
        }
        // A shared byte reader or size query can name a service stored
        // behind another shared reference. No other signature can
        // introduce a service field.
        if let [arg, ret] = sig.inputs_and_output.as_slice()
            && !sig.safety().is_unsafe()
            && sig.abi() == rustc_abi::ExternAbi::Rust
            && !sig.c_variadic()
            && let ty::Ref(_, t, rustc_ast::Mutability::Not) = *arg.kind()
            && let ty::Adt(adt, args) = *t.kind()
            && adt.did().is_local()
            && adt.is_struct()
            && args.is_empty()
        {
            if *ret == t {
                handles.entry(adt.did()).or_default().cloned = true;
            }
            if snapshots
                && let ty::Adt(out, params) = *ret.kind()
                && core_or_alloc_def_path(tcx, out.did()).as_deref() == Some("alloc::sync::Arc")
                && matches!(params.as_slice(), [elem, alloc]
                    if elem.as_type().is_some_and(|b| matches!(*b.kind(), ty::Slice(e) if e == tcx.types.u8))
                        && alloc.as_type().is_some_and(|a| is_global_allocator(tcx, a)))
            {
                handles.entry(adt.did()).or_default().snapshot = true;
            }
            let size = matches!(*ret.kind(), ty::Uint(ty::UintTy::Usize));
            let bytes = matches!(*ret.kind(), ty::Ref(_, slice, rustc_ast::Mutability::Not)
                if matches!(*slice.kind(), ty::Slice(elem) if elem == tcx.types.u8));
            if size || bytes {
                let usage = handles.entry(adt.did()).or_default();
                usage.borrowed = true;
                usage.size_query |= size;
                usage.byte_reader |= bytes;
            }
        }
        // An explicitly opaque tracker may also arrive directly
        // from its constructor. Require a separate shared-service
        // declaration and a consuming destructor in the same scope.
        if sig.inputs().is_empty()
            && !sig.safety().is_unsafe()
            && sig.abi() == rustc_abi::ExternAbi::Rust
            && !sig.c_variadic()
            && let ty::Adt(adt, args) = *sig.output().kind()
            && adt.did().is_local()
            && adt.is_struct()
            && args.is_empty()
        {
            handles.entry(adt.did()).or_default().constructor = true;
        }
        // A byte lease can travel in Result and ControlFlow before
        // the caller lends it to the only operation exposing its bytes.
        if let [arg, ret] = sig.inputs_and_output.as_slice()
            && !sig.safety().is_unsafe()
            && sig.abi() == rustc_abi::ExternAbi::Rust
            && !sig.c_variadic()
            && let ty::Ref(_, t, rustc_ast::Mutability::Mut) = *arg.kind()
            && let ty::Adt(adt, args) = *t.kind()
            && adt.did().is_local()
            && adt.is_struct()
            && args.iter().all(|arg| arg.as_region().is_some())
            && let ty::Ref(_, slice, rustc_ast::Mutability::Mut) = *ret.kind()
            && matches!(*slice.kind(), ty::Slice(elem) if elem == tcx.types.u8)
        {
            let usage = handles.entry(adt.did()).or_default();
            usage.borrowed = true;
            usage.byte_writer = true;
        }
        // A release queue receives exactly the transaction's local
        // buffer type by mutable reference. Record its element identity
        // and reject a second instantiation of the same queue type.
        if !sig.safety().is_unsafe()
            && sig.abi() == rustc_abi::ExternAbi::Rust
            && !sig.c_variadic()
            && sig.output().is_unit()
            && let [queue, buffer] = sig.inputs()
            && let ty::Ref(_, queue, Mutability::Not) = *queue.kind()
            && let ty::Ref(_, buffer, Mutability::Mut) = *buffer.kind()
            && let ty::Adt(adt, args) = *queue.kind()
            && adt.did().is_local()
            && adt.is_struct()
            && args.types().eq([buffer])
            && let Some(elem) = queue_element(tcx, args)
        {
            let uses = handles.entry(adt.did()).or_default();
            uses.borrowed = true;
            uses.release_queue = Some(match uses.release_queue {
                Some(old) if old != elem => adt.did(),
                _ => elem,
            });
        }
        // A service can receive a reference to a private transaction
        // handle. The handle stays behind that shared reference and
        // no body may inspect its state. Never open this path through
        // a return type, mutable parameter, raw pointer or cast.
        if !sig.safety().is_unsafe()
            && sig.abi() == rustc_abi::ExternAbi::Rust
            && !sig.c_variadic()
            && let [receiver, _, tracker, ..] = sig.inputs()
            && matches!(receiver.kind(), ty::Ref(_, _, rustc_ast::Mutability::Not))
            && matches!(tracker.kind(), ty::Ref(_, _, rustc_ast::Mutability::Not))
        {
            for arg in [receiver, tracker] {
                if let ty::Ref(_, inner, rustc_ast::Mutability::Not) = *arg.kind()
                    && let ty::Adt(adt, args) = *inner.kind()
                    && adt.did().is_local()
                    && adt.is_struct()
                    && args.is_empty()
                {
                    let uses = handles.entry(adt.did()).or_default();
                    uses.shared_arg = true;
                    uses.borrowed = true;
                }
            }
        }
        if mode == ir::AliasingMode::TreeBorrowsV3 {
            continue;
        }
        for t in sig.inputs_and_output.iter() {
            let (t, borrowed) = match *t.kind() {
                ty::Ref(_, inner, _) => (inner, true),
                _ => (t, false),
            };
            if let ty::Adt(adt, _) = *t.kind()
                && adt.is_struct()
                && adt.did().is_local()
            {
                handles.entry(adt.did()).or_default().borrowed |= borrowed;
            }
        }
    }
    let drops: HashSet<_> = drop_glue.collect();
    for def in &drops {
        if let Some(uses) = handles.get_mut(def) {
            uses.drop_glue = uses.byte_reader
                || uses.byte_writer
                || (uses.shared_arg && (uses.constructor || (uses.size_query && uses.cloned)));
        }
    }
    for (resolver, lease) in resolvers {
        if handles.get(&lease).is_some_and(|u| u.drop_glue && u.byte_reader) {
            let entry = handles.entry(resolver).or_default();
            entry.resolver = true;
            entry.drop_glue |= drops.contains(&resolver);
            entry.borrowed = true;
        }
    }
    let handles = STUB_HANDLES.replace(handles);
    let gives_refs = with_aliasing_mode(mode, || stubs.iter().any(|&def| gives_refs(tcx, def)));
    Restore(handles, SHARED_OWNERS.replace(owners.collect()), STUB_GIVES_REFS.replace(gives_refs))
}

/// Whether the result of the function `def` may hold a reference or own a
/// buffer.
fn gives_refs(tcx: TyCtxt<'_>, def: DefId) -> bool {
    let output = tcx.fn_sig(def).instantiate_identity().skip_norm_wip().output();
    let output = tcx.instantiate_bound_regions_with_erased(output);
    ty(tcx, output).map_or(true, |t| t.has_ref_v2())
}

/// Whether the result of an assumed function of this capture may hold a
/// reference or own a buffer. Nothing is known then of what else leads to the
/// same place.
pub(in crate::extract) fn a_stub_gives_refs() -> bool {
    STUB_GIVES_REFS.get() || super::services::gives_refs()
}

pub(super) fn owned_service(def: DefId) -> bool {
    STUB_HANDLES
        .with_borrow(|h| h.get(&def).is_some_and(|u| u.shared_arg && u.constructor && u.drop_glue))
}

pub(crate) fn has_snapshot_contract() -> bool {
    STUB_HANDLES.with_borrow(|h| h.values().any(|u| u.snapshot && u.byte_reader && u.drop_glue))
}

pub(crate) fn has_lease_drop_contract(def: DefId) -> bool {
    STUB_HANDLES.with_borrow(|h| h.get(&def).is_some_and(|u| u.drop_glue))
}

/// Active [`ir::AliasingMode`] during MIR body extraction, which has to be
/// inside [`with_aliasing_mode`].
pub(in crate::extract) fn current_aliasing_mode() -> ir::AliasingMode {
    ir::AliasingMode::current()
}

/// Run `f` with [`current_aliasing_mode`] set to `mode`, restoring the
/// previous mode on normal return or unwind.
pub(crate) fn with_aliasing_mode<R>(
    mode: ir::AliasingMode,
    f: impl FnOnce() -> R,
) -> R {
    let _scope = mode.enter();
    f()
}

/// Decode a `TyKind::Int` or `TyKind::Uint` into [`IntTy`], preserving pointer-
/// sized `isize`/`usize` (`bit_width() == None`) as [`IntWidth::Isize`], whose
/// width is that of the target ([`ir::TargetLayout`]), and mapping 8..=128-bit
/// integers 1-to-1.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_ast_ir/src/lib.rs#L58-L67
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_ast_ir/src/lib.rs#L134-L143
pub(super) fn int_ty(t: ty::Ty<'_>) -> Result<IntTy> {
    let (bit_width, signed) = match *t.kind() {
        ty::Uint(u) => (u.bit_width(), false),
        ty::Int(i) => (i.bit_width(), true),
        _ => return Err(format!("expected integer type, got {t:?}")),
    };
    let width = match bit_width {
        None => IntWidth::Isize,
        Some(8) => IntWidth::I8,
        Some(16) => IntWidth::I16,
        Some(32) => IntWidth::I32,
        Some(64) => IntWidth::I64,
        Some(128) => IntWidth::I128,
        Some(bits) => {
            return Err(format!("unsupported integer width {bits}"));
        }
    };
    Ok(IntTy { width, signed })
}

/// Decode `f32` or `f64` into [`ir::Ty::Float`], an opaque scalar holding the
/// value's raw IEEE 754 bit pattern ("The IEEE 754-2008 "binary32" and
/// "binary64" floating-point types are `f32` and `f64`, respectively.").
/// `f16` and `f128` are refused. The model gives `f32` and `f64` the size and
/// alignment of `u32` and `u64`, so `tcx.layout_of` must agree exactly.
/// https://github.com/rust-lang/reference/blob/a286e1ecb8ce193d50056e4bb042eea9b23876ef/src/types/numeric.md?plain=1#L32
fn float_ty<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Result<ir::Ty> {
    let width = match *t.kind() {
        ty::Float(f) if f.bit_width() == 32 => ir::FloatWidth::F32,
        ty::Float(f) if f.bit_width() == 64 => ir::FloatWidth::F64,
        _ => return Err(format!("unsupported float type {t:?}")),
    };
    let layout = tcx
        .layout_of(TypingEnv::fully_monomorphized().as_query_input(t))
        .map_err(|err| format!("failed to compute float layout for {t:?}: {err}"))?;
    // `Trusted.MirSemantics.layoutOfTyV2` gives a float the layout of the
    // integer with its width.
    let bytes = u64::from(width.bits_width().bits() / 8);
    let align = 1 << ir::TargetLayout::current().int_align_log2(width.bits_width());
    if layout.size.bytes() != bytes || layout.align.abi.bytes() != align {
        return Err(format!(
            "float layout (size {}, align {}) disagrees with modeled size {bytes} and \
             alignment {align}: {t:?}",
            layout.size.bytes(),
            layout.align.abi.bytes(),
        ));
    }
    Ok(ir::Ty::Float { width })
}

/// Derive a nominal 32-bit identity for a concrete `ty::FnDef`, using its
/// defining crate name and canonical path with anonymized-region generic
/// arguments (`Trusted.MirAst.MirTy.fnDef`).
fn fn_def_id<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, args: ty::GenericArgsRef<'tcx>) -> u32 {
    let args = tcx.erase_and_anonymize_regions(args);
    let path = canonical_def_path_with_args(tcx, def_id, args);
    let crate_name = tcx.crate_name(def_id.krate);
    ir::synthetic_struct_id(&format!("anneal:fndef:v1:{crate_name}:{path}"))
}

/// Derive a canonical 32-bit identity for a concrete `ty::FnPtr`, using its
/// region-anonymized full signature (safety, ABI, parameters, variadic flag,
/// and return type) with trimming and visible-reexport shortcuts disabled
/// (`Trusted.MirAst.MirTy.fnPtr`).
fn fn_ptr_id<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> u32 {
    let anon = tcx.erase_and_anonymize_regions(t);
    let printed = rustc_middle::ty::print::with_no_trimmed_paths!(
        rustc_middle::ty::print::with_no_visible_paths!(format!("{anon:?}"))
    );
    ir::synthetic_struct_id(&format!("anneal:fnptr:v1:{printed}"))
}

/// Decode a concrete zero-sized function item (`ty::FnDef`) into
/// [`ir::Ty::FnDef`], cross-checking `rustc`'s layout as an inhabited
/// 1-aligned ZST and refusing unmonomorphized or shadowed definitions, and
/// those that only a call by name checks ([`refuse_hidden_bounds`]).
fn fn_def_ty<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Result<ir::Ty> {
    let typing_env = TypingEnv::fully_monomorphized();
    let norm = tcx
        .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(t))
        .map_err(|_| format!("unnormalizable fn item type: {t:?}"))?;
    if norm.has_non_region_param()
        || norm.has_aliases()
        || norm.has_non_region_infer()
        || norm.has_placeholders()
        || norm.has_escaping_bound_vars()
    {
        return Err(format!("non-concrete fn item type is unsupported: {t:?}"));
    }
    let ty::FnDef(norm_def_id, norm_args) = *norm.kind() else {
        return Err(format!("normalized fn item type changed kind: {norm:?}"));
    };
    let mut visited = HashSet::new();
    if let Some((ext, path)) = check_shadowed_def_id(tcx, norm_def_id, &mut visited)
        .or_else(|| find_shadowed_local_def_in_args_visited(tcx, norm_args, &mut visited))
    {
        return Err(format!(
            "fn item `{path}` shadows external crate `{ext}`: {t:?}"
        ));
    }
    refuse_hidden_bounds(tcx, norm_def_id, norm_args)?;
    let layout = tcx
        .layout_of(typing_env.as_query_input(norm))
        .map_err(|err| format!("failed to compute fn item layout for {t:?}: {err}"))?;
    if layout.is_unsized()
        || layout.is_uninhabited()
        || layout.size.bytes() != 0
        || layout.align.abi.bytes() != 1
    {
        return Err(format!(
            "fn item layout (size {}, align {}, unsized {}, uninhabited {}) disagrees with \
             modeled 1-aligned ZST: {t:?}",
            layout.size.bytes(),
            layout.align.abi.bytes(),
            layout.is_unsized(),
            layout.is_uninhabited(),
        ));
    }
    Ok(ir::Ty::FnDef {
        id: fn_def_id(tcx, norm_def_id, norm_args),
    })
}

/// Size and alignment in bytes of a pointer on the modeled target.
fn pointer_layout() -> (u64, u64) {
    let target = ir::TargetLayout::current();
    (target.pointer_bytes() as u64, 1 << target.pointer_align_log2)
}

/// Decode a concrete non-null function pointer (`ty::FnPtr`) into
/// [`ir::Ty::FnPtr`], cross-checking `rustc`'s layout and scalar validity
/// range (`1..=usize::MAX` of the target) against the Profile v2 model.
fn fn_ptr_ty<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Result<ir::Ty> {
    let typing_env = TypingEnv::fully_monomorphized();
    let norm = tcx
        .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(t))
        .map_err(|_| format!("unnormalizable fn pointer type: {t:?}"))?;
    if norm.has_non_region_param()
        || norm.has_aliases()
        || norm.has_non_region_infer()
        || norm.has_placeholders()
        || norm.has_escaping_bound_vars()
    {
        return Err(format!("non-concrete fn pointer type is unsupported: {t:?}"));
    }
    if !matches!(norm.kind(), ty::FnPtr(..)) {
        return Err(format!("normalized fn pointer type changed kind: {norm:?}"));
    }
    let layout = tcx
        .layout_of(typing_env.as_query_input(norm))
        .map_err(|err| format!("failed to compute fn pointer layout for {t:?}: {err}"))?;
    let dl = tcx.data_layout();
    let pointer = pointer_layout();
    let non_null_scalar = matches!(
        layout.backend_repr,
        BackendRepr::Scalar(scalar)
            if scalar.size(dl).bytes() == pointer.0
                && scalar.valid_range(dl).start == 1
                && scalar.valid_range(dl).end == IntWidth::Isize.mask()
    );
    if layout.is_unsized()
        || layout.is_uninhabited()
        || (layout.size.bytes(), layout.align.abi.bytes()) != pointer
        || !non_null_scalar
    {
        return Err(format!(
            "fn pointer layout (size {}, align {}, repr {:?}) disagrees with modeled \
             non-null pointer-sized scalar: {t:?}",
            layout.size.bytes(),
            layout.align.abi.bytes(),
            layout.backend_repr,
        ));
    }
    Ok(ir::Ty::FnPtr {
        id: fn_ptr_id(tcx, norm),
    })
}

/// Whether `adt` is the authenticated sysroot `core::marker::PhantomData`
/// (`#[lang = "phantom_data"]`), pinned to the sysroot `core` crate via
/// [`core_def_path`].
pub(super) fn is_core_phantom_data_adt(tcx: TyCtxt<'_>, adt: ty::AdtDef<'_>) -> bool {
    adt.is_struct()
        && adt.is_phantom_data()
        && core_def_path(tcx, adt.did()).as_deref() == Some("core::marker::PhantomData")
}

/// Lower authenticated sysroot `core::marker::PhantomData<T>` to
/// [`ir::Ty::Unit`] (`MirTy.unit`) for any concrete type argument `T`
/// (including `!Freeze`, raw-pointer, reference, or otherwise unmodeled marker
/// arguments), after verifying that `PhantomData<T>` itself is concrete,
/// `Freeze`, `Unpin`, `Drop`-free, fieldless, inhabited, and a 1-aligned ZST
/// in `rustc`'s layout.
///
/// Enclosing ADTs (`struct_ty_with_args`, `adt_enum_ty`, `union_ty_with_args`)
/// run `rustc`'s `is_freeze`, `is_unpin`, and `has_dtor` / `needs_drop` checks
/// on the enclosing type before translating field types, so
/// `PhantomData<UnsafeCell<u8>>` inside a struct preserves `Freeze` and lowers
/// to `MirTy.unit`, while `!Unpin` markers such as
/// `PhantomData<core::marker::PhantomPinned>` fail closed both on enclosing
/// ADTs and as standalone `PhantomData` types.
fn phantom_data_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
) -> Result<ir::Ty> {
    if args.len() != 1 || args[0].as_type().is_none() {
        return Err(format!("unsupported PhantomData generic arguments: {t:?}"));
    }
    if adt.has_dtor(tcx) || !adt.non_enum_variant().fields.is_empty() {
        return Err(format!("unexpected PhantomData definition shape: {t:?}"));
    }
    let typing_env = TypingEnv::fully_monomorphized();
    let norm = tcx
        .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(t))
        .map_err(|_| format!("unnormalizable PhantomData type: {t:?}"))?;
    if norm.has_non_region_param()
        || norm.has_aliases()
        || norm.has_non_region_infer()
        || norm.has_placeholders()
        || norm.has_escaping_bound_vars()
        || norm.references_error()
    {
        return Err(format!("non-concrete PhantomData type is unsupported: {t:?}"));
    }
    if norm.has_unsafe_fields() || !norm.is_freeze(tcx, typing_env) {
        return Err(format!("interior-mutable or unsafe-field PhantomData is unsupported: {t:?}"));
    }
    if !norm.is_unpin(tcx, typing_env) {
        return Err(format!("!Unpin PhantomData is unsupported: {t:?}"));
    }
    let layout = tcx
        .layout_of(typing_env.as_query_input(norm))
        .map_err(|err| format!("failed to compute PhantomData layout for {t:?}: {err}"))?;
    if layout.is_unsized()
        || layout.is_uninhabited()
        || layout.size.bytes() != 0
        || layout.align.abi.bytes() != 1
    {
        return Err(format!(
            "PhantomData layout (size {}, align {}, unsized {}, uninhabited {}) disagrees with \
             1-aligned ZST: {t:?}",
            layout.size.bytes(),
            layout.align.abi.bytes(),
            layout.is_unsized(),
            layout.is_uninhabited(),
        ));
    }
    Ok(ir::Ty::Unit)
}

/// Whether `t` contains a runtime reference or raw pointer value, skipping
/// inside `ty::FnDef`, `ty::FnPtr`, and `core::marker::PhantomData` arguments
/// because none of those store any reference or raw pointer in memory.
fn contains_value_ptr_or_ref<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    let mut walk = t.walk();
    while let Some(arg) = walk.next() {
        if let Some(inner) = arg.as_type() {
            match inner.kind() {
                ty::FnDef(..) | ty::FnPtr(..) => {
                    walk.skip_current_subtree();
                }
                ty::Adt(adt, _) if is_core_phantom_data_adt(tcx, *adt) => {
                    walk.skip_current_subtree();
                }
                ty::Ref(..) | ty::RawPtr(..) => return true,
                _ => {}
            }
        }
    }
    false
}

/// Validate a zero-variant uninhabited enum (`core::convert::Infallible` or a
/// crate-local non-generic `Drop`-free empty enum) against `rustc`'s layout
/// (`Variants::Empty`, uninhabited, size 0, alignment 1) and lower it to
/// [`ir::Ty::Never`].
///
/// A zero-variant enum without a `Drop` impl has no valid values, zero size,
/// alignment 1, and no drop glue, so its MIR runtime semantics (including
/// uninhabited-type validity UB on reads, loads, and references, and
/// `Variants::Single` elision in `Option<E>` / `Result<T, E>`) coincide with
/// `!` (`Trusted.MirAst.MirTy.never`).
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/convert/mod.rs#L930
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L1937-L1944
fn empty_enum_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
) -> Result<ir::Ty> {
    if adt.has_dtor(tcx) {
        return Err(format!("enums with a Drop impl are unsupported: {t:?}"));
    }
    let layout = tcx
        .layout_of(TypingEnv::fully_monomorphized().as_query_input(t))
        .map_err(|err| format!("failed to compute enum layout for {t:?}: {err}"))?;
    if layout.is_uninhabited()
        && matches!(layout.variants, Variants::Empty)
        && layout.size.bytes() == 0
        && layout.align.abi.bytes() == 1
    {
        return Ok(ir::Ty::Never);
    }
    // Overaligned crate-local zero-variant enums (`#[repr(align(N))] enum E`)
    // carry alignment > 1, so lowering them to 1-aligned `MirTy.never` would
    // lose pointer/access alignment. Lower them to `MirTy.adtEnum` with
    // `AdtTagEncoding::Empty` and exact `align_log2`.
    if adt.did().is_local()
        && !adt.repr().packed()
        && layout.is_uninhabited()
        && matches!(layout.variants, Variants::Empty)
        && layout.size.bytes() == 0
    {
        let discr = int_ty(t.discriminant_ty(tcx))
            .map_err(|err| format!("unsupported enum discriminant type for {t:?}: {err}"))?;
        let align_log2 = layout.align.abi.bytes().trailing_zeros();
        let aty = ir::AdtEnumTy::try_new(
            enum_id(tcx, adt.did()),
            true,
            0,
            align_log2,
            discr,
            Vec::new(),
            0,
            IntTy { width: IntWidth::I8, signed: false },
            (0, 0),
            ir::AdtTagEncoding::Empty,
            Vec::new(),
        )
        .map_err(|reason| format!("{reason}: {t:?}"))?;
        return Ok(ir::Ty::AdtEnum(Box::new(aty)));
    }
    Err(format!(
        "zero-variant enum layout (size {}, align {}, variants {:?}, uninhabited {}) \
         disagrees with uninhabited 1-aligned ZST: {t:?}",
        layout.size.bytes(),
        layout.align.abi.bytes(),
        layout.variants,
        layout.is_uninhabited(),
    ))
}

/// Extract the in-memory tag representation of a fieldless enum from `rustc`'s
/// monomorphized `Variants` layout (`Empty`, `Single { index }`, `Multiple`
/// where "each variant comes with a *discriminant* ... encoded as a *tag* on
/// the machine").
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L1937-L1952
///
/// The tag representation alone fixes the layout that
/// `Trusted.MirSemantics.layoutOfTy` assigns the enum: `ZeroSized` is size 0
/// with alignment 1, and `Scalar(w)` is `intLayout w`, which has the byte width
/// of `w` and the alignment that the target gives it, 8 for a `u128` tag on
/// `armv7`. `#[repr(align(N))]` can raise the enum's own `LayoutData` size and
/// alignment above its tag's ("pub align: AbiAlign, pub size: Size,"), which
/// would change pointer stride and access alignment under Profile v2. So the
/// computed `layout.size` and `layout.align.abi` must equal those values
/// exactly; any other layout is refused rather than modeled with the tag's
/// layout.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L2133-L2134
pub(super) fn enum_tag_repr<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    variant_count: usize,
) -> Result<ir::EnumTagRepr> {
    let layout = tcx
        .layout_of(TypingEnv::fully_monomorphized().as_query_input(t))
        .map_err(|err| format!("failed to compute enum layout for {t:?}: {err}"))?;
    match &layout.variants {
        Variants::Empty => Err(format!("uninhabited zero-variant enums are unsupported: {t:?}")),
        Variants::Single { index } => {
            if index.as_usize() == 0
                && layout.size.bytes() == 0
                && layout.align.abi.bytes() == 1
                && variant_count == 1
            {
                Ok(ir::EnumTagRepr::ZeroSized)
            } else {
                Err(format!(
                    "non-zero-sized or over-aligned single-variant enum \
                     representations are unsupported (size {}, align {}): {t:?}",
                    layout.size.bytes(),
                    layout.align.abi.bytes(),
                ))
            }
        }
        Variants::Multiple { tag, tag_encoding: TagEncoding::Direct, tag_field, .. }
            if tag_field.as_usize() == 0 =>
        {
            match tag.primitive() {
                Primitive::Int(integer, signed) => {
                    let width = match integer {
                        Integer::I8 => IntWidth::I8,
                        Integer::I16 => IntWidth::I16,
                        Integer::I32 => IntWidth::I32,
                        Integer::I64 => IntWidth::I64,
                        Integer::I128 => IntWidth::I128,
                    };
                    let tag_bytes = integer.size().bytes();
                    let tag_align = 1 << ir::TargetLayout::current().int_align_log2(width);
                    if layout.size.bytes() != tag_bytes || layout.align.abi.bytes() != tag_align {
                        return Err(format!(
                            "enum layout (size {}, align {}) differs from its {tag_bytes}-byte \
                         tag; over-aligned enum representations are unsupported: {t:?}",
                            layout.size.bytes(),
                            layout.align.abi.bytes(),
                        ));
                    }
                    Ok(ir::EnumTagRepr::Scalar(IntTy { width, signed }))
                }
                other => Err(format!("non-integer enum tag primitive {other:?}: {t:?}")),
            }
        }
        other => Err(format!("unsupported enum variant layout {other:?}: {t:?}")),
    }
}

/// Cross-check `rustc`'s monomorphized layout for an addressable Profile v2
/// `core::option::Option<T>` (either a supported scalar/unit/int payload where
/// `elem.is_sized_no_ref() && elem.is_option_payload_supported_v2()` or a
/// niche-encoded reference `&T`, `&[T]`, or `&str` or owned handle `Box<T>`,
/// `Box<[T]>`, or `Vec<T>`) against the exact size, alignment, tag encoding,
/// tag offset, payload offset, and variant discriminants assumed by
/// `Trusted.MirSemantics.{Layout,Bytes,Step}`.
pub(super) fn verify_addressable_option_layout<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    elem: &ir::Ty,
) -> Result<()> {
    let opt_ty = ir::Ty::Option { elem: Box::new(elem.clone()) };
    // Tree Borrows lowers the two shared index and byte-slice niches
    // to a payload enum. Check the null niche against the reference
    // itself without giving a native Option<&T> a layout in that mode.
    let expected =
        if current_aliasing_mode() == ir::AliasingMode::TreeBorrowsV3 && elem.shared_niche() {
            elem.v2_layout()
        } else {
            opt_ty.v2_layout()
        };
    let Some((expected_size, expected_align_log2)) = expected else {
        return Err(format!("addressable Option lacks a Profile v2 layout: {t:?}"));
    };
    let expected_align = 1u64
        .checked_shl(expected_align_log2)
        .ok_or_else(|| format!("Option alignment shift overflow for {t:?}"))?;
    let layout = tcx
        .layout_of(TypingEnv::fully_monomorphized().as_query_input(t))
        .map_err(|err| format!("failed to compute Option layout for {t:?}: {err}"))?;
    if layout.size.bytes() != expected_size as u64 || layout.align.abi.bytes() != expected_align {
        return Err(format!(
            "Option layout (size {}, align {}) disagrees with modeled Profile v2 layout \
             (size {expected_size}, align {expected_align}): {t:?}",
            layout.size.bytes(),
            layout.align.abi.bytes(),
        ));
    }
    let discrs: Vec<(usize, u128)> =
        adt.discriminants(tcx).map(|(v, d)| (v.as_usize(), d.val)).collect();
    if discrs != [(0, 0), (1, 1)] {
        return Err(format!(
            "Option discriminants {discrs:?} disagree with modeled (None=0, Some=1): {t:?}"
        ));
    }
    let Variants::Multiple { tag, tag_encoding, tag_field, variants, .. } = &layout.variants else {
        return Err(format!(
            "Option layout is not Variants::Multiple ({:?}): {t:?}",
            layout.variants
        ));
    };
    let tag_offset = layout.fields.offset(tag_field.as_usize()).bytes();
    if tag_field.as_usize() != 0 || tag_offset != 0 {
        return Err(format!(
            "Option tag is not at field 0 offset 0 (tag_field={}, offset={tag_offset}): {t:?}",
            tag_field.as_usize(),
        ));
    }
    let dl = tcx.data_layout();
    let tag_bytes = tag.size(dl).bytes();
    let some_variant = variants
        .get(VariantIdx::from_usize(1))
        .ok_or_else(|| format!("Option layout missing Some variant 1: {t:?}"))?;
    match elem {
        ir::Ty::Bool => {
            let TagEncoding::Niche { untagged_variant, niche_variants, niche_start } = tag_encoding
            else {
                return Err(format!(
                    "Option<bool> layout is not niche-encoded ({tag_encoding:?}): {t:?}"
                ));
            };
            if untagged_variant.as_usize() != 1
                || niche_variants.start.as_usize() != 0
                || niche_variants.last.as_usize() != 0
                || *niche_start != 2
                || tag_bytes != 1
                || some_variant.field_offsets.get(FieldIdx::from_usize(0)).copied().map(Size::bytes)
                    != Some(0)
            {
                return Err(format!(
                    "Option<bool> niche layout disagrees with modeled (None=2, Some=0/1): {t:?}"
                ));
            }
        }
        ir::Ty::Unit => {
            if !matches!(tag_encoding, TagEncoding::Direct)
                || tag_bytes != 1
                || some_variant.field_offsets.get(FieldIdx::from_usize(0)).copied().map(Size::bytes)
                    != Some(1)
            {
                return Err(format!(
                    "Option<()> layout disagrees with modeled 1-byte direct tag: {t:?}"
                ));
            }
        }
        ir::Ty::Int(_) => {
            let (inner_size, _) = elem
                .v2_layout()
                .ok_or_else(|| format!("Option payload lacks Profile v2 layout: {t:?}"))?;
            if !matches!(tag_encoding, TagEncoding::Direct)
                || tag_bytes != expected_align
                || some_variant.field_offsets.get(FieldIdx::from_usize(0)).copied().map(Size::bytes)
                    != Some(expected_align)
                || layout.size.bytes() != expected_align + inner_size as u64
            {
                return Err(format!(
                    "Option<int> direct layout disagrees with modeled \
                     (tag_size={expected_align}, payload_offset={expected_align}): {t:?}"
                ));
            }
        }
        ir::Ty::Ref { .. } | ir::Ty::Box { .. } | ir::Ty::Vec { .. } => {
            let kind = match elem {
                ir::Ty::Ref { .. } => ir::OptionHandleNicheKind::Ref,
                ir::Ty::Box { .. } => ir::OptionHandleNicheKind::Box,
                ir::Ty::Vec { .. } => ir::OptionHandleNicheKind::Vec,
                _ => unreachable!(),
            };
            let TagEncoding::Niche { untagged_variant, niche_variants, niche_start } = tag_encoding
            else {
                return Err(format!(
                    "Option<{kind:?}> layout is not niche-encoded ({tag_encoding:?}): {t:?}"
                ));
            };
            let some_payload_offset =
                some_variant.field_offsets.get(FieldIdx::from_usize(0)).copied().map(Size::bytes);
            ir::check_niche_option_handle_layout(
                kind,
                tag_bytes,
                tag_offset,
                untagged_variant.as_usize(),
                (niche_variants.start.as_usize(), niche_variants.last.as_usize()),
                *niche_start,
                some_payload_offset,
            )
            .map_err(|reason| format!("{reason}: {t:?}"))?;
        }
        other => {
            return Err(format!("unexpected addressable Option payload {other:?} in {t:?}"));
        }
    }
    Ok(())
}

/// The type grammar is `TyKind` at the pinned compiler revision:
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/ty_kind.rs
///
/// Enum values in the owned syntax carry raw tag bits. The table below records
/// the compiler's `Discr` ("Bit representation of the discriminant (e.g.,
/// `-1i8` is `0xFF_u128`)") and layout tag representation separately because
/// MIR warns: "the value of the discriminant is not the same thing as the
/// variant index."
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/util.rs#L35-L39
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1433-L1443
///
/// A `core::ptr::NonNull<T>` is admitted only here, as a whole local or
/// the payload of an immediate Option, never through [`ty_in`].
pub fn ty<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Result<ir::Ty> {
    if let ty::Adt(adt, _) = *t.kind()
        && owned_service(adt.did())
        && let Some(token) = service_token(tcx, t)
    {
        return Ok(token);
    }
    if let Some(non_null) = top_level_non_null_ty(tcx, t) {
        return non_null;
    }
    // "`Option<NonNull<T>>` has the same size as `*mut T`." Its niche
    // differs from Option<*mut T>. Keep the discriminant explicit and
    // the entire local non-addressable. An entry argument may supply
    // any raw pointer in Some, just as for a bare NonNull argument.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/non_null.rs#L18-L21
    if let ty::Adt(adt, args) = *t.kind()
        && args.len() == 1
        && adt.is_enum()
        && is_core_option(tcx, adt.did())
        && let Some(payload) = args[0].as_type()
        && let Some(raw) = top_level_non_null_ty(tcx, payload)
    {
        let option = ir::Ty::Option { elem: Box::new(raw?) };
        if option.v2_layout().is_some() {
            return Err(format!("unexpected addressable Option<NonNull> in {t:?}"));
        }
        return Ok(option);
    }
    // Apart from the registered owned case above, Tree Borrows
    // requires a shared reference to a non-Freeze service.
    let direct = current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
        || matches!(*t.kind(), ty::Ref(_, _, rustc_ast::Mutability::Not));
    let position = if direct { Position::Direct } else { Position::Nested };
    ty_in_position(tcx, t, &mut Vec::new(), position)
}

/// Translate `t` in a nested type position (inside tuples, arrays, slices,
/// structs, references, raw pointers, `Box`, `Vec`, cast targets, etc.), where
/// top-level `core::ptr::NonNull<T>` is refused via [`ty_in`].
pub(crate) fn ty_nested<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Result<ir::Ty> {
    ty_in(tcx, t, &mut Vec::new())
}

/// A crate-local struct or payload enum whose translation is in progress, and
/// whether a recursive occurrence of it has been emitted as
/// [`ir::Ty::RecSelf`].
pub(super) struct RecVisit {
    did: DefId,
    back_edge: bool,
}

/// Recognize only the erased backend type from the pinned error trait.
/// "pub trait Error: Debug + Display" has no type arguments. Do not turn
/// another trait, or Error with different bounds, into a backend handle.
/// library/core/src/error.rs:59, rust-lang/rust
/// f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1.
pub(super) fn is_backend_error<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    let ty::Dynamic(preds, ..) = *t.kind() else { return false };
    let Some(principal) = preds.principal() else { return false };
    if !principal.bound_vars().is_empty() || preds.projection_bounds().next().is_some() {
        return false;
    }
    let tr = tcx.instantiate_bound_regions_with_erased(principal);
    if !tr.args.is_empty() || core_def_path(tcx, tr.def_id).as_deref() != Some("core::error::Error")
    {
        return false;
    }
    let (mut send, mut sync) = (false, false);
    for did in preds.auto_traits() {
        match core_def_path(tcx, did).as_deref() {
            Some("core::marker::Send") if !send => send = true,
            Some("core::marker::Sync") if !sync => sync = true,
            _ => return false,
        }
    }
    send && sync
}

/// The handle's layout matters even in variants that are never taken.
/// Its referent stays opaque. The caller has already authenticated the
/// sysroot type and, for Box, the Global allocator.
fn checked_error_handle<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>, ty: ir::Ty) -> Result<ir::Ty> {
    let layout = tcx
        .layout_of(TypingEnv::fully_monomorphized().as_query_input(t))
        .map_err(|err| format!("error handle layout for {t:?}: {err}"))?;
    if ty.v2_layout()
        != Some((layout.size.bytes() as usize, layout.align.abi.bytes().trailing_zeros()))
    {
        return Err(format!("unexpected error handle layout: {t:?}"));
    }
    Ok(ty)
}

/// [`ty`] with the crate-local structs currently being translated in
/// `visiting`, innermost last. A struct can reach itself only through a
/// pointer or an owning `Box`/`Vec` handle: non-local synthetic structs refuse
/// reference and raw-pointer fields before recursing, and non-recursive
/// `Freeze` crate-local structs (and their concrete generic instantiations)
/// with reference or raw-pointer fields (`isPtrOrRefStructTyV2`) reject any
/// re-entry of `visiting` (only `Box`/`Vec` handles emit [`ir::Ty::RecSelf`]).
/// A `Box` or `Vec` whose pointee is the innermost struct in `visiting` becomes
/// the back edge [`ir::Ty::RecSelf`] ([`handle_pointee_ty`]), and that struct
/// is emitted as the closed [`ir::Ty::RecAdt`], the same term wherever the
/// struct occurs. Every other re-entry of a struct in `visiting` fails closed:
/// inline recursion (which `rustc` rejects with `E0072`), recursion through any
/// other type constructor (such as `Box<[Self]>`), and mutual recursion.
pub(super) fn ty_in<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    visiting: &mut Vec<RecVisit>,
) -> Result<ir::Ty> {
    ty_in_position(tcx, t, visiting, Position::Nested)
}

enum Position {
    Nested,
    Direct,
    Field(usize),
}

/// Use the same type for a field in the record and in its MIR projection.
/// Its position does not propagate into pointer targets or other components.
pub(super) fn ty_field<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    visiting: &mut Vec<RecVisit>,
    index: usize,
) -> Result<ir::Ty> {
    ty_in_position(tcx, t, visiting, Position::Field(index))
}

/// Only a direct local or its immediate reference pointee may fall back to
/// an opaque handle. In particular, cast targets and raw pointer pointees
/// always take the ordinary nested path.
fn ty_in_position<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    visiting: &mut Vec<RecVisit>,
    position: Position,
) -> Result<ir::Ty> {
    let allow_handle = matches!(position, Position::Direct);
    if let ty::Adt(..) = t.kind()
        && let Some(token) = super::services::token(tcx, t)?
    {
        return Ok(token);
    }
    // Every admitted value must fit the owned scalar representation. Rejecting
    // a type is deliberate: replacing a pointer, payload, or unmodeled
    // aggregate with a machine word would assign semantics the proof model does
    // not provide.
    if let Some(iter) = super::calls::iterator_state_ty(tcx, t, visiting)? {
        return Ok(iter);
    }
    match *t.kind() {
        ty::Bool => Ok(ir::Ty::Bool),
        ty::Char => Ok(ir::Ty::Char),
        ty::Str => Ok(ir::Ty::Str),
        ty::Never => Ok(ir::Ty::Never),
        ty::Dynamic(preds, ..) => {
            let info = dyn_trait_info(tcx, preds, visiting)?;
            Ok(ir::Ty::DynTrait { trait_id: info.trait_id })
        }
        ty::Tuple(elements) if elements.is_empty() => Ok(ir::Ty::Unit),
        // `BinOp::{Add,Sub,Mul}WithOverflow` "returns `(T, bool)` of both the
        // wrapped result and a bool indicating whether it overflowed", which is
        // the sole non-empty tuple type `Trusted.MirSemantics.isOverflowPairTy`
        // executes; every other non-empty tuple remains refused.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1626-L1642
        ty::Tuple(elements) if elements.len() == 2 => {
            if let (Ok(ir::Ty::Int(ity)), Ok(ir::Ty::Bool)) =
                (ty_in(tcx, elements[0], visiting), ty_in(tcx, elements[1], visiting))
            {
                Ok(ir::Ty::OverflowPair(ity))
            } else {
                let mut fields = Vec::with_capacity(elements.len());
                for elem in elements {
                    let ft = ty_in(tcx, elem, visiting)?;
                    if !ft.is_sized() {
                        return Err(format!("unsized tuple element in {t:?} is unsupported"));
                    }
                    fields.push(ft);
                }
                tuple_ty(tcx, t, fields)
            }
        }
        ty::Tuple(elements) => {
            let mut fields = Vec::with_capacity(elements.len());
            for elem in elements {
                let ft = ty_in(tcx, elem, visiting)?;
                if !ft.is_sized() {
                    return Err(format!("unsized tuple element in {t:?} is unsupported"));
                }
                fields.push(ft);
            }
            tuple_ty(tcx, t, fields)
        }
        // "pub struct Location<'a> {" at the panic_location lang item.
        // Only a shared handle can pass through an error. Owned Location
        // and mutable access remain outside the fragment.
        // library/core/src/panic/location.rs:36-46, rust-lang/rust
        // f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1.
        ty::Ref(_, pointee, Mutability::Not)
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && matches!(*pointee.kind(), ty::Adt(adt, args)
                    if adt.is_struct() && args.len() == 1 && args[0].as_region().is_some()
                        && core_def_path(tcx, adt.did()).as_deref()
                            == Some("core::panic::location::Location")) =>
        {
            checked_error_handle(tcx, t, ir::Ty::OpaquePanicLocation)
        }
        ty::Ref(_region, pointee, mutability) => {
            let mutability = match mutability {
                rustc_ast::Mutability::Not => ir::Mutability::Shared,
                rustc_ast::Mutability::Mut => ir::Mutability::Mut,
            };
            if mutability == ir::Mutability::Shared && allow_handle {
                if let Some(borrow) = shared_txn_handle(tcx, pointee)? {
                    return Ok(ir::Ty::Ref { mutability, pointee: Box::new(borrow) });
                }
            }
            let ty = if allow_handle && matches!(pointee.kind(), ty::Adt(..)) {
                ty_in_position(tcx, pointee, visiting, Position::Direct)?
            } else {
                ty_in(tcx, pointee, visiting)?
            };
            let pointee = Box::new(if mutability == ir::Mutability::Shared {
                vec_element(tcx, pointee, ty)?
            } else {
                ty
            });
            Ok(ir::Ty::Ref { mutability, pointee })
        }
        ty::RawPtr(pointee, mutability) => {
            let mutability = match mutability {
                rustc_ast::Mutability::Not => ir::Mutability::Shared,
                rustc_ast::Mutability::Mut => ir::Mutability::Mut,
            };
            // Under `--concurrent`, `Atomic<T>` and `UnsafeCell<T>` are
            // first-class types everywhere; in sequential modes an atomic is
            // admitted only here, as an opaque raw-pointer pointee.
            let pointee_ty = if current_aliasing_mode() == ir::AliasingMode::ConcurrentV2 {
                ty_in(tcx, pointee, visiting)?
            } else {
                raw_ptr_pointee_ty(tcx, pointee, visiting)?
            };
            Ok(ir::Ty::RawPtr { mutability, pointee: Box::new(pointee_ty) })
        }
        ty::Slice(elem) => {
            let elem_ty = vec_element(tcx, elem, ty_in(tcx, elem, visiting)?)?;
            if !elem_ty.is_sized() {
                return Err(format!("unsized slice element in {t:?} is unsupported"));
            }
            Ok(ir::Ty::Slice { elem: Box::new(elem_ty) })
        }
        ty::Array(elem, len) => {
            let elem_ty = ty_in(tcx, elem, visiting)?;
            if !elem_ty.is_sized() {
                return Err(format!("unsized array element in {t:?} is unsupported"));
            }
            let len_u64 = len
                .try_to_target_usize(tcx)
                .ok_or_else(|| format!("unevaluated or non-usize array length in {t:?}"))?;
            let len_usize = usize::try_from(len_u64)
                .map_err(|_| format!("array length {len_u64} overflows usize in {t:?}"))?;
            Ok(ir::Ty::Array { elem: Box::new(elem_ty), len: len_usize })
        }
        ty::Uint(_) | ty::Int(_) => Ok(ir::Ty::Int(int_ty(t)?)),
        ty::Float(_) => float_ty(tcx, t),
        ty::FnDef(..) => fn_def_ty(tcx, t),
        ty::FnPtr(..) => fn_ptr_ty(tcx, t),
        // `core::cmp::Ordering` ("a lang item only so that `BinOp::Cmp` in MIR
        // can return it") maps to `Trusted.MirAst.MirTy.ordering` before the
        // crate-local fieldless enum arm (`capture.rs` refuses crate-local
        // language items except under `--stdlib-crate`, where
        // `check_local_ordering` validates a local `Ordering`'s shape; any
        // new language-item-keyed arm needs a matching check in
        // `check_stdlib_capability`).
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/cmp.rs#L400-L415
        // `Box<T, A>` is the `owned_box` lang item, a pointer plus an allocator
        // (`library/alloc/src/boxed.rs:227-237`, `rust-lang/rust`
        // `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
        //
        // > #[lang = "owned_box"]
        // > ...
        // > pub struct Box<
        // >     T: ?Sized,
        // >     #[unstable(...)] A: Allocator = Global,
        // > >(Unique<T>, A);
        //
        // (with the `#[unstable]` attribute's arguments elided here).
        // Only `A = Global` is modeled (`Trusted.MirSemantics.AllocContracts`).
        // The lang item alone does not pin the type: under `--stdlib-crate` a
        // crate-local `#[lang = "owned_box"]` item is possible, so the path
        // must also be the sysroot `alloc::boxed::Box`.
        ty::Adt(adt, args)
            if tcx.is_lang_item(adt.did(), rustc_hir::LangItem::OwnedBox)
                && core_or_alloc_def_path(tcx, adt.did()).as_deref()
                    == Some("alloc::boxed::Box")
                && matches!(args.len(), 1 | 2)
                && args.get(1).is_none_or(|a| {
                    a.as_type().is_some_and(|alloc_ty| is_global_allocator(tcx, alloc_ty))
                }) =>
        {
            let Some(pointee_ty) = args[0].as_type() else {
                return Err(format!("unsupported Box type argument: {t:?}"));
            };
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && is_backend_error(tcx, pointee_ty)
            {
                return checked_error_handle(tcx, t, ir::Ty::OpaqueBoxedError);
            }
            Ok(ir::Ty::Box { pointee: Box::new(handle_pointee_ty(tcx, pointee_ty, visiting)?) })
        }
        ty::Adt(adt, _)
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && core_or_alloc_def_path(tcx, adt.did()).as_deref()
                    == Some("alloc::sync::Arc") =>
        {
            // The table owns a release queue and a tracker in slots 3
            // and 5. Ty::is_table checks the complete receiver. Keep
            // their shared loans above separate from these fields.
            // Recognizing a service must never give a raw pointer or
            // cast target the representation of a table field.
            if let Some(arc) = shared_txn_handle(tcx, t)?
                && matches!(position, Position::Field(3 | 5))
            {
                return Ok(arc);
            }
            if let Some(def) = shared_owner(tcx, t)? {
                let id = super::SnapshotOp::owner_id(tcx, def);
                return ir::Ty::opaque_handle(id, 8, 3);
            }
            if current_aliasing_mode() != ir::AliasingMode::TreeBorrowsV3
                && !has_snapshot_contract()
            {
                return Err(format!("unsupported type: {t:?}"));
            }
            let arc = arc_ty(tcx, t, None)?;
            if has_snapshot_contract() { super::SnapshotOp::token() } else { Ok(arc) }
        }
        // "head: WrappedIndex", "len: usize", "buf: RawVec<T, A>".
        // The head occupies the third word. Represent the first three
        // words as a Vec of possibly uninitialized slots so no read or
        // drop requires the unused prefix to hold initialized ranges.
        // Only the ring operations interpret its initialized interval.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/collections/vec_deque/mod.rs#L104-L116
        ty::Adt(adt, args)
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && core_or_alloc_def_path(tcx, adt.did()).as_deref()
                    == Some("alloc::collections::vec_deque::VecDeque")
                && args.len() == 2
                && args[1].as_type().is_some_and(|a| is_global_allocator(tcx, a)) =>
        {
            let elem = args[0].as_type().ok_or("missing deque element")?;
            let env = TypingEnv::fully_monomorphized();
            let layout =
                tcx.layout_of(env.as_query_input(t)).map_err(|e| format!("deque layout: {e}"))?;
            if !matches!(elem.kind(), ty::Tuple(_))
                || !ty_in(tcx, elem, visiting)?.is_range_pair()
                || elem.needs_drop(tcx, env)
                || layout.size.bytes() != 32
                || layout.align.abi.bytes() != 8
                || struct_field_path_offset(tcx, t, &["buf", "inner", "cap"])? != (0, 8)
                || struct_field_path_offset(tcx, t, &["buf", "inner", "ptr"])? != (8, 8)
                || struct_field_path_offset(tcx, t, &["head"])? != (16, 8)
                || struct_field_path_offset(tcx, t, &["len"])? != (24, 8)
            {
                return Err(format!("unsupported deque element or layout: {t:?}"));
            }
            let word = ir::Ty::Int(ir::IntTy { width: ir::IntWidth::Isize, signed: false });
            let slot = ir::Ty::Union(ir::UnionTy::try_new_synthetic(
                "anneal:adt:v1:deque:slot".into(),
                32,
                3,
                vec![ir::Ty::Unit, ir::Ty::Array { elem: Box::new(word.clone()), len: 4 }],
            )?);
            Ok(ir::Ty::Struct(ir::StructTy::try_new_synthetic(
                ir::Ty::DEQUE_KEY.into(),
                32,
                3,
                vec![0, 24],
                vec![ir::Ty::Vec { elem: Box::new(slot) }, word],
            )?))
        }
        // `alloc::vec::Vec<T, A>` (`library/alloc/src/vec/mod.rs:438-441`, at
        // `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
        //
        // > pub struct Vec<T, #[unstable(...)] A: Allocator = Global> {
        // >     buf: RawVec<T, A>,
        // >     len: usize,
        // > }
        //
        // (with the `#[unstable]` attribute's arguments elided here).
        // Only `A = Global` and sized `T` are modeled. The field order is not a
        // layout guarantee ("The order of these fields is completely
        // unspecified", `:312-314`), which is why raw pointers to a `Vec` are
        // not admitted (`ir::Ty::is_supported_v2_local`).
        ty::Adt(adt, args)
            if core_or_alloc_def_path(tcx, adt.did()).as_deref() == Some("alloc::vec::Vec")
                && matches!(args.len(), 1 | 2)
                && args.get(1).is_none_or(|a| {
                    a.as_type().is_some_and(|alloc_ty| is_global_allocator(tcx, alloc_ty))
                }) =>
        {
            let Some(elem_ty) = args[0].as_type() else {
                return Err(format!("unsupported Vec element type: {t:?}"));
            };
            let elem = handle_pointee_ty(tcx, elem_ty, visiting)?;
            let elem = vec_element(tcx, elem_ty, elem)?;
            if !elem.is_sized() {
                return Err(format!("unsized Vec element in {t:?} is unsupported"));
            }
            check_vec_layout(tcx, t)?;
            Ok(ir::Ty::Vec { elem: Box::new(elem) })
        }
        ty::Adt(..) if let Some(elem_ty) = super::collections::btree_set_elem(tcx, t) => {
            let elem = handle_pointee_ty(tcx, elem_ty, visiting)?;
            super::collections::btree_set_ty(tcx, t, elem)
        }
        ty::Adt(adt, args)
            if args.is_empty()
                && tcx.is_lang_item(adt.did(), rustc_hir::LangItem::OrderingEnum) =>
        {
            Ok(ir::Ty::Ordering)
        }
        // "pub struct String {" contains "vec: Vec<u8>,". Check the
        // complete struct against rustc, including the Vec's own layout.
        // library/alloc/src/string.rs:353-355, rust-lang/rust
        // f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1.
        ty::Adt(adt, args)
            if current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
                && args.is_empty()
                && adt.is_struct()
                && core_or_alloc_def_path(tcx, adt.did()).as_deref()
                    == Some("alloc::string::String") =>
        {
            let sty = struct_ty_with_args(
                tcx,
                t,
                adt,
                args,
                StructIdentity::Synthetic(ir::Ty::STRING_KEY.into()),
                visiting,
            )?;
            if adt.has_dtor(tcx) || !sty.is_owned_string() {
                return Err(format!("unexpected alloc String layout or drop: {t:?}"));
            }
            Ok(sty)
        }
        // `core::sync::atomic::Ordering`, `core::cell::UnsafeCell<T>`, and
        // `core::sync::atomic::Atomic<T>` are admitted as first-class Profile
        // v2 types only under `--concurrent` (`AliasingMode::ConcurrentV2`).
        ty::Adt(adt, args)
            if current_aliasing_mode() == ir::AliasingMode::ConcurrentV2
                && args.is_empty()
                && adt.is_enum()
                && core_def_path(tcx, adt.did()).as_deref()
                    == Some("core::sync::atomic::Ordering") =>
        {
            let ety = fieldless_enum_ty(tcx, t, adt, std_adt_id(t))?.as_sysroot();
            if ety.discriminants() != [0, 1, 2, 3, 4] {
                return Err(format!(
                    "unexpected core::sync::atomic::Ordering discriminants: {:?}",
                    ety.discriminants()
                ));
            }
            Ok(ir::Ty::Enum(ety))
        }
        ty::Adt(adt, args)
            if current_aliasing_mode() == ir::AliasingMode::ConcurrentV2
                && args.len() == 1
                && adt.is_struct()
                && is_sysroot_unsafe_cell(tcx, t) =>
        {
            if !adt.repr().transparent() {
                return Err(format!("UnsafeCell is not #[repr(transparent)]: {t:?}"));
            }
            let Some(inner_raw) = args[0].as_type() else {
                return Err(format!("unsupported UnsafeCell type argument: {t:?}"));
            };
            let inner = ty_in(tcx, inner_raw, visiting)?;
            if !inner.is_sized() {
                return Err(format!("unsized UnsafeCell inner type is unsupported: {t:?}"));
            }
            let Some((size, align_log2)) = inner.v2_layout() else {
                return Err(format!("UnsafeCell inner type lacks Profile v2 layout: {t:?}"));
            };
            let typing_env = TypingEnv::fully_monomorphized();
            let layout = tcx
                .layout_of(typing_env.as_query_input(t))
                .map_err(|err| format!("failed to compute layout for {t:?}: {err}"))?;
            if layout.is_unsized()
                || layout.size.bytes() != size as u64
                || layout.align.abi.bytes().trailing_zeros() != align_log2
            {
                return Err(format!(
                    "UnsafeCell layout disagrees with inner {inner:?}: {t:?}"
                ));
            }
            Ok(ir::Ty::UnsafeCell { inner: Box::new(inner) })
        }
        ty::Adt(adt, args)
            if current_aliasing_mode() == ir::AliasingMode::ConcurrentV2
                && args.len() == 1
                && adt.is_struct()
                && is_core_atomic(tcx, t) =>
        {
            let Some(inner_raw) = args[0].as_type() else {
                return Err(format!("unsupported Atomic type argument: {t:?}"));
            };
            let inner = ty_in(tcx, inner_raw, visiting)?;
            if !inner.is_atomic_elem_v2() {
                return Err(format!("unsupported Atomic element type {inner:?}: {t:?}"));
            }
            let Some((size, align_log2)) = inner.v2_layout() else {
                return Err(format!("Atomic inner type lacks Profile v2 layout: {t:?}"));
            };
            let typing_env = TypingEnv::fully_monomorphized();
            let layout = tcx
                .layout_of(typing_env.as_query_input(t))
                .map_err(|err| format!("failed to compute layout for {t:?}: {err}"))?;
            if layout.is_unsized()
                || layout.size.bytes() != size as u64
                || layout.align.abi.bytes().trailing_zeros() != align_log2
            {
                return Err(format!(
                    "Atomic layout disagrees with inner {inner:?}: {t:?}"
                ));
            }
            Ok(ir::Ty::Atomic { inner: Box::new(inner) })
        }
        // `core::cell::UnsafeCell<T>` (`#[lang = "unsafe_cell"]`,
        // `#[repr(transparent)]`) and `core::cell::Cell<T>`
        // (`#[repr(transparent)]` over `UnsafeCell<T>`) are admitted ONLY under
        // `AliasingMode::TreeBorrowsV3` (`mirProfileVersion = 3`), lowered as
        // layout-verified synthetic 1-field structs at offset `0` while
        // `extract::tb_meta` emits exact per-byte freeze maps into
        // `TbProgramMeta`. Under `NoAliasingV2` they remain refused
        // fail-closed.
        ty::Adt(adt, args)
            if current_aliasing_mode() == ir::AliasingMode::TreeBorrowsV3
                && (is_sysroot_unsafe_cell(tcx, t) || is_sysroot_cell(tcx, t)) =>
        {
            if !adt.repr().transparent() {
                return Err(format!("cell wrapper is not #[repr(transparent)]: {t:?}"));
            }
            struct_ty_with_args(
                tcx,
                t,
                adt,
                args,
                StructIdentity::Synthetic(std_adt_key(t)),
                visiting,
            )
        }
        // `core::cell::{BorrowRef, BorrowRefMut, Ref, RefMut}` are admitted
        // under `AliasingMode::TreeBorrowsV3` as `tcx.layout_of`-verified
        // synthetic structs carrying `&Cell<isize>` (with per-struct-field
        // Tree Borrows freeze facts in `extract::tb_meta`) and (for `Ref` /
        // `RefMut`) a private `NonNull<T>` pointer field. Their `Drop::drop`
        // impls (`BorrowRef::drop` / `BorrowRefMut::drop`) are verified against
        // `tcx.instance_mir` and lowered in `extract::drops`.
        ty::Adt(adt, args)
            if current_aliasing_mode() == ir::AliasingMode::TreeBorrowsV3
                && adt.is_struct()
                && matches!(
                    core_def_path(tcx, adt.did()).as_deref(),
                    Some(
                        "core::cell::BorrowRef"
                            | "core::cell::BorrowRefMut"
                            | "core::cell::Ref"
                            | "core::cell::RefMut"
                    )
                ) =>
        {
            sysroot_cell_ref_ty(tcx, t, adt, args, visiting)
        }
        // `Rev` stores exactly the inner iterator ("iter: T"). Keep its
        // nominal identity, checking its layout just like RangeInclusive.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/adapters/rev.rs#L15-L24
        ty::Adt(adt, args)
            if adt.is_struct()
                && core_def_path(tcx, adt.did()).as_deref()
                    == Some("core::iter::adapters::rev::Rev")
                && args.len() == 1
                && args[0]
                    .as_type()
                    .is_some_and(|inner| super::calls::is_int_range(tcx, inner)) =>
        {
            struct_ty_with_args(
                tcx,
                t,
                adt,
                args,
                StructIdentity::Synthetic(format!("anneal:rev:{}", std_adt_key(t))),
                visiting,
            )
        }
        // An iterator adapter ([`super::adapters`]).
        ty::Adt(adt, args) if super::adapters::is_adapter(tcx, adt.did()) => {
            struct_ty_with_args(
                tcx,
                t,
                adt,
                args,
                StructIdentity::Adapter(super::adapters::adapter_key(tcx, adt.did(), t)),
                visiting,
            )
        }
        // `core::ops::range::RangeTo<Idx>` (`#[lang = "RangeTo"]`, one field
        // `pub end: Idx`), `RangeFrom<Idx>` (`#[lang = "RangeFrom"]`, one
        // field `pub start: Idx`), and `Range<Idx>` (`#[lang = "Range"]`, two
        // fields `pub start: Idx, pub end: Idx`) keep
        // `MirTy.{rangeTo,rangeFrom,range}` for `Idx = usize` so existing
        // `SliceIndex` contracts stay unchanged. For every other owned-data
        // index type with a Profile v2 layout (`Idx != usize`, such as `u64`,
        // `u32`, `i64`, etc.), and for `RangeInclusive<Idx>`,
        // `RangeToInclusive<Idx>` (for all owned-data index types including
        // `usize`), and `RangeFull`, lower to a `tcx.layout_of`-verified
        // synthetic `MirTy.struct_` (`StructTy::try_new_synthetic`) so
        // `#[repr(Rust)]` field offsets come directly from `rustc` without
        // extending Ring-0 Lean AST/semantics. Range<&[u8]> uses a separate
        // two-loan layout below. Other non-owned or layout-less index
        // types (such as `&u64` and `*const u64`) fail closed. Identify
        // ranges within the authenticated sysroot `core` crate
        // ([`core_range`]), never by printed path, so a look-alike local
        // struct or enum cannot acquire these range types.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/range.rs#L77-L89
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/range.rs#L192-L201
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/range.rs#L276-L285
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/range.rs#L353-L370
        ty::Adt(adt, args) if adt.is_struct() && core_range(tcx, adt.did()).is_some() => {
            let range = core_range(tcx, adt.did()).expect("checked above");
            if matches!(range, CoreRange::Full) {
                if !args.is_empty() {
                    return Err(format!("unsupported core ADT argument: {t:?}"));
                }
                return struct_ty_with_args(
                    tcx,
                    t,
                    adt,
                    args,
                    StructIdentity::Synthetic(std_adt_key(t)),
                    visiting,
                );
            }
            if args.len() != 1 {
                return Err(format!("unsupported core ADT argument: {t:?}"));
            }
            let Some(arg_ty) = args[0].as_type() else {
                return Err(format!("unsupported core ADT argument: {t:?}"));
            };
            let elem = ty_in(tcx, arg_ty, visiting)?;
            if elem == ir::Ty::Int(IntTy { width: IntWidth::Isize, signed: false }) {
                match range {
                    CoreRange::To => return Ok(ir::Ty::RangeTo { elem: Box::new(elem) }),
                    CoreRange::From => return Ok(ir::Ty::RangeFrom { elem: Box::new(elem) }),
                    CoreRange::Range => {
                        // `Range` is now addressable through Iterator::next.
                        // Check both offsets before assuming repr(Rust)
                        // preserves the order of "pub start" and "pub end".
                        let layout = tcx
                            .layout_of(TypingEnv::fully_monomorphized().as_query_input(t))
                            .map_err(|err| format!("failed to compute range layout: {err}"))?;
                        let FieldsShape::Arbitrary { offsets, .. } = &layout.fields else {
                            return Err(format!("unexpected range layout: {t:?}"));
                        };
                        let (word, align) = pointer_layout();
                        if layout.size.bytes() != 2 * word
                            || layout.align.abi.bytes() != align
                            || offsets.iter().map(|o| o.bytes()).ne([0, word])
                        {
                            return Err(format!("unsupported range layout: {t:?}"));
                        }
                        return Ok(ir::Ty::Range { elem: Box::new(elem) });
                    }
                    CoreRange::Inclusive | CoreRange::ToInclusive | CoreRange::Full => {}
                }
            }
            // A half-open byte-key range owns two shared slice references.
            // Preserve rustc's offsets and apply both field checks as for
            // core adapters. This is not a usize range used for indexing.
            if matches!(range, CoreRange::Range)
                && elem.is_shared_bytes()
                && current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
            {
                return struct_ty_with_args(
                    tcx,
                    t,
                    adt,
                    args,
                    StructIdentity::Adapter(std_adt_key(t)),
                    visiting,
                );
            }
            // Storing a checked range in a collection does not make it
            // a supported index type for a second range.
            if elem.is_half_open_usize_range()
                || !elem.is_owned_data()
                || elem.v2_layout().is_none()
            {
                return Err(format!("unsupported range index type in {t:?}"));
            }
            struct_ty_with_args(
                tcx,
                t,
                adt,
                args,
                StructIdentity::Synthetic(std_adt_key(t)),
                visiting,
            )
        }
        ty::Adt(adt, args)
            if args.len() == 1
                && adt.is_struct()
                && matches!(
                    core_def_path(tcx, adt.did()).as_deref(),
                    Some("core::num::nonzero::NonZero" | "core::num::NonZero")
                ) =>
        {
            let Some(arg_ty) = args[0].as_type() else {
                return Err(format!("unsupported core ADT argument: {t:?}"));
            };
            if !matches!(arg_ty.kind(), ty::Int(_) | ty::Uint(_)) {
                return Err(format!("unsupported NonZero element type in {t:?}"));
            }
            Ok(ir::Ty::NonZero(int_ty(arg_ty)?))
        }
        // `core::mem::ManuallyDrop<T>` (`#[lang = "manually_drop"]`,
        // `#[repr(transparent)]`) wraps `value: MaybeDangling<T>` solely to
        // suppress automatic `Drop::drop` glue while preserving `T`'s exact
        // layout and bit validity
        // (`library/core/src/mem/manually_drop.rs:156-163`, `rust-lang/rust`
        // `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). Lower to a
        // `tcx.layout_of`-verified single-field synthetic `MirTy.struct_`
        // wrapping `T` at offset 0 (admitting any `T` that may be a field of a
        // crate-local struct).
        ty::Adt(adt, args)
            if args.len() == 1 && adt.is_struct() && is_core_manually_drop_adt(tcx, adt) =>
        {
            manually_drop_ty(tcx, t, adt, args, visiting)
        }
        // `core::mem::MaybeUninit<T>` (`#[lang = "maybe_uninit"]`,
        // `#[repr(transparent)] pub union MaybeUninit<T> { uninit: (), value:
        // ManuallyDrop<T> }`,
        // `library/core/src/mem/maybe_uninit.rs:351-358`, `rust-lang/rust`
        // `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). Capture lowers it to
        // the synthetic `MirTy.union_` `[.unit, ManuallyDrop<T>]` with `T`'s
        // layout, admitting only pointer-free `Freeze` data `T`
        // ([`maybe_uninit_ty`]).
        ty::Adt(adt, args) if args.len() == 1 && is_core_maybe_uninit_adt(tcx, adt) => {
            maybe_uninit_ty(tcx, t, adt, args, visiting)
        }
        // `core::marker::PhantomData<T>` (`#[lang = "phantom_data"]`) lowers to
        // `MirTy.unit` after verifying concreteness, `Freeze`, `Unpin`, and a
        // 1-aligned ZST layout. Enclosing ADTs check `is_freeze`, `is_unpin`,
        // and destructor invariants on the outer type before translating
        // fields.
        ty::Adt(adt, args) if args.len() == 1 && is_core_phantom_data_adt(tcx, adt) => {
            phantom_data_ty(tcx, t, adt, args)
        }
        // A static closure is the struct of its upvars
        // ([`super::closures::closure_ty`]).
        ty::Closure(..) => super::closures::closure_ty(tcx, t, visiting),
        // `core::option::Option<T>` (`#[lang = "Option"]`, variants `None` = 0
        // and `Some(T)` = 1) maps to `MirTy.option` when `T` is sized, pinned
        // to the authenticated sysroot `core` crate ([`is_core_option`]).
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L594-L606
        ty::Adt(adt, args)
            if args.len() == 1 && adt.is_enum() && is_core_option(tcx, adt.did()) =>
        {
            let Some(arg_ty) = args[0].as_type() else {
                return Err(format!("unsupported core ADT argument: {t:?}"));
            };
            let elem = ty_in(tcx, arg_ty, visiting)?;
            if !elem.is_sized() {
                return Err(format!("unsized Option payload in {t:?} is unsupported"));
            }
            let shared = elem.shared_niche();
            if matches!(elem, ir::Ty::Box { .. } | ir::Ty::Vec { .. })
                || shared
                || elem.is_option_ref_payload_v2()
                || (elem.is_sized_no_ref() && elem.is_option_payload_supported_v2())
            {
                verify_addressable_option_layout(tcx, t, adt, &elem)?;
            }
            let owned = elem.is_owned_data();
            // Tree Borrows uses rustc's layout for payload enums, including
            // borrowed page entries and tuples of their borrowed slices.
            // Pointers that cannot be variant fields (such as references
            // to reference slots) must stay immediate. Their Option has no
            // model layout, so no projection can expose its bytes.
            let needs_enum_layout = match &elem {
                // A non-Freeze pointee needs a byte map at fn entry.
                // Keep the sole reference immediate so the Option local
                // carries that map, including on an unwrapped return.
                ir::Ty::Ref { .. }
                    if matches!(*arg_ty.kind(), ty::Ref(_, pt, _)
                        if !pt.is_freeze(tcx, TypingEnv::fully_monomorphized())) =>
                {
                    false
                }
                ir::Ty::Ref { .. } | ir::Ty::RawPtr { .. } => {
                    elem.is_supported_tb_struct_field() || elem.is_ref_enum_field_v2()
                }
                // Some aggregates work only as locals. For example, a
                // borrowed Bound can point at a Vec handle and a by-value
                // cell can contain a pointer. Neither can be a field in
                // an ordinary nested enum with implicit freeze facts.
                ir::Ty::Struct(_) | ir::Ty::AdtEnum(_) => {
                    !elem.has_interior_mutability_tb()
                        && (elem.is_supported_tb_struct_field() || elem.is_buffer_owner_tb())
                }
                _ => false,
            };
            // An adapter such as `Chain` stores the iterators that it wraps in
            // `Option`s, so an `Option` of an iterator or an adapter needs
            // `rustc`'s layout. Only the sequential model has these types, and
            // it follows the references in such an enum.
            let holds_iterator = current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
                && matches!(elem, ir::Ty::Struct(_) | ir::Ty::AdtEnum(_))
                && (elem.contains_iterator() || super::adapters::is_adapter_ty(tcx, arg_ty))
                && elem.is_ref_data_v2();
            let option = ir::Ty::Option { elem: Box::new(elem) };
            if (current_aliasing_mode() == ir::AliasingMode::TreeBorrowsV3
                || current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
                    && matches!(&option, ir::Ty::Option { elem }
                        if matches!(&**elem, ir::Ty::Ref { mutability: ir::Mutability::Shared,
                            pointee } if pointee.is_cursor())))
                && needs_enum_layout
                && (shared || option.v2_layout().is_none())
            {
                return adt_enum_ty(tcx, t, adt, args, std_adt_id(t), false, visiting);
            }
            if holds_iterator && !owned {
                return adt_enum_ty(tcx, t, adt, args, std_adt_id(t), false, visiting);
            }
            // Remaining owned payloads need either the dedicated Option
            // layout or a checked rustc enum layout. For unowned payloads,
            // is_supported_v2_local and is_supported_tb_local check which
            // immediate Options are admissible. This choice depends only
            // on T and the aliasing mode.
            if option.v2_layout().is_some() || !owned {
                Ok(option)
            } else {
                adt_enum_ty(tcx, t, adt, args, std_adt_id(t), false, visiting)
            }
        }
        // "pub enum Bound<T> {" has Included(T), Excluded(T), Unbounded.
        // library/core/src/ops/range.rs:692-702, rust-lang/rust
        // f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1. Read the actual
        // layout and reject elements outside the range-key fragment.
        ty::Adt(adt, args) if is_core_bound(tcx, adt) => {
            let lowered = adt_enum_ty(tcx, t, adt, args, std_adt_id(t), false, visiting)?;
            if lowered.bound_payload().is_none() {
                return Err(format!("unexpected core Bound payloads: {t:?}"));
            }
            Ok(lowered)
        }
        // Only the authenticated Cow<[u8]> has the borrowed slice and
        // Global Vec payloads used by the byte operations. Keep rustc's
        // variant offsets, niche encoding and actual discriminants.
        // "pub enum Cow<'a, B: ?Sized + 'a>" has payloads "&'a B" and
        // "<B as ToOwned>::Owned".
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/borrow.rs#L167-L180
        ty::Adt(adt, args) if is_byte_cow_adt(tcx, adt, args) => {
            let ty = adt_enum_ty(tcx, t, adt, args, std_adt_id(t), false, visiting)?;
            if !ty.is_byte_cow() {
                return Err(format!("unexpected byte Cow payloads: {t:?}"));
            }
            Ok(ty)
        }
        // `core::result::Result<T, E>` (variants `Ok(T)` = 0 and `Err(E)` = 1),
        // pinned to the authenticated sysroot `core` crate ([`core_def_path`]),
        // is a payload enum with `rustc`'s layout.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/result.rs#L557-L567
        ty::Adt(adt, args)
            if args.len() == 2
                && adt.is_enum()
                && core_def_path(tcx, adt.did()).as_deref() == Some("core::result::Result") =>
        {
            adt_enum_ty(tcx, t, adt, args, std_adt_id(t), false, visiting)
        }
        // `core::ops::ControlFlow<B, C>` (variants `Continue(C)` = 0 and
        // `Break(B)` = 1), the result of `Try::branch` that `?` matches on,
        // pinned to the sysroot `core` crate like `Result`.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/control_flow.rs#L89-L101
        ty::Adt(adt, args)
            if args.len() == 2
                && adt.is_enum()
                && core_def_path(tcx, adt.did()).as_deref()
                    == Some("core::ops::control_flow::ControlFlow") =>
        {
            adt_enum_ty(tcx, t, adt, args, std_adt_id(t), false, visiting)
        }
        // `core::fmt::Formatter<'_>`: opaque layout-less sysroot formatting
        // buffer admitted strictly behind `&mut` (`&mut Formatter<'_>`).
        // `library/core/src/fmt/mod.rs:561`, `rust-lang/rust`
        // `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`.
        ty::Adt(adt, args)
            if adt.is_struct()
                && args.len() == 1
                && args[0].as_region().is_some()
                && core_def_path(tcx, adt.did()).as_deref() == Some("core::fmt::Formatter") =>
        {
            Ok(ir::Ty::FmtFormatter)
        }
        // `core::fmt::Error`: zero-sized unit struct (`pub struct Error;`)
        // returned in `core::fmt::Result = Result<(), core::fmt::Error>`,
        // pinned to the authenticated sysroot `core` crate and lowered to a
        // layout-verified synthetic ZST struct (`size = 0`, `align = 1`).
        // `library/core/src/fmt/mod.rs:111`, `rust-lang/rust`
        // `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`.
        ty::Adt(adt, args)
            if args.is_empty()
                && adt.is_struct()
                && core_def_path(tcx, adt.did()).as_deref() == Some("core::fmt::Error") =>
        {
            if !adt.non_enum_variant().fields.is_empty() {
                return Err(format!(
                    "core::fmt::Error unexpectedly has fields: {t:?}"
                ));
            }
            let sty = struct_ty_with_args(
                tcx,
                t,
                adt,
                args,
                StructIdentity::Synthetic(std_adt_key(t)),
                visiting,
            )?;
            match &sty {
                ir::Ty::Struct(s)
                    if s.fields().is_empty()
                        && s.layout().size() == 0
                        && s.layout().align_log2() == 0 =>
                {
                    Ok(sty)
                }
                _ => Err(format!(
                    "core::fmt::Error layout disagrees with 1-aligned ZST: {t:?}"
                )),
            }
        }
        // `core::num::IntErrorKind`, the fieldless enum inside
        // `core::num::TryFromIntError`, pinned to the authenticated sysroot
        // `core` crate. `Trusted.MirSemantics.execIntTryFrom` builds its
        // `PosOverflow` (variant 2) and `NegOverflow` (variant 3) values, so
        // the six variants must have the default discriminants `0` to `5`.
        // `library/core/src/num/error.rs:91-129`, `rust-lang/rust`
        // `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`.
        ty::Adt(adt, args)
            if args.is_empty()
                && adt.is_enum()
                && core_def_path(tcx, adt.did()).as_deref()
                    == Some("core::num::error::IntErrorKind") =>
        {
            let ety = fieldless_enum_ty(tcx, t, adt, std_adt_id(t))?.as_sysroot();
            if ety.discriminants() != [0, 1, 2, 3, 4, 5] {
                return Err(format!(
                    "unexpected core::num::IntErrorKind discriminants: {:?}",
                    ety.discriminants()
                ));
            }
            Ok(ir::Ty::Enum(ety))
        }
        // `core::num::TryFromIntError`, the error of the checked integer
        // conversions (`pub struct TryFromIntError(pub(crate) IntErrorKind);`),
        // pinned to the authenticated sysroot `core` crate and lowered to a
        // layout-verified synthetic struct whose one field is its
        // `IntErrorKind`.
        // `library/core/src/num/error.rs:9-10`, `rust-lang/rust`
        // `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`.
        ty::Adt(adt, args)
            if args.is_empty()
                && adt.is_struct()
                && core_def_path(tcx, adt.did()).as_deref()
                    == Some("core::num::error::TryFromIntError") =>
        {
            let sty = struct_ty_with_args(
                tcx,
                t,
                adt,
                args,
                StructIdentity::Synthetic(std_adt_key(t)),
                visiting,
            )?;
            if !sty.is_try_from_int_error() || sty.v2_layout() != Some((1, 0)) {
                return Err(format!(
                    "core::num::TryFromIntError is not a 1-byte struct of one IntErrorKind: {t:?}"
                ));
            }
            Ok(sty)
        }
        // `core::array::TryFromSliceError`, the error of the slice-to-array
        // conversions (`pub struct TryFromSliceError(());`), pinned to the
        // authenticated sysroot `core` crate and lowered to a layout-verified
        // synthetic zero-sized struct whose one field is `()`.
        // `library/core/src/array/mod.rs:182-183`, `rust-lang/rust`
        // `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`.
        ty::Adt(adt, args)
            if args.is_empty()
                && adt.is_struct()
                && core_def_path(tcx, adt.did()).as_deref()
                    == Some("core::array::TryFromSliceError") =>
        {
            let sty = struct_ty_with_args(
                tcx,
                t,
                adt,
                args,
                StructIdentity::Synthetic(std_adt_key(t)),
                visiting,
            )?;
            if !sty.is_try_from_slice_error() || sty.v2_layout() != Some((0, 0)) {
                return Err(format!(
                    "core::array::TryFromSliceError is not a zero-sized struct of one `()`: {t:?}"
                ));
            }
            Ok(sty)
        }
        // `core::convert::Infallible`, the empty enum in `?`'s residuals
        // `Result<Infallible, E>` and `Option<Infallible>`, has no values, as
        // `!` has none.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/convert/mod.rs#L930
        ty::Adt(adt, args)
            if args.is_empty()
                && adt.is_enum()
                && adt.variants().is_empty()
                && core_def_path(tcx, adt.did()).as_deref()
                    == Some("core::convert::Infallible") =>
        {
            empty_enum_ty(tcx, t, adt)
        }
        // `core::ptr::metadata::DynMetadata<dyn Trait>`
        // (`#[lang = "dyn_metadata"]`), modeled by symbolic vtable token
        // `MirTy.dynMetadata trait_id` with the verified layout of a pointer.
        ty::Adt(adt, args)
            if args.len() == 1
                && tcx.is_lang_item(adt.did(), rustc_hir::LangItem::DynMetadata)
                && core_def_path(tcx, adt.did()).as_deref()
                    == Some("core::ptr::metadata::DynMetadata") =>
        {
            let Some(dyn_ty) = args[0].as_type() else {
                return Err(format!("unsupported DynMetadata type argument: {t:?}"));
            };
            let ir::Ty::DynTrait { trait_id } = ty_in(tcx, dyn_ty, visiting)? else {
                return Err(format!(
                    "DynMetadata requires a `dyn Trait` type argument: {t:?}"
                ));
            };
            if !t.has_escaping_bound_vars() {
                let layout = tcx
                    .layout_of(TypingEnv::fully_monomorphized().as_query_input(t))
                    .map_err(|err| format!("failed to compute DynMetadata layout for {t:?}: {err}"))?;
                if (layout.size.bytes(), layout.align.abi.bytes()) != pointer_layout() {
                    return Err(format!("unexpected DynMetadata layout for {t:?}"));
                }
            }
            Ok(ir::Ty::DynMetadata { trait_id })
        }
        // Fixed-width packed `#[repr(simd)]` structs from sysroot `core`
        // (`core::arch::*` vectors and `core::simd::Simd<T, N>`) or the local
        // crate lower to `MirTy.simd` after verifying `FieldsShape::Array`,
        // zero trailing padding, and natural lane layout against `layout_of`.
        // `compiler/rustc_ty_utils/src/layout.rs`, `rust-lang/rust`
        // `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`.
        ty::Adt(adt, args)
            if adt.is_struct()
                && adt.repr().simd()
                && (adt.did().is_local() || core_def_path(tcx, adt.did()).is_some()) =>
        {
            simd_ty(tcx, t, adt, args)
        }
        // `Trusted.MirAst.EnumTy` keys nominal enum identity by the `u32` that
        // `enum_id` derives from the enum's semantic path, so the key does not
        // move when unrelated items shift compiler indices. This arm admits
        // non-type/const-generic (`args` has at most lifetime regions, and
        // `predicates_of` has at most region-outlives clauses) enums "defined
        // in the crate currently being compiled" (`is_local()`). Their paths
        // are crate-relative, type/const generic instantiations take the
        // instance arm below, and `capture.rs` refuses any emitted key shared
        // by two local enum definitions. Crate-local `Drop`-free zero-variant
        // enums lower to [`ir::Ty::Never`] via [`empty_enum_ty`] after layout
        // verification (`Variants::Empty`, uninhabited, size 0, align 1).
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/def_id.rs#L291-L295
        ty::Adt(adt, args)
            if adt.did().is_local()
                && adt.is_enum()
                && (args.is_empty() || tcx.as_lang_item(adt.did()).is_none())
                && args.iter().all(|a| a.as_region().is_some())
                && tcx
                    .generics_of(adt.did())
                    .own_params
                    .iter()
                    .all(|p| matches!(p.kind, ty::GenericParamDefKind::Lifetime))
                && tcx.predicates_of(adt.did()).predicates.iter().all(|(clause, _)| {
                    matches!(clause.kind().skip_binder(), ty::ClauseKind::RegionOutlives(_))
                }) =>
        {
            if adt.variants().is_empty() {
                return empty_enum_ty(tcx, t, adt);
            }
            if !t.is_unpin(tcx, TypingEnv::fully_monomorphized()) {
                return Err(format!("!Unpin enums are unsupported: {t:?}"));
            }
            // A fieldless enum has no "Fields of this variant" in any variant.
            // Payload values have no tag-only scalar representation.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/mod.rs#L1209-L1210
            if adt.variants().iter().any(|variant| !variant.fields.is_empty()) {
                // A payload enum. Like a struct, it may reach itself only
                // through a direct `Box<Self>` or `Vec<Self>` field, which
                // [`handle_pointee_ty`] emits as the back edge, making the
                // enum the closed [`ir::Ty::RecAdt`]; any other re-entry
                // finds it in `visiting` here and is refused.
                if visiting.iter().any(|v| v.did == adt.did()) {
                    return Err(format!(
                        "recursive payload enums are unsupported except through a direct \
                         `Box<Self>` or `Vec<Self>` field: {t:?}"
                    ));
                }
                let id = enum_id(tcx, adt.did());
                visiting.push(RecVisit { did: adt.did(), back_edge: false });
                let result = adt_enum_ty(tcx, t, adt, args, id, true, visiting);
                let back_edge = visiting.pop().is_some_and(|v| v.back_edge);
                let aty = result?;
                if back_edge {
                    if !aty.is_owned_data() {
                        return Err(format!(
                            "recursive payload enums cannot carry borrowed references or raw \
                             pointers: {t:?}"
                        ));
                    }
                    return Ok(ir::Ty::RecAdt { id, defn: Box::new(aty) });
                }
                return Ok(aty);
            }
            if adt.repr().align.is_some()
                && enum_tag_repr(tcx, t, adt.variants().len()).is_err()
            {
                // Overaligned fieldless enums (`#[repr(uN, align(N))]`,
                // `#[repr(align(N))]`) have a layout size or alignment larger
                // than their tag, so Profile v1's padding-free `MirTy.enum`
                // cannot model them. Lower them to Profile v2 `MirTy.adtEnum`
                // with exact size, alignment, tag offset, and uninitialized
                // padding bytes.
                return adt_enum_ty(tcx, t, adt, args, enum_id(tcx, adt.did()), true, visiting);
            }
            let ety = fieldless_enum_ty(tcx, t, adt, enum_id(tcx, adt.did()))?;
            Ok(ir::Ty::Enum(ety))
        }
        // Non-generic structs (`args` has at most lifetime regions, and
        // `predicates_of` has at most outlives predicates) "defined in the
        // crate currently being compiled" (`is_local()`) map to
        // `Trusted.MirAst.MirTy.struct_`, keyed by `struct_id` like enums.
        // Outlives predicates, including the ones rustc infers for a field
        // such as `state: &'a mut State<'a>` (`State<'a>: 'a`), constrain only
        // lifetimes, which are erased before layout and monomorphization.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/def_id.rs#L291-L295
        ty::Adt(adt, args)
            if adt.did().is_local()
                && adt.is_struct()
                && args.iter().all(|a| a.as_region().is_some())
                && tcx
                    .generics_of(adt.did())
                    .own_params
                    .iter()
                    .all(|p| matches!(p.kind, ty::GenericParamDefKind::Lifetime))
                && tcx.predicates_of(adt.did()).predicates.iter().all(|(clause, _)| {
                    matches!(
                        clause.kind().skip_binder(),
                        ty::ClauseKind::RegionOutlives(..) | ty::ClauseKind::TypeOutlives(..)
                    )
                }) =>
        {
            if visiting.iter().any(|v| v.did == adt.did()) {
                return Err(format!(
                    "recursive struct types are unsupported except through a direct \
                     `Box<Self>` or `Vec<Self>` field: {t:?}"
                ));
            }
            struct_ty(tcx, t, adt, args, visiting, allow_handle)
        }
        // A crate-local non-generic union, lowered to `MirTy.union_`.
        ty::Adt(adt, args)
            if adt.did().is_local() && adt.is_union() && args.types().next().is_none() =>
        {
            if args.consts().count() > 0 {
                return Err(format!("const generic union types are unsupported: {t:?}"));
            }
            if visiting.iter().any(|v| v.did == adt.did()) {
                return Err(format!("recursive union types are unsupported: {t:?}"));
            }
            visiting.push(RecVisit { did: adt.did(), back_edge: false });
            let result = union_ty_with_args(
                tcx,
                t,
                adt,
                args,
                StructIdentity::Local { id: struct_id(tcx, adt.did()), stub: false },
                visiting,
            );
            visiting.pop();
            result
        }
        // A crate-local struct, enum, or union instantiated with type (and for
        // structs/enums, const) arguments, such as `SizeInfo<usize>` or
        // `Buf<4>`. Its key names the whole instantiation
        // ([`local_instance_key`]), so distinct instantiations of one
        // definition get distinct ids; `capture.rs` refuses any such id that a
        // definition or a different type shares.
        ty::Adt(adt, args)
            if adt.did().is_local()
                && (((adt.is_struct() || adt.is_enum())
                    && (args.types().next().is_some() || args.consts().next().is_some()))
                    || (adt.is_union() && args.types().next().is_some())) =>
        {
            local_instance_ty(tcx, t, adt, args, visiting)
        }
        _ => Err(format!("unsupported type: {t:?}")),
    }
}

/// Lower a fixed-width packed `#[repr(simd)]` struct from sysroot `core` or the
/// local crate into [`ir::Ty::Simd`], verifying zero trailing padding,
/// packed lane stride, and natural lane scalar layout against `rustc`'s
/// `layout_of`.
///
/// Scalable vectors (`#[repr(scalable)]`), non-packed non-power-of-two SIMD
/// structs with trailing padding (`layout.size != lanes * elem.byte_size()`),
/// pointer/`bool`/`char`/`f16`/`f128` lanes, `Drop`, unsafe fields, `!Freeze`,
/// and `!Unpin` types all fail closed.
fn simd_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
) -> Result<ir::Ty> {
    let typing_env = TypingEnv::fully_monomorphized();
    if adt.repr().scalable() {
        return Err(format!("scalable SIMD vectors are unsupported: {t:?}"));
    }
    if adt.has_dtor(tcx) {
        return Err(format!("SIMD structs with a Drop impl are unsupported: {t:?}"));
    }
    if t.has_unsafe_fields() || !t.is_freeze(tcx, typing_env) {
        return Err(format!(
            "interior-mutable or unsafe-field SIMD structs are unsupported: {t:?}"
        ));
    }
    if !t.is_unpin(tcx, typing_env) {
        return Err(format!("!Unpin SIMD structs are unsupported: {t:?}"));
    }
    if t.has_non_region_param()
        || t.has_non_region_infer()
        || t.has_escaping_bound_vars()
        || t.references_error()
    {
        return Err(format!("non-monomorphic SIMD type is unsupported: {t:?}"));
    }
    let layout = tcx
        .layout_of(typing_env.as_query_input(t))
        .map_err(|err| format!("failed to compute SIMD layout for {t:?}: {err}"))?;
    if layout.is_unsized() || layout.is_uninhabited() {
        return Err(format!("unsized or uninhabited SIMD type is unsupported: {t:?}"));
    }
    if !matches!(layout.variants, Variants::Single { index } if index.as_usize() == 0) {
        return Err(format!("unexpected SIMD variant layout: {t:?}"));
    }
    if matches!(layout.backend_repr, BackendRepr::SimdScalableVector { .. }) {
        return Err(format!("scalable SIMD vectors are unsupported: {t:?}"));
    }
    let variant = adt.non_enum_variant();
    let field_defs: Vec<_> = variant.fields.iter().collect();
    let (elem_raw, count, stride_bytes) = match (&layout.fields, field_defs.as_slice()) {
        (FieldsShape::Arbitrary { offsets, .. }, [single])
            if offsets.len() == 1 && offsets[FieldIdx::ZERO].bytes() == 0 =>
        {
            let field_ty = tcx
                .try_normalize_erasing_regions(typing_env, single.ty(tcx, args))
                .map_err(|_| format!("unnormalizable SIMD field type in {t:?}"))?;
            let ty::Array(arr_elem, len_const) = *field_ty.kind() else {
                return Err(format!(
                    "single-field SIMD struct lacks array field: {t:?}"
                ));
            };
            let arr_len = len_const
                .try_to_target_usize(tcx)
                .ok_or_else(|| format!("non-constant SIMD array length in {t:?}"))?;
            let field_layout = tcx
                .layout_of(typing_env.as_query_input(field_ty))
                .map_err(|err| format!("failed to compute SIMD array field layout for {t:?}: {err}"))?;
            let FieldsShape::Array { stride, count } = &field_layout.fields else {
                return Err(format!("unexpected SIMD inner array layout: {t:?}"));
            };
            if *count != arr_len {
                return Err(format!(
                    "SIMD array length {arr_len} disagrees with layout count {count}: {t:?}"
                ));
            }
            match layout.backend_repr {
                BackendRepr::SimdVector { count: vec_count, .. } if vec_count == arr_len => {}
                BackendRepr::Memory { sized: true }
                    if adt.repr().packed() && !arr_len.is_power_of_two() => {}
                _ => {
                    return Err(format!("unexpected SIMD backend repr for {t:?}"));
                }
            }
            let elem_raw = tcx
                .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(arr_elem))
                .map_err(|_| format!("unnormalizable SIMD lane type in {t:?}"))?;
            (elem_raw, arr_len, stride.bytes())
        }
        (FieldsShape::Array { stride, count }, fields) => {
            let lanes = usize::try_from(*count)
                .map_err(|_| format!("SIMD lane count {count} exceeds host usize: {t:?}"))?;
            if lanes == 0 || lanes > ir::MAX_SIMD_LANES {
                return Err(format!("unsupported SIMD lane count {lanes} in {t:?}"));
            }
            let elem_raw = match fields {
                [single] => {
                    let field_ty = tcx
                        .try_normalize_erasing_regions(typing_env, single.ty(tcx, args))
                        .map_err(|_| format!("unnormalizable SIMD field type in {t:?}"))?;
                    match *field_ty.kind() {
                        ty::Array(arr_elem, len_const) => {
                            let arr_len = len_const
                                .try_to_target_usize(tcx)
                                .ok_or_else(|| format!("non-constant SIMD array length in {t:?}"))?;
                            if arr_len != *count {
                                return Err(format!(
                                    "SIMD array length {arr_len} disagrees with layout count {count}: {t:?}"
                                ));
                            }
                            tcx.try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(arr_elem))
                                .map_err(|_| format!("unnormalizable SIMD lane type in {t:?}"))?
                        }
                        _ if lanes == 1 => field_ty,
                        _ => {
                            return Err(format!(
                                "single-field SIMD struct with {lanes} lanes lacks array field: {t:?}"
                            ));
                        }
                    }
                }
                fields if fields.len() == lanes => {
                    let first = tcx
                        .try_normalize_erasing_regions(typing_env, fields[0].ty(tcx, args))
                        .map_err(|_| format!("unnormalizable SIMD lane type in {t:?}"))?;
                    for field in &fields[1..] {
                        let next = tcx
                            .try_normalize_erasing_regions(typing_env, field.ty(tcx, args))
                            .map_err(|_| format!("unnormalizable SIMD lane type in {t:?}"))?;
                        if next != first {
                            return Err(format!("heterogeneous SIMD fields are unsupported: {t:?}"));
                        }
                    }
                    first
                }
                _ => {
                    return Err(format!(
                        "SIMD struct field count disagrees with {lanes} lanes: {t:?}"
                    ));
                }
            };
            (elem_raw, *count, stride.bytes())
        }
        _ => {
            return Err(format!("unexpected SIMD field layout: {t:?}"));
        }
    };
    let lanes = usize::try_from(count)
        .map_err(|_| format!("SIMD lane count {count} exceeds host usize: {t:?}"))?;
    if lanes == 0 || lanes > ir::MAX_SIMD_LANES {
        return Err(format!("unsupported SIMD lane count {lanes} in {t:?}"));
    }
    let elem = match *elem_raw.kind() {
        ty::Int(_) | ty::Uint(_) => ir::SimdElemTy::Int(int_ty(elem_raw)?),
        ty::Float(ty::FloatTy::F32) => ir::SimdElemTy::Float {
            width: ir::FloatWidth::F32,
        },
        ty::Float(ty::FloatTy::F64) => ir::SimdElemTy::Float {
            width: ir::FloatWidth::F64,
        },
        _ => return Err(format!("unsupported SIMD lane type {elem_raw:?} in {t:?}")),
    };
    let elem_layout = tcx
        .layout_of(typing_env.as_query_input(elem_raw))
        .map_err(|err| format!("failed to compute SIMD lane layout for {elem_raw:?}: {err}"))?;
    let elem_bytes = elem.byte_size() as u64;
    if elem_layout.size.bytes() != elem_bytes
        || elem_layout.align.abi.bytes() != (1u64 << elem.align_log2())
    {
        return Err(format!(
            "SIMD lane layout disagrees with natural scalar layout for {t:?}"
        ));
    }
    if stride_bytes != elem_bytes {
        return Err(format!(
            "SIMD lane stride {stride_bytes} disagrees with packed lane size {elem_bytes}: {t:?}"
        ));
    }
    let expected_size = count
        .checked_mul(elem_bytes)
        .ok_or_else(|| format!("SIMD byte size overflow for {t:?}"))?;
    if layout.size.bytes() != expected_size {
        return Err(format!(
            "SIMD struct with trailing padding (size {} != {expected_size}) is unsupported: {t:?}",
            layout.size.bytes()
        ));
    }
    let align_bytes = layout.align.abi.bytes();
    if !align_bytes.is_power_of_two() {
        return Err(format!("non-power-of-two SIMD alignment {align_bytes}: {t:?}"));
    }
    let align_log2 = align_bytes.trailing_zeros();
    if !ir::simd_admitted(elem, lanes, align_log2) {
        return Err(format!(
            "SIMD layout ({elem:?}, lanes={lanes}, align_log2={align_log2}) is not admitted: {t:?}"
        ));
    }
    Ok(ir::Ty::Simd {
        elem,
        lanes,
        align_log2,
    })
}

/// Translate a crate-local fieldless enum (non-generic or generic
/// instantiation) into [`ir::EnumTy`] under nominal key `id`.
///
/// `discriminant_ty` "Returns the type of the discriminant of this type": the
/// `repr` integer, or `isize` by default. That is the "typeck type" of the
/// discriminant; layout may store a smaller tag, which `enum_tag_repr` records
/// separately. `discriminants` computes explicit and implicit discriminants;
/// explicit discriminant `AnonConst`s are recorded as selected constant roots
/// so `--stdlib-crate=core` audits them alongside global CTFE interception.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/sty.rs#L1682-L1685
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L198-L204
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/adt.rs#L660-L679
fn fieldless_enum_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    id: u32,
) -> Result<ir::EnumTy> {
    let discr = int_ty(t.discriminant_ty(tcx))
        .map_err(|err| format!("unsupported enum discriminant type for {t:?}: {err}"))?;
    let tag_repr = enum_tag_repr(tcx, t, adt.variants().len())?;
    for variant in adt.variants() {
        if let ty::VariantDiscr::Explicit(discr_did) = variant.discr {
            ctfe::record_selected_const_root(discr_did, None);
        }
    }
    let discriminants = adt
        .discriminants(tcx)
        .map(|(_, entry)| {
            if int_ty(entry.ty)? != discr {
                return Err("enum discriminant type disagrees with discriminant_ty".into());
            }
            Ok(entry.val)
        })
        .collect::<Result<Vec<_>>>()?;
    ir::EnumTy::try_new(id, discr, tag_repr, discriminants)
        .map_err(|reason| format!("{reason}: {t:?}"))
}

/// The identity key of the crate-local struct or enum `t`, which `args`
/// instantiates: `anneal:struct-inst:v1:` or `anneal:enum-inst:v1:`, then
/// `rust-path-v1::` and the definition's path applied to the region-erased
/// `args` ([`crate::mir_shared::local_adt_instance_key`]). The prefixes keep
/// these keys apart from definition keys ([`struct_id`], [`enum_id`]) and from
/// sysroot keys ([`std_adt_key`]).
///
/// Every argument must be concrete: no type or const parameter, inference
/// variable, unnormalized alias, or bound variable. Const arguments must be
/// evaluated scalar leaf values (`bool`, `char`, signed/unsigned integers).
/// Language items and definitions or arguments under a local module named like
/// a loaded crate stay refused. Every trait, const-arg-type, outlives, and
/// well-formedness predicate of `adt` is checked against
/// `TypingEnv::fully_monomorphized()` via
/// [`crate::mono::verify_predicates_and_wf`] (lifting erased MIR regions to
/// `'static`), while layout, `Freeze`, drop glue, and field translations come
/// from the concrete instantiation itself.
fn local_instance_key<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
    kind: &str,
) -> Result<String> {
    if tcx.as_lang_item(adt.did()).is_some() {
        return Err(format!("generic language-item {kind} types are unsupported: {t:?}"));
    }
    // As for instance identities, a definition or argument under a local
    // module named like a loaded crate would print as that crate's item.
    let mut visited = HashSet::new();
    if let Some((ext, shadowed)) = check_shadowed_def_id(tcx, adt.did(), &mut visited)
        .or_else(|| find_shadowed_local_def_in_args_visited(tcx, args, &mut visited))
    {
        return Err(format!(
            "external crate shadowing: {kind} instantiation {t:?} references crate-local \
             `{shadowed}` shadowing external crate `{ext}`"
        ));
    }
    if t.has_non_region_param()
        || t.has_non_region_infer()
        || t.has_aliases()
        || t.has_escaping_bound_vars()
        || t.has_placeholders()
        || t.references_error()
    {
        return Err(format!(
            "{kind} instantiations with non-concrete arguments are unsupported: {t:?}"
        ));
    }
    for ct in args.consts() {
        let ty::ConstKind::Value(cv) = ct.kind() else {
            return Err(format!(
                "non-concrete const generic argument `{ct:?}` of {kind} type is unsupported: {t:?}"
            ));
        };
        if !matches!(cv.ty.kind(), ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_))
            || !matches!(*cv.valtree, ty::ValTreeKind::Leaf(_))
        {
            return Err(format!(
                "non-scalar const generic argument `{ct:?}` of {kind} type is unsupported: {t:?}"
            ));
        }
    }
    let static_args = crate::mono::replace_erased_regions_with_static(tcx, args);
    crate::mono::verify_predicates_and_wf(
        tcx,
        TypingEnv::fully_monomorphized(),
        adt.did(),
        static_args,
        &format!("generic {kind} instantiation"),
    )?;
    Ok(crate::mir_shared::local_adt_instance_key(tcx, adt.did(), args, kind))
}

/// Translate the crate-local struct or enum `t`, which `args` instantiates
/// with concrete type and/or scalar const arguments, exactly as a non-generic
/// one ([`struct_ty_with_args`], [`empty_enum_ty`], [`fieldless_enum_ty`],
/// [`adt_enum_ty`]: layout and every field verified against `rustc`'s layout
/// of this instantiation), but keyed by [`local_instance_key`] and recording
/// the key of its definition, so that `capture.rs` refuses definitions that
/// share a printed path. Like non-generic crate-local structs, a generic
/// crate-local struct instantiation admits owned-data, borrowed-reference, and
/// raw-pointer fields
/// ([`ir::StructTy::try_new_synthetic_ptr_or_ref`], gated by
/// [`ir::Ty::is_supported_v2_local`] and Profile v2's no-mix check across
/// struct fields). Any recursion through the definition is refused, including
/// a finite nesting such as `W<W<u8>>`.
fn local_instance_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
    visiting: &mut Vec<RecVisit>,
) -> Result<ir::Ty> {
    let kind = if adt.is_struct() {
        "struct"
    } else if adt.is_union() {
        "union"
    } else {
        "enum"
    };
    let key = local_instance_key(tcx, t, adt, args, kind)?;
    if visiting.iter().any(|v| v.did == adt.did()) {
        return Err(format!("recursive generic {kind} types are unsupported: {t:?}"));
    }
    // [`handle_pointee_ty`] never emits a back edge to a generic definition,
    // so this entry only refuses re-entry.
    visiting.push(RecVisit { did: adt.did(), back_edge: false });
    let result = if adt.is_struct() {
        struct_ty_with_args(tcx, t, adt, args, StructIdentity::LocalInstance(key), visiting)
            .and_then(|sty| match sty {
                ir::Ty::Struct(sty) => {
                    Ok(ir::Ty::Struct(sty.with_instance_def(struct_id(tcx, adt.did()))?))
                }
                _ => Err(format!("struct instantiation {t:?} is not a struct")),
            })
    } else if adt.is_union() {
        union_ty_with_args(tcx, t, adt, args, StructIdentity::Synthetic(key), visiting).and_then(
            |uty| match uty {
                ir::Ty::Union(uty) => {
                    Ok(ir::Ty::Union(uty.with_instance_def(struct_id(tcx, adt.did()))?))
                }
                _ => Err(format!("union instantiation {t:?} is not a union")),
            },
        )
    } else if adt.variants().is_empty() {
        empty_enum_ty(tcx, t, adt)
    } else if adt.variants().iter().all(|variant| variant.fields.is_empty()) {
        let id = ir::synthetic_struct_id(&key);
        let def = enum_id(tcx, adt.did());
        fieldless_enum_ty(tcx, t, adt, id)
            .and_then(|ety| {
                ety.with_instance_key(key, def)
                    .map_err(|reason| format!("{reason}: {t:?}"))
            })
            .map(ir::Ty::Enum)
    } else {
        let id = ir::synthetic_struct_id(&key);
        let def = enum_id(tcx, adt.did());
        adt_enum_ty(tcx, t, adt, args, id, true, visiting).and_then(|aty| match aty {
            ir::Ty::AdtEnum(aty) => {
                Ok(ir::Ty::AdtEnum(Box::new((*aty).with_instance_key(key, def)?)))
            }
            _ => Err(format!("enum instantiation {t:?} is not a payload enum")),
        })
    };
    visiting.pop();
    result
}

#[derive(Clone, Debug)]
pub(crate) struct DynTraitInfo<'tcx> {
    pub(crate) trait_id: u32,
    pub(crate) canonical_key: String,
    pub(crate) poly_principal: ty::PolyExistentialTraitRef<'tcx>,
    pub(crate) auto_traits: Vec<DefId>,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct BodyDynInfo<'tcx> {
    pub(crate) dyn_traits: Vec<DynTraitInfo<'tcx>>,
    pub(crate) unsize_pairs: Vec<(u32, ty::Ty<'tcx>)>,
}

/// Check the `TraitDef` safety/modifier flags required for safe trait objects
/// and whole-crate trait admission.
pub(crate) fn check_trait_def_flags(
    tcx: TyCtxt<'_>,
    def: DefId,
    context: &str,
) -> Result<()> {
    let ty::TraitDef {
        def_id: _,
        impl_restriction,
        safety,
        constness,
        paren_sugar,
        has_auto_impl,
        is_marker,
        is_coinductive,
        is_fundamental,
        skip_array_during_method_dispatch,
        skip_boxed_slice_during_method_dispatch,
        specialization_kind,
        must_implement_one_of,
        force_dyn_incompatible,
        deny_explicit_impl,
    } = tcx.trait_def(def);
    if *safety != hir::Safety::Safe {
        return Err(format!("{context} (unsafe trait)"));
    }
    if *constness != hir::Constness::NotConst {
        return Err(format!("{context} (const trait)"));
    }
    if *has_auto_impl {
        return Err(format!("{context} (auto trait)"));
    }
    if *is_marker
        || *is_coinductive
        || *is_fundamental
        || *paren_sugar
        || *skip_array_during_method_dispatch
        || *skip_boxed_slice_during_method_dispatch
        || *deny_explicit_impl
        || must_implement_one_of.is_some()
        || force_dyn_incompatible.is_some()
        || !matches!(impl_restriction, ImplRestrictionKind::Unrestricted)
        || !matches!(specialization_kind, TraitSpecializationKind::None)
    {
        return Err(format!("{context} (unmodeled trait modifier)"));
    }
    Ok(())
}

/// Extract and validate the canonical `DynTraitInfo` for a `ty::Dynamic`
/// predicate list (`dyn Principal<Args> + AutoTraits`).
///
/// Enforces Profile v2's fail-closed trait-object admission boundary: requires
/// a crate-local, non-higher-ranked principal trait without associated-type
/// projections, non-core supertraits, or const/uninstantiated type parameters;
/// restricts auto-trait bounds to `core::marker::{Send, Sync, Unpin}`; and
/// derives the 32-bit `trait_id` hash from the normalized, region-erased
/// principal path, type arguments, and sorted auto-trait list. Downstream
/// `record_dyn_info` checks structural `(principal, auto_traits)` equality on
/// every `trait_id` reuse so distinct trait objects cannot collide onto the
/// same vtable identity (mirroring Miri's `check_vtable_for_type`
/// `InvalidVTableTrait` check on `ty::Dynamic` predicate lists).
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/traits.rs#L65-L103
fn dyn_trait_info<'tcx>(
    tcx: TyCtxt<'tcx>,
    preds: &'tcx ty::List<ty::PolyExistentialPredicate<'tcx>>,
    visiting: &mut Vec<RecVisit>,
) -> Result<DynTraitInfo<'tcx>> {
    if preds.projection_bounds().next().is_some() {
        return Err("trait objects with associated-type projections are unsupported".into());
    }
    let Some(principal) = preds.principal() else {
        return Err("marker-only trait objects without a principal trait are unsupported".into());
    };
    if !principal.bound_vars().is_empty() {
        return Err("higher-ranked trait object principals are unsupported".into());
    }
    let trait_ref = tcx.instantiate_bound_regions_with_erased(principal);
    let trait_did = trait_ref.def_id;
    let trait_path = canonical_def_path(tcx, trait_did);
    if !trait_did.is_local() {
        return Err(format!("non-local dyn trait `{trait_path}` is unsupported"));
    }
    check_trait_def_flags(
        tcx,
        trait_did,
        &format!("unsupported dyn trait `{trait_path}`"),
    )?;
    for super_ref in rustc_trait_selection::traits::supertraits(
        tcx,
        ty::Binder::dummy(ty::TraitRef::identity(tcx, trait_did)),
    ) {
        let super_did = super_ref.def_id();
        if super_did == trait_did {
            continue;
        }
        if let Some(core_path) = core_def_path(tcx, super_did)
            && matches!(
                core_path.as_str(),
                "core::marker::MetaSized" | "core::marker::PointeeSized"
            )
        {
            continue;
        }
        return Err(format!(
            "dyn trait `{trait_path}` with supertrait `{}` is unsupported",
            canonical_def_path(tcx, super_did)
        ));
    }
    if trait_ref.args.has_non_region_param()
        || trait_ref.args.has_non_region_infer()
        || trait_ref.args.references_error()
    {
        return Err(format!("uninstantiated generic dyn trait `{trait_path}` is unsupported"));
    }
    let typing_env = TypingEnv::fully_monomorphized();
    let mut arg_keys = Vec::new();
    for arg in trait_ref.args.iter() {
        match arg.kind() {
            ty::GenericArgKind::Lifetime(_) => {}
            ty::GenericArgKind::Type(arg_ty) => {
                let norm_ty = tcx
                    .try_normalize_erasing_regions(
                        typing_env,
                        ty::EarlyBinder::bind(arg_ty).instantiate_identity(),
                    )
                    .unwrap_or_else(|_| tcx.erase_and_anonymize_regions(arg_ty));
                let erased_ty = tcx.erase_and_anonymize_regions(norm_ty);
                let _ = ty_in(tcx, erased_ty, visiting)?;
                let printed = rustc_middle::ty::print::with_no_trimmed_paths!(
                    rustc_middle::ty::print::with_no_visible_paths!(format!("{erased_ty:?}"))
                );
                arg_keys.push(printed);
            }
            ty::GenericArgKind::Const(_) => {
                return Err(format!(
                    "const-generic dyn trait `{trait_path}` is unsupported"
                ));
            }
        }
    }
    let mut auto_entries: Vec<(String, DefId)> = Vec::new();
    for auto_did in preds.auto_traits() {
        let Some(p) = core_def_path(tcx, auto_did) else {
            return Err(format!(
                "unsupported non-core auto trait `{}` on dyn trait `{trait_path}`",
                canonical_def_path(tcx, auto_did)
            ));
        };
        if !matches!(
            p.as_str(),
            "core::marker::Send" | "core::marker::Sync" | "core::marker::Unpin"
        ) {
            return Err(format!(
                "unsupported auto trait `{p}` on dyn trait `{trait_path}`"
            ));
        }
        auto_entries.push((p, auto_did));
    }
    auto_entries.sort_by(|a, b| a.0.cmp(&b.0));
    auto_entries.dedup_by(|a, b| a.0 == b.0);
    let auto_paths: Vec<String> = auto_entries.iter().map(|(p, _)| p.clone()).collect();
    let auto_traits: Vec<DefId> = auto_entries.iter().map(|(_, did)| *did).collect();
    let canonical_key = format!(
        "anneal:dyn:v1:{trait_path}|{}|{}",
        arg_keys.join(","),
        auto_paths.join(",")
    );
    let digest = Sha256::digest(canonical_key.as_bytes());
    let trait_id = u32::from_be_bytes([digest[0], digest[1], digest[2], digest[3]]);
    Ok(DynTraitInfo {
        trait_id,
        canonical_key,
        poly_principal: principal,
        auto_traits,
    })
}

pub(super) fn collect_dyn_in_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    raw_t: ty::Ty<'tcx>,
    out: &mut Vec<DynTraitInfo<'tcx>>,
) {
    for arg in raw_t.walk() {
        if let Some(nested) = arg.as_type()
            && let ty::Dynamic(preds, ..) = *nested.kind()
            && let Ok(info) = dyn_trait_info(tcx, preds, &mut Vec::new())
        {
            out.push(info);
        }
    }
}

pub(super) fn collect_dyn_uses_from_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    mentioned: &[bool],
    erased_blocks: &[bool],
) -> BodyDynInfo<'tcx> {
    let mut out = BodyDynInfo::default();
    for (local, decl) in body.local_decls.iter_enumerated() {
        let idx = local.as_usize();
        if idx <= body.arg_count || mentioned[idx] {
            collect_dyn_in_ty(tcx, decl.ty, &mut out.dyn_traits);
        }
    }
    for (bb, block) in body.basic_blocks.iter_enumerated() {
        if erased_blocks[bb.as_usize()] {
            continue;
        }
        for stmt in &block.statements {
            if let mir::StatementKind::Assign(assign) = &stmt.kind
                && let mir::Rvalue::Cast(
                    mir::CastKind::PointerCoercion(
                        rustc_middle::ty::adjustment::PointerCoercion::Unsize,
                        _,
                    ),
                    src_op,
                    target_ty,
                ) = &assign.1
            {
                let src_ty = src_op.ty(&body.local_decls, tcx);
                collect_dyn_in_ty(tcx, src_ty, &mut out.dyn_traits);
                collect_dyn_in_ty(tcx, *target_ty, &mut out.dyn_traits);
                if !src_ty.has_non_region_param()
                    && !target_ty.has_non_region_param()
                    && !src_ty.has_non_region_infer()
                    && !target_ty.has_non_region_infer()
                    && !src_ty.references_error()
                    && !target_ty.references_error()
                {
                    let (src_tail, dst_tail) = match (src_ty.kind(), target_ty.kind()) {
                        (
                            &ty::Ref(_, spt, _),
                            &ty::Ref(_, dpt, _) | &ty::RawPtr(dpt, _),
                        )
                        | (&ty::RawPtr(spt, _), &ty::RawPtr(dpt, _)) => {
                            tcx.struct_lockstep_tails_for_codegen(spt, dpt, typing_env)
                        }
                        _ => (src_ty, *target_ty),
                    };
                    if let ty::Dynamic(preds, ..) = *dst_tail.kind()
                        && !src_tail.is_trait()
                        && let Ok(info) = dyn_trait_info(tcx, preds, &mut Vec::new())
                    {
                        let trait_id = info.trait_id;
                        out.dyn_traits.push(info);
                        out.unsize_pairs.push((trait_id, src_tail));
                    }
                }
            }
        }
        if let Some(term) = &block.terminator
            && let mir::TerminatorKind::Call { func, .. } = &term.kind
        {
            collect_dyn_in_ty(tcx, func.ty(body, tcx), &mut out.dyn_traits);
        }
    }
    out
}

/// Lower a concrete pointer-free crate-local union into `ir::Ty::Union`.
fn union_ty_with_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
    identity: StructIdentity,
    visiting: &mut Vec<RecVisit>,
) -> Result<ir::Ty> {
    let typing_env = TypingEnv::fully_monomorphized();
    if adt.has_dtor(tcx) {
        return Err(format!("unions with a Drop impl are unsupported: {t:?}"));
    }
    if t.has_unsafe_fields() || !t.is_freeze(tcx, typing_env) {
        return Err(format!("interior-mutable or unsafe-field unions are unsupported: {t:?}"));
    }
    let repr = adt.repr();
    if repr.packed() || repr.simd() || repr.scalable() {
        return Err(format!(
            "packed, simd, or scalable union representations are unsupported: {t:?}"
        ));
    }
    let layout = tcx
        .layout_of(typing_env.as_query_input(t))
        .map_err(|err| format!("failed to compute union layout for {t:?}: {err}"))?;
    if layout.is_uninhabited() || layout.is_unsized() {
        return Err(format!("uninhabited or unsized unions are unsupported: {t:?}"));
    }
    if !matches!(layout.variants, Variants::Single { index } if index.as_usize() == 0) {
        return Err(format!("unexpected union variant layout: {t:?}"));
    }
    if !matches!(&layout.fields, FieldsShape::Union(..)) {
        return Err(format!("unexpected union field layout: {t:?}"));
    }
    let variant = adt.non_enum_variant();
    let mut fields = Vec::with_capacity(variant.fields.len());
    for (index, field) in variant.fields.iter_enumerated() {
        let field_raw = tcx
            .try_normalize_erasing_regions(typing_env, field.ty(tcx, args))
            .map_err(|_| format!("unnormalizable field {index:?} in {t:?}"))?;
        if contains_value_ptr_or_ref(tcx, field_raw) {
            return Err(format!(
                "union field {index:?} of type {field_raw:?} contains a reference or raw pointer: {t:?}"
            ));
        }
        let field_ty = ty_in(tcx, field_raw, visiting)?;
        let (field_size, field_align_log2) = field_ty
            .v2_layout()
            .ok_or_else(|| format!("union field {index:?} in {t:?} lacks layout"))?;
        let field_layout = tcx
            .layout_of(typing_env.as_query_input(field_raw))
            .map_err(|err| format!("failed to compute layout for {field_raw:?}: {err}"))?;
        if field_layout.size.bytes() != field_size as u64
            || field_layout.align.abi.bytes().trailing_zeros() != field_align_log2
        {
            return Err(format!(
                "union field {index:?} model layout disagrees with rustc in {t:?}"
            ));
        }
        fields.push(field_ty);
    }
    let size = usize::try_from(layout.size.bytes())
        .map_err(|_| format!("union size overflows usize in {t:?}"))?;
    let align_log2 = layout.align.abi.bytes().trailing_zeros();
    let uty = match identity {
        StructIdentity::FieldView(_) => return Err("unions do not support field views".into()),
        StructIdentity::Local { id, .. } => ir::UnionTy::try_new(id, size, align_log2, fields),
        StructIdentity::LocalInstance(key)
        | StructIdentity::Synthetic(key)
        | StructIdentity::Adapter(key) => {
            ir::UnionTy::try_new_synthetic(key, size, align_log2, fields)
        }
    }
    .map_err(|reason| format!("{reason}: {t:?}"))?;
    Ok(ir::Ty::Union(uty))
}
/// Translate `Rvalue::Aggregate(AggregateKind::Adt(def, variant, ..), ops)`
/// constructing variant `variant` of the payload enum `enum_raw`. Its
/// operands are indexed by `FieldIdx`, in the variant's field order.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1550-L1556
pub(super) fn adt_enum_aggregate<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    enum_raw: ty::Ty<'tcx>,
    variant: rustc_abi::VariantIdx,
    ops: &[mir::Operand<'tcx>],
    mut fn_ptrs: Option<&mut super::FnPtrCollector<'_, 'tcx>>,
) -> Result<ir::Rvalue> {
    let enum_ir = ty(tcx, enum_raw)?;
    if enum_ir.as_adt_enum().is_none() {
        return Err(format!("enum aggregate of a non-payload enum {enum_raw:?}"));
    }
    let mut fields = Vec::with_capacity(ops.len());
    for op in ops.iter() {
        fields.push(super::rvalues::operand_with_fn_ptrs(
            tcx,
            typing_env,
            op,
            fn_ptrs.as_deref_mut(),
        )?);
    }
    Ok(ir::Rvalue::AggregateAdtEnum { ty: enum_ir, variant_idx: variant.as_usize(), fields })
}

/// Translate the tuple `t`, whose fields translate to `fields`.
///
/// A Profile v2 `.tuple` has no memory layout: `rustc` lays tuples out like
/// `repr(Rust)` structs and may reorder their fields. So every non-empty
/// tuple of owned data (other than the `(int, bool)` overflow pair, which
/// [`ty_in`] intercepts as [`ir::Ty::OverflowPair`]) is lowered to a synthetic
/// struct ([`ir::StructTy::try_new_tuple`]) with `rustc`'s verified field
/// offsets, so it can be stored in memory, borrowed behind `&`/`&mut`/`*const`/
/// `*mut`, placed in arrays/slices/`Vec`/`Box`/`Option`/`Result`, or stored in
/// struct and enum fields. `FieldsShape::Arbitrary` stores "Offsets for the
/// first byte of each field, ordered to match the source definition order", so
/// the struct's fields stay in source order: `.k` projects the `k`th element,
/// and drop glue drops the elements in order, as for the tuple. Each element's
/// model layout must agree with `rustc`'s, and uninhabited tuples fail closed.
/// Under Tree Borrows, pairs of shared references to bytes or byte
/// slices, tuples mixing byte Cows with owned data and the result of a
/// checked byte Arc record move need actual offsets. They use the
/// same layout checks through [`ir::StructTy::try_new_byte_tuple_tb`].
/// All remaining tuples stay a `.tuple`.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L1663-L1667
pub(super) fn tuple_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    fields: Vec<ir::Ty>,
) -> Result<ir::Ty> {
    let borrowed = (current_aliasing_mode() == ir::AliasingMode::TreeBorrowsV3
        && ir::Ty::byte_tuple_tb(&fields))
        || (current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
            && ir::Ty::split_fields(&fields));
    layout_tuple_ty(tcx, t, fields, borrowed)
}

/// A static prefix predicate receives a reference to a stack pair.
/// Use the same compiler offsets as Tree Borrows, without changing
/// immediate tuples returned by other iterators.
pub(super) fn prefix_argument<'tcx>(
    tcx: TyCtxt<'tcx>,
    raw: ty::Ty<'tcx>,
    env: ty::Ty<'tcx>,
) -> Result<Option<ir::Ty>> {
    if current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
        && ir::TargetLayout::current().pointer_bytes() == 8
        && let ty::Ref(_, receiver, _) = *env.kind()
        && let ty::Closure(_, params) = *receiver.kind()
        && params.as_closure().upvar_tys().is_empty()
        && let ty::Ref(_, pair, Mutability::Not) = *raw.kind()
        && let ty::Tuple(fields) = *pair.kind()
        && fields.len() == 2
        && fields
            .iter()
            .all(|t| matches!(*t.kind(), ty::Ref(_, byte, Mutability::Not) if byte == tcx.types.u8))
    {
        let items = fields.iter().map(|t| ty(tcx, t)).collect::<Result<_>>()?;
        let pointee = Box::new(layout_tuple_ty(tcx, pair, items, true)?);
        return Ok(Some(ir::Ty::Ref { mutability: ir::Mutability::Shared, pointee }));
    }
    Ok(None)
}

/// Pair temporaries stay immediate. A stored pair needs the tuple's
/// actual offsets in Vec, in a slice, and through a shared reference.
pub(in crate::extract) fn vec_element<'tcx>(
    tcx: TyCtxt<'tcx>,
    raw: ty::Ty<'tcx>,
    elem: ir::Ty,
) -> Result<ir::Ty> {
    match elem {
        ir::Ty::Tuple { fields }
            if current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
                && ir::TargetLayout::current().pointer_bytes() == 8
                && fields.len() == 2
                && fields.iter().all(ir::Ty::is_shared_bytes) =>
        {
            layout_tuple_ty(tcx, raw, fields, true)
        }
        t => Ok(t),
    }
}

fn layout_tuple_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    fields: Vec<ir::Ty>,
    borrowed: bool,
) -> Result<ir::Ty> {
    if !borrowed && !fields.iter().all(ir::Ty::is_owned_data) {
        return Ok(ir::Ty::Tuple { fields });
    }
    // A back edge inside the tuple would key the struct by open field types
    // that differ from the closed ones it has elsewhere.
    if !fields.iter().all(|f| f.rec_ty_wf(None)) {
        return Err(format!("a recursive occurrence inside the tuple {t:?} is unsupported"));
    }
    let typing_env = TypingEnv::fully_monomorphized();
    let layout = tcx
        .layout_of(typing_env.as_query_input(t))
        .map_err(|err| format!("failed to compute tuple layout for {t:?}: {err}"))?;
    if layout.is_uninhabited() {
        return Err(format!("uninhabited tuples are unsupported: {t:?}"));
    }
    if !matches!(layout.variants, Variants::Single { index } if index.as_usize() == 0) {
        return Err(format!("unexpected tuple variant layout: {t:?}"));
    }
    let FieldsShape::Arbitrary { offsets, .. } = &layout.fields else {
        return Err(format!("unexpected tuple field layout: {t:?}"));
    };
    let ty::Tuple(elements) = *t.kind() else {
        return Err(format!("expected a tuple type, got {t:?}"));
    };
    if offsets.len() != fields.len() || elements.len() != fields.len() {
        return Err(format!("tuple layout field count disagrees with {t:?}"));
    }
    let mut field_offsets = Vec::with_capacity(fields.len());
    for (index, (field_ty, elem_raw)) in fields.iter().zip(elements.iter()).enumerate() {
        let (field_size, field_align_log2) = field_ty
            .v2_layout()
            .ok_or_else(|| format!("tuple element {index} in {t:?} lacks layout"))?;
        let elem_layout = tcx
            .layout_of(typing_env.as_query_input(elem_raw))
            .map_err(|err| format!("failed to compute layout for {elem_raw:?}: {err}"))?;
        if elem_layout.size.bytes() != field_size as u64
            || elem_layout.align.abi.bytes().trailing_zeros() != field_align_log2
        {
            return Err(format!(
                "tuple element {index} model layout disagrees with rustc in {t:?}"
            ));
        }
        let offset = usize::try_from(offsets[rustc_abi::FieldIdx::from_usize(index)].bytes())
            .map_err(|_| format!("tuple element offset overflows usize in {t:?}"))?;
        field_offsets.push(offset);
    }
    let size = usize::try_from(layout.size.bytes())
        .map_err(|_| format!("tuple size overflows usize in {t:?}"))?;
    let align_log2 = layout.align.abi.bytes().trailing_zeros();
    let constructor = if !borrowed {
        ir::StructTy::try_new_tuple
    } else if current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
        && fields.iter().all(ir::Ty::is_shared_bytes)
    {
        ir::StructTy::try_new_stored_byte_pair
    } else {
        ir::StructTy::try_new_byte_tuple_tb
    };
    let sty = constructor(size, align_log2, field_offsets, fields)
        .map_err(|reason| format!("{reason}: {t:?}"))?;
    Ok(ir::Ty::Struct(sty))
}

/// Canonical pre-hash identity key for a monomorphic sysroot ADT instantiation
/// (`Result<T, E>`, an `Option<T>` without a `MirTy.option` layout,
/// `ControlFlow<B, C>`, or a `core::ops::Range*`, an iterator, or an iterator
/// adapter lowered to a synthetic struct), using defining paths
/// (`with_no_trimmed_paths` and `with_no_visible_paths`) so visible re-exports
/// (such as `std::ops::Range` vs `core::ops::range::Range`) cannot alter the
/// key. A closure in the type counts as its path ([`closures_by_path`]).
pub(super) fn std_adt_key(t: ty::Ty<'_>) -> String {
    // Printing the type needs the context of this thread, too.
    ty::tls::with(|tcx| {
        let t = closures_by_path(tcx, tcx.lift(t));
        let printed = rustc_middle::ty::print::with_no_trimmed_paths!(
            rustc_middle::ty::print::with_no_visible_paths!(format!("{t:?}"))
        );
        format!("anneal:adt:v1:{printed}")
    })
}

/// Key a sysroot payload enum instantiation such as `Result<T, E>` or
/// `Bound<T>` for `AdtEnumLayout.id` by its canonical monomorphic type
/// ([`std_adt_key`]). No crate-local nominal collision check applies.
/// `MirTy.beq` compares the whole layout and variants.
pub(super) fn std_adt_id(t: ty::Ty<'_>) -> u32 {
    ir::synthetic_struct_id(&std_adt_key(t))
}

/// Key the payload struct of variant `vidx` of the payload enum `id`. It is
/// not a nominal struct: [`ir::Ty::collect_struct_ids`] skips it.
pub(super) fn variant_struct_id(id: u32, vidx: usize) -> u32 {
    let digest = Sha256::digest(format!("anneal:variant:v1:{id}:{vidx}"));
    u32::from_be_bytes([digest[0], digest[1], digest[2], digest[3]])
}

pub(super) fn is_core_bound<'tcx>(tcx: TyCtxt<'tcx>, adt: ty::AdtDef<'tcx>) -> bool {
    current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
        && adt.is_enum()
        && core_def_path(tcx, adt.did()).as_deref() == Some("core::ops::range::Bound")
}

/// Only the sysroot byte Cow combines a slice and an owning buffer in
/// Profile v2. In particular this excludes lookalike local enums.
pub(super) fn is_byte_cow_adt<'tcx>(
    tcx: TyCtxt<'tcx>,
    adt: ty::AdtDef<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
) -> bool {
    current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
        && adt.is_enum()
        && core_or_alloc_def_path(tcx, adt.did()).as_deref() == Some("alloc::borrow::Cow")
        && matches!(args.types().next(), Some(b)
            if matches!(*b.kind(), ty::Slice(e) if e == tcx.types.u8))
}

/// Translate the payload or overaligned/uninhabited enum `t` (a crate-local
/// enum, a concrete instantiation of a generic one, `Result<T, E>`, `Bound<T>`,
/// `Cow<[u8]>`, `ControlFlow<B, C>`, or a non-specialized `Option<T>`)
/// into [`ir::Ty::AdtEnum`], reading its tag and every variant's field offsets
/// from `rustc`'s layout (`Variants::Empty`, `Variants::Single`, or
/// `Variants::Multiple { tag, tag_encoding, tag_field, .. }`).
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L1937-L2000
///
/// As for structs ([`struct_ty`]), admission refuses a `Drop` impl, unsafe
/// fields, interior mutability, and `packed` representations. Profile v2
/// accepts owned data and shared fields in reference enums, including the
/// borrowed range shapes and byte Cow. Its sequential model also follows all
/// other reference data in a field ([`ir::Ty::is_ref_data_v2`]). Tree Borrows
/// has its own rules for raw pointers and mutable references in fields.
/// Completely uninhabited
/// enums lower with [`ir::AdtTagEncoding::Empty`], and uninhabited variants of
/// inhabited `Variants::Single` and `Variants::Multiple` enums lower via
/// [`ir::StructTy::try_new_uninhabited_variant`]. Each field's model layout
/// must agree with `rustc`'s layout of its type, and
/// [`ir::AdtEnumTy::try_new`] checks the rest of
/// `Trusted.MirSemantics.adtEnumHeadWfV2` and `adtVariantsWfV2`.
pub(super) fn adt_enum_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
    id: u32,
    local: bool,
    visiting: &mut Vec<RecVisit>,
) -> Result<ir::Ty> {
    let typing_env = TypingEnv::fully_monomorphized();
    if t.has_unsafe_fields()
        || (current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
            && !t.is_freeze(tcx, typing_env))
    {
        return Err(format!("interior-mutable or unsafe-field enums are unsupported: {t:?}"));
    }
    if !t.is_unpin(tcx, typing_env) {
        return Err(format!("!Unpin enums are unsupported: {t:?}"));
    }
    if adt.repr().packed() {
        return Err(format!("packed enum representations are unsupported: {t:?}"));
    }
    let layout = tcx
        .layout_of(typing_env.as_query_input(t))
        .map_err(|err| format!("failed to compute enum layout for {t:?}: {err}"))?;
    let n = adt.variants().len();
    let uninhabited_enum = layout.is_uninhabited();
    if uninhabited_enum && adt.has_dtor(tcx) {
        return Err(format!("enums with a Drop impl are unsupported: {t:?}"));
    }
    let all_fieldless = adt.variants().iter().all(|v| v.fields.is_empty());
    let int_tag = |prim: Primitive| -> Result<IntTy> {
        match prim {
            Primitive::Int(integer, signed) => Ok(IntTy {
                width: match integer {
                    Integer::I8 => IntWidth::I8,
                    Integer::I16 => IntWidth::I16,
                    Integer::I32 => IntWidth::I32,
                    Integer::I64 => IntWidth::I64,
                    Integer::I128 => IntWidth::I128,
                },
                signed,
            }),
            // A pointer niche is read at the pointer-sized unsigned integer
            // type (`tag_scalar_layout.primitive().to_int_ty()`).
            Primitive::Pointer(_) => Ok(IntTy { width: IntWidth::Isize, signed: false }),
            other => Err(format!("non-integer enum tag primitive {other:?}: {t:?}")),
        }
    };
    // `Variants::Single { index }` on an inhabited enum holds one inhabited
    // variant, recorded in the tag range; its other variants must be
    // uninhabited (checked below and in [`ir::AdtEnumTy::try_new`]). An
    // uninhabited enum (`Variants::Empty`, or `Variants::Single` with
    // `layout.is_uninhabited()`) lowers to `AdtTagEncoding::Empty`.
    let single = if uninhabited_enum {
        None
    } else {
        match &layout.variants {
            Variants::Single { index } => Some(index.as_usize()),
            _ => None,
        }
    };
    let (encoding, tag_offset, tag, tag_valid_range) = if uninhabited_enum {
        match &layout.variants {
            Variants::Empty => {}
            Variants::Single { index } if index.as_usize() < n => {}
            other => {
                return Err(format!(
                    "unsupported uninhabited enum variant layout {other:?}: {t:?}"
                ));
            }
        }
        (
            ir::AdtTagEncoding::Empty,
            0,
            IntTy {
                width: IntWidth::I8,
                signed: false,
            },
            (0, 0),
        )
    } else {
        match &layout.variants {
            Variants::Single { index } if index.as_usize() < n => {
                if all_fieldless && layout.size.bytes() != 0 {
                    return Err(format!(
                        "non-zero-sized single-variant fieldless enum layout is unsupported: {t:?}"
                    ));
                }
                (
                    ir::AdtTagEncoding::Single,
                    0,
                    IntTy {
                        width: IntWidth::I8,
                        signed: false,
                    },
                    (index.as_u32() as u128, index.as_u32() as u128),
                )
            }
            Variants::Multiple {
                tag,
                tag_encoding,
                tag_field,
                ..
            } => {
                let tag_ty = int_tag(tag.primitive())?;
                let tag_offset = match &layout.fields {
                    FieldsShape::Arbitrary { offsets, .. } => *offsets
                        .get(*tag_field)
                        .ok_or_else(|| format!("no layout for the tag field of {t:?}"))?,
                    FieldsShape::Primitive if tag_field.as_usize() == 0 => Size::ZERO,
                    _ => return Err(format!("unexpected enum field layout: {t:?}")),
                };
                let tag_offset = usize::try_from(tag_offset.bytes())
                    .map_err(|_| format!("enum tag offset overflows usize in {t:?}"))?;
                let range = tag.valid_range(&tcx);
                let encoding = match tag_encoding {
                    TagEncoding::Direct => ir::AdtTagEncoding::Direct,
                    TagEncoding::Niche {
                        untagged_variant,
                        niche_variants,
                        niche_start,
                    } => ir::AdtTagEncoding::Niche {
                        untagged: untagged_variant.as_u32(),
                        first: niche_variants.start.as_u32(),
                        last: niche_variants.last.as_u32(),
                        start: *niche_start,
                    },
                };
                (encoding, tag_offset, tag_ty, (range.start, range.end))
            }
            other => return Err(format!("unsupported enum variant layout {other:?}: {t:?}")),
        }
    };
    let discr = int_ty(t.discriminant_ty(tcx))
        .map_err(|err| format!("unsupported enum discriminant type for {t:?}: {err}"))?;
    // Record explicit discriminant `AnonConst`s as selected constant roots so
    // `--stdlib-crate=core` audits them strictly alongside global CTFE
    // interception (mirroring fieldless enums above).
    for variant in adt.variants() {
        if let ty::VariantDiscr::Explicit(discr_did) = variant.discr {
            ctfe::record_selected_const_root(discr_did, None);
        }
    }
    let discriminants = adt
        .discriminants(tcx)
        .map(|(_, entry)| {
            if int_ty(entry.ty)? != discr {
                return Err("enum discriminant type disagrees with discriminant_ty".into());
            }
            Ok(entry.val)
        })
        .collect::<Result<Vec<_>>>()?;
    let size = usize::try_from(layout.size.bytes())
        .map_err(|_| format!("enum size overflows usize in {t:?}"))?;
    let align_log2 = layout.align.abi.bytes().trailing_zeros();
    let cx = rustc_middle::ty::layout::LayoutCx::new(tcx, typing_env);
    let tree_borrows = current_aliasing_mode() == ir::AliasingMode::TreeBorrowsV3;
    let bound = is_core_bound(tcx, adt);
    let mut variants = Vec::with_capacity(n);
    for (vidx, variant) in adt.variants().iter_enumerated() {
        let vlayout = layout.for_variant(&cx, vidx);
        let variant_uninhabited = vlayout.is_uninhabited();
        if variant_uninhabited
            && (single == Some(vidx.as_usize())
                || matches!(
                    encoding,
                    ir::AdtTagEncoding::Niche { untagged, .. }
                        if untagged as usize == vidx.as_usize()
                ))
        {
            return Err(format!(
                "uninhabited variant {} cannot be the untagged variant of {t:?}",
                vidx.as_usize()
            ));
        }
        // The offsets in a variant without a value count, too: a union keeps
        // the bytes of its fields (`Trusted.MirSemantics.isDataByteV2`). A
        // variant that the layout of the enum leaves out has only fields of
        // size zero (`absent` in `rustc_abi`), all at offset 0.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/layout.rs#L84-L100
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/layout/simple.rs#L128-L139
        let offsets: Vec<Size> = match &vlayout.fields {
            FieldsShape::Arbitrary { offsets, .. } => offsets.iter().copied().collect(),
            FieldsShape::Union(count) if variant_uninhabited => {
                vec![Size::ZERO; count.get()]
            }
            FieldsShape::Primitive if variant.fields.is_empty() => Vec::new(),
            _ => return Err(format!("unexpected enum variant field layout: {t:?}")),
        };
        if offsets.len() != variant.fields.len() {
            return Err(format!("enum variant layout field count disagrees with {t:?}"));
        }
        let mut fields = Vec::with_capacity(offsets.len());
        let mut field_offsets = Vec::with_capacity(offsets.len());
        for (index, field) in variant.fields.iter_enumerated() {
            let field_raw = tcx
                .try_normalize_erasing_regions(typing_env, field.ty(tcx, args))
                .map_err(|_| format!("unnormalizable enum field {index:?} in {t:?}"))?;
            // As for synthetic structs in [`struct_ty_with_args`]: refuse any
            // direct reference or raw pointer in the field's own type, except
            // that the field may itself be a shared reference to a ref-free
            // type as in `Result<&T, E>` ([`ir::Ty::is_ref_enum_field_v2`]).
            // Crate-local structs carrying reference or raw-pointer fields can
            // pass this shallow walk and are then rejected fail-closed by
            // [`StructTy::try_new_variant`] / [`Ty::is_owned_data`] /
            // [`Ty::is_ref_enum_field_v2`].
            // Under Tree Borrows a variant field may also be any reference or
            // raw pointer that [`ir::StructTy::try_new_variant_tb`] admits
            // (`Option<&mut T>`, `Result<&mut T, E>`), since the model tracks
            // their tags in memory.
            // The sequential model follows the references in a payload enum, so
            // there a field may be any reference data
            // ([`ir::Ty::is_ref_data_v2`]).
            let no_ptr = |t: ty::Ty<'tcx>| !contains_value_ptr_or_ref(tcx, t);
            let shared_ref_field = matches!(
                field_raw.kind(),
                ty::Ref(_, pointee, Mutability::Not) if no_ptr(*pointee)
            );
            // A generic argument can be a pointer used only in
            // PhantomData. Classify the stored fields of an owned
            // Option payload after lowering, including checked ranges.
            // For a direct enum returned by a checked move constructor
            // only variant zero has a value. Keep size, alignment,
            // discriminants, offsets and inhabitedness of every variant.
            // No layout or behavior of an inactive field is inferred.
            // check_byte_arc_calls checks the entire unit for escapes.
            let dormant = tree_borrows && local && n == 4 && vidx.as_usize() != 0
                && encoding == ir::AdtTagEncoding::Direct
                && discriminants == [0, 1, 2, 3]
                && !adt.has_dtor(tcx) && t.is_freeze(tcx, typing_env)
                && adt.variants().iter().all(|v| v.fields.len() == 1)
                && matches!(field_raw.kind(), ty::Adt(_, _))
                && matches!(variants.first(), Some(ir::Ty::Struct(s))
                    if matches!(s.fields(), [page] if page.byte_arc_move_record()));
            let field_ty = if dormant {
                let key = format!("inactive:{id}");
                field_view::query_slot(tcx, field_raw, &key, vidx.as_usize())
                    .ok_or_else(|| format!("inactive field lacks layout in {t:?}"))
            } else {
                ty_in(tcx, field_raw, visiting)
            };
            let followed = current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
                && field_ty.as_ref().is_ok_and(ir::Ty::is_ref_data_v2);
            if !tree_borrows
                && !followed
                && !bound
                && !shared_ref_field
                && !no_ptr(field_raw)
                // The key and value parameters of a cursor may be
                // references which occur only in PhantomData. Verify
                // the lowered payload and all nested fields here.
                && !(local && n == 3 && vidx.as_usize() == 1
                    && field_ty.as_ref().is_ok_and(|p| p.is_cursor() && p.owned_lease_payload()))
                && !(is_core_option(tcx, adt.did())
                    && field_ty.as_ref().is_ok_and(|t| t.is_owned_data() ||
                        matches!(t, ir::Ty::Ref { mutability: ir::Mutability::Shared, pointee }
                            if pointee.is_cursor() && pointee.owned_lease_payload())))
                && !(matches!(core_def_path(tcx, adt.did()).as_deref(),
                        Some("core::result::Result" | "core::ops::control_flow::ControlFlow"))
                    && field_ty.as_ref().is_ok_and(|ty|
                        ty.owned_lease_payload() || ty.is_split_tuple()))
            {
                return Err(format!(
                    "enum field {index:?} of type {field_raw:?} contains a reference or raw \
                     pointer, which is outside the Profile v2 data fragment: {t:?}"
                ));
            }
            let field_ty = field_ty?;
            let (field_size, field_align_log2) = field_ty
                .v2_layout()
                .ok_or_else(|| format!("enum field {index:?} in {t:?} lacks layout"))?;
            let field_layout = tcx
                .layout_of(typing_env.as_query_input(field_raw))
                .map_err(|err| format!("failed to compute layout for {field_raw:?}: {err}"))?;
            if field_layout.size.bytes() != field_size as u64
                || field_layout.align.abi.bytes().trailing_zeros() != field_align_log2
            {
                return Err(format!(
                    "enum field {index:?} model layout disagrees with rustc in {t:?}"
                ));
            }
            let offset = usize::try_from(offsets[index.as_usize()].bytes())
                .map_err(|_| format!("enum field offset overflows usize in {t:?}"))?;
            fields.push(field_ty);
            field_offsets.push(offset);
        }
        // Fail closed if `rustc`'s variant inhabitedness disagrees with the
        // model's `is_inhabited_v2` predicate (e.g. a field whose model
        // inhabitedness differs from `rustc`).
        let model_uninhabited = !fields.iter().all(ir::Ty::is_inhabited_v2);
        if variant_uninhabited != model_uninhabited {
            return Err(format!(
                "enum variant {} inhabitedness disagrees with model in {t:?}",
                vidx.as_usize()
            ));
        }
        let sty = if variant_uninhabited {
            ir::StructTy::try_new_uninhabited_variant(
                variant_struct_id(id, vidx.as_usize()),
                size,
                align_log2,
                field_offsets,
                fields,
            )
        } else if bound {
            ir::StructTy::try_new_bound_variant(
                variant_struct_id(id, vidx.as_usize()),
                size,
                align_log2,
                field_offsets,
                fields,
            )
        } else if tree_borrows
            || is_byte_cow_adt(tcx, adt, args)
            || (current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
                && matches!(&*fields, [pair] if pair.is_split_tuple())
                && matches!(
                    core_def_path(tcx, adt.did()).as_deref(),
                    Some("core::result::Result" | "core::ops::control_flow::ControlFlow")
                ))
            || (current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
                && matches!(&*fields, [key] if key.is_shared_bytes())
                && (local
                    || core_def_path(tcx, adt.did()).as_deref()
                        == Some("core::ops::control_flow::ControlFlow")))
        {
            // This layout constructor admits wide references. Check the
            // full Cow or Bound in ty_in and the shape of local enums
            // and ControlFlow in is_ref_enum_v2.
            ir::StructTy::try_new_variant_tb(
                variant_struct_id(id, vidx.as_usize()),
                size,
                align_log2,
                field_offsets,
                fields,
            )
        } else {
            ir::StructTy::try_new_variant(
                variant_struct_id(id, vidx.as_usize()),
                size,
                align_log2,
                field_offsets,
                fields,
            )
        }
        .map_err(|reason| format!("enum variant {}: {reason}: {t:?}", vidx.as_usize()))?;
        variants.push(ir::Ty::Struct(sty));
    }
    let aty = ir::AdtEnumTy::try_new(
        id,
        local,
        size,
        align_log2,
        discr,
        discriminants,
        tag_offset,
        tag,
        tag_valid_range,
        encoding,
        variants,
    )
    .map_err(|reason| format!("{reason}: {t:?}"))?;
    Ok(ir::Ty::AdtEnum(Box::new(aty)))
}

/// The byte offset and size of the field reached from `t` by the struct field
/// names in `path`, read from `rustc`'s layouts: `FieldsShape::Arbitrary`
/// stores "Offsets for the first byte of each field".
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L1663-L1667
pub(super) fn struct_field_path_offset<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    path: &[&str],
) -> Result<(u64, u64)> {
    let typing_env = TypingEnv::fully_monomorphized();
    let mut cur = t;
    let mut offset = 0u64;
    for name in path {
        let ty::Adt(adt, args) = *cur.kind() else {
            return Err(format!("field `{name}` of non-ADT {cur:?} in {t:?}"));
        };
        if !adt.is_struct() {
            return Err(format!("field `{name}` of non-struct {cur:?} in {t:?}"));
        }
        let Some((index, field)) =
            adt.non_enum_variant().fields.iter_enumerated().find(|(_, f)| f.name.as_str() == *name)
        else {
            return Err(format!("no field `{name}` in {cur:?} in {t:?}"));
        };
        let layout = tcx
            .layout_of(typing_env.as_query_input(cur))
            .map_err(|err| format!("failed to compute layout for {cur:?}: {err}"))?;
        let FieldsShape::Arbitrary { offsets, .. } = &layout.fields else {
            return Err(format!("unexpected field layout of {cur:?} in {t:?}"));
        };
        let field_offset = offsets
            .get(index)
            .ok_or_else(|| format!("no layout for field `{name}` of {cur:?} in {t:?}"))?;
        offset = offset
            .checked_add(field_offset.bytes())
            .ok_or_else(|| format!("field offset overflow in {t:?}"))?;
        cur = tcx
            .try_normalize_erasing_regions(typing_env, field.ty(tcx, args))
            .map_err(|_| format!("unnormalizable field `{name}` in {t:?}"))?;
    }
    let size = tcx
        .layout_of(typing_env.as_query_input(cur))
        .map_err(|err| format!("failed to compute layout for {cur:?}: {err}"))?
        .size
        .bytes();
    Ok((offset, size))
}

fn queue_element<'tcx>(tcx: TyCtxt<'tcx>, args: ty::GenericArgsRef<'tcx>) -> Option<DefId> {
    let [buffer] = args.as_slice() else { return None };
    let ty::Adt(vec, params) = *buffer.as_type()?.kind() else { return None };
    let [elem, alloc] = params.as_slice() else { return None };
    let ty::Adt(record, fields) = *elem.as_type()?.kind() else { return None };
    (core_or_alloc_def_path(tcx, vec.did()).as_deref() == Some("alloc::vec::Vec")
        && is_global_allocator(tcx, alloc.as_type()?)
        && record.did().is_local()
        && record.is_struct()
        && fields.is_empty())
    .then_some(record.did())
}

/// A non-Freeze service is either loaned through a shared reference or
/// owned under explicit construction and destruction contracts. Neither
/// case permits field projection. The compiler's size, alignment and
/// Tree Borrows freeze spans remain authoritative.
pub(in crate::extract) fn service_token<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
) -> Option<ir::Ty> {
    let env = TypingEnv::fully_monomorphized();
    let ty::Adt(adt, args) = *t.kind() else { return None };
    let uses = STUB_HANDLES.with_borrow(|h| h.get(&adt.did()).copied())?;
    let service = (args.is_empty() && uses.shared_arg)
        || (uses.release_queue.is_some() && queue_element(tcx, args) == uses.release_queue);
    if !service
        || t.is_freeze(tcx, env)
        || !t.is_unpin(tcx, env)
        || t.has_unsafe_fields()
        || adt.repr().packed()
        || adt.repr().simd()
        || adt.repr().scalable()
    {
        return None;
    }
    let layout = tcx.layout_of(env.as_query_input(t)).ok()?;
    if !layout.is_sized()
        || layout.is_uninhabited()
        || layout.align.abi.bytes() != 8
        || layout.size.bytes() == 0
        || !matches!(layout.variants, Variants::Single { index } if index.as_usize() == 0)
        || !matches!(layout.fields, FieldsShape::Arbitrary { .. })
    {
        return None;
    }
    ir::Ty::opaque_handle(struct_id(tcx, adt.did()), usize::try_from(layout.size.bytes()).ok()?, 3)
        .ok()
}

fn shared_txn_handle<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Result<Option<ir::Ty>> {
    if let Some(token) = super::services::token(tcx, t)? {
        return Ok(Some(token));
    }
    if let ty::Adt(adt, args) = *t.kind()
        && core_or_alloc_def_path(tcx, adt.did()).as_deref() == Some("alloc::sync::Arc")
        && let Some(inner) = args.types().next()
        && let Some(ir::Ty::OpaqueHandle(l)) = service_token(tcx, inner)
    {
        // A service loan and a shared owner have distinct nominal
        // tokens. A reference to Arc<T> cannot pick one representation
        // while clone or consuming glue uses the other.
        if shared_owner(tcx, t)?.is_some() {
            return Err("Arc service conflicts with a shared owner contract".into());
        }
        return arc_ty(tcx, t, Some(l.id())).map(Some);
    }
    Ok(service_token(tcx, t))
}

/// Only an explicitly named, concrete local owner can cross this
/// boundary. The token is distinct from both the owner and the byte
/// snapshot. Its contract exposes no pointer, counter or data access.
pub(super) fn shared_owner<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
) -> Result<Option<rustc_span::def_id::LocalDefId>> {
    let ty::Adt(arc, args) = *t.kind() else { return Ok(None) };
    if core_or_alloc_def_path(tcx, arc.did()).as_deref() == Some("alloc::sync::Arc")
        && let Some(ty::Adt(inner, params)) = args.types().next().map(|t| t.kind())
        && params.is_empty()
        && let Some(def) = inner.did().as_local()
        && SHARED_OWNERS.with_borrow(|owners| owners.contains(&inner.did()))
    {
        arc_ty(tcx, t, Some(super::SnapshotOp::owner_id(tcx, def)))?;
        return Ok(Some(def));
    }
    Ok(None)
}

/// Verify both sides of Arc's indirection. The pointer addresses
/// ArcInner. NonNull carries the slice length for a byte snapshot.
/// The sized service case uses a thin pointer.
/// "ptr: NonNull<ArcInner<T>>" and "#[repr(C, align(2))]" with two
/// "Atomic<usize>" fields preceding "data: T".
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/sync.rs#L269-L276
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/sync.rs#L382-L397
pub(super) fn arc_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    service: Option<u32>,
) -> Result<ir::Ty> {
    let env = TypingEnv::fully_monomorphized();
    let refused = || {
        if service.is_some() {
            format!("unexpected Arc service layout or allocator: {t:?}")
        } else {
            format!("unexpected Arc<[u8]> layout or allocator: {t:?}")
        }
    };
    let layout = |ty| tcx.layout_of(env.as_query_input(ty)).map_err(|_| refused());
    let field = |owner: ty::Ty<'tcx>, name: &str| {
        let ty::Adt(adt, args) = *owner.kind() else { return Err(refused()) };
        let f = adt.non_enum_variant().fields.iter().find(|f| f.name.as_str() == name);
        tcx.try_normalize_erasing_regions(env, f.ok_or_else(refused)?.ty(tcx, args))
            .map_err(|_| refused())
    };
    let ty::Adt(adt, args) = *t.kind() else { return Err(refused()) };
    let [elem, alloc] = args.as_slice() else { return Err(refused()) };
    let bytes = elem.as_type().ok_or_else(refused)?;
    if (service.is_none() && !matches!(*bytes.kind(), ty::Slice(e) if e == tcx.types.u8))
        || !alloc.as_type().is_some_and(|a| is_global_allocator(tcx, a))
        || !adt.is_struct()
        || !adt.has_dtor(tcx)
        || !t.is_freeze(tcx, env)
        || pointer_layout() != (8, 8)
    {
        return Err(refused());
    }
    let handle = layout(t)?;
    let dl = tcx.data_layout();
    let width = if service.is_some() { 8 } else { 16 };
    let data = match handle.backend_repr {
        BackendRepr::Scalar(p) if service.is_some() => p,
        BackendRepr::ScalarPair(p, n)
            if service.is_none()
                && n.primitive() == Primitive::Int(Integer::I64, false)
                && n.valid_range(dl).start == 0
                && n.valid_range(dl).end == u64::MAX as u128 =>
        {
            p
        }
        _ => return Err(refused()),
    };
    if handle.size.bytes() != width
        || handle.align.abi.bytes() != 8
        || !matches!(data.primitive(), Primitive::Pointer(_))
        || data.valid_range(dl).start != 1
        || data.valid_range(dl).end != u64::MAX as u128
        || struct_field_path_offset(tcx, t, &["ptr"])? != (0, width)
    {
        return Err(refused());
    }
    let ptr = field(t, "ptr")?;
    let ty::Adt(_, ptr_args) = *ptr.kind() else { return Err(refused()) };
    if !crate::mir_shared::is_nonnull_ptr_ty(tcx, ptr) || ptr_args.len() != 1 {
        return Err(refused());
    }
    let inner = ptr_args[0].as_type().ok_or_else(refused)?;
    let ty::Adt(def, _) = *inner.kind() else { return Err(refused()) };
    if !def.is_struct()
        || core_or_alloc_def_path(tcx, def.did()).as_deref() != Some("alloc::sync::ArcInner")
        || !def.repr().c()
        || def.non_enum_variant().fields.len() != 3
        || layout(inner)?.is_unsized() != service.is_none()
        || layout(inner)?.align.abi.bytes() != 8
        || field(inner, "data")? != bytes
        || struct_field_path_offset(tcx, inner, &["data"])?.0 != 16
    {
        return Err(refused());
    }
    for (name, off) in [("strong", 0), ("weak", 8)] {
        let counter = field(inner, name)?;
        if !is_core_atomic(tcx, counter)
            || !matches!(*counter.kind(), ty::Adt(_, a) if a.types().eq([tcx.types.usize]))
            || layout(counter)?.align.abi.bytes() != 8
            || struct_field_path_offset(tcx, inner, &[name])? != (off, 8)
        {
            return Err(refused());
        }
    }

    if let Some(id) = service {
        if layout(inner)?.size.bytes() != layout(bytes)?.size.bytes() + 16 {
            return Err(refused());
        }
        // Private NonNull, addressing byte zero of ArcInner. The
        // nominal id binds the service at offset 16. Keep the full
        // allocation extent, including both counters, for loan checks.
        return ir::StructTy::try_new_synthetic_ptr_or_ref(
            format!("{}{id}", ir::Ty::SERVICE_ARC_KEY),
            8,
            3,
            vec![0],
            vec![ir::Ty::RawPtr {
                mutability: ir::Mutability::Shared,
                pointee: Box::new(ir::Ty::Array {
                    elem: Box::new(ir::Ty::Int(IntTy { width: IntWidth::I8, signed: false })),
                    len: usize::try_from(layout(inner)?.size.bytes()).map_err(|_| refused())?,
                }),
            }],
        )
        .map(ir::Ty::Struct);
    }
    // The private field retains the original address and metadata.
    // ArcAsBytes projects the data. ArcCloneBytes preserves the complete
    // handle and increments only the first word in ArcInner.
    let ptr_ty = ir::Ty::RawPtr {
        mutability: ir::Mutability::Shared,
        pointee: Box::new(ir::Ty::Slice {
            elem: Box::new(ir::Ty::Int(IntTy { width: IntWidth::I8, signed: false })),
        }),
    };
    ir::StructTy::try_new_synthetic_ptr_or_ref_tb(
        ir::Ty::BYTE_ARC_KEY.into(),
        16,
        3,
        vec![0],
        vec![ptr_ty],
    )
    .map(ir::Ty::Struct)
}

/// Check `rustc`'s layout of the `Vec` type `t` against the model's handle
/// (`ir::check_vec_layout`): its size and alignment, and the offsets and
/// sizes of `buf.inner.cap`, `buf.inner.ptr`, and `len`.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/mod.rs#L438-L441
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/raw_vec/mod.rs#L73-L95
pub(super) fn check_vec_layout<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Result<()> {
    let layout = tcx
        .layout_of(TypingEnv::fully_monomorphized().as_query_input(t))
        .map_err(|err| format!("failed to compute Vec layout for {t:?}: {err}"))?;
    let (cap, cap_size) = struct_field_path_offset(tcx, t, &["buf", "inner", "cap"])?;
    let (ptr, ptr_size) = struct_field_path_offset(tcx, t, &["buf", "inner", "ptr"])?;
    let (len, len_size) = struct_field_path_offset(tcx, t, &["len"])?;
    ir::check_vec_layout(
        layout.size.bytes(),
        layout.align.abi.bytes().trailing_zeros(),
        cap,
        ptr,
        len,
        [cap_size, ptr_size, len_size],
    )
    .map_err(|reason| format!("{reason}: {t:?}"))
}

/// Translate the pointee of a `Box` or the element of a `Vec`. When it is the
/// innermost struct or payload enum being translated, emit the back edge
/// [`ir::Ty::RecSelf`] (`Trusted.MirAst.MirTy.recSelf`) and record it, so the
/// struct or enum becomes [`ir::Ty::RecAdt`]. When it is one being translated
/// further out, the types are mutually recursive
/// (`Trusted.MirSemantics.recTyWfV2` admits only self-recursion), so refuse.
/// Only crate-local structs and payload enums are pushed onto `visiting`.
pub(super) fn handle_pointee_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    visiting: &mut Vec<RecVisit>,
) -> Result<ir::Ty> {
    if let ty::Adt(adt, args) = *t.kind()
        && adt.did().is_local()
        && (adt.is_struct() || adt.is_enum())
        && args.is_empty()
        && let Some(pos) = visiting.iter().position(|v| v.did == adt.did())
    {
        if pos + 1 != visiting.len() {
            let kind = if adt.is_struct() { "struct" } else { "payload enum" };
            return Err(format!("mutually recursive {kind} types are unsupported: {t:?}"));
        }
        visiting[pos].back_edge = true;
        let id = if adt.is_struct() { struct_id(tcx, adt.did()) } else { enum_id(tcx, adt.did()) };
        return Ok(ir::Ty::RecSelf { id });
    }
    ty_in(tcx, t, visiting)
}

/// Translate `core::mem::ManuallyDrop<T>` (`#[lang = "manually_drop"]`,
/// `#[repr(transparent)]`) into a single-field synthetic `MirTy.struct_`
/// wrapping the translated `T` at byte offset `0`, verifying that `rustc`'s
/// layout for `ManuallyDrop<T>` matches `T`'s exact size and alignment.
///
/// In the pinned sysroot (`library/core/src/mem/manually_drop.rs:156-163`),
/// `ManuallyDrop<T>`'s sole private field is `value: MaybeDangling<T>`
/// (`#[repr(transparent)]` around `T`), so this translates `args[0]` (`T`)
/// directly rather than recursing through `MaybeDangling`. Unsized,
/// uninhabited, interior-mutable (`!Freeze`), unsafe-field, or recursively
/// open (`!rec_ty_wf(None)`) payloads fail closed.
fn manually_drop_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
    visiting: &mut Vec<RecVisit>,
) -> Result<ir::Ty> {
    let typing_env = TypingEnv::fully_monomorphized();
    if adt.has_dtor(tcx) {
        return Err(format!("ManuallyDrop with a Drop impl is unsupported: {t:?}"));
    }
    if !adt.repr().transparent() {
        return Err(format!("non-transparent ManuallyDrop layout is unsupported: {t:?}"));
    }
    if t.has_unsafe_fields() || !t.is_freeze(tcx, typing_env) {
        return Err(format!(
            "interior-mutable or unsafe-field ManuallyDrop is unsupported: {t:?}"
        ));
    }
    let layout = tcx
        .layout_of(typing_env.as_query_input(t))
        .map_err(|err| format!("failed to compute ManuallyDrop layout for {t:?}: {err}"))?;
    if layout.is_uninhabited() || layout.is_unsized() {
        return Err(format!("uninhabited or unsized ManuallyDrop is unsupported: {t:?}"));
    }
    if !matches!(layout.variants, Variants::Single { index } if index.as_usize() == 0) {
        return Err(format!("unexpected ManuallyDrop variant layout: {t:?}"));
    }
    let FieldsShape::Arbitrary { offsets, .. } = &layout.fields else {
        return Err(format!("unexpected ManuallyDrop field layout: {t:?}"));
    };
    let variant = adt.non_enum_variant();
    if variant.fields.len() != 1
        || offsets.len() != 1
        || offsets[FieldIdx::from_usize(0)].bytes() != 0
    {
        return Err(format!("unexpected ManuallyDrop field count or offset: {t:?}"));
    }
    let inner_raw = args
        .first()
        .and_then(|arg| arg.as_type())
        .ok_or_else(|| format!("missing ManuallyDrop type argument: {t:?}"))?;
    let inner_raw = tcx
        .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(inner_raw))
        .map_err(|_| format!("unnormalizable ManuallyDrop inner type in {t:?}"))?;
    let inner_layout = tcx
        .layout_of(typing_env.as_query_input(inner_raw))
        .map_err(|err| format!("failed to compute layout for {inner_raw:?}: {err}"))?;
    if inner_layout.is_uninhabited() || inner_layout.is_unsized() {
        return Err(format!("uninhabited or unsized ManuallyDrop payload: {t:?}"));
    }
    if layout.size != inner_layout.size || layout.align.abi != inner_layout.align.abi {
        return Err(format!(
            "ManuallyDrop layout disagrees with inner type {inner_raw:?} in {t:?}"
        ));
    }
    let inner_ty = ty_in(tcx, inner_raw, visiting)?;
    if !inner_ty.rec_ty_wf(None) {
        return Err(format!(
            "a recursive occurrence inside ManuallyDrop {t:?} is unsupported"
        ));
    }
    let (inner_size, inner_align_log2) = inner_ty
        .v2_layout()
        .ok_or_else(|| format!("ManuallyDrop inner type in {t:?} lacks layout"))?;
    if inner_layout.size.bytes() != inner_size as u64
        || inner_layout.align.abi.bytes().trailing_zeros() != inner_align_log2
    {
        return Err(format!(
            "ManuallyDrop inner model layout disagrees with rustc in {t:?}"
        ));
    }
    let size = usize::try_from(layout.size.bytes())
        .map_err(|_| format!("ManuallyDrop size overflows usize in {t:?}"))?;
    let align_log2 = layout.align.abi.bytes().trailing_zeros();
    let key = std_adt_key(tcx.erase_and_anonymize_regions(t));
    let sty = ir::StructTy::try_new_synthetic_ptr_or_ref(
        key,
        size,
        align_log2,
        vec![0],
        vec![inner_ty],
    )
    .map_err(|reason| format!("{reason}: {t:?}"))?;
    Ok(ir::Ty::Struct(sty))
}

/// Translate sysroot `core::mem::MaybeUninit<T>` into the synthetic
/// `MirTy.union_` `[.unit, ManuallyDrop<T>]` keyed by [`std_adt_key`].
///
/// In the pinned sysroot (`library/core/src/mem/maybe_uninit.rs:351-358`,
/// `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
///
/// > `#[lang = "maybe_uninit"] #[derive(Copy)] #[repr(transparent)]
/// > #[rustc_pub_transparent] pub union MaybeUninit<T> { uninit: (), value:
/// > ManuallyDrop<T>, }`
///
/// [`union_ty_with_args`] translates both fields (`()` to `.unit` and
/// `ManuallyDrop<T>` via [`manually_drop_ty`]) and verifies `rustc`'s
/// `layout_of`. Capture admits only a concrete, sized, inhabited `T` whose
/// translation is pointer-free, function-pointer-free Profile v2 data
/// ([`ir::Ty::is_supported_v2_data`]) and a `Freeze` `MaybeUninit<T>`; every
/// other `T` (references, raw pointers, heap handles, `UnsafeCell`/atomics)
/// fails closed, and [`ir::UnionTy::is_maybe_uninit_of`] must hold of the
/// result.
fn maybe_uninit_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
    visiting: &mut Vec<RecVisit>,
) -> Result<ir::Ty> {
    let typing_env = TypingEnv::fully_monomorphized();
    if !adt.repr().transparent() {
        return Err(format!("non-transparent MaybeUninit layout is unsupported: {t:?}"));
    }
    if t.has_non_region_param() || t.has_non_region_infer() || t.references_error() {
        return Err(format!("non-concrete MaybeUninit is unsupported: {t:?}"));
    }
    let inner_raw = args
        .first()
        .and_then(|arg| arg.as_type())
        .ok_or_else(|| format!("missing MaybeUninit type argument: {t:?}"))?;
    let inner_raw = tcx
        .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(inner_raw))
        .map_err(|_| format!("unnormalizable MaybeUninit inner type in {t:?}"))?;
    if !inner_raw.is_sized(tcx, typing_env) {
        return Err(format!("MaybeUninit of an unsized type is unsupported: {t:?}"));
    }
    if contains_value_ptr_or_ref(tcx, inner_raw) {
        return Err(format!(
            "MaybeUninit of a type holding a reference or raw pointer is unsupported \
            : {t:?}"
        ));
    }
    if t.has_unsafe_fields() || !t.is_freeze(tcx, typing_env) {
        return Err(format!(
            "MaybeUninit of an interior-mutable (`!Freeze`) type is unsupported: {t:?}"
        ));
    }
    let inner_ty = ty_in(tcx, inner_raw, visiting)?;
    if !inner_ty.is_supported_v2_data() || inner_ty.has_fn_ptr_v2() {
        return Err(format!(
            "MaybeUninit payload {inner_ty:?} is outside the pointer-free Profile v2 data \
             fragment: {t:?}"
        ));
    }
    let key = std_adt_key(tcx.erase_and_anonymize_regions(t));
    let mu = union_ty_with_args(tcx, t, adt, args, StructIdentity::Synthetic(key), visiting)?;
    match &mu {
        ir::Ty::Union(uty) if uty.is_maybe_uninit_of(&inner_ty) => Ok(mu),
        _ => Err(format!("unexpected MaybeUninit lowering {mu:?} of {t:?}")),
    }
}

/// Identity source for a lowered [`ir::StructTy`]: a non-generic crate-local
/// nominal struct keyed by [`struct_id`], a concrete instantiation of a
/// generic crate-local struct keyed by its canonical pre-hash string
/// ([`ir::StructTy::try_new_synthetic_ptr_or_ref`]), or a non-local synthetic
/// struct keyed by its canonical pre-hash string
/// ([`ir::StructTy::try_new_synthetic`]).
pub(super) enum StructIdentity {
    FieldView(String),
    Local { id: u32, stub: bool },
    LocalInstance(String),
    Synthetic(String),
    /// A core iterator adapter or Range<&[u8]>. Fields may hold references.
    /// Keyed like `Synthetic`.
    Adapter(String),
}

/// Close the recursive definition before deciding whether a direct stub
/// operand needs an opaque representation. A back edge puts the whole
/// definition in memory, even if the stub takes its argument by value.
fn struct_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
    visiting: &mut Vec<RecVisit>,
    allow_handle: bool,
) -> Result<ir::Ty> {
    let lease = STUB_HANDLES.with_borrow(|h| {
        h.get(&adt.did())
            .is_some_and(|u| u.byte_writer || u.drop_glue || u.resolver || u.size_query)
    });
    let stub = if (allow_handle || lease)
        && (current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
            || (t.is_freeze(tcx, TypingEnv::fully_monomorphized()) && !adt.repr().packed()))
    {
        STUB_HANDLES.with_borrow(|handles| handles.get(&adt.did()).map(|uses| uses.borrowed))
    } else {
        None
    };
    let id = struct_id(tcx, adt.did());
    visiting.push(RecVisit { did: adt.did(), back_edge: false });
    let result = struct_ty_with_args(
        tcx,
        t,
        adt,
        args,
        StructIdentity::Local { id, stub: stub.is_some() },
        visiting,
    );
    let back_edge = visiting.pop().is_some_and(|v| v.back_edge);
    let ty = result?;
    // A field-level fallback already hides every field, including
    // any provisional back edge seen before the unsupported field.
    let ir::Ty::Struct(sty) = &ty else { return Ok(ty) };
    let (size, align) = (sty.layout().size(), sty.layout().align_log2());
    let ty = if back_edge { ir::Ty::RecAdt { id, defn: Box::new(ty) } } else { ty };

    // The implementation of the byte reader is external. Never give
    // the same receiver a concrete Arc projection or an Arc contract.
    // The program must contain the matching external declaration.
    if stub == Some(true)
        && STUB_HANDLES.with_borrow(|h| h.get(&adt.did()).is_some_and(|u| u.byte_reader))
        && (ty.byte_arc_record_offset().is_some()
            || (has_snapshot_contract()
                && STUB_HANDLES.with_borrow(|h| h.get(&adt.did()).is_some_and(|u| u.snapshot))))
    {
        return ir::Ty::opaque_handle(id, size, align);
    }

    // Even supported fields can form an unsupported local, for example
    // by mixing borrowed and owned buffers. A borrow additionally needs
    // a byte codec, which opaque panic locations do not have.
    if let Some(borrowed) = stub {
        let supported = ty.is_supported_v2_local()
            && (!borrowed
                || ir::Ty::Ref {
                    mutability: ir::Mutability::Shared,
                    pointee: Box::new(ty.clone()),
                }
                .is_supported_v2_local());
        if !supported {
            return ir::Ty::opaque_handle(id, size, align);
        }
    }
    if back_edge && !ty.is_owned_data() {
        return Err(format!(
            "recursive struct types cannot carry borrowed references or raw pointers: {t:?}"
        ));
    }
    Ok(ty)
}

/// Translate a monomorphic struct type (a crate-local non-generic struct, a
/// concrete instantiation of a generic one, or an admitted monomorphized
/// sysroot struct such as non-`usize`
/// `core::ops::{Range, RangeTo, RangeFrom}<I>`), taking its size, alignment,
/// and per-field offsets from `rustc`'s layout rather than from declaration
/// order: `FieldsShape::Arbitrary` stores "Offsets for the first byte of each
/// field, ordered to match the source definition order. This vector does not
/// go in increasing order."
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L1663-L1667
///
/// Admission refuses structs whose values carry behavior or invariants the
/// model lacks: a `Drop` impl, unsafe fields, interior mutability (`!Freeze`),
/// `simd` or `scalable` representations, uninhabited layouts, and open
/// recursive back edges inside synthetic structs. `#[repr(packed)]` /
/// `#[repr(packed(N))]` structs are admitted with effective field alignment
/// `min(field_align, struct_align)`. Crate-local structs, their concrete
/// generic instantiations, and iterator adapters
/// ([`StructIdentity::Adapter`]) admit owned-data, borrowed-reference, and
/// raw-pointer fields (checked by
/// [`ir::StructTy::try_new_ptr_or_ref`] /
/// [`ir::StructTy::try_new_synthetic_ptr_or_ref`] and
/// [`ir::Ty::is_supported_v2_local`]), while the other non-local synthetic
/// structs refuse reference and raw-pointer fields outright. Each field's model
/// layout must agree with `rustc`'s layout of the field type. Note: opt-in
/// Profile v3 Tree Borrows capture (`AliasingMode::TreeBorrowsV3`) still keeps
/// `impl Drop` and `StructTy::try_new_tb` raw-pointer-wrapper lowering separate
/// here until full `TbProgramMeta` and `Drop` glue extraction land.
pub(super) fn struct_ty_with_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
    identity: StructIdentity,
    visiting: &mut Vec<RecVisit>,
) -> Result<ir::Ty> {
    let typing_env = TypingEnv::fully_monomorphized();
    // A `Drop` impl does not change a struct's layout or values; it matters
    // only where a value is dropped (`drops::elaborate_drop` handles user
    // `Drop::drop` impls under `-Cpanic=abort` and refuses them under
    // `-Cpanic=unwind`).
    if t.has_unsafe_fields()
        || (current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
            && !t.is_freeze(tcx, typing_env))
    {
        return Err(format!("interior-mutable or unsafe-field structs are unsupported: {t:?}"));
    }
    if !t.is_unpin(tcx, typing_env) {
        return Err(format!("!Unpin structs are unsupported: {t:?}"));
    }
    let repr = adt.repr();
    if repr.simd() || repr.scalable() {
        return Err(format!(
            "simd or scalable struct representations are unsupported: {t:?}"
        ));
    }
    let layout = tcx
        .layout_of(typing_env.as_query_input(t))
        .map_err(|err| format!("failed to compute struct layout for {t:?}: {err}"))?;
    if layout.is_uninhabited() {
        return Err(format!("uninhabited structs are unsupported: {t:?}"));
    }
    if !matches!(layout.variants, Variants::Single { index } if index.as_usize() == 0) {
        return Err(format!("unexpected struct variant layout: {t:?}"));
    }
    let FieldsShape::Arbitrary { offsets, .. } = &layout.fields else {
        return Err(format!("unexpected struct field layout: {t:?}"));
    };
    let variant = adt.non_enum_variant();
    if offsets.len() != variant.fields.len() {
        return Err(format!("struct layout field count disagrees with {t:?}"));
    }
    let is_synthetic = !matches!(identity, StructIdentity::Local { .. });
    let refuse_ptr_or_ref = matches!(identity, StructIdentity::Synthetic(_));
    let mut fields = Vec::with_capacity(offsets.len());
    let mut field_offsets = Vec::with_capacity(offsets.len());
    for (index, field) in variant.fields.iter_enumerated() {
        let field_raw = tcx
            .try_normalize_erasing_regions(typing_env, field.ty(tcx, args))
            .map_err(|_| format!("unnormalizable field {index:?} in {t:?}"))?;
        // For non-local synthetic structs (`core::ops::Range*`), refuse any
        // reference or raw pointer in the field's own type before translating.
        // Crate-local structs (and their concrete generic instantiations) admit
        // borrowed references and raw pointers checked by
        // `ir::StructTy::try_new_ptr_or_ref` /
        // `ir::StructTy::try_new_synthetic_ptr_or_ref` and
        // `is_supported_v2_local`.
        if refuse_ptr_or_ref && {
            let allow_cell_raw_ptr = current_aliasing_mode() == ir::AliasingMode::TreeBorrowsV3
                && (is_sysroot_unsafe_cell(tcx, t) || is_sysroot_cell(tcx, t));
            let mut walk = field_raw.walk();
            let mut has_disallowed = false;
            while let Some(arg) = walk.next() {
                if let Some(inner) = arg.as_type() {
                    match inner.kind() {
                        ty::FnDef(..) | ty::FnPtr(..) => walk.skip_current_subtree(),
                        ty::Adt(fadt, _) if is_core_phantom_data_adt(tcx, *fadt) => {
                            walk.skip_current_subtree();
                        }
                        ty::Ref(..) => {
                            has_disallowed = true;
                            break;
                        }
                        ty::RawPtr(..) if !allow_cell_raw_ptr => {
                            has_disallowed = true;
                            break;
                        }
                        _ => {}
                    }
                }
            }
            has_disallowed
        } {
            return Err(format!(
                "struct field {index:?} of type {field_raw:?} contains a reference or raw \
                 pointer, which is outside the Profile v2 data fragment: {t:?}"
            ));
        }
        // A field can translate as a local but lack a memory layout
        // or be inadmissible as a struct field (such as RangeFrom).
        let field_ty = if let StructIdentity::FieldView(ref key) = identity
            && key.starts_with(field_view::OWNED_VIEW)
        {
            field_view::owned_field(tcx, field_raw, key, index.as_usize(), visiting)
        } else if let StructIdentity::FieldView(ref key) = identity
            && key.starts_with(field_view::FRESH_VIEW)
        {
            if matches!(field_raw.kind(), ty::Ref(_, _, Mutability::Not)) {
                field_view::storage(tcx, field_raw, key, index.as_usize())
                    .ok_or_else(|| format!("unsupported fresh service slot {field_raw:?}"))
            } else {
                ty_in(tcx, field_raw, visiting)
            }
        } else if let StructIdentity::FieldView(ref key) = identity
            && key.starts_with(field_view::QUERY_VIEW)
        {
            field_view::query_slot(tcx, field_raw, key, index.as_usize())
                .ok_or_else(|| format!("unsupported query receiver slot {field_raw:?}"))
        } else {
            let field_ty = if (matches!(identity, StructIdentity::LocalInstance(_))
                || (matches!(identity, StructIdentity::Local { .. })
                    && matches!(field_raw.kind(), ty::Ref(_, t, Mutability::Not)
                    if matches!(t.kind(), ty::Adt(adt, _) if STUB_HANDLES.with_borrow(
                        |h| h.get(&adt.did()).is_some_and(|u| u.shared_arg))))))
                && let Some(service) = field_view::shared_service_field(tcx, field_raw, visiting)
            {
                Ok(service)
            } else {
                ty_field(tcx, field_raw, visiting, index.as_usize())
            };
            if let StructIdentity::FieldView(ref owner) = identity
                && !field_ty.as_ref().is_ok_and(|t| field_view::visible(t, owner))
            {
                // A container of supported locals can still be outside
                // the field grammar. For instance, a byte Arc is allowed
                // behind a shared page, but cannot be moved out of a Vec.
                // A projected field can never use this fallback.
                field_view::service(tcx, field_raw)
                    .or_else(|| field_view::storage(tcx, field_raw, owner, index.as_usize()))
                    .map_or(field_ty, Ok)
            } else {
                field_ty
            }
        };
        let field = field_ty.and_then(|ty| {
            let layout = ty
                .v2_layout()
                .ok_or_else(|| format!("struct field {index:?} in {t:?} lacks layout"))?;
            Ok((ty, layout))
        });
        // A matching stub may abstract unsupported fields only after
        // the ordinary Freeze, Unpin, representation and layout checks
        // above. Preserve the allocation size, alignment and nominal key.
        if let StructIdentity::Local { id, stub: true } = identity
            && layout.is_sized()
            && !field.as_ref().is_ok_and(|(ty, _)| ty.is_struct_field_v2())
        {
            let size = usize::try_from(layout.size.bytes())
                .map_err(|_| format!("opaque handle size overflows usize in {t:?}"))?;
            return ir::Ty::opaque_handle(id, size, layout.align.abi.bytes().trailing_zeros());
        }
        let (field_ty, (field_size, field_align_log2)) = field?;
        // A back edge inside a synthetic struct (just like inside a tuple
        // lowered to a struct) would produce open `RecSelf` fields inside the
        // recursive definition that disagree with its closed fields elsewhere.
        if is_synthetic && !field_ty.rec_ty_wf(None) {
            return Err(format!(
                "a recursive occurrence inside synthetic struct {t:?} is unsupported"
            ));
        }
        let field_layout = tcx
            .layout_of(typing_env.as_query_input(field_raw))
            .map_err(|err| format!("failed to compute layout for {field_raw:?}: {err}"))?;
        if field_layout.size.bytes() != field_size as u64
            || field_layout.align.abi.bytes().trailing_zeros() != field_align_log2
        {
            return Err(format!(
                "struct field {index:?} model layout disagrees with rustc in {t:?}"
            ));
        }
        let offset = usize::try_from(offsets[index].bytes())
            .map_err(|_| format!("struct field offset overflows usize in {t:?}"))?;
        fields.push(field_ty);
        field_offsets.push(offset);
    }
    let size = usize::try_from(layout.size.bytes())
        .map_err(|_| format!("struct size overflows usize in {t:?}"))?;
    let align_log2 = layout.align.abi.bytes().trailing_zeros();
    let tree_borrows = current_aliasing_mode() == ir::AliasingMode::TreeBorrowsV3;
    let sty = match identity {
        StructIdentity::Local { id, .. } if tree_borrows => {
            ir::StructTy::try_new_ptr_or_ref_tb(id, size, align_log2, field_offsets, fields)
        }
        StructIdentity::Local { id, .. } => {
            ir::StructTy::try_new_ptr_or_ref(id, size, align_log2, field_offsets, fields)
        }
        StructIdentity::LocalInstance(key) | StructIdentity::FieldView(key) if tree_borrows => {
            ir::StructTy::try_new_synthetic_ptr_or_ref_tb(
                key,
                size,
                align_log2,
                field_offsets,
                fields,
            )
        }
        StructIdentity::FieldView(key)
            if current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
                && (key.starts_with(field_view::BORROWED_VIEW)
                    || key.starts_with(field_view::FRESH_VIEW)
                    || key.starts_with(field_view::SIZE_VIEW)
                    || key.starts_with(field_view::QUERY_VIEW)) =>
        {
            ir::StructTy::try_new_synthetic_ptr_or_ref_tb(
                key,
                size,
                align_log2,
                field_offsets,
                fields,
            )
        }
        StructIdentity::FieldView(key)
            if current_aliasing_mode() == ir::AliasingMode::NoAliasingV2
                && key.starts_with(field_view::OWNED_VIEW) =>
        {
            ir::StructTy::try_new_synthetic(key, size, align_log2, field_offsets, fields)
        }
        StructIdentity::FieldView(_) => return Err("field view requires Tree Borrows".into()),
        StructIdentity::LocalInstance(key) | StructIdentity::Adapter(key) => {
            ir::StructTy::try_new_synthetic_ptr_or_ref(key, size, align_log2, field_offsets, fields)
        }
        StructIdentity::Synthetic(key) => {
            if tree_borrows && !fields.iter().all(ir::Ty::is_owned_data) {
                ir::StructTy::try_new_synthetic_tb(key, size, align_log2, field_offsets, fields)
            } else {
                ir::StructTy::try_new_synthetic(key, size, align_log2, field_offsets, fields)
            }
        }
    }
    .map_err(|reason| format!("{reason}: {t:?}"))?;
    Ok(ir::Ty::Struct(sty))
}

/// Lower authenticated sysroot `core::cell::{BorrowRef, BorrowRefMut, Ref,`
/// `RefMut}` under `AliasingMode::TreeBorrowsV3` into a layout-verified
/// `MirTy.struct_` (`StructTy::try_new_synthetic_ptr_or_ref`), checking every
/// field's layout against `tcx.layout_of`.
fn sysroot_cell_ref_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
    visiting: &mut Vec<RecVisit>,
) -> Result<ir::Ty> {
    let typing_env = TypingEnv::fully_monomorphized();
    let Some(path) = core_def_path(tcx, adt.did()) else {
        return Err(format!("non-sysroot cell ref type is unsupported: {t:?}"));
    };
    let is_borrow_guard = matches!(path.as_str(), "core::cell::BorrowRef" | "core::cell::BorrowRefMut");
    if is_borrow_guard {
        if args.len() != 1 || args[0].as_region().is_none() {
            return Err(format!("unexpected BorrowRef generic args: {t:?}"));
        }
    } else if args.len() != 2 || args[0].as_region().is_none() || args[1].as_type().is_none() {
        return Err(format!("unexpected Ref/RefMut generic args: {t:?}"));
    }
    if t.has_unsafe_fields() || !t.is_unpin(tcx, typing_env) {
        return Err(format!("unsupported cell ref attributes/markers: {t:?}"));
    }
    let layout = tcx
        .layout_of(typing_env.as_query_input(t))
        .map_err(|err| format!("failed to compute layout for {t:?}: {err}"))?;
    if layout.is_uninhabited() || layout.is_unsized() {
        return Err(format!("uninhabited or unsized cell ref type is unsupported: {t:?}"));
    }
    if !matches!(layout.variants, Variants::Single { index } if index.as_usize() == 0) {
        return Err(format!("unexpected cell ref variant layout: {t:?}"));
    }
    let FieldsShape::Arbitrary { offsets, .. } = &layout.fields else {
        return Err(format!("unexpected cell ref field layout: {t:?}"));
    };
    let variant = adt.non_enum_variant();
    if offsets.len() != variant.fields.len() {
        return Err(format!("cell ref layout field count disagrees with {t:?}"));
    }
    let mut fields = Vec::with_capacity(offsets.len());
    let mut field_offsets = Vec::with_capacity(offsets.len());
    for (index, field) in variant.fields.iter_enumerated() {
        let field_raw = tcx
            .try_normalize_erasing_regions(typing_env, field.ty(tcx, args))
            .map_err(|_| format!("unnormalizable field {index:?} in {t:?}"))?;
        let field_layout = tcx
            .layout_of(typing_env.as_query_input(field_raw))
            .map_err(|err| format!("failed to compute layout for {field_raw:?}: {err}"))?;
        let field_ty = if !is_borrow_guard
            && let Some(nn_res) = super::calls::top_level_non_null_ty(tcx, field_raw)
        {
            nn_res?
        } else if !is_borrow_guard
            && matches!(field_raw.kind(), ty::Adt(fadt, _) if fadt.is_phantom_data())
        {
            if !field_layout.is_zst() || field_layout.align.abi.bytes() != 1 {
                return Err(format!("unexpected PhantomData layout in {t:?}"));
            }
            ir::Ty::Unit
        } else {
            ty_in(tcx, field_raw, visiting)?
        };
        if !field_ty.rec_ty_wf(None) {
            return Err(format!("recursive occurrence inside {t:?} is unsupported"));
        }
        let (field_size, field_align_log2) = field_ty
            .v2_layout()
            .ok_or_else(|| format!("cell ref field {index:?} in {t:?} lacks layout"))?;
        if field_layout.size.bytes() != field_size as u64
            || field_layout.align.abi.bytes().trailing_zeros() != field_align_log2
        {
            return Err(format!(
                "cell ref field {index:?} model layout disagrees with rustc in {t:?}"
            ));
        }
        let offset = usize::try_from(offsets[index].bytes())
            .map_err(|_| format!("cell ref field offset overflows usize in {t:?}"))?;
        fields.push(field_ty);
        field_offsets.push(offset);
    }
    let size = usize::try_from(layout.size.bytes())
        .map_err(|_| format!("cell ref size overflows usize in {t:?}"))?;
    let align_log2 = layout.align.abi.bytes().trailing_zeros();
    let key = std_adt_key(tcx.erase_and_anonymize_regions(t));
    let sty = ir::StructTy::try_new_synthetic_ptr_or_ref(
        key,
        size,
        align_log2,
        field_offsets,
        fields,
    )
    .map_err(|reason| format!("{reason}: {t:?}"))?;
    let struct_ty = ir::Ty::Struct(sty);
    if !struct_ty.is_ptr_or_ref_struct_v2() {
        return Err(format!("cell ref type {t:?} is outside Profile v3 struct fragment"));
    }
    Ok(struct_ty)
}

pub use crate::mir_shared::{enum_id, struct_id};
