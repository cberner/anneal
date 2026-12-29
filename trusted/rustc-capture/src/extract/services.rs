// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Explicit sequential contracts for a borrowed ordered index, a
//! shared queue and an exclusive guard. Each operation has its own
//! selector. A token alone never authorizes a call. Record every
//! concrete signature before resolving the external body indices.

use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
};

use rustc_abi::ExternAbi;
use rustc_ast::Mutability;
use rustc_hir::def::DefKind;
use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_span::def_id::DefId;

use super::{
    Result, SnapshotOp,
    calls::{core_or_alloc_def_path, is_global_allocator},
    canonical_def_path, codegen_attrs_for_def, types,
};
use crate::ir;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Action {
    Get,
    Clone,
    Borrow,
    Drop,
    Lock,
    Access,
    Unwrap,
    Release,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct Service {
    action: Action,
    container: u32,
    record: u32,
}

impl Service {
    fn family(self) -> &'static str {
        match self.action {
            Action::Get => "index",
            Action::Access | Action::Unwrap | Action::Release => "guard",
            _ => "queue",
        }
    }

    pub(crate) fn path(self, tcx: TyCtxt<'_>) -> String {
        let record = canonical_def_path(tcx, SnapshotOp::local(self.record));
        let container = canonical_def_path(tcx, SnapshotOp::local(self.container));
        let op = match self.action {
            Action::Get => return format!("index::<{record}>::get"),
            Action::Clone => "clone",
            Action::Borrow => "deref",
            Action::Drop | Action::Release => "drop",
            Action::Lock => "lock",
            Action::Access => "deref_mut",
            Action::Unwrap => "unwrap",
        };
        format!("{}::<{container}, {record}>::{op}", self.family())
    }

    pub(crate) fn token_id(self, tcx: TyCtxt<'_>) -> u32 {
        let alias = match self.action {
            Action::Get => self,
            Action::Release | Action::Access | Action::Unwrap => {
                Self { action: Action::Release, ..self }
            }
            _ => Self { action: Action::Drop, ..self },
        };
        ir::synthetic_struct_id(&format!("anneal:service:v1:{}", alias.path(tcx)))
    }

    fn record_id(self) -> DefId {
        SnapshotOp::local(self.record).to_def_id()
    }

    fn container_id(self) -> DefId {
        SnapshotOp::local(self.container).to_def_id()
    }

    pub(super) fn signature(self) -> Result<Vec<ir::Ty>> {
        SERVICES
            .with_borrow(|m| m.get(&self).and_then(|i| i.as_ref().map(|(_, tys)| tys.clone())))
            .ok_or_else(|| "missing service signature".to_owned())
    }

    fn register(self, tcx: TyCtxt<'_>, def: DefId, tys: Vec<ir::Ty>) -> Result<SnapshotOp> {
        SERVICES.with_borrow_mut(|m| {
            let slot = m
                .get_mut(&self)
                .ok_or_else(|| format!("missing selected service contract {}", self.path(tcx)))?;
            let sig = (def, tys);
            if slot.as_ref().is_some_and(|s| *s != sig) {
                return Err("service contract has conflicting definitions or signatures".into());
            }
            *slot = Some(sig);
            Ok(SnapshotOp::Service(self))
        })
    }
}

/// Resolve canonical paths before type extraction. Reject ambiguity,
/// including identifiers that would hide an external crate.
pub(crate) fn select(tcx: TyCtxt<'_>, paths: &BTreeSet<String>) -> Result<Vec<Service>> {
    let mut out = Vec::new();
    for path in paths {
        let resolve = |name: &str, record: bool| {
            let mut defs = tcx.iter_local_def_id().filter(|&d| {
                tcx.def_kind(d) == DefKind::Struct && canonical_def_path(tcx, d) == name
            });
            if let Some(def) = defs.next()
                && defs.next().is_none()
                && (!record || tcx.generics_of(def).is_empty())
                && super::shadowed_external_crate_prefix(tcx, name).is_none()
            {
                return Ok(def.local_def_index.as_u32());
            }
            Err(format!("expected a unique local service type in {path}"))
        };
        let service =
            if let Some(k) = path.strip_prefix("index::<").and_then(|p| p.strip_suffix(">::get")) {
                let record = resolve(k, true)?;
                Service { action: Action::Get, container: record, record }
            } else if let Some((family @ ("queue" | "guard"), rest)) = path.split_once("::<")
                && let Some((params, op)) = rest.rsplit_once(">::")
                && let Some((owner, key)) = params.split_once(", ")
            {
                let action = match (family, op) {
                    ("queue", "clone") => Action::Clone,
                    ("queue", "deref") => Action::Borrow,
                    ("queue", "drop") => Action::Drop,
                    ("queue", "lock") => Action::Lock,
                    ("guard", "deref_mut") => Action::Access,
                    ("guard", "unwrap") => Action::Unwrap,
                    ("guard", "drop") => Action::Release,
                    _ => continue,
                };
                Service { action, container: resolve(owner, false)?, record: resolve(key, true)? }
            } else {
                continue;
            };
        if service.path(tcx) != *path {
            return Err(format!("noncanonical service contract {path}"));
        }
        out.push(service);
    }
    Ok(out)
}

type Services = BTreeMap<Service, Option<(DefId, Vec<ir::Ty>)>>;

thread_local! {
    static SERVICES: RefCell<Services> = const { RefCell::new(BTreeMap::new()) };
}

pub(crate) fn scope(ops: &BTreeSet<SnapshotOp>) -> impl Drop {
    struct Restore(Services);
    impl Drop for Restore {
        fn drop(&mut self) {
            SERVICES.replace(std::mem::take(&mut self.0));
        }
    }
    Restore(
        SERVICES.replace(
            ops.iter()
                .filter_map(|op| match op {
                    SnapshotOp::Service(s) => Some((*s, None)),
                    _ => None,
                })
                .collect(),
        ),
    )
}

/// A lookup or queue operation can return a borrow, including one
/// inside a guard or a shared buffer. These external methods have no
/// local function entry in the ordinary stub list.
pub(super) fn gives_refs() -> bool {
    SERVICES.with_borrow(|m| {
        m.keys().any(|s| match s.action {
            Action::Get
            | Action::Clone
            | Action::Borrow
            | Action::Lock
            | Action::Access
            | Action::Unwrap => true,
            Action::Drop | Action::Release => false,
        })
    })
}

fn find(family: &str, owner: DefId, key: DefId) -> Option<Service> {
    SERVICES.with_borrow(|m| {
        m.keys()
            .find(|s| s.family() == family && s.container_id() == owner && s.record_id() == key)
            .copied()
    })
}

fn key<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Option<DefId> {
    let ty::Adt(adt, args) = *t.kind() else { return None };
    let env = TypingEnv::fully_monomorphized();
    (adt.did().is_local()
        && args.is_empty()
        && adt.is_struct()
        // Inspect the field types before starting a fresh type translation.
        // A borrowed map in its own key must not re-enter identification.
        && adt.non_enum_variant().fields.iter().all(|field| {
            tcx.try_normalize_erasing_regions(env, field.ty(tcx, args))
                .is_ok_and(|f| matches!(f.kind(), ty::Int(_) | ty::Uint(_)))
        })
        && !t.needs_drop(tcx, env)
        && t.is_freeze(tcx, env)
        && t.is_unpin(tcx, env)
        && types::ty(tcx, t).is_ok_and(|k| k.is_storage_record()))
    .then_some(adt.did())
}

fn container<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>, family: &str) -> Option<Service> {
    let ty::Adt(adt, args) = *t.kind() else { return None };
    let arg = match (family, args.as_slice()) {
        ("queue", [v]) => v.as_type()?,
        ("guard", [r, v]) if r.as_region().is_some() => v.as_type()?,
        _ => return None,
    };
    let ty::Adt(vec, ga) = *arg.kind() else { return None };
    let [k, alloc] = ga.as_slice() else { return None };
    if core_or_alloc_def_path(tcx, vec.did()).as_deref()? != "alloc::vec::Vec"
        || !is_global_allocator(tcx, alloc.as_type()?)
    {
        return None;
    }
    find(family, adt.did(), key(tcx, k.as_type()?)?)
}

// Read the monomorphic field types. Names and sizes alone cannot
// identify the hidden shared borrow or the value behind the lock.
fn fields<'tcx, const N: usize>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    destructor: bool,
) -> Option<[ty::Ty<'tcx>; N]> {
    let ty::Adt(adt, args) = *t.kind() else { return None };
    if !adt.did().is_local()
        || !adt.is_struct()
        || adt.has_dtor(tcx) != destructor
        || t.has_unsafe_fields()
        || adt.repr().packed()
        || adt.repr().simd()
        || adt.repr().scalable()
    {
        return None;
    }
    let fields = &adt.non_enum_variant().fields;
    if fields.len() != N {
        return None;
    }
    let env = TypingEnv::fully_monomorphized();
    fields
        .iter()
        .map(|f| tcx.try_normalize_erasing_regions(env, f.ty(tcx, args)).ok())
        .collect::<Option<Vec<_>>>()?
        .try_into()
        .ok()
}

/// The queue has one lock bit and one cell containing exactly its
/// vector. Only the external service may operate on either field.
fn queue_buffer<'tcx>(tcx: TyCtxt<'tcx>, q: ty::Ty<'tcx>) -> Option<ty::Ty<'tcx>> {
    let ty::Adt(_, ga) = *q.kind() else { return None };
    let [v] = ga.as_slice() else { return None };
    let [bit, cell] = fields(tcx, q, false)?;
    let ty::Adt(_, arg) = *bit.kind() else { return None };
    let ty::Adt(uc, data) = *cell.kind() else { return None };
    (super::atomic::is_core_atomic(tcx, bit)
        && arg.as_slice() == [tcx.types.bool.into()]
        && super::core_def_path(tcx, uc.did()).as_deref() == Some("core::cell::UnsafeCell")
        && data.as_slice() == [*v])
    .then_some(v.as_type()?)
}

/// The guard has a single shared loan into that queue. Do not exempt
/// other !Freeze loans from Tree Borrows' nested reference check.
fn guard_queue<'tcx>(tcx: TyCtxt<'tcx>, g: ty::Ty<'tcx>) -> Option<ty::Ty<'tcx>> {
    let ty::Adt(_, ga) = *g.kind() else { return None };
    let [r, v] = ga.as_slice() else { return None };
    let [borrow, marker] = fields(tcx, g, true)?;
    let ty::Ref(_, q, Mutability::Not) = *borrow.kind() else { return None };
    let ty::Adt(p, pa) = *marker.kind() else { return None };
    let [raw] = pa.as_slice() else { return None };
    (r.as_region().is_some()
        && p.is_phantom_data()
        && matches!(raw.as_type()?.kind(), ty::RawPtr(t, Mutability::Not) if t.is_unit())
        && queue_buffer(tcx, q)? == v.as_type()?)
    .then_some(q)
}

fn lock_result<'tcx>(
    tcx: TyCtxt<'tcx>,
    result: ty::Ty<'tcx>,
) -> Option<(ty::Ty<'tcx>, ty::Ty<'tcx>)> {
    let ty::Adt(res, ga) = *result.kind() else { return None };
    let [ok, err] = ga.as_slice() else { return None };
    let ty::Adt(_, ea) = *err.as_type()?.kind() else { return None };
    let guard = ok.as_type()?;
    let [wrapped] = fields(tcx, err.as_type()?, false)?;
    (super::core_def_path(tcx, res.did()).as_deref() == Some("core::result::Result")
        && ea.as_slice() == [*ok]
        && wrapped == guard
        && container(tcx, guard, "guard").is_some())
    .then_some((guard, guard_queue(tcx, guard)?))
}

fn identify<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Option<Service> {
    if SERVICES.with_borrow(BTreeMap::is_empty) {
        return None;
    }
    let ty::Adt(adt, ga) = *t.kind() else { return None };
    if adt.did().is_local() {
        return container(tcx, t, "guard");
    }
    match (core_or_alloc_def_path(tcx, adt.did()).as_deref()?, ga.as_slice()) {
        ("alloc::collections::btree::map::BTreeMap", [k, v, a])
            if k == v && is_global_allocator(tcx, a.as_type()?) =>
        {
            let k = key(tcx, k.as_type()?)?;
            find("index", k, k)
        }
        ("alloc::sync::Arc", [q, a]) if is_global_allocator(tcx, a.as_type()?) => {
            container(tcx, q.as_type()?, "queue")
        }
        _ => None,
    }
}

pub(super) fn token<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Result<Option<ir::Ty>> {
    let Some(service) = identify(tcx, t) else { return Ok(None) };
    let env = TypingEnv::fully_monomorphized();
    let l = tcx.layout_of(env.as_query_input(t)).map_err(|e| format!("service layout: {e}"))?;
    let shape = match service.family() {
        "guard" => guard_queue(tcx, t).is_some() && l.size.bytes() == 8,
        "queue" => matches!(t.kind(), ty::Adt(_, ga)
            if ga.types().next().and_then(|q| queue_buffer(tcx, q)).is_some()),
        _ => true,
    };
    if !shape
        || !matches!(
            types::current_aliasing_mode(),
            ir::AliasingMode::NoAliasingV2 | ir::AliasingMode::TreeBorrowsV3
        )
        || !l.is_sized()
        || l.is_uninhabited()
        || t.has_unsafe_fields()
        || !t.is_unpin(tcx, env)
        || !t.is_freeze(tcx, env)
        || !t.needs_drop(tcx, env)
        || l.align.abi.bytes() != 8
        || l.size.bytes() == 0
    {
        return Err(format!("unsupported service representation: {t:?}"));
    }
    let id = service.token_id(tcx);
    if service.family() == "queue" {
        types::arc_ty(tcx, t, Some(id))?;
    }
    ir::Ty::opaque_handle(id, l.size.bytes() as usize, 3).map(Some)
}

pub(super) fn is_guard_token<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Result<bool> {
    if !identify(tcx, t).is_some_and(|s| s.family() == "guard") {
        return Ok(false);
    }
    Ok(matches!(token(tcx, t)?, Some(ir::Ty::OpaqueHandle(_))))
}

pub(super) fn drop_op<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    model: &ir::Ty,
) -> Result<Option<SnapshotOp>> {
    let Some(mut s) = identify(tcx, t) else { return Ok(None) };
    s.action = match s.family() {
        "queue" => Action::Drop,
        "guard" => Action::Release,
        _ => return Err("ordered index only supports shared access".into()),
    };
    s.register(tcx, s.container_id(), vec![ir::Ty::Unit, model.clone()]).map(Some)
}

/// Each selected operation has exactly one resolved instance. Borrowed
/// lookups include the key's Borrow and Ord effects. The pinned method
/// calls "root_node.search_tree(key)" and on success returns the second
/// element of "handle.into_kv()".
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/collections/btree/map.rs#L717-L726
pub(super) fn call<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<SnapshotOp>> {
    if SERVICES.with_borrow(BTreeMap::is_empty)
        || !matches!(tcx.def_kind(def), DefKind::AssocFn)
        || !matches!(
            tcx.item_name(def).as_str(),
            "get" | "lock" | "clone" | "deref" | "deref_mut" | "unwrap"
        )
    {
        return Ok(None);
    }
    let Ok(Some(instance)) = ty::Instance::try_resolve(tcx, env, def, args) else {
        return Ok(None);
    };
    let ty::InstanceKind::Item(did) = instance.def else { return Ok(None) };
    let actual = tcx.fn_sig(did).instantiate(tcx, instance.args);
    let Ok(actual) = tcx.try_normalize_erasing_regions(env, actual) else {
        return Ok(None);
    };
    let sig = tcx.instantiate_bound_regions_with_erased(actual);
    let Some(&first) = sig.inputs().first() else { return Ok(None) };
    // The error branch calls Debug via "unwrap_failed". Its
    // effects, the caller location, and abort are all external.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/result.rs#L1224-L1235
    if did == def
        && core_or_alloc_def_path(tcx, did).as_deref()
            == Some("core::result::Result::<T, E>::unwrap")
        && let Some(mut service) = container(tcx, sig.output(), "guard")
        && sig.inputs().len() == 1
        && lock_result(tcx, first).is_some_and(|(guard, _)| guard == sig.output())
    {
        service.action = Action::Unwrap;
        codegen_attrs_for_def(tcx, did, true)?;
        return service
            .register(tcx, did, vec![types::ty(tcx, sig.output())?, types::ty(tcx, first)?])
            .map(Some);
    }
    let ty::Ref(_, inner, mu) = *first.kind() else { return Ok(None) };
    let selected = match core_or_alloc_def_path(tcx, did).as_deref() {
        Some("alloc::collections::btree::map::BTreeMap::<K, V, A>::get")
            if did == def
                && matches!(instance.args.as_slice(), [k, v, _, q] if k == v && k == q)
                && mu == Mutability::Not =>
        {
            identify(tcx, inner).filter(|s| s.family() == "index").map(|s| (s, Action::Get))
        }
        Some("<alloc::sync::Arc<T, A> as core::clone::Clone>::clone")
            if mu == Mutability::Not && sig.output() == inner =>
        {
            identify(tcx, inner).filter(|s| s.family() == "queue").map(|s| (s, Action::Clone))
        }
        Some("<alloc::sync::Arc<T, A> as core::ops::deref::Deref>::deref")
            if mu == Mutability::Not =>
        {
            identify(tcx, inner).filter(|s| s.family() == "queue").map(|s| (s, Action::Borrow))
        }
        None if did.is_local()
            && tcx.item_name(did).as_str() == "lock"
            && did == def
            && tcx.trait_of_assoc(did).is_none()
            && mu == Mutability::Not
            && sig.inputs().len() == 1 =>
        {
            container(tcx, inner, "queue").map(|s| (s, Action::Lock))
        }
        None if did.is_local()
            && mu == Mutability::Mut
            && sig.inputs().len() == 1
            && tcx.trait_of_assoc(def).is_some_and(|id| {
                super::core_def_path(tcx, id).as_deref() == Some("core::ops::deref::DerefMut")
            })
            && tcx.item_name(did).as_str() == "deref_mut" =>
        {
            container(tcx, inner, "guard").map(|s| (s, Action::Access))
        }
        _ => None,
    };
    let Some((mut service, action)) = selected else { return Ok(None) };
    if action == Action::Lock {
        // "ty::AssocKind::Fn { has_self: true, .. }" distinguishes
        // the method from an associated function taking &Queue. Check
        // the instantiated impl too, so its self type is the queue.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/assoc.rs#L148-L150
        if !tcx.associated_item(did).is_method()
            || !tcx.impl_of_assoc(did).is_some_and(|owner| {
                let actual = tcx.type_of(owner).instantiate(tcx, instance.args);
                tcx.try_normalize_erasing_regions(env, actual).is_ok_and(|t| t == inner)
            })
        {
            return Err("expected a lock method on the selected queue".into());
        }
    }
    match action {
        // The selector identifies the concrete queue, but has no
        // arguments for a second, method-level specialization.
        Action::Lock if tcx.generics_of(did).own_requires_monomorphization() => {
            return Err("generic lock method cannot use a queue contract".into());
        }
        Action::Lock if !lock_result(tcx, sig.output()).is_some_and(|(_, q)| q == inner) => {
            return Err("unexpected lock result for selected queue".into());
        }
        Action::Access
            if !matches!(*sig.output().kind(), ty::Ref(_, v, Mutability::Mut)
            if guard_queue(tcx, inner).and_then(|q| queue_buffer(tcx, q)) == Some(v)) =>
        {
            return Err("unexpected vector for selected guard".into());
        }
        _ => {}
    }
    service.action = action;
    if sig.abi() != ExternAbi::Rust || sig.c_variadic() || sig.safety().is_unsafe() {
        return Err("expected a safe Rust service method".into());
    }
    codegen_attrs_for_def(tcx, did, false)?;
    let tys = std::iter::once(sig.output())
        .chain(sig.inputs().iter().copied())
        .map(|t| types::ty(tcx, t))
        .collect::<Result<Vec<_>>>()?;
    service.register(tcx, did, tys).map(Some)
}

pub(crate) fn ids(tcx: TyCtxt<'_>, ops: &BTreeSet<SnapshotOp>) -> Result<BTreeSet<u32>> {
    let mut seen = BTreeMap::new();
    for op in ops {
        if let SnapshotOp::Service(s) = op {
            let key = (s.family(), s.container, s.record);
            if seen.insert(s.token_id(tcx), key).is_some_and(|old| old != key) {
                return Err("service tokens have colliding identities".into());
            }
        }
    }
    Ok(seen.into_keys().collect())
}
