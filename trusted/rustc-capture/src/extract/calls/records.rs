// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Static adapters over stored records. Each mapper is a captured
//! crate-local closure or function item. Creating Map does not call it.
//! The terminal consumer calls the mapper for each input in order.

use rustc_middle::{
    mir,
    ty::{TyCtxt, TypeVisitableExt, TypingEnv},
};
use rustc_span::Spanned;

use super::{
    RawTerminator, Result, UnwindMode, core_def_path, core_or_alloc_def_path,
    current_aliasing_mode, direct_core_call_callee, local, operand, ty, unwind_action,
};
use crate::{
    extract::closures::{closure_target, resolve_callback},
    ir,
};

const MAP: &str = "core::iter::traits::iterator::Iterator::map";
const EXTEND: &str = "core::iter::traits::collect::Extend::extend";
const DEQUE_EXTEND: &str = "<alloc::collections::vec_deque::VecDeque<T, A> as core::iter::traits::collect::Extend<T>>::extend";
const VEC_EXTEND: &str =
    "<alloc::vec::Vec<T, A> as core::iter::traits::collect::Extend<T>>::extend";

pub(super) fn enabled(tcx: TyCtxt<'_>) -> bool {
    current_aliasing_mode() != ir::AliasingMode::ConcurrentV2
        && tcx.sess.panic_strategy() == rustc_target::spec::PanicStrategy::Abort
}

/// Only an immutable loan of a local, frozen accessor may cross the
/// callback. Its shape is checked again by IR validation.
pub(in crate::extract) fn branch_mapper<'tcx>(tcx: TyCtxt<'tcx>, f: ty::Ty<'tcx>) -> bool {
    let ty::Closure(_, params) = *f.kind() else { return false };
    let params = params.as_closure();
    let [loan] = params.upvar_tys().as_slice() else { return false };
    let ty::Ref(_, view, rustc_ast::Mutability::Not) = *loan.kind() else { return false };
    let env = TypingEnv::fully_monomorphized();
    let sig = tcx.instantiate_bound_regions_with_erased(params.sig());
    enabled(tcx)
        && matches!(*view.kind(), ty::Adt(def, _) if def.is_struct() && def.did().is_local())
        && !view.has_non_region_param()
        && view.is_freeze(tcx, env)
        && !f.needs_drop(tcx, env)
        && matches!(
            params.kind_ty().to_opt_closure_kind(),
            Some(ty::ClosureKind::Fn | ty::ClosureKind::FnMut)
        )
        && sig.inputs() == [ty::Ty::new_tup(tcx, &[tcx.types.usize])]
        && ty(tcx, *loan).is_ok_and(|t| t.is_reader_ref())
}

/// "Map { iter, f }" stores both fields unchanged.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/adapters/map.rs#L66-L71
pub(in crate::extract) fn range_map<'tcx>(
    tcx: TyCtxt<'tcx>,
    raw: ty::Ty<'tcx>,
) -> Option<(ty::Ty<'tcx>, ty::Ty<'tcx>)> {
    let ty::Adt(def, args) = *raw.kind() else { return None };
    if core_def_path(tcx, def.did()).as_deref() != Some("core::iter::adapters::map::Map") {
        return None;
    }
    let range = args.type_at(0);
    let f = args.type_at(1);
    (ty(tcx, range).is_ok_and(|t| t.is_half_open_usize_range())
        && branch_mapper(tcx, f)
        && closure_target(tcx, f).is_ok())
    .then_some((range, f))
}

/// A Global vector of named frames converts to a private IntoIter
/// and then to Map<_, fn(Frame) -> (Lease, usize)>. Both record types
/// must have the same size and alignment. Each call of the concrete
/// function item is captured and executed during in-place collection.
/// "if in_place_collectible::<T, I::Src>(I::MERGE_BY, I::EXPAND_BY)"
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/in_place_collect.rs#L168-L188
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/in_place_collect.rs#L226-L245
pub(in crate::extract) fn frame_source<'tcx>(
    tcx: TyCtxt<'tcx>,
    src: ty::Ty<'tcx>,
    vector: bool,
) -> Option<ty::Ty<'tcx>> {
    let ty::Adt(a, g) = *src.kind() else { return None };
    let expected = if vector { "alloc::vec::Vec" } else { "alloc::vec::into_iter::IntoIter" };
    if !enabled(tcx)
        || ir::TargetLayout::current().pointer_bytes() != 8
        || core_or_alloc_def_path(tcx, a.did()).as_deref() != Some(expected)
        || g.len() != 2
        || !super::is_global_allocator(tcx, g[1].as_type()?)
    {
        return None;
    }
    let frame = g[0].as_type()?;
    super::super::SnapshotOp::frame_id(tcx, frame).ok()?;
    Some(frame)
}

pub(in crate::extract) fn frame_map<'tcx>(
    tcx: TyCtxt<'tcx>,
    raw: ty::Ty<'tcx>,
) -> Option<(ty::Ty<'tcx>, ty::Ty<'tcx>, ty::Ty<'tcx>)> {
    let ty::Adt(a, ga) = *raw.kind() else { return None };
    if ga.len() != 2
        || core_def_path(tcx, a.did()).as_deref() != Some("core::iter::adapters::map::Map")
    {
        return None;
    }
    let it = ga[0].as_type()?;
    let src = frame_source(tcx, it, false)?;
    let f = ga[1].as_type()?;
    let ty::FnDef(id, args) = *f.kind() else { return None };
    if !id.is_local()
        || !args.is_empty()
        || !tcx.is_mir_available(id)
        || !matches!(
            tcx.def_kind(id),
            rustc_hir::def::DefKind::AssocFn | rustc_hir::def::DefKind::Fn
        )
    {
        return None;
    }
    let env = TypingEnv::fully_monomorphized();
    let inst = ty::Instance::try_resolve(tcx, env, id, args).ok()??;
    if !matches!(inst.def, ty::InstanceKind::Item(d) if d == id) {
        return None;
    }
    let bound = tcx.fn_sig(id).instantiate(tcx, args);
    let sig = tcx.try_normalize_erasing_regions(env, bound).ok()?.skip_binder();
    let out = sig.output();
    let ty::Tuple(fs) = *out.kind() else { return None };
    let ir::Ty::Struct(x) = ty(tcx, src).ok()? else { return None };
    let ir::Ty::Struct(y) = ty(tcx, out).ok()? else { return None };
    (sig.abi() == rustc_abi::ExternAbi::Rust && !sig.c_variadic() && sig.safety().is_safe()
        && sig.inputs() == [src] && fs.len() == 2 && fs[1] == tcx.types.usize
        && x.fields() == y.fields() && x.layout().size() == y.layout().size()
        && x.layout().align_log2() == y.layout().align_log2()
        && matches!(*fs[0].kind(), ty::Adt(token, _) if super::super::has_lease_drop_contract(token.did())))
        .then_some((it, f, out))
}

/// A leaf page number and an owned upper key. The IntoIter has not
/// advanced. It can only move into a Map consumed by Vec::from_iter.
/// The destination's larger element rules out in-place collection.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/in_place_collect.rs
pub(in crate::extract) fn bound_iter<'tcx>(
    tcx: TyCtxt<'tcx>,
    it: ty::Ty<'tcx>,
) -> Option<ty::Ty<'tcx>> {
    let ty::Adt(def, args) = *it.kind() else { return None };
    if !enabled(tcx)
        || core_or_alloc_def_path(tcx, def.did()).as_deref()
            != Some("alloc::vec::into_iter::IntoIter")
        || args.len() != 2
        || !super::is_global_allocator(tcx, args[1].as_type()?)
    {
        return None;
    }
    let e = args[0].as_type()?;
    ty(tcx, e).is_ok_and(|t| t.is_page_bound()).then_some(e)
}

pub(in crate::extract) fn bound_map<'tcx>(
    tcx: TyCtxt<'tcx>,
    raw: ty::Ty<'tcx>,
) -> Option<(ty::Ty<'tcx>, ty::Ty<'tcx>)> {
    let ty::Adt(def, args) = *raw.kind() else { return None };
    if core_def_path(tcx, def.did()).as_deref() != Some("core::iter::adapters::map::Map")
        || args.len() != 2
    {
        return None;
    }
    let it = args[0].as_type()?;
    let e = bound_iter(tcx, it)?;
    let f = args[1].as_type()?;
    let ty::Closure(_, c) = *f.kind() else { return None };
    let c = c.as_closure();
    let sig = tcx.instantiate_bound_regions_with_erased(c.sig());
    (c.upvar_tys().is_empty()
        && closure_target(tcx, f).is_ok()
        && matches!(
            c.kind_ty().to_opt_closure_kind(),
            Some(ty::ClosureKind::Fn | ty::ClosureKind::FnMut)
        )
        && sig.inputs() == [ty::Ty::new_tup(tcx, &[e])]
        && ty(tcx, sig.output())
            .is_ok_and(|t| t.is_spliced_child() && t.v2_layout() == Some((64, 4))))
    .then_some((it, f))
}

/// The logical iterator contains the two slices returned by as_slices.
/// "Iter::new(a.iter(), b.iter())" in the pinned VecDeque.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/collections/vec_deque/mod.rs#L1571-L1574
pub(in crate::extract) fn ring_iter<'tcx>(
    tcx: TyCtxt<'tcx>,
    raw: ty::Ty<'tcx>,
) -> Option<ty::Ty<'tcx>> {
    let ty::Adt(a, args) = *raw.kind() else { return None };
    if !enabled(tcx)
        || core_or_alloc_def_path(tcx, a.did()).as_deref()
            != Some("alloc::collections::vec_deque::iter::Iter")
    {
        return None;
    }
    let pair = args.types().next()?;
    ty(tcx, pair).is_ok_and(|t| t.is_range_pair()).then_some(pair)
}

/// Permit one frozen loan in the environment. Validate the exact
/// input and output before carrying it across the factory return.
pub(in crate::extract) fn entry_map<'tcx>(
    tcx: TyCtxt<'tcx>,
    raw: ty::Ty<'tcx>,
) -> Option<(ty::Ty<'tcx>, ty::Ty<'tcx>)> {
    let ty::Adt(a, args) = *raw.kind() else { return None };
    if core_def_path(tcx, a.did()).as_deref() != Some("core::iter::adapters::map::Map") {
        return None;
    }
    let it = args.type_at(0);
    let pair = ring_iter(tcx, it)?;
    let f = args.type_at(1);
    let ty::Closure(_, params) = *f.kind() else { return None };
    let params = params.as_closure();
    let [loan] = params.upvar_tys().as_slice() else { return None };
    let sig = tcx.instantiate_bound_regions_with_erased(params.sig());
    let input = ty::Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, pair);
    let env = TypingEnv::fully_monomorphized();
    (matches!(
        params.kind_ty().to_opt_closure_kind(),
        Some(ty::ClosureKind::Fn | ty::ClosureKind::FnMut)
    ) && closure_target(tcx, f).is_ok()
        && !f.needs_drop(tcx, env)
        && sig.inputs() == [ty::Ty::new_tup(tcx, &[input])]
        && ty(tcx, *loan).is_ok_and(|t| t.is_entry_buffer_ref())
        && matches!(*sig.output().kind(), ty::Tuple(fs)
            if fs.len() == 2 && fs.iter().all(|e| ty(tcx, e).is_ok_and(|t| t.is_shared_bytes()))))
    .then_some((it, f))
}

/// The entry factory is a direct local call. Only the function that
/// defines the mapper can return this private cursor, over exactly the
/// captured loan. Its result has no destructor.
pub(in crate::extract) fn entry_factory_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    decls: &mir::LocalDecls<'tcx>,
    func: &mir::Operand<'tcx>,
    args: &[Spanned<mir::Operand<'tcx>>],
    dst: ty::Ty<'tcx>,
) -> bool {
    let [arg] = args else { return false };
    let ty::FnDef(did, _) = *func.ty(decls, tcx).kind() else { return false };
    let Some((_, f)) = entry_map(tcx, dst) else { return false };
    let ty::Closure(mapper, params) = *f.kind() else { return false };
    did.is_local()
        && tcx.parent(mapper) == did
        && tcx.is_mir_available(did)
        && params.as_closure().upvar_tys().as_slice() == [arg.node.ty(decls, tcx)]
        && matches!(&arg.node, mir::Operand::Move(p) | mir::Operand::Copy(p)
            if p.projection.is_empty())
}

pub(super) fn ring_iter_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    decls: &mir::LocalDecls<'tcx>,
    func: &mir::Operand<'tcx>,
    args: &[Spanned<mir::Operand<'tcx>>],
    dst: ty::Ty<'tcx>,
) -> bool {
    let [arg] = args else { return false };
    let ty::FnDef(did, ga) = *func.ty(decls, tcx).kind() else { return false };
    core_or_alloc_def_path(tcx, did).as_deref()
        == Some("alloc::collections::vec_deque::VecDeque::<T, A>::iter")
        && ga.len() == 2
        && super::is_global_allocator(tcx, ga.type_at(1))
        && ring_iter(tcx, dst) == Some(ga.type_at(0))
        && matches!(&arg.node, mir::Operand::Move(p) | mir::Operand::Copy(p)
            if p.projection.is_empty())
}

/// A Map over pairs can cross one direct call as the first argument
/// of the range planner. The capture of its instantiated body checks
/// every use of that argument. No closure escapes the cursor.
pub(in crate::extract) fn pair_map<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
) -> Option<(ty::Ty<'tcx>, ty::Ty<'tcx>)> {
    super::slice_map(tcx, t).filter(|(e, _)| enabled(tcx) && matches!(e.kind(), ty::Tuple(_)))
}

pub(in crate::extract) fn plan_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    decls: &mir::LocalDecls<'tcx>,
    func: &mir::Operand<'tcx>,
    args: &[Spanned<mir::Operand<'tcx>>],
    dst: ty::Ty<'tcx>,
) -> bool {
    let [it, k, v, n] = args else { return false };
    let ty::FnDef(did, ga) = *func.ty(decls, tcx).kind() else { return false };
    let map = it.node.ty(decls, tcx);
    let width = |t| {
        matches!(ty(tcx, t), Ok(ir::Ty::Option { elem })
        if matches!(*elem, ir::Ty::Int(ir::IntTy { width: ir::IntWidth::Isize, signed: false })))
    };
    did.is_local()
        && tcx.is_mir_available(did)
        && ga.len() == 1
        && ga[0].as_type() == Some(map)
        && matches!(&it.node, mir::Operand::Move(p) if p.projection.is_empty())
        && pair_map(tcx, map).is_some()
        && width(k.node.ty(decls, tcx))
        && width(v.node.ty(decls, tcx))
        && n.node.ty(decls, tcx) == tcx.types.usize
        && matches!(ty(tcx, dst), Ok(ir::Ty::Vec { elem }) if elem.is_half_open_usize_range())
}

const COLLECT: &str = "core::iter::traits::iterator::Iterator::collect";
const NEXT: &str = "core::iter::traits::iterator::Iterator::next";
const INTO: &str = "core::iter::traits::collect::IntoIterator::into_iter";

/// Authenticate the entire family of private cursor consumers. The
/// only supported collection is Vec with the Global allocator.
fn consume<'tcx>(
    tcx: TyCtxt<'tcx>,
    path: &str,
    ga: ty::GenericArgsRef<'tcx>,
    src: ty::Ty<'tcx>,
    dst: ty::Ty<'tcx>,
) -> Option<(ir::CallVia, ty::Ty<'tcx>, ty::Ty<'tcx>)> {
    let t = ga.first()?.as_type()?;
    if path == NEXT
        && ga.len() == 1
        && matches!(*src.kind(), ty::Ref(_, pt, rustc_ast::Mutability::Mut) if pt == t)
    {
        let (e, f) = pair_map(tcx, t)?;
        return Some((
            ir::CallVia::MapNext,
            ty::Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, e),
            f,
        ));
    }
    if path != COLLECT || ga.len() != 2 || t != src || ga[1].as_type() != Some(dst) {
        return None;
    }
    let ty::Adt(a, args) = *dst.kind() else { return None };
    if core_or_alloc_def_path(tcx, a.did()).as_deref() != Some("alloc::vec::Vec")
        || args.len() != 2
        || !super::is_global_allocator(tcx, args.type_at(1))
    {
        return None;
    }
    if let Some((it, f, out)) = frame_map(tcx, t) {
        let ty::FnDef(did, _) = *f.kind() else { return None };
        let ir::Ty::FnDef { id: mapper } = ty(tcx, f).ok()? else { return None };
        let identity = crate::extract::item_identity(tcx, did);
        return (out == args.type_at(0)).then_some((
            ir::CallVia::PathCollect { mapper, identity },
            frame_source(tcx, it, false)?,
            f,
        ));
    }
    let ty::Adt(_, params) = *t.kind() else { return None };
    let (input, f) = if let Some((it, f)) = entry_map(tcx, t) {
        (ty::Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, ring_iter(tcx, it)?), f)
    } else if let Some((it, f)) = bound_map(tcx, t) {
        (bound_iter(tcx, it)?, f)
    } else {
        (tcx.types.usize, range_map(tcx, t)?.1)
    };
    let ty::Closure(_, closure) = *f.kind() else { return None };
    let sig = tcx.instantiate_bound_regions_with_erased(closure.as_closure().sig());
    (sig.output() == args.type_at(0) && params.type_at(1) == f).then_some((
        ir::CallVia::CollectMap,
        input,
        f,
    ))
}

pub(in crate::extract) fn record_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    decls: &mir::LocalDecls<'tcx>,
    func: &mir::Operand<'tcx>,
    args: &[Spanned<mir::Operand<'tcx>>],
    dst: ty::Ty<'tcx>,
) -> bool {
    if super::chain::chain_call(tcx, decls, func, args, dst) {
        return true;
    }
    let Some((_, ga, path)) = direct_core_call_callee(tcx, func) else { return false };
    if let [arg] = args {
        let src = arg.node.ty(decls, tcx);
        return (path == INTO
            && ga.len() == 1
            && ga[0].as_type() == Some(src)
            && src == dst
            && pair_map(tcx, src).is_some())
            || consume(tcx, &path, ga, src, dst).is_some();
    }
    let [a, b] = args else { return false };
    let (first, second) = (a.node.ty(decls, tcx), b.node.ty(decls, tcx));
    match path.as_str() {
        MAP => {
            ga.len() == 3
                && ga[0].as_type() == Some(first)
                && ga[2].as_type() == Some(second)
                && (range_map(tcx, dst) == Some((first, second))
                    || entry_map(tcx, dst) == Some((first, second))
                    || bound_map(tcx, dst) == Some((first, second))
                    || frame_map(tcx, dst) == Some((first, second, ga.type_at(1))))
        }
        EXTEND => range_map(tcx, second).is_some(),
        _ => false,
    }
}

/// The only function item supported by this map is the inherent
/// to_vec on bytes. The byte specialization copies the slice. Neither
/// the callback nor the element has drop glue.
/// "Some(x) => Some(f(x)),"
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L1157-L1166
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/slice.rs#L372-L379
fn copy_option<'tcx>(
    tcx: TyCtxt<'tcx>,
    ga: ty::GenericArgsRef<'tcx>,
    f: &mir::Operand<'tcx>,
) -> bool {
    let mir::Operand::Constant(f) = f else { return false };
    let mir::Const::Val(mir::ConstValue::ZeroSized, item) = f.const_ else { return false };
    let ty::FnDef(did, args) = *item.kind() else { return false };
    ga.len() == 3
        && ga[2].as_type() == Some(item)
        && args.len() == 1
        && args[0].as_type() == Some(tcx.types.u8)
        && core_or_alloc_def_path(tcx, did).as_deref() == Some("alloc::slice::<impl [T]>::to_vec")
        && tcx.is_mir_available(did)
        && matches!(ty::Instance::try_resolve(tcx, TypingEnv::fully_monomorphized(), did, args),
            Ok(Some(ty::Instance { def: ty::InstanceKind::Item(id), .. })) if id == did)
        && ty(tcx, ga.type_at(0)).is_ok_and(|t| t.is_shared_bytes())
        && ty(tcx, ga.type_at(1)).is_ok_and(|t| t.is_byte_vec())
}

/// "self.extend_trusted(iterator)" visits a mapped range in index
/// order. A vector uses "self.append_elements(iterator.as_slice() as _);"
/// and "iterator.forget_remaining_elements_and_dealloc();".
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/spec_extend.rs#L22-L39
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/mod.rs#L4056-L4077
pub(super) fn lower<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    term: &mir::TerminatorKind<'tcx>,
    in_cleanup: bool,
    mode: UnwindMode<'_>,
    instances: &mut Vec<ty::Instance<'tcx>>,
) -> Result<Option<RawTerminator>> {
    let mir::TerminatorKind::Call { func, args, destination, target: Some(exit), unwind, .. } =
        term
    else {
        return Ok(None);
    };
    if !enabled(tcx) || in_cleanup {
        return Ok(None);
    }
    let Some((did, ga, path)) = direct_core_call_callee(tcx, func) else { return Ok(None) };
    let dst_ty = destination.ty(&body.local_decls, tcx).ty;
    if let [arg] = args.as_ref()
        && let Some((via, input, f)) =
            consume(tcx, &path, ga, arg.node.ty(&body.local_decls, tcx), dst_ty)
    {
        let instance = ty::Instance::try_resolve(tcx, env, did, ga)
            .map_err(|e| format!("resolving {path}: {e:?}"))?;
        let Some(ty::Instance { def: ty::InstanceKind::Item(id), .. }) = instance else {
            return Err(format!("unexpected iterator method in {path}"));
        };
        if !tcx.is_mir_available(id)
            || if path == NEXT {
                core_def_path(tcx, id).as_deref()
                    != Some(
                        "<core::iter::adapters::map::Map<I, F> as core::iter::traits::iterator::Iterator>::next",
                    )
            } else {
                id != did
            }
        {
            return Err(format!("unexpected iterator implementation: {}", tcx.def_path_str(id)));
        }
        // Report the unsupported receiver at the collect site, before
        // the final IR check compares the resolved callback signature.
        if path == COLLECT
            && entry_map(tcx, ga.type_at(0)).is_some()
            && !matches!(*f.kind(), ty::Closure(_, args)
                if args.as_closure().kind_ty().to_opt_closure_kind() == Some(ty::ClosureKind::FnMut))
        {
            return Err("entry collection requires a mutable mapper receiver".into());
        }
        let tuple = ty::Ty::new_tup(tcx, &[input]);
        let callee = if matches!(via, ir::CallVia::PathCollect { .. }) {
            let ty::FnDef(did, _) = *f.kind() else { return Err("missing frame callback".into()) };
            super::LocalCallTarget::Def(did.expect_local())
        } else {
            resolve_callback(tcx, env, f, tuple, ty::ClosureKind::FnMut)?
        };
        return Ok(Some(RawTerminator::LocalCallVia {
            via,
            callee: super::callee_ref(instances, callee),
            args: vec![operand(tcx, env, &arg.node)?],
            dst: local(destination)?,
            target: Some(exit.as_u32()),
            unwind: unwind_action(*unwind, &path, mode)?,
        }));
    }
    let [a, b] = args.as_ref() else { return Ok(None) };
    let second = b.node.ty(&body.local_decls, tcx);
    let copy = path == "core::option::Option::<T>::map" && copy_option(tcx, ga, &b.node);
    let transfer = path == EXTEND
        && matches!(ty(tcx, second), Ok(ir::Ty::Vec { elem })
        if elem.is_spliced_child());
    let ring = path == EXTEND
        && matches!(ty(tcx, second), Ok(ir::Ty::Vec { elem })
        if elem.is_range_pair())
        && matches!(ty(tcx, a.node.ty(&body.local_decls, tcx)), Ok(ir::Ty::Ref {
            mutability: ir::Mutability::Mut, pointee }) if pointee.is_range_deque());
    if !copy && !ring && !transfer && !record_call(tcx, &body.local_decls, func, args, dst_ty) {
        return Ok(None);
    }
    let instance = ty::Instance::try_resolve(tcx, env, did, ga)
        .map_err(|e| format!("resolving {path}: {e:?}"))?;
    let Some(ty::Instance { def: ty::InstanceKind::Item(id), args: resolved }) = instance else {
        return Err(format!("unexpected sysroot instance for {path}"));
    };
    if !tcx.is_mir_available(id)
        || if path == EXTEND {
            core_or_alloc_def_path(tcx, id).as_deref()
                != Some(if ring { DEQUE_EXTEND } else { VEC_EXTEND })
        } else {
            id != did
        }
    {
        return Err(format!("unexpected sysroot impl for {path}"));
    }
    let dst = local(destination)?;
    let target = Some(exit.as_u32());
    let unwind = unwind_action(*unwind, &path, mode)?;
    let mut inputs = vec![operand(tcx, env, &a.node)?];
    if !copy {
        inputs.push(operand(tcx, env, &b.node)?);
    }
    if path == EXTEND {
        if resolved.len() != 3
            || !super::is_global_allocator(tcx, resolved.type_at(1))
            || resolved[2].as_type() != Some(second)
        {
            return Err(format!("unsupported extension arguments: {ga:?}"));
        }
        if let Some((_, f)) = range_map(tcx, second) {
            let tuple = ty::Ty::new_tup(tcx, &[tcx.types.usize]);
            let callee = resolve_callback(tcx, env, f, tuple, ty::ClosureKind::FnMut)?;
            return Ok(Some(RawTerminator::LocalCallVia {
                via: ir::CallVia::ExtendMap,
                callee: super::callee_ref(instances, callee),
                args: inputs,
                dst,
                target,
                unwind,
            }));
        }
    }
    let op = if copy {
        ir::CoreCallOp::OptionMapToVec
    } else if ring {
        ir::CoreCallOp::DequeExtend
    } else if transfer {
        ir::CoreCallOp::VecExtendMove
    } else {
        ir::CoreCallOp::SliceMap
    };
    Ok(Some(RawTerminator::Resolved(ir::Terminator::CoreCall {
        op,
        args: inputs,
        dst: ir::Place { local: dst, projection: vec![] },
        target,
        unwind,
    })))
}
