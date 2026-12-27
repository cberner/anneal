// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Static dispatch for a private, forward-only Chain of Maps. Both
//! ranges use the same immutable closure. The middle iterator reads
//! replacement records and calls a second, empty closure.

use rustc_middle::{
    mir,
    ty::{TyCtxt, TypingEnv},
};
use rustc_span::Spanned;

use super::{
    RawTerminator, Result, UnwindMode, core_def_path, direct_core_call_callee, local, operand, ty,
    unwind_action,
};
use crate::{
    extract::closures::{closure_identity, closure_target, resolve_callback},
    ir,
};

const MAP: &str = "core::iter::traits::iterator::Iterator::map";
const CHAIN: &str = "core::iter::traits::iterator::Iterator::chain";
const NEXT: &str = "core::iter::traits::iterator::Iterator::next";
const INTO: &str = "core::iter::traits::collect::IntoIterator::into_iter";
const MAP_TY: &str = "core::iter::adapters::map::Map";
const CHAIN_TY: &str = "core::iter::adapters::chain::Chain";

type T<'tcx> = ty::Ty<'tcx>;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Piece<'tcx> {
    Kept { range: T<'tcx>, f: T<'tcx> },
    Inserted { e: T<'tcx>, f: T<'tcx> },
}

fn parts<'tcx>(tcx: TyCtxt<'tcx>, raw: T<'tcx>, path: &str) -> Option<(T<'tcx>, T<'tcx>)> {
    let ty::Adt(def, args) = *raw.kind() else { return None };
    if args.len() != 2 || core_def_path(tcx, def.did()).as_deref() != Some(path) {
        return None;
    }
    Some((args[0].as_type()?, args[1].as_type()?))
}

fn piece<'tcx>(tcx: TyCtxt<'tcx>, t: T<'tcx>) -> Option<Piece<'tcx>> {
    let (it, map) = parts(tcx, t, MAP_TY)?;
    if let ty::Ref(_, f, rustc_ast::Mutability::Not) = *map.kind() {
        let ty::Closure(_, c) = *f.kind() else { return None };
        return (ty(tcx, it).is_ok_and(|t| t.is_half_open_usize_range())
            && super::branch_mapper(tcx, f)
            && c.as_closure().kind_ty().to_opt_closure_kind() == Some(ty::ClosureKind::Fn)
            && closure_target(tcx, f).is_ok())
        .then_some(Piece::Kept { range: it, f });
    }
    let ty::Adt(def, args) = *it.kind() else { return None };
    if core_def_path(tcx, def.did()).as_deref() != Some("core::slice::iter::Iter") {
        return None;
    }
    let e = args.types().next()?;
    let ty::Closure(_, c) = *map.kind() else { return None };
    let c = c.as_closure();
    let input = ty::Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, e);
    let sig = tcx.instantiate_bound_regions_with_erased(c.sig());
    (ty(tcx, e).is_ok_and(|t| t.is_page_bound())
        && c.upvar_tys().is_empty()
        && sig.inputs() == [ty::Ty::new_tup(tcx, &[input])]
        && closure_target(tcx, map).is_ok()
        && matches!(
            c.kind_ty().to_opt_closure_kind(),
            Some(ty::ClosureKind::Fn | ty::ClosureKind::FnMut)
        ))
    .then_some(Piece::Inserted { e, f: map })
}

/// Check the exact, non-recursive shape before constructing any local.
fn pieces<'tcx>(tcx: TyCtxt<'tcx>, t: T<'tcx>) -> Option<Vec<Piece<'tcx>>> {
    if !super::records::enabled(tcx) {
        return None;
    }
    if let Some(p) = piece(tcx, t) {
        return Some(vec![p]);
    }
    let (a, b) = parts(tcx, t, CHAIN_TY)?;
    let (left, middle, right) = if let Some((x, y)) = parts(tcx, a, CHAIN_TY) {
        (x, y, Some(piece(tcx, b)?))
    } else {
        (a, b, None)
    };
    let first @ Piece::Kept { .. } = piece(tcx, left)? else { return None };
    let second @ Piece::Inserted { .. } = piece(tcx, middle)? else { return None };
    if right.is_some_and(|r| r != first) {
        return None;
    }
    let mut out = vec![first, second];
    out.extend(right);
    Some(out)
}

pub(in crate::extract) fn is_chain_local<'tcx>(tcx: TyCtxt<'tcx>, raw: T<'tcx>) -> bool {
    match *raw.kind() {
        ty::Ref(_, t, rustc_ast::Mutability::Mut) => pieces(tcx, t).is_some_and(|ps| ps.len() == 3),
        _ => pieces(tcx, raw).is_some(),
    }
}

/// Both active ranges and the slice are fused, forward iterators. An
/// exhausted field represents a cleared Option. No caller may inspect
/// fields, take the address of a component, or drive the chain backward.
/// "a: Option<A>," "b: Option<B>," and "Chain { a: Some(a), b: Some(b) }".
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/adapters/chain.rs#L23-L42
pub(super) fn local_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: T<'tcx>,
    borrow: bool,
) -> Result<Option<ir::Ty>> {
    let Some(ps) = pieces(tcx, t) else { return Ok(None) };
    if borrow && ps.len() != 3 {
        return Ok(None);
    }
    let mut fields = Vec::new();
    let mut offsets = Vec::new();
    let mut size = 0;
    let mut key = String::from("anneal:iterator:chain:v1:");
    for p in ps {
        offsets.extend([size, size + 16]);
        let (name, f) = match p {
            Piece::Kept { range, f } => {
                fields.push(ty(tcx, range)?);
                fields.push(ir::Ty::Ref {
                    mutability: ir::Mutability::Shared,
                    pointee: Box::new(ty(tcx, f)?),
                });
                size += 24;
                ("range", f)
            }
            Piece::Inserted { e, f } => {
                let elem = Box::new(ty(tcx, e)?);
                fields.push(ir::Ty::Ref {
                    mutability: ir::Mutability::Shared,
                    pointee: Box::new(ir::Ty::Slice { elem }),
                });
                fields.push(ty(tcx, f)?);
                size += 16;
                ("slice", f)
            }
        };
        let id = closure_identity(tcx, f)?;
        key.push_str(&format!("{name}:{}:{id}", id.len()));
    }
    let layout = tcx
        .layout_of(TypingEnv::fully_monomorphized().as_query_input(t))
        .map_err(|e| format!("cannot determine chain layout: {e}"))?;
    let actual = layout.size.bytes() as usize;
    let expected = if size == 64 { 72 } else { size };
    if actual != expected || layout.align.abi.bytes() != 8 {
        return Err(format!("unsupported iterator layout {actual} for {size} bytes"));
    }
    let out = ir::Ty::Struct(ir::StructTy::try_new_synthetic_ptr_or_ref_tb(
        key, actual, 3, offsets, fields,
    )?);
    Ok(Some(if borrow {
        ir::Ty::Ref { mutability: ir::Mutability::Mut, pointee: Box::new(out) }
    } else {
        out
    }))
}

pub(in crate::extract) fn chain_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    decls: &mir::LocalDecls<'tcx>,
    func: &mir::Operand<'tcx>,
    args: &[Spanned<mir::Operand<'tcx>>],
    dst: T<'tcx>,
) -> bool {
    let Some((_, ga, path)) = direct_core_call_callee(tcx, func) else { return false };
    let Some(t) = ga.first().and_then(|a| a.as_type()) else { return false };
    match (path.as_str(), args) {
        (MAP | CHAIN, [a, b]) => {
            let it = a.node.ty(decls, tcx);
            let f = b.node.ty(decls, tcx);
            let kind = if path == MAP { MAP_TY } else { CHAIN_TY };
            t == it
                && ga.len() == (if path == MAP { 3 } else { 2 })
                && ga.last().and_then(|a| a.as_type()) == Some(f)
                && parts(tcx, dst, kind) == Some((it, f))
                && pieces(tcx, dst).is_some()
        }
        (INTO | NEXT, [a]) if ga.len() == 1 && pieces(tcx, t).is_some_and(|p| p.len() == 3) => {
            let src = a.node.ty(decls, tcx);
            if path == INTO {
                src == t && dst == t
            } else {
                matches!(*src.kind(), ty::Ref(_, pt, rustc_ast::Mutability::Mut) if pt == t)
            }
        }
        _ => false,
    }
}

/// Check the selected default and both call targets. The reference
/// impl of FnMut forwards to Fn via "(**self).call(args)". Range
/// borrows use that path. The slice's empty closure is called by FnMut.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/function.rs#L268-L276
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/traits/iterator.rs#L510-L516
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
    if in_cleanup
        || !chain_call(
            tcx,
            &body.local_decls,
            func,
            args,
            destination.ty(&body.local_decls, tcx).ty,
        )
    {
        return Ok(None);
    }
    let (did, ga, path) = direct_core_call_callee(tcx, func).ok_or("missing chain method")?;
    let instance = ty::Instance::try_resolve(tcx, env, did, ga)
        .map_err(|e| format!("resolving {path}: {e:?}"))?;
    let Some(ty::Instance { def: ty::InstanceKind::Item(id), .. }) = instance else {
        return Err(format!("unexpected iterator method in {path}"));
    };
    let target_path = core_def_path(tcx, id);
    if !tcx.is_mir_available(id)
        || match path.as_str() {
            MAP | CHAIN => id != did,
            NEXT => {
                target_path.as_deref()
                    != Some(
                        "<core::iter::adapters::chain::Chain<A, B> as core::iter::traits::iterator::Iterator>::next",
                    )
            }
            INTO => {
                target_path.as_deref()
                    != Some("<I as core::iter::traits::collect::IntoIterator>::into_iter")
            }
            _ => true,
        }
    {
        return Err(format!("unexpected chain implementation: {target_path:?}"));
    }
    let args = args.iter().map(|a| operand(tcx, env, &a.node)).collect::<Result<Vec<_>>>()?;
    let dst = local(destination)?;
    let target = Some(exit.as_u32());
    let unwind = unwind_action(*unwind, &path, mode)?;
    if path == NEXT {
        let parts = pieces(tcx, ga.type_at(0)).ok_or("expected a private chain")?;
        let [Piece::Kept { f, .. }, Piece::Inserted { e, f: g }, _] = parts.as_slice() else {
            return Err("expected three maps".into());
        };
        let element = ty::Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, *e);
        let kept = resolve_callback(
            tcx,
            env,
            *f,
            ty::Ty::new_tup(tcx, &[tcx.types.usize]),
            ty::ClosureKind::Fn,
        )?;
        let inserted = resolve_callback(
            tcx,
            env,
            *g,
            ty::Ty::new_tup(tcx, &[element]),
            ty::ClosureKind::FnMut,
        )?;
        return Ok(Some(RawTerminator::LocalChainNext {
            kept: super::callee_ref(instances, kept),
            inserted: super::callee_ref(instances, inserted),
            args,
            dst,
            target,
            unwind,
        }));
    }
    let op = match path.as_str() {
        MAP => ir::CoreCallOp::SliceMap,
        CHAIN => ir::CoreCallOp::IterChain,
        INTO => ir::CoreCallOp::SliceIntoIter,
        _ => return Err("unexpected chain operation".into()),
    };
    Ok(Some(RawTerminator::Resolved(ir::Terminator::CoreCall {
        op,
        args,
        dst: ir::Place { local: dst, projection: vec![] },
        target,
        unwind,
    })))
}
