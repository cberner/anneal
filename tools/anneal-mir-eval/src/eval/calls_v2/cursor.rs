// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Abort-only cursor adapters in `Trusted.MirSemantics.Step.CallsTermV2`.
//! A suspended caller keeps its private state after the declared MIR locals.
//! The callback cannot name those slots. On return we remove them before
//! writing the destination or entering the next callback.

use alloc::{collections::BTreeSet, format, vec};

use super::{
    Body, CallSite, CallVia, Checked, EvalConfig, FaultDetail, LocalSlot, MachineState, MemPlace,
    Mutability, Program, ProjectionElem, StepOutcome, Ty, Val, check_args_match,
    check_held_together, check_val, layout_of_ty, load_indirect, signature, unsupported,
};
use crate::{
    eval::{
        MoveTracker, deallocate_local, eval_ref_rvalue_v2,
        options_v2::{borrow_payload, enum_val, variant_of},
        store_indirect_tracked,
    },
    ir::{IntTy, IntWidth, PanicStrategy, Place},
    memory::{entry_ownership_ok, owned_valid, refs_valid_in_mem_list},
    value::{
        PtrVal, empty_env, endpoint_payload, is_bound_key_ref, is_byte_vec, is_edit_env,
        is_edit_result, is_frame_cursor, is_leaf_run, is_path_element, is_run_env,
        is_storage_failure, mut_pointee, option_field, result_fields, shared_pointee,
    },
};

pub(in crate::eval) struct CursorCall<'a> {
    pub(super) via: &'a CallVia,
    pub(in crate::eval) callee: usize,
    pub(in crate::eval) site: CallSite<'a>,
}

fn mismatch() -> FaultDetail {
    unsupported("cursor adapter disagrees with its signature or continuation")
}

fn edit_signature(via: &CallVia, src: &Ty, env: &Ty, dst: &Ty, ret: &Ty, params: &[Ty]) -> bool {
    match (via, params) {
        (CallVia::BoundMap, [receiver, key]) => {
            empty_env(env)
                && shared_pointee(receiver).is_some_and(|t| t.structural_eq(env))
                && is_bound_key_ref(key)
                && endpoint_payload(src).is_some_and(|t| t.structural_eq(key))
                && is_byte_vec(ret)
                && endpoint_payload(dst).is_some_and(is_byte_vec)
        }
        (CallVia::ResultAndThen, [param, Ty::Unit]) => {
            is_edit_env(env)
                && env.structural_eq(param)
                && dst.structural_eq(ret)
                && is_edit_result(dst)
                && matches!((result_fields(src), result_fields(dst)),
                    (Some((Ty::Unit, e)), Some((_, out))) if e.structural_eq(out))
        }
        (CallVia::ResultInspectErr, [param, loan]) => {
            is_edit_env(env)
                && env.structural_eq(param)
                && *ret == Ty::Unit
                && src.structural_eq(dst)
                && matches!((result_fields(src), shared_pointee(loan)),
                    (Some((Ty::Bool, err)), Some(e)) if is_storage_failure(err) && e.structural_eq(err))
        }
        (CallVia::OptionInsertWith, [param]) => {
            is_run_env(env)
                && env.structural_eq(param)
                && is_leaf_run(ret)
                && mut_pointee(src).and_then(option_field).is_some_and(|t| t.structural_eq(ret))
                && mut_pointee(dst).is_some_and(|t| t.structural_eq(ret))
        }
        _ => false,
    }
}

/// Capture binds the function item. The allocation can be reused only
/// when element layouts agree in size and alignment and the lease has
/// the same nominal type. The field offsets can differ. As in
/// `pathInputV2`, check ownership of the source before accessing
/// individual destination fields in the conversion.
fn path_input<'a>(
    mapper: u32,
    src: &'a Ty,
    val: &Val,
    dst: &Ty,
    ret: &Ty,
    params: &[Ty],
) -> Checked<(&'a Ty, Val)> {
    let (Ty::Struct(map), Val::Tuple(fields), Ty::Vec { elem }, [item]) = (src, val, dst, params)
    else {
        return Err(mismatch());
    };
    let ([buf @ Ty::Vec { elem: from }, Ty::FnDef { id }], [v, Val::Unit]) =
        (map.fields.as_slice(), fields.as_slice())
    else {
        return Err(mismatch());
    };
    let (Ty::Struct(a), Ty::Struct(b)) = (&**from, &**elem) else { return Err(mismatch()) };
    if *id != mapper
        || !is_frame_cursor(src)
        || !is_path_element(elem)
        || !item.structural_eq(from)
        || !ret.structural_eq(elem)
        || a.fields != b.fields
        || a.layout.size == 0
        || a.layout.size != b.layout.size
        || a.layout.align_log2 != b.layout.align_log2
    {
        return Err(mismatch());
    }
    Ok((buf, v.clone()))
}

fn path_slot(vec: &Val, i: u64, ty: &Ty) -> Checked<Option<MemPlace>> {
    let Val::Vec { ptr, cap, len } = vec else { return Err(mismatch()) };
    let stride = layout_of_ty(ty, true).ok_or_else(mismatch)?.size;
    if len > cap || i > *len {
        return Err(FaultDetail::undefined("path iterator beyond its buffer"));
    }
    if i == *len {
        return Ok(None);
    }
    if ptr.offset_bytes != 0 {
        return Err(mismatch());
    }
    let alloc_id = ptr.alloc_id.ok_or_else(|| FaultDetail::undefined("missing path buffer"))?;
    let offset =
        i.checked_mul(stride).ok_or_else(|| FaultDetail::undefined("path slot overflow"))?;
    Ok(Some(MemPlace { alloc_id, offset }))
}

fn immediate(val: Val) -> LocalSlot {
    LocalSlot::Immediate { val: Some(val) }
}

impl CursorCall<'_> {
    fn finish(
        &self,
        state: &mut MachineState,
        caller: &Body,
        val: Val,
        config: &EvalConfig,
    ) -> Checked<StepOutcome> {
        let target = self.site.target.ok_or_else(mismatch)?;
        state.write_local_v2(&caller.local_tys, self.site.dst_local, val, config)?;
        Ok(state.jump(target, format!("cursor(->bb{target})")))
    }

    pub(super) fn start(
        &self,
        state: &mut MachineState,
        panic: PanicStrategy,
        caller: &Body,
        cb: &Body,
        dst: &Ty,
        config: &EvalConfig,
    ) -> Checked<StepOutcome> {
        // startSliceFoldV2 dispatches on the destination before the
        // adapter, while startEditV2 always takes two moves.
        let shape = match self.via {
            CallVia::PathCollect { .. } => {
                self.site.args.len() == 1 && matches!(dst, Ty::Vec { .. } | Ty::Int(IntTy::USIZE))
            }
            _ => self.site.args.len() == 2,
        };
        if panic != PanicStrategy::Abort
            || !shape
            || !self.site.args.iter().all(|arg| matches!(arg.as_place(), Some((_, [], true))))
        {
            return Err(mismatch());
        }
        let args = state.take_operands_v2(caller, self.site, config)?;
        let (ret, params) = signature(cb)?;
        if let CallVia::PathCollect { mapper, identity } = self.via {
            let [(src, v)] = args.as_slice() else { return Err(mismatch()) };
            // The usize fold arm checks the operand and destination
            // before it rejects a non-counting adapter.
            if *dst == Ty::Int(IntTy::USIZE) {
                super::check_live_destination(&state.active_frame().locals, self.site.dst_local)?;
                if !check_val(v, src, true) {
                    return Err(FaultDetail::undefined("invalid fold cursor"));
                }
                // This branch maps failed checks to undefined even when
                // validation follows references inside the operand.
                refs_valid_in_mem_list(
                    &state.mem,
                    config.endian,
                    core::slice::from_ref(src),
                    core::slice::from_ref(v),
                )?;
                return Err(mismatch());
            }
            if identity.is_empty() || *identity != cb.identity {
                return Err(mismatch());
            }
            let (buf, vec) = path_input(*mapper, src, v, dst, ret, params)?;
            owned_valid(&state.mem, config.endian, true, buf, &vec)?;
            super::check_live_destination(&state.active_frame().locals, self.site.dst_local)?;
            return self.advance(state, caller, cb, vec, 0, config);
        }

        let [(src, v), (env, f)]: [_; 2] = args.try_into().map_err(|_| mismatch())?;
        if !edit_signature(self.via, &src, &env, dst, ret, params)
            || state.active_frame().locals.len() != caller.local_tys.len()
        {
            return Err(mismatch());
        }
        let tys = [src, env];
        let vals = [v, f];
        if !check_args_match(&vals, &tys, true)
            || !entry_ownership_ok(&state.mem, config.endian, &tys, &vals)
        {
            return Err(FaultDetail::undefined("invalid cursor receiver or callback environment"));
        }
        // startEditV2 checks editArgsValidV2 before selecting the branch.
        // Invalid loans are undefined here even for a nested receiver.
        check_held_together(&state.mem, config.endian, &tys, &vals, |_, err| err)?;
        super::check_live_destination(&state.active_frame().locals, self.site.dst_local)?;
        let [src, env] = tys;
        let [v, f] = vals;
        let mut inner = vec![(env, f)];
        match self.via {
            CallVia::BoundMap => match variant_of(&v)? {
                (2, []) => return self.finish(state, caller, v, config),
                (i @ (0 | 1), [key]) => {
                    // The closure's shared receiver is a ZST aligned to one.
                    inner[0] = (
                        params[0].clone(),
                        Val::Ptr(PtrVal {
                            alloc_id: None,
                            offset_bytes: 1,
                            width: IntWidth::Isize,
                        }),
                    );
                    inner.push((params[1].clone(), key.clone()));
                    state.active_frame().locals.push(immediate(Val::Bool(i == 1)));
                }
                _ => return Err(mismatch()),
            },
            CallVia::ResultAndThen => match variant_of(&v)? {
                (0, [Val::Unit]) => inner.push((Ty::Unit, Val::Unit)),
                (1, [_]) => return self.finish(state, caller, v, config),
                _ => return Err(mismatch()),
            },
            CallVia::ResultInspectErr => match variant_of(&v)? {
                (0, [_]) => return self.finish(state, caller, v, config),
                (1, [_]) => {
                    // Use the ordinary MIR projection and promotion rules.
                    // The result slot must live until the observer returns.
                    let loan = &params[1];
                    let err = shared_pointee(loan).ok_or_else(mismatch)?;
                    let field = Place {
                        local: 0,
                        projection: vec![
                            ProjectionElem::Downcast { variant_idx: 1 },
                            ProjectionElem::Field { field_idx: 0, ty: err.clone() },
                        ],
                    };
                    let mut saved = [immediate(v)];
                    let mut moved = MoveTracker {
                        locals: &mut BTreeSet::new(),
                        bytes: &mut state.move_deinit_bytes,
                    };
                    let arg = eval_ref_rvalue_v2(
                        core::slice::from_ref(&src),
                        &mut saved,
                        &mut moved,
                        &mut state.mem,
                        loan,
                        Mutability::Shared,
                        &field,
                        config.endian,
                    )?;
                    state.active_frame().locals.extend(saved);
                    inner.push((loan.clone(), arg));
                }
                _ => return Err(mismatch()),
            },
            CallVia::OptionInsertWith => {
                let ty = mut_pointee(&src).ok_or_else(mismatch)?;
                if let Some(loan) =
                    borrow_payload(&state.mem, config.endian, Mutability::Mut, ty, ret, &v)?
                {
                    return self.finish(state, caller, loan, config);
                }
                state.active_frame().locals.push(immediate(v));
            }
            _ => return Err(mismatch()),
        }
        state.enter_callee_v2(self.callee, cb, inner, self.site, config)
    }

    /// The prefix before i holds outputs. No callback can access the
    /// vector header while the same buffer also holds unconverted inputs.
    fn advance(
        &self,
        state: &mut MachineState,
        caller: &Body,
        cb: &Body,
        vec: Val,
        i: u64,
        config: &EvalConfig,
    ) -> Checked<StepOutcome> {
        let (_, [item]) = signature(cb)? else { return Err(mismatch()) };
        if state.active_frame().locals.len() != caller.local_tys.len() {
            return Err(mismatch());
        }
        let Some(slot) = path_slot(&vec, i, item)? else {
            return self.finish(state, caller, vec, config);
        };
        let value = load_indirect(&state.mem, config.endian, item, slot, true)?
            .ok_or_else(|| FaultDetail::undefined("uninitialized path element"))?;
        state.active_frame().locals.extend([immediate(vec), immediate(Val::usize_val(i))]);
        state.enter_callee_v2(self.callee, cb, vec![(item.clone(), value)], self.site, config)
    }

    pub(in crate::eval) fn resume(
        &self,
        state: &mut MachineState,
        program: &Program,
        caller: &Body,
        value: Val,
        config: &EvalConfig,
    ) -> Checked<StepOutcome> {
        let cb = program.bodies.get(self.callee).ok_or_else(mismatch)?;
        let (ret, _) = signature(cb)?;
        let dst = caller.local_tys.get(self.site.dst_local as usize).ok_or_else(mismatch)?;
        let locals = &mut state.active_frame().locals;
        if locals.len() < caller.local_tys.len() || program.panic != PanicStrategy::Abort {
            return Err(mismatch());
        }
        let saved = locals.split_off(caller.local_tys.len());
        let result = match (self.via, saved.as_slice()) {
            (CallVia::BoundMap, [LocalSlot::Immediate { val: Some(Val::Bool(upper)) }])
                if is_byte_vec(ret) && endpoint_payload(dst).is_some_and(is_byte_vec) =>
            {
                enum_val(usize::from(*upper), vec![value])
            }
            (CallVia::ResultAndThen, []) if ret.structural_eq(dst) => value,
            (CallVia::ResultInspectErr, [slot @ LocalSlot::Indirect { place }])
                if value == Val::Unit =>
            {
                let original = load_indirect(&state.mem, config.endian, dst, *place, true)?
                    .ok_or_else(|| FaultDetail::undefined("uninitialized inspected result"))?;
                deallocate_local(&mut state.mem, &mut state.move_deinit_bytes, slot)?;
                original
            }
            (
                CallVia::OptionInsertWith,
                [LocalSlot::Immediate { val: Some(p @ Val::Ptr(ptr)) }],
            ) => {
                let [arg, _] = self.site.args else { return Err(mismatch()) };
                let Some((id, [], true)) = arg.as_place() else { return Err(mismatch()) };
                let ty =
                    caller.local_tys.get(id as usize).and_then(mut_pointee).ok_or_else(mismatch)?;
                if !mut_pointee(dst).is_some_and(|t| t.structural_eq(ret)) {
                    return Err(mismatch());
                }
                let slot = crate::eval::heap_v2::place(*ptr, 0)?;
                let (_, mut moved, mem) = state.active_parts();
                store_indirect_tracked(
                    mem,
                    &mut moved,
                    config.endian,
                    ty,
                    slot,
                    &enum_val(1, vec![value]),
                    true,
                )?;
                borrow_payload(mem, config.endian, Mutability::Mut, ty, ret, p)?
                    .ok_or_else(mismatch)?
            }
            (
                CallVia::PathCollect { identity, .. },
                [
                    LocalSlot::Immediate { val: Some(vec) },
                    LocalSlot::Immediate { val: Some(pos @ Val::Scalar(i)) },
                ],
            ) if !identity.is_empty()
                && *identity == cb.identity
                && check_val(pos, &Ty::Int(IntTy::USIZE), true) =>
            {
                let i = i.bits as u64;
                let slot = path_slot(vec, i, ret)?.ok_or_else(mismatch)?;
                let (_, mut moved, mem) = state.active_parts();
                store_indirect_tracked(mem, &mut moved, config.endian, ret, slot, &value, true)?;
                return self.advance(state, caller, cb, vec.clone(), i + 1, config);
            }
            _ => return Err(mismatch()),
        };
        self.finish(state, caller, result, config)
    }
}
