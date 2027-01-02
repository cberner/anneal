// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Callbacks on private iterators use ordinary call frames. Until a
//! callback returns, extra locals on its caller carry the cursor,
//! partial result and any address-taken temporary. The caller stays at
//! its call terminator throughout, as in CallsTermV2.

use alloc::{format, vec, vec::Vec};

use super::{CallSite, Checked, callee_body, check_held_together, signature, unsupported};
use crate::{
    eval::{
        CoreCallValue, EvalConfig, LocalSlot, MachineState, StepOutcome, admission_v2,
        deallocate_local,
        heap_v2::{exec_heap_op_v2, place},
        slices_v2::{check_payload_valid, exec_slice_op_v2, load_receiver, take_front},
        store_indirect_tracked,
        vec_ops_v2::panic_owning,
    },
    ir::{
        Body, CallVia, CoreCallOp, IntTy, IntWidth, Mutability, Operand, PanicStrategy, Program,
        Terminator, Ty,
    },
    memory::{
        MemPlace, free_buffer, layout_of_ty, load_indirect, ptr_add_in_mem, refs_valid_in_mem,
        store_indirect, values_disjoint,
    },
    value::{
        FaultDetail, PtrVal, Val, check_val, empty_env, is_bound_cursor, is_branch_env,
        is_buffer_cursor, is_child_chain, is_child_view, is_entry_map, is_index_cursor,
        is_integer_record, is_pair_map, is_prefix_cursor, is_range_map, is_slice_iterator_state,
        is_spliced_child, is_stored_pair,
    },
};

pub(super) struct Adapter<'a> {
    pub(super) body: &'a Body,
    pub(super) site: CallSite<'a>,
    pub(super) callee: usize,
    pub(super) callback: &'a Body,
    pub(super) dst_ty: &'a Ty,
}

fn mismatch() -> FaultDetail {
    unsupported("iterator or callback has an unsupported signature")
}

fn immediate(val: Val) -> LocalSlot {
    LocalSlot::Immediate { val: Some(val) }
}

fn ptr(mp: MemPlace) -> Val {
    Val::Ptr(PtrVal {
        alloc_id: Some(mp.alloc_id),
        offset_bytes: mp.offset,
        width: IntWidth::Isize,
    })
}

fn empty_receiver(env: &Ty, param: &Ty) -> Checked<Val> {
    if !empty_env(env) {
        return Err(mismatch());
    }
    match param {
        Ty::Ref { pointee, .. } if pointee.structural_eq(env) => {
            Ok(Val::Ptr(PtrVal { alloc_id: None, offset_bytes: 1, width: IntWidth::Isize }))
        }
        _ if param.structural_eq(env) => Ok(Val::Tuple(vec![])),
        _ => Err(mismatch()),
    }
}

fn word(v: &Val) -> Checked<u64> {
    match v {
        Val::Scalar(s) if check_val(v, &Ty::Int(IntTy::USIZE), true) => {
            Ok(s.truncated_bits() as u64)
        }
        _ => Err(mismatch()),
    }
}

fn temporary(
    st: &mut MachineState,
    config: &EvalConfig,
    ty: &Ty,
    value: &Val,
) -> Checked<MemPlace> {
    let layout = layout_of_ty(ty, true).ok_or_else(mismatch)?;
    let slot = st.mem.try_allocate_stack(layout)?;
    store_indirect(&mut st.mem, config.endian, ty, slot, value, true)?;
    Ok(slot)
}

impl MachineState {
    pub(in crate::eval) fn resume_iterator_v2(
        &mut self,
        program: &Program,
        body: &Body,
        term: &Terminator,
        ret: Val,
        config: &EvalConfig,
    ) -> Checked<StepOutcome> {
        let Terminator::CallVia { via, callee, args, dst_local, dst_projection, target, unwind } =
            term
        else {
            return Err(mismatch());
        };
        let site = CallSite {
            args,
            dst_local: *dst_local,
            dst_projection,
            target: *target,
            unwind: *unwind,
        };
        let dst_ty = body.local_tys.get(*dst_local as usize).ok_or_else(mismatch)?;
        let callee = *callee as usize;
        let callback = callee_body(program, callee)?;
        let call = Adapter { body, site, callee, callback, dst_ty };
        let slots = &mut self.frames.last_mut().ok_or_else(mismatch)?.locals;
        if slots.len() < body.local_tys.len() {
            return Err(mismatch());
        }
        let saved = slots.split_off(body.local_tys.len());
        let src = || call.src_ty(0);
        match (via, ret, saved.as_slice()) {
            (CallVia::WindowsAll, Val::Bool(keep), [LocalSlot::Immediate { val: Some(p) }]) => {
                call.windows(self, config, src()?, p, keep)
            }
            (
                CallVia::CollectMap,
                value,
                [
                    LocalSlot::Immediate { val: Some(cursor) },
                    LocalSlot::Immediate { val: Some(vec) },
                    LocalSlot::Indirect { place },
                ],
            ) => call.collect(self, config, cursor, vec.clone(), *place, Some(value)),
            (
                CallVia::ExtendMap,
                value,
                [
                    LocalSlot::Immediate { val: Some(p) },
                    LocalSlot::Immediate { val: Some(range) },
                    LocalSlot::Indirect { place },
                ],
            ) => call.extend(program, self, config, (p, range), *place, Some(value)),
            (
                CallVia::MappedSum,
                value,
                [
                    LocalSlot::Immediate { val: Some(cursor) },
                    LocalSlot::Immediate { val: Some(i) },
                    LocalSlot::Immediate { val: Some(total) },
                    tmp @ LocalSlot::Indirect { place },
                ],
            ) => {
                let (next, overflow) = word(total)?.overflowing_add(word(&value)?);
                if overflow && program.overflow_checks {
                    deallocate_local(&mut self.mem, &mut self.move_deinit_bytes, tmp)?;
                    return self.eval_unwind_panic_v2(
                        program,
                        body,
                        site.unwind,
                        "iterator sum overflow",
                    );
                }
                let i = word(i)?.checked_add(1).ok_or_else(mismatch)?;
                call.mapped_sum(self, config, cursor, *place, i, next)
            }
            (
                CallVia::PrefixCount,
                Val::Bool(keep),
                [
                    LocalSlot::Immediate { val: Some(cursor) },
                    LocalSlot::Immediate { val: Some(i) },
                    tmp @ LocalSlot::Indirect { .. },
                ],
            ) => {
                deallocate_local(&mut self.mem, &mut self.move_deinit_bytes, tmp)?;
                let index = word(i)?.checked_add(u64::from(keep)).ok_or_else(mismatch)?;
                call.prefix(self, config, src()?, cursor, index, keep)
            }
            _ => Err(mismatch()),
        }
    }
}

impl Adapter<'_> {
    fn src_ty(&self, idx: usize) -> Checked<&Ty> {
        let Some((src, [], true)) = self.site.args.get(idx).and_then(Operand::as_place) else {
            return Err(mismatch());
        };
        self.body.local_tys.get(src as usize).ok_or_else(mismatch)
    }

    fn finish(&self, st: &mut MachineState, config: &EvalConfig, out: Val) -> Checked<StepOutcome> {
        let target = self.site.target.ok_or_else(mismatch)?;
        st.write_local_v2(&self.body.local_tys, self.site.dst_local, out, config)?;
        Ok(st.jump(target, format!("iterator(->bb{target})")))
    }

    fn invoke(
        &self,
        st: &mut MachineState,
        config: &EvalConfig,
        args: Vec<(Ty, Val)>,
        saved: impl IntoIterator<Item = LocalSlot>,
    ) -> Checked<StepOutcome> {
        let locals = &mut st.frames.last_mut().ok_or_else(mismatch)?.locals;
        if locals.len() != self.body.local_tys.len() {
            return Err(mismatch());
        }
        locals.extend(saved);
        st.enter_callee_v2(self.callee, self.callback, args, self.site, config)
    }

    pub(super) fn start(
        &self,
        st: &mut MachineState,
        program: &Program,
        via: &CallVia,
        config: &EvalConfig,
    ) -> Checked<StepOutcome> {
        if program.panic != PanicStrategy::Abort || !self.site.dst_projection.is_empty() {
            return Err(mismatch());
        }
        self.src_ty(0)?;
        let args = st.call_args_v2(self.body, self.site, config)?;
        match (via, args.as_slice(), self.dst_ty) {
            (CallVia::WindowsAll, [(ty, p), (env, Val::Tuple(fs))], Ty::Bool) if fs.is_empty() => {
                let (_, params) = signature(self.callback)?;
                empty_receiver(env, params.first().ok_or_else(mismatch)?)?;
                self.windows(st, config, ty, p, true)
            }
            (CallVia::CollectMap, [(ty, v)], Ty::Vec { elem }) => {
                self.start_collect(program, st, config, ty, v, elem)
            }
            (
                CallVia::ExtendMap,
                [(_, p @ Val::Ptr(_)), (ty @ Ty::Struct(s), Val::Tuple(fs))],
                Ty::Unit,
            ) if is_range_map(ty) => {
                self.src_ty(1)?;
                let [range @ Val::Range { .. }, f] = fs.as_slice() else { return Err(mismatch()) };
                let env = &s.fields[1];
                if !matches!(signature(self.callback)?, (_, [Ty::Ref{pointee,..},_] )
                    if pointee.structural_eq(env))
                    || !check_val(f, env, true)
                {
                    return Err(mismatch());
                }
                let slot = temporary(st, config, env, f)?;
                self.extend(program, st, config, (p, range), slot, None)
            }
            (CallVia::ChainNext { inserted }, [(recv, p)], Ty::Option { .. }) => {
                let at = *inserted as usize;
                self.chain_next(st, config, at, callee_body(program, at)?, recv, p)
            }
            (CallVia::MapNext, [(recv, p)], Ty::Option { elem }) if elem.is_usize() => {
                self.map_next(st, config, recv, p)
            }
            (
                CallVia::MappedSum,
                [(ty @ Ty::Struct(s), v @ Val::Tuple(vs))],
                Ty::Int(IntTy::USIZE),
            ) => {
                if !check_val(v, ty, true) {
                    return Err(FaultDetail::undefined("invalid map cursor"));
                }
                refs_valid_in_mem(&st.mem, config.endian, ty, v)?;
                let env = s.fields.last().ok_or_else(mismatch)?;
                let slot = temporary(st, config, env, vs.last().ok_or_else(mismatch)?)?;
                self.mapped_sum(st, config, v, slot, 0, 0)
            }
            (CallVia::PrefixCount, [(ty, v)], Ty::Int(IntTy::USIZE)) => {
                if !check_val(v, ty, true) {
                    return Err(FaultDetail::undefined("invalid prefix cursor"));
                }
                refs_valid_in_mem(&st.mem, config.endian, ty, v)?;
                self.prefix(st, config, ty, v, 0, true)
            }
            _ => Err(mismatch()),
        }
    }

    /// Keep the mutable vector and the mapper's private slot apart.
    /// Reserve the full range before the first callback. On a return,
    /// append its value before asking the mapper for the next one.
    fn extend(
        &self,
        program: &Program,
        st: &mut MachineState,
        config: &EvalConfig,
        (p, remaining): (&Val, &Val),
        slot: MemPlace,
        value: Option<Val>,
    ) -> Checked<StepOutcome> {
        let (elem, [param @ Ty::Ref { pointee: env, .. }, index]) = signature(self.callback)?
        else {
            return Err(mismatch());
        };
        let recv = self.src_ty(0)?;
        let Ty::Ref { mutability: Mutability::Mut, pointee } = recv else { return Err(mismatch()) };
        let Val::Range { start, end } = *remaining else { return Err(mismatch()) };
        if !matches!(pointee.as_ref(), Ty::Vec { elem: ty } if ty.structural_eq(elem))
            || !is_branch_env(env)
            || !index.is_usize()
            || !is_spliced_child(elem)
            || slot.offset != 0
        {
            return Err(mismatch());
        }
        let (op, arg) = match value {
            Some(v) => {
                if !values_disjoint(
                    &st.mem,
                    config.endian,
                    &[recv.clone(), elem.clone()],
                    &[p.clone(), v.clone()],
                ) {
                    return Err(FaultDetail::undefined("extended element overlaps vector"));
                }
                (CoreCallOp::VecPush, (elem.clone(), v))
            }
            None => {
                check_held_together(
                    &st.mem,
                    config.endian,
                    &[recv.clone(), param.clone()],
                    &[p.clone(), ptr(slot)],
                    crate::memory::values_fault,
                )?;
                (CoreCallOp::VecReserve, (index.clone(), Val::usize_val(end.saturating_sub(start))))
            }
        };
        let (_, mut moved, mem) = st.active_parts();
        let args = [(recv.clone(), p.clone()), arg];
        let tmp = LocalSlot::Indirect { place: slot };
        match exec_heap_op_v2(mem, &mut moved, &op, &args, &Ty::Unit, config.endian)? {
            CoreCallValue::Returned(Val::Unit) => {}
            CoreCallValue::Panicked(reason) if matches!(op, CoreCallOp::VecReserve) => {
                deallocate_local(&mut st.mem, &mut st.move_deinit_bytes, &tmp)?;
                return st.eval_unwind_panic_v2(program, self.body, self.site.unwind, reason);
            }
            _ => return Err(mismatch()),
        }
        if start >= end {
            deallocate_local(&mut st.mem, &mut st.move_deinit_bytes, &tmp)?;
            return self.finish(st, config, Val::Unit);
        }
        self.invoke(
            st,
            config,
            vec![(param.clone(), ptr(slot)), (index.clone(), Val::usize_val(start))],
            [immediate(p.clone()), immediate(Val::range(start + 1, end)), tmp],
        )
    }

    fn start_collect(
        &self,
        program: &Program,
        st: &mut MachineState,
        config: &EvalConfig,
        ty: &Ty,
        cursor: &Val,
        elem: &Ty,
    ) -> Checked<StepOutcome> {
        let (ret, [Ty::Ref { mutability, pointee: env }, item]) = signature(self.callback)? else {
            return Err(mismatch());
        };
        let (Ty::Struct(s), Val::Tuple(fields)) = (ty, cursor) else { return Err(mismatch()) };
        let closure = fields.last().ok_or_else(mismatch)?;
        if !s.fields.last().is_some_and(|f| env.structural_eq(f)) || !check_val(closure, env, true)
        {
            return Err(mismatch());
        }
        let n = match fields.as_slice() {
            [Val::Range { start, end }, _]
                if is_range_map(ty)
                    && is_integer_record(elem)
                    && ret.structural_eq(elem)
                    && item.is_usize() =>
            {
                end.saturating_sub(*start)
            }
            [Val::Vec { len, .. }, Val::Tuple(fs)]
                if is_bound_cursor(ty)
                    && fs.is_empty()
                    && matches!(&s.fields[0], Ty::Vec{elem:src} if item.structural_eq(src))
                    && is_spliced_child(elem)
                    && ret.structural_eq(elem)
                    && layout_of_ty(elem, true)
                        .is_some_and(|l| l.size == 64 && l.align_log2 == 4) =>
            {
                *len
            }
            [Val::SlicePtr { len: a, .. }, Val::SlicePtr { len: b, .. }, _]
                if is_entry_map(ty)
                    && *mutability == Mutability::Mut
                    && is_stored_pair(elem)
                    && matches!((ret,elem), (Ty::Tuple{fields}, Ty::Struct(t)) if fields == &t.fields)
                    && matches!((&s.fields[0],item),
                    (Ty::Ref {pointee:src,..}, Ty::Ref {mutability:Mutability::Shared,pointee})
                    if matches!(src.as_ref(),Ty::Slice {elem} if elem.structural_eq(pointee))) =>
            {
                let Some(count) = a.checked_add(*b) else {
                    return st.eval_unwind_panic_v2(
                        program,
                        self.body,
                        self.site.unwind,
                        "collection capacity overflow",
                    );
                };
                count
            }
            _ => return Err(mismatch()),
        };
        let op = CoreCallOp::VecWithCapacity { elem: elem.clone() };
        let (_, mut moved, mem) = st.active_parts();
        let args = [(Ty::Int(IntTy::USIZE), Val::usize_val(n))];
        let vec = match exec_heap_op_v2(mem, &mut moved, &op, &args, self.dst_ty, config.endian)? {
            CoreCallValue::Panicked(reason) => {
                // The panic drops the iterator (`panicOwningV2`).
                panic_owning(config.endian, ty, cursor, reason)?;
                return st.eval_unwind_panic_v2(
                    program,
                    self.body,
                    self.site.unwind,
                    "collection capacity overflow",
                );
            }
            CoreCallValue::Returned(v) => v,
        };
        let slot = temporary(st, config, env, closure)?;
        self.collect(st, config, cursor, vec, slot, None)
    }

    /// The destination is private until all elements are initialized.
    /// Its length doubles as the position in the original source.
    fn collect(
        &self,
        st: &mut MachineState,
        config: &EvalConfig,
        cursor: &Val,
        mut vec: Val,
        slot: MemPlace,
        value: Option<Val>,
    ) -> Checked<StepOutcome> {
        let (Ty::Vec { elem }, Val::Vec { ptr: p, cap, len }, Val::Tuple(fields)) =
            (self.dst_ty, &mut vec, cursor)
        else {
            return Err(mismatch());
        };
        let (_, [param, item]) = signature(self.callback)? else { return Err(mismatch()) };
        if let Some(v) = value {
            if *len >= *cap || !check_val(&v, elem, true) {
                return Err(mismatch());
            }
            let stride = layout_of_ty(elem, true).ok_or_else(mismatch)?.size;
            let dst = place(*p, len.checked_mul(stride).ok_or_else(mismatch)?)?;
            let (_, mut moved, mem) = st.active_parts();
            store_indirect_tracked(mem, &mut moved, config.endian, elem, dst, &v, true)?;
            *len += 1;
        }
        let tmp = LocalSlot::Indirect { place: slot };
        if *len == *cap {
            deallocate_local(&mut st.mem, &mut st.move_deinit_bytes, &tmp)?;
            if let [Val::Vec { ptr, cap, .. }, _] = fields.as_slice()
                && *cap != 0
            {
                // All elements moved. Retire only the source allocation.
                free_buffer(&mut st.mem, *ptr)?;
            }
            return self.finish(st, config, vec);
        }
        let i = *len;
        let arg = match fields.as_slice() {
            [Val::Range { start, end }, _] if i < end.saturating_sub(*start) => {
                Val::usize_val(start + i)
            }
            [Val::SlicePtr { ptr: a, len: n }, Val::SlicePtr { ptr: b, len: k }, _] => {
                let (base, index) = if i < *n {
                    (*a, i)
                } else if i - *n < *k {
                    (*b, i - *n)
                } else {
                    return Err(mismatch());
                };
                Val::Ptr(ptr_add_in_mem(&st.mem, 32, base, index)?)
            }
            [Val::Vec { ptr: base, len: n, .. }, _] if i < *n && base.offset_bytes == 0 => {
                let mp = place(*base, i.checked_mul(40).ok_or_else(mismatch)?)?;
                load_indirect(&st.mem, config.endian, item, mp, true)?
                    .ok_or_else(|| FaultDetail::undefined("uninitialized collection source"))?
            }
            _ => return Err(mismatch()),
        };
        self.invoke(
            st,
            config,
            vec![(param.clone(), ptr(slot)), (item.clone(), arg)],
            [immediate(cursor.clone()), immediate(vec), tmp],
        )
    }

    fn mapped_sum(
        &self,
        st: &mut MachineState,
        config: &EvalConfig,
        cursor: &Val,
        slot: MemPlace,
        i: u64,
        total: u64,
    ) -> Checked<StepOutcome> {
        let ty = self.src_ty(0)?;
        let (Ty::Struct(s), Val::Tuple(vs)) = (ty, cursor) else { return Err(mismatch()) };
        let (Ty::Int(IntTy::USIZE), [param, item]) = signature(self.callback)? else {
            return Err(mismatch());
        };
        let (Some(Ty::Ref { mutability: Mutability::Shared, pointee }), Some(env)) =
            (s.fields.first(), s.fields.last())
        else {
            return Err(mismatch());
        };
        let Ty::Slice { elem } = pointee.as_ref() else { return Err(mismatch()) };
        if !matches!(param, Ty::Ref {mutability: Mutability::Mut, pointee} if pointee.structural_eq(env))
            || !matches!(item, Ty::Ref {mutability: Mutability::Shared, pointee} if pointee.structural_eq(elem))
            || slot.offset != 0
        {
            return Err(mismatch());
        }
        let (base, bound) = match vs.as_slice() {
            [Val::SlicePtr { ptr, len }, _]
                if is_pair_map(ty)
                    || (is_index_cursor(ty) && admission_v2::mapper_locals(self.callback)) =>
            {
                (*ptr, *len)
            }
            [Val::SlicePtr { ptr, len }, limit, _] if is_buffer_cursor(ty) => {
                (*ptr, (*len).min(word(limit)?))
            }
            _ => return Err(mismatch()),
        };
        if i > bound {
            return Err(mismatch());
        }
        let tmp = LocalSlot::Indirect { place: slot };
        if i == bound {
            deallocate_local(&mut st.mem, &mut st.move_deinit_bytes, &tmp)?;
            return self.finish(st, config, Val::usize_val(total));
        }
        let size = layout_of_ty(elem, true).ok_or_else(mismatch)?.size;
        let p = ptr_add_in_mem(&st.mem, size, base, i)?;
        self.invoke(
            st,
            config,
            vec![(param.clone(), ptr(slot)), (item.clone(), Val::Ptr(p))],
            [
                immediate(cursor.clone()),
                immediate(Val::usize_val(i)),
                immediate(Val::usize_val(total)),
                tmp,
            ],
        )
    }

    /// Consume at most one item from the three fused maps. Store the
    /// new cursor before entering the selected body, including for the
    /// first element of the replacement slice.
    fn chain_next(
        &self,
        st: &mut MachineState,
        config: &EvalConfig,
        inserted: usize,
        other: &Body,
        recv: &Ty,
        p: &Val,
    ) -> Checked<StepOutcome> {
        let (Ty::Ref { mutability: Mutability::Mut, pointee: ty }, Ty::Option { elem }) =
            (recv, self.dst_ty)
        else {
            return Err(mismatch());
        };
        let Ty::Struct(s) = ty.as_ref() else { return Err(mismatch()) };
        let [_, env, view @ Ty::Ref { pointee, .. }, mid, _, _] = s.fields.as_slice() else {
            return Err(mismatch());
        };
        let Ty::Slice { elem: record } = pointee.as_ref() else { return Err(mismatch()) };
        let (keep_ty, [keep_env, index]) = signature(self.callback)? else {
            return Err(mismatch());
        };
        let (insert_ty, [param, item]) = signature(other)? else { return Err(mismatch()) };
        if !is_child_chain(ty, true)
            || !is_child_view(elem)
            || !keep_ty.structural_eq(elem)
            || !insert_ty.structural_eq(elem)
            || !index.is_usize()
            || !keep_env.structural_eq(env)
            || !matches!(item, Ty::Ref { mutability: Mutability::Shared, pointee }
                if pointee.structural_eq(record))
        {
            return Err(mismatch());
        }
        let receiver = empty_receiver(mid, param)?;
        let (_, mut moved, mem) = st.active_parts();
        let (place, mut v) = load_receiver(mem, &moved, config.endian, Mutability::Mut, ty, p)?;
        check_payload_valid(mem, config.endian, ty, &v)?;
        let Val::Tuple(fields) = &mut v else { return Err(mismatch()) };
        let [
            Val::Range { start: i, end: a },
            left,
            data,
            Val::Tuple(fs),
            Val::Range { start: j, end: b },
            right,
        ] = fields.as_mut_slice()
        else {
            return Err(mismatch());
        };
        if !fs.is_empty() {
            return Err(mismatch());
        }
        let keep = |f: &Val, i: &mut u64| {
            let value = Val::usize_val(*i);
            *i += 1;
            (self.callee, self.callback, vec![(env.clone(), f.clone()), (index.clone(), value)])
        };
        let (callee, callback, args) = if *i < *a {
            keep(left, i)
        } else if let Some((head, tail)) = take_front(mem, view, data, 1)? {
            *data = tail;
            (inserted, other, vec![(param.clone(), receiver), (item.clone(), Val::Ptr(head))])
        } else if *j < *b {
            keep(right, j)
        } else {
            return self.finish(st, config, Val::OptionVal(None));
        };
        store_indirect_tracked(mem, &mut moved, config.endian, ty, place, &v, true)?;
        st.enter_callee_v2(callee, callback, args, self.site, config)
    }

    fn map_next(
        &self,
        st: &mut MachineState,
        config: &EvalConfig,
        recv: &Ty,
        p: &Val,
    ) -> Checked<StepOutcome> {
        let Ty::Ref { mutability: Mutability::Mut, pointee: ty } = recv else {
            return Err(mismatch());
        };
        let Ty::Struct(s) = ty.as_ref() else { return Err(mismatch()) };
        let (Ty::Int(IntTy::USIZE), [param, item]) = signature(self.callback)? else {
            return Err(mismatch());
        };
        if !is_pair_map(ty) {
            return Err(mismatch());
        }
        let [view @ Ty::Ref { pointee, .. }, env] = s.fields.as_slice() else {
            return Err(mismatch());
        };
        let Ty::Slice { elem } = pointee.as_ref() else { return Err(mismatch()) };
        if !matches!(item, Ty::Ref {mutability: Mutability::Shared, pointee} if pointee.structural_eq(elem))
        {
            return Err(mismatch());
        }
        let receiver = empty_receiver(env, param)?;
        let (_, mut moved, mem) = st.active_parts();
        let (place, val) = load_receiver(mem, &moved, config.endian, Mutability::Mut, ty, p)?;
        check_held_together(
            mem,
            config.endian,
            &[recv.clone(), ty.as_ref().clone()],
            &[p.clone(), val.clone()],
            crate::memory::values_fault,
        )?;
        let Val::Tuple(fields) = &val else { return Err(mismatch()) };
        let [data, Val::Tuple(fs)] = fields.as_slice() else { return Err(mismatch()) };
        if !fs.is_empty() {
            return Err(mismatch());
        }
        let Some((head, tail)) = take_front(mem, view, data, 1)? else {
            return self.finish(st, config, Val::OptionVal(None));
        };
        let next = Val::Tuple(vec![tail, Val::Tuple(vec![])]);
        store_indirect_tracked(mem, &mut moved, config.endian, ty, place, &next, true)?;
        self.invoke(st, config, vec![(param.clone(), receiver), (item.clone(), Val::Ptr(head))], [])
    }

    fn windows(
        &self,
        st: &mut MachineState,
        config: &EvalConfig,
        ty: &Ty,
        p: &Val,
        keep: bool,
    ) -> Checked<StepOutcome> {
        let (Ty::Ref { mutability: Mutability::Mut, pointee }, Val::Ptr(_)) = (ty, p) else {
            return Err(mismatch());
        };
        let Ty::Struct(s) = pointee.as_ref() else { return Err(mismatch()) };
        let [input, Ty::NonZero(IntTy::USIZE)] = s.fields.as_slice() else {
            return Err(mismatch());
        };
        let (Ty::Bool, [param @ Ty::Ref { pointee: env, .. }, item]) = signature(self.callback)?
        else {
            return Err(mismatch());
        };
        if !is_slice_iterator_state(pointee)
            || !item.structural_eq(input)
            || s.layout.size != 24
            || s.layout.align_log2 != 3
            || s.layout.field_offsets != [0, 16]
        {
            return Err(mismatch());
        }
        let receiver = empty_receiver(env, param)?;
        if !keep {
            return self.finish(st, config, Val::Bool(false));
        }
        let (_, mut moved, mem) = st.active_parts();
        let option = Ty::Option { elem: item.clone().into() };
        let CoreCallValue::Returned(Val::OptionVal(next)) = exec_slice_op_v2(
            mem,
            &mut moved,
            &CoreCallOp::SliceNext,
            &[(ty.clone(), p.clone())],
            &option,
            config.endian,
        )?
        else {
            return Err(mismatch());
        };
        let Some(window) = next else { return self.finish(st, config, Val::Bool(true)) };
        self.invoke(
            st,
            config,
            vec![(param.clone(), receiver), (item.clone(), *window)],
            [immediate(p.clone())],
        )
    }

    fn prefix(
        &self,
        st: &mut MachineState,
        config: &EvalConfig,
        ty: &Ty,
        cursor: &Val,
        i: u64,
        keep: bool,
    ) -> Checked<StepOutcome> {
        let (Ty::Struct(s), Val::Tuple(fields)) = (ty, cursor) else { return Err(mismatch()) };
        let [Val::SlicePtr { ptr: a, len: n }, Val::SlicePtr { ptr: b, len: k }, Val::Tuple(fs)] =
            fields.as_slice()
        else {
            return Err(mismatch());
        };
        let bound = (*n).min(*k);
        if !is_prefix_cursor(ty)
            || !admission_v2::prefix_callback(self.callback)
            || !fs.is_empty()
            || i > bound
        {
            return Err(mismatch());
        }
        let (_, [param, loan @ Ty::Ref { pointee: pair, .. }]) = signature(self.callback)? else {
            return Err(mismatch());
        };
        let receiver = empty_receiver(&s.fields[2], param)?;
        if !keep || i == bound {
            return self.finish(st, config, Val::usize_val(i));
        }
        let left = ptr_add_in_mem(&st.mem, 1, *a, i)?;
        let right = ptr_add_in_mem(&st.mem, 1, *b, i)?;
        let value = Val::Tuple(vec![Val::Ptr(left), Val::Ptr(right)]);
        let place = temporary(st, config, pair, &value)?;
        self.invoke(
            st,
            config,
            vec![(param.clone(), receiver), (loan.clone(), ptr(place))],
            [
                immediate(cursor.clone()),
                immediate(Val::usize_val(i)),
                LocalSlot::Indirect { place },
            ],
        )
    }
}
