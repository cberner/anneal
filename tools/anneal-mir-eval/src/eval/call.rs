// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use super::*;

impl MachineState {
    // A direct call shares the same memory and fuel as its caller. Restrict
    // unwinding to Continue so a panic can propagate straight to the root.
    pub(super) fn call_v2(
        &mut self,
        program: &Program,
        body: &Body,
        terminator: &Terminator,
        config: &EvalConfig,
    ) -> Result<StepOutcome, FaultDetail> {
        let (def_id, sysroot_op, args, dst_local, dst_projection, target) = match terminator {
            Terminator::Call {
                callee,
                args,
                dst_local,
                dst_projection,
                target: Some(target),
                unwind: UnwindAction::Continue,
            } => (*callee as usize, None, args, dst_local, dst_projection, target),
            Terminator::SysrootCall {
                op,
                args,
                dst_local,
                dst_projection,
                target: Some(target),
                unwind: UnwindAction::Continue,
            } => (0, Some(*op), args, dst_local, dst_projection, target),
            _ => return Err(FaultDetail::unsupported("unsupported direct call continuation")),
        };
        let active = self.frames.len() - 1;
        let synthetic = sysroot_op.map(sysroot_num_body);
        let callee = synthetic
            .as_ref()
            .or_else(|| program.bodies.get(def_id))
            .ok_or_else(|| FaultDetail::unsupported("missing direct callee"))?;
        validate_body_entry(callee, config)?;
        let dst = body
            .local_tys
            .get(*dst_local as usize)
            .ok_or_else(|| FaultDetail::unsupported("invalid call destination"))?;
        if callee.is_unsafe
            || callee.target_feature > body.target_feature
            || program.has_local_panic_handler
            || self.frames.len() >= 256
            || !move_definitely_disjoint(args, *dst_local, dst_projection)
            || call_in_place_args_v2(&self.frames[active].locals, args)
            || local_is_indirect_v2(&self.frames[active].locals, *dst_local)
            || !callee.return_ty().is_some_and(|ret| ret.structural_eq(dst))
            || body.blocks.get(*target as usize).is_none_or(|bb| bb.cleanup)
        {
            return Err(FaultDetail::unsupported("unsupported Profile v2 direct call"));
        }
        let params =
            callee.param_tys().ok_or_else(|| FaultDetail::unsupported("bad call arity"))?;
        // Use the same pinned numeric frames as Profile v1. Their steps
        // count against evaluator fuel, unlike an atomic Lean contract.
        if sysroot_op.is_some() && !call_args_match_body(&body.local_tys, args, params) {
            return Err(FaultDetail::unsupported("invalid numeric sysroot arguments"));
        }
        let mut locals = self.frames[active].locals.clone();
        let mut moved_locals = self.moved_locals_per_frame[active].clone();
        let mut bytes = self.move_deinit_bytes.clone();
        let mut moved = MoveTracker { locals: &mut moved_locals, bytes: &mut bytes };
        let mut mem = self.mem.clone();
        let typed = eval_arg_operands_v2(
            &body.local_tys,
            &mut locals,
            &mut moved,
            &mut mem,
            args,
            config.endian,
        )?;
        match locals.get(*dst_local as usize) {
            None => return Err(FaultDetail::unsupported("missing call destination")),
            Some(LocalSlot::Dead) => {
                return Err(FaultDetail::undefined_classified(
                    UbClass::DeadLocalAccess,
                    "dead call destination",
                ));
            }
            Some(_) => {}
        }
        if typed.len() != params.len()
            || typed
                .iter()
                .zip(params)
                .any(|((ty, val), param)| !ty.structural_eq(param) || !check_val(val, param, true))
        {
            return Err(FaultDetail::unsupported("invalid direct call arguments"));
        }
        let values: Vec<_> = typed.into_iter().map(|(_, val)| val).collect();
        refs_valid_in_mem_list(&mem, config.endian, params, &values)?;
        if !spans_pairwise_disjoint(&ref_access_spans_list(params, &values)) {
            return Err(FaultDetail::undefined("overlapping mutable call arguments"));
        }
        self.frames[active].locals = locals;
        self.moved_locals_per_frame[active] = moved_locals;
        self.move_deinit_bytes = bytes;
        self.mem = mem;
        self.frames.push(FrameState {
            def_id,
            block_idx: 0,
            stmt_idx: 0,
            locals: init_locals(callee, &values),
            sysroot_op,
            return_to: Some(CallReturnTarget {
                block_idx: Some(*target as usize),
                dst_local: *dst_local,
                dst_projection: Vec::new(),
            }),
        });
        self.moved_locals_per_frame.push(BTreeSet::new());
        Ok(StepOutcome::Stepped { summary: format!("call({def_id})") })
    }

    pub(super) fn return_v2(
        &mut self,
        program: &Program,
        ty: &Ty,
        val: Val,
        endian: TargetEndian,
    ) -> Result<StepOutcome, FaultDetail> {
        let active = self.frames.len() - 1;
        let frame = &self.frames[active];
        let Some(CallReturnTarget { block_idx: Some(next), dst_local, dst_projection }) =
            &frame.return_to
        else {
            return Err(FaultDetail::unsupported("missing direct call continuation"));
        };
        let caller = &self.frames[active - 1];
        let dst = *dst_local as usize;
        if !dst_projection.is_empty()
            || !program
                .bodies
                .get(caller.def_id)
                .and_then(|b| b.local_tys.get(dst))
                .is_some_and(|t| t.structural_eq(ty))
            || !matches!(
                caller.locals.get(dst),
                Some(LocalSlot::Immediate { .. } | LocalSlot::PartialTuple { .. })
            )
            || !check_val(&val, ty, true)
        {
            return Err(FaultDetail::unsupported("invalid direct call return"));
        }
        let mut mem = self.mem.clone();
        let mut bytes = self.move_deinit_bytes.clone();
        for slot in &frame.locals {
            deallocate_local(&mut mem, &mut bytes, slot)?;
        }
        refs_valid_in_mem(&mem, endian, ty, &val)?;
        if !spans_pairwise_disjoint(&ref_access_spans(ty, &val)) {
            return Err(FaultDetail::undefined_classified(
                UbClass::OverlappingMutRefsReturned,
                "overlapping mutable return references",
            ));
        }
        let next = *next;
        self.moved_locals_per_frame[active - 1].remove(dst_local);
        self.frames.pop();
        self.moved_locals_per_frame.pop();
        self.mem = mem;
        self.move_deinit_bytes = bytes;
        let caller = &mut self.frames[active - 1];
        caller.locals[dst] = LocalSlot::Immediate { val: Some(val) };
        caller.block_idx = next;
        caller.stmt_idx = 0;
        Ok(StepOutcome::Stepped { summary: format!("return(->bb{next})") })
    }
}
