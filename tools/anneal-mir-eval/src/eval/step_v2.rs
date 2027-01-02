// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Profile v2 statements, terminators, calls, returns, and unwinding,
//! mirroring `Trusted.MirSemantics.Step.CallsTermV2` and `evalStatementV2`.
//!
//! A step mutates the machine in place. [`MachineState::step_v2`] restores the
//! state from before the step unless the step completes, so a trace that ends
//! in a fault, an abort, or a terminal value still shows the machine as it was
//! when that statement or terminator began.

use alloc::{collections::BTreeSet, format, string::String, sync::Arc};

use super::{
    CallReturnTarget, CoreCallValue, EvalConfig, FrameState, LocalSlot, MachineState, MoveTracker,
    MoveView, ReadSlotVal, StepOutcome, TerminalOut, assign_fault_v2, call_args_match_body,
    calls_v2::{CallResult, CallSite, call_result, free_unfinished_box},
    check_assign_copy_hazard_v2, core_call_operands_admitted_v2, deallocate_local,
    drops_v2::drop_place_v2,
    enums_v2::set_discriminant_v2,
    eval_arg_operands_v2, eval_operand_to_slot_v2, eval_primitive_operand_v2, eval_rvalue_v2,
    eval_switch_target, exec_core_call_op, exec_ptr_copy_nonoverlapping, has_escaping_rodata_ptr,
    live_uninit_slot, load_indirect, move_definitely_disjoint, place_mention_fault_v2,
    place_static_ty_v2, read_place_v2, resolve_place_dest_v2, sysroot_num_bin_op, sysroot_num_body,
    uninit_class, validate_panic_abort_args, write_place_dest_v2,
};
use crate::{
    ir::{
        AssertKind, BinOp, Block, Body, CoreCallOp, IntTy, IntWidth, Mutability, Operand,
        PanicStrategy, Program, ProjectionElem, Statement, SysrootNumOp, Terminator, Ty,
        UnwindAction,
    },
    memory::{
        Held, MemoryState, layout_of_ty, refs_stay_in_caller_mem, refs_valid_in_mem,
        values_disjoint,
    },
    ops::eval_bin_op,
    value::{FaultDetail, UbClass, Val},
};

/// Whether `unwind` may appear on a call under `panic`, matching
/// `Trusted.MirSemantics.callUnwindAllowedV2`.
pub(super) const fn call_unwind_allowed_v2(panic: PanicStrategy, unwind: UnwindAction) -> bool {
    !matches!((panic, unwind), (PanicStrategy::Abort, UnwindAction::Cleanup { .. }))
}

/// Whether a failing `Assert` with `msg` panics rather than being unmodeled,
/// matching `Trusted.MirSemantics.assertMsgMayPanicV2`.
fn check_assert_may_panic(msg: AssertKind, overflow_checks: bool) -> Result<(), FaultDetail> {
    match msg {
        AssertKind::BoundsCheck
        | AssertKind::Overflow { op: BinOp::Div | BinOp::Rem }
        | AssertKind::DivByZero
        | AssertKind::RemByZero => Ok(()),
        AssertKind::Overflow {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl | BinOp::Shr,
        }
        | AssertKind::OverflowNeg => {
            if overflow_checks {
                Ok(())
            } else {
                Err(FaultDetail::unsupported(format!(
                    "optional overflow Assert ({msg:?}) requires overflow_checks=true"
                )))
            }
        }
        AssertKind::MisalignedPtrDeref | AssertKind::NullPtrDeref => Err(FaultDetail::unsupported(
            format!("pointer-dereference assert panic ({msg:?}) is unsupported in Profile v2"),
        )),
        other => Err(FaultDetail::unsupported(format!(
            "panicking Assert ({other:?}) is unsupported in Profile v2"
        ))),
    }
}

impl MachineState {
    /// Locals, move tracking, and memory of the active frame.
    pub(super) fn active_parts(&mut self) -> (&mut [LocalSlot], MoveTracker<'_>, &mut MemoryState) {
        let idx = self.frames.len() - 1;
        (
            &mut self.frames[idx].locals,
            MoveTracker {
                locals: &mut self.moved_locals_per_frame[idx],
                bytes: &mut self.move_deinit_bytes,
            },
            &mut self.mem,
        )
    }

    pub(super) fn active_frame(&mut self) -> &mut FrameState {
        let idx = self.frames.len() - 1;
        &mut self.frames[idx]
    }

    pub(super) fn jump(&mut self, block: u32, summary: String) -> StepOutcome {
        let frame = self.active_frame();
        frame.block_idx = block as usize;
        frame.stmt_idx = 0;
        StepOutcome::Stepped { summary }
    }

    /// Execute one transition of `Trusted.MirSemantics.evalStepV2`.
    pub(super) fn step_v2(&mut self, program: &Program, config: &EvalConfig) -> StepOutcome {
        self.ensure_moved_tracking();
        let Some(frame) = self.frames.last() else {
            return StepOutcome::Fault(FaultDetail::unsupported("empty call stack"));
        };
        let (def_id, block_idx, stmt_idx) = (frame.def_id, frame.block_idx, frame.stmt_idx);
        let Some(body) = program.bodies.get(def_id) else {
            return StepOutcome::Fault(FaultDetail::unsupported("frame def_id out of bounds"));
        };
        let Some(bb) = body.blocks.get(block_idx) else {
            return StepOutcome::Fault(FaultDetail::unsupported("basic block index out of bounds"));
        };
        self.step_count += 1;
        let frame_idx = self.frames.len() - 1;
        let old_locals = self.frames[frame_idx].locals.clone();
        let old_moved = self.moved_locals_per_frame[frame_idx].clone();
        let old_move_bytes = Arc::clone(&self.move_deinit_bytes);
        self.mem.begin_step();
        let outcome = if let Some(stmt) = bb.statements.get(stmt_idx) {
            self.eval_statement_v2(body, stmt, config, &old_locals)
        } else if stmt_idx == bb.statements.len() {
            self.eval_terminator_v2(program, body, bb, config)
        } else {
            Err(FaultDetail::unsupported("statement index out of bounds"))
        };
        let outcome = outcome.unwrap_or_else(StepOutcome::Fault);
        if matches!(outcome, StepOutcome::Stepped { .. }) {
            self.mem.commit_step();
        } else {
            self.mem.roll_back();
            self.frames[frame_idx].locals = old_locals;
            self.moved_locals_per_frame[frame_idx] = old_moved;
            self.move_deinit_bytes = old_move_bytes;
        }
        outcome
    }

    fn eval_statement_v2(
        &mut self,
        body: &Body,
        stmt: &Statement,
        config: &EvalConfig,
        old_locals: &[LocalSlot],
    ) -> Result<StepOutcome, FaultDetail> {
        let tys = body.local_tys.as_slice();
        let endian = config.endian;
        let summary: String = match stmt {
            Statement::Nop => "nop".into(),
            Statement::PlaceMention { local, projection } => {
                self.mention_place_v2(body, *local, projection, config)?;
                format!("place_mention(_{local})")
            }
            Statement::PlaceMentionPlace { place } => {
                self.mention_place_v2(body, place.local, &place.projection, config)?;
                format!("place_mention(_{})", place.local)
            }
            Statement::StorageLive { local } => {
                let idx = *local as usize;
                let local_ty = tys.get(idx).ok_or_else(|| {
                    FaultDetail::unsupported("StorageLive local out of bounds in body")
                })?;
                self.replace_slot_v2(*local, live_uninit_slot(local_ty))?;
                format!("storage_live(_{local})")
            }
            Statement::StorageDead { local } => {
                if *local == 0 {
                    return Err(FaultDetail::unsupported(
                        "StorageDead on return place _0 is unsupported",
                    ));
                }
                self.replace_slot_v2(*local, LocalSlot::Dead)?;
                format!("storage_dead(_{local})")
            }
            stmt if stmt.as_assign().is_some() => {
                let (local, projection, value) = stmt.as_assign().expect("checked is_some");
                let dst_ty = place_static_ty_v2(tys, local, projection).ok_or_else(|| {
                    FaultDetail::unsupported(
                        "assignment destination place has no Profile v2 static type",
                    )
                })?;
                let (locals, mut moved, mem) = self.active_parts();
                // `evalStatementV2` resolves the destination before it
                // evaluates the rvalue.
                let dest = resolve_place_dest_v2(
                    tys,
                    locals,
                    moved.as_view(),
                    mem,
                    local,
                    projection,
                    &dst_ty,
                    endian,
                )?;
                // The copy-hazard check looks at the state from before the
                // assignment, but the assignment's own faults come first.
                let hazard = check_assign_copy_hazard_v2(
                    tys, old_locals, mem, &dest, &dst_ty, value, endian,
                );
                let val = eval_rvalue_v2(tys, locals, &mut moved, mem, &dst_ty, value, endian)
                    .map_err(|fault| {
                        assign_fault_v2(tys, locals, &mut moved, mem, &dst_ty, value, endian, fault)
                    })?;
                write_place_dest_v2(locals, &mut moved, mem, &dest, &dst_ty, val, endian)?;
                hazard?;
                if projection.is_empty() {
                    format!("assign(_{local})")
                } else {
                    format!("assign_place(*_{local})")
                }
            }
            Statement::IntrinsicAssume { cond } => {
                let (locals, mut moved, mem) = self.active_parts();
                match eval_operand_to_slot_v2(tys, locals, &mut moved, mem, cond, endian)? {
                    (Ty::Bool, ReadSlotVal::Init(Val::Bool(true))) => "assume".into(),
                    (Ty::Bool, ReadSlotVal::Init(Val::Bool(false))) => {
                        return Err(FaultDetail::undefined("intrinsic assume of `false`"));
                    }
                    (Ty::Bool, ReadSlotVal::Uninit(class)) => {
                        return Err(FaultDetail::undefined_classified(
                            class,
                            "intrinsic assume of an uninitialized condition",
                        ));
                    }
                    _ => {
                        return Err(FaultDetail::unsupported("intrinsic assume needs a `bool`"));
                    }
                }
            }
            Statement::IntrinsicCopyNonoverlapping { elem, src, dst, count } => {
                let operands = [src.clone(), dst.clone(), count.clone()];
                let (locals, mut moved, mem) = self.active_parts();
                let args = eval_arg_operands_v2(tys, locals, &mut moved, mem, &operands, endian)?;
                let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
                let [
                    (Ty::RawPtr { mutability: Mutability::Shared, pointee: src_pt }, Val::Ptr(s)),
                    (Ty::RawPtr { mutability: Mutability::Mut, pointee: dst_pt }, Val::Ptr(d)),
                    (count_ty, Val::Scalar(n)),
                ] = args.as_slice()
                else {
                    return Err(FaultDetail::unsupported(
                        "intrinsic copy_nonoverlapping operand types are not modeled",
                    ));
                };
                if !src_pt.structural_eq(elem)
                    || !dst_pt.structural_eq(elem)
                    || !count_ty.structural_eq(&usize_ty)
                {
                    return Err(FaultDetail::unsupported(
                        "intrinsic copy_nonoverlapping operand types disagree",
                    ));
                }
                exec_ptr_copy_nonoverlapping(mem, &mut moved, elem, *s, *d, n.bits as u64)?;
                "copy_nonoverlapping".into()
            }
            Statement::SetDiscriminant { place, variant_idx } => {
                let (locals, mut moved, mem) = self.active_parts();
                set_discriminant_v2(tys, locals, &mut moved, mem, place, *variant_idx, endian)?;
                format!("set_discriminant(_{}, {variant_idx})", place.local)
            }
            _ => return Err(FaultDetail::unsupported("unmodeled MIR statement")),
        };
        self.active_frame().stmt_idx += 1;
        Ok(StepOutcome::Stepped { summary })
    }

    /// `evalStatementV2`'s `placeMention`: read the place and drop the value.
    /// If it cannot be read, that alone is not undefined behavior.
    fn mention_place_v2(
        &mut self,
        body: &Body,
        local: u32,
        projection: &[ProjectionElem],
        config: &EvalConfig,
    ) -> Result<(), FaultDetail> {
        let (locals, mut moved, mem) = self.active_parts();
        let (ty, _) = read_place_v2(
            &body.local_tys,
            locals,
            &mut moved,
            mem,
            false,
            local,
            projection,
            config.endian,
        )
        .map_err(|fault| {
            let place = (local, projection);
            let tys = &body.local_tys;
            place_mention_fault_v2(tys, locals, moved.as_view(), mem, place, config.endian, fault)
        })?;
        if matches!(projection.first(), Some(ProjectionElem::Deref))
            && layout_of_ty(&ty, true).is_none_or(|lay| lay.size == 0)
        {
            return Err(FaultDetail::unsupported(
                "PlaceMention of a zero-sized dereference is unsupported",
            ));
        }
        Ok(())
    }

    /// Overwrite the slot of `local`, retiring its stack allocation.
    fn replace_slot_v2(&mut self, local: u32, new: LocalSlot) -> Result<(), FaultDetail> {
        let (locals, moved, mem) = self.active_parts();
        let slot = locals
            .get_mut(local as usize)
            .ok_or_else(|| FaultDetail::unsupported("storage annotation local out of bounds"))?;
        let old = core::mem::replace(slot, new);
        moved.locals.remove(&local);
        deallocate_local(mem, moved.bytes, &old)
    }

    fn eval_terminator_v2(
        &mut self,
        program: &Program,
        body: &Body,
        bb: &Block,
        config: &EvalConfig,
    ) -> Result<StepOutcome, FaultDetail> {
        let tys = body.local_tys.as_slice();
        let endian = config.endian;
        match &bb.terminator {
            Terminator::Goto { block } => Ok(self.jump(*block, format!("goto(bb{block})"))),
            Terminator::Ret => {
                if bb.cleanup {
                    return Err(FaultDetail::unsupported(
                        "Return from cleanup block is unsupported",
                    ));
                }
                let ret_ty = tys
                    .first()
                    .ok_or_else(|| FaultDetail::unsupported("body missing return local _0 type"))?;
                let ret_val = self.read_return_local_v2(ret_ty, config)?;
                if self.frames.len() == 1 {
                    self.return_from_root_v2(ret_ty, ret_val, config)
                } else {
                    self.return_to_caller_v2(program, ret_ty, ret_val, config)
                }
            }
            Terminator::Unreachable => Err(FaultDetail::undefined_classified(
                UbClass::UnreachableExecuted,
                "executed Unreachable terminator",
            )),
            Terminator::SwitchInt { operand, targets, otherwise } => {
                let (locals, mut moved, mem) = self.active_parts();
                let discr =
                    eval_primitive_operand_v2(tys, locals, &mut moved, mem, operand, endian)?;
                let target = eval_switch_target(&discr, *otherwise, targets)?;
                Ok(self.jump(target, format!("switch_int(->bb{target})")))
            }
            Terminator::Assert { cond, expected, msg, target, unwind } => {
                let (locals, mut moved, mem) = self.active_parts();
                let Val::Bool(actual) =
                    eval_primitive_operand_v2(tys, locals, &mut moved, mem, cond, endian)?
                else {
                    return Err(FaultDetail::unsupported("Assert condition must be bool"));
                };
                if actual == *expected {
                    return Ok(self.jump(*target, format!("assert_ok(->bb{target})")));
                }
                check_assert_may_panic(*msg, program.overflow_checks)?;
                self.eval_unwind_panic_v2(
                    program,
                    body,
                    *unwind,
                    &format!("panicking Assert ({msg:?})"),
                )
            }
            Terminator::CoreCall { op, args, dst, target: Some(target), unwind } => {
                if !dst.projection.is_empty() {
                    return Err(FaultDetail::unsupported(
                        "CoreCall destination must be an unprojected local",
                    ));
                }
                let (locals, mut moved, mem) = self.active_parts();
                if !core_call_operands_admitted_v2(locals, op, args, dst) {
                    return Err(FaultDetail::unsupported(
                        "CoreCall operands or destination fail Profile v2 admission \
                         (overlapping move/dst or indirect in-place/destination local)",
                    ));
                }
                let dst_ty = tys.get(dst.local as usize).ok_or_else(|| {
                    FaultDetail::unsupported("CoreCall destination local out of bounds")
                })?;
                let typed_args = eval_arg_operands_v2(tys, locals, &mut moved, mem, args, endian)?;
                check_live_destination(locals, dst.local)?;
                let result =
                    exec_core_call_op(mem, &mut moved, body, op, &typed_args, dst_ty, config)?;
                let val = match result {
                    CoreCallValue::Returned(v) => v,
                    CoreCallValue::Panicked(reason) => {
                        return self.eval_unwind_panic_v2(program, body, *unwind, reason);
                    }
                };
                self.write_local_v2(tys, dst.local, val, config)?;
                Ok(self.jump(*target, format!("core_call({op:?}->bb{target})")))
            }
            Terminator::CoreCall {
                op: CoreCallOp::PanicAbort,
                args,
                dst,
                target: None,
                unwind,
            } => {
                // The `.coreCall .panicAbort args dst none unwind` arm of
                // `evalTerminatorV2`: a live `!` destination, then
                // `validatePanicAbortArgs`, then `evalCorePanicAbort`.
                if !dst.projection.is_empty() {
                    return Err(FaultDetail::unsupported(
                        "panicAbort destination must be an unprojected local",
                    ));
                }
                let dst_idx = dst.local as usize;
                let (locals, mut moved, mem) = self.active_parts();
                if !matches!(
                    (tys.get(dst_idx), locals.get(dst_idx)),
                    (
                        Some(Ty::Never),
                        Some(LocalSlot::Immediate { .. } | LocalSlot::Indirect { .. })
                    )
                ) {
                    return Err(FaultDetail::unsupported(
                        "panicAbort destination must be a live `!` local",
                    ));
                }
                let typed_args = eval_arg_operands_v2(tys, locals, &mut moved, mem, args, endian)?;
                validate_panic_abort_args(mem, &typed_args, endian)?;
                self.eval_unwind_panic_v2(program, body, *unwind, "panicAbort")
            }
            Terminator::UnwindResume => {
                if !bb.cleanup {
                    return Err(FaultDetail::unsupported(
                        "UnwindResume in non-cleanup block is unsupported",
                    ));
                }
                if program.has_local_panic_handler {
                    return Err(FaultDetail::unsupported(
                        "UnwindResume with a crate-local #[panic_handler] is unsupported",
                    ));
                }
                if program.panic != PanicStrategy::Unwind {
                    return Err(FaultDetail::unsupported("UnwindResume requires -Cpanic=unwind"));
                }
                self.leave_frame_unwinding_v2(program)
            }
            Terminator::Call { callee, args, dst_local, dst_projection, target, unwind }
            | Terminator::CallNe {
                eq_callee: callee,
                args,
                dst_local,
                dst_projection,
                target,
                unwind,
            } => {
                let site = CallSite {
                    args,
                    dst_local: *dst_local,
                    dst_projection,
                    target: *target,
                    unwind: *unwind,
                };
                self.eval_call_v2(program, body, *callee as usize, site, config)
            }
            Terminator::CallVia {
                via,
                callee,
                args,
                dst_local,
                dst_projection,
                target,
                unwind,
            } => {
                let site = CallSite {
                    args,
                    dst_local: *dst_local,
                    dst_projection,
                    target: *target,
                    unwind: *unwind,
                };
                self.eval_call_via_v2(program, body, via, *callee as usize, site, config)
            }
            Terminator::CallIndirect {
                abi,
                func,
                args,
                dst_local,
                dst_projection,
                target,
                unwind,
            } => {
                let site = CallSite {
                    args,
                    dst_local: *dst_local,
                    dst_projection,
                    target: *target,
                    unwind: *unwind,
                };
                self.eval_call_indirect_v2(program, body, *abi, func, site, config)
            }
            Terminator::VtableCall { trait_id, slot_idx, args, dst_local, target, unwind } => {
                let site = CallSite {
                    args,
                    dst_local: *dst_local,
                    dst_projection: &[],
                    target: *target,
                    unwind: *unwind,
                };
                self.eval_vtable_call_v2(program, body, *trait_id, *slot_idx, site, config)
            }
            Terminator::Drop { place, target, .. } => {
                let (locals, mut moved, mem) = self.active_parts();
                drop_place_v2(tys, locals, &mut moved, mem, place, endian)?;
                Ok(self.jump(*target, format!("drop(_{}->bb{target})", place.local)))
            }
            Terminator::SysrootCall {
                op,
                args,
                dst_local,
                dst_projection,
                target: Some(target),
                unwind,
            } => self.eval_sysroot_call_v2(
                program,
                body,
                *op,
                args,
                *dst_local,
                dst_projection,
                *target,
                *unwind,
                config,
            ),
            Terminator::OsSync { .. } => {
                Err(FaultDetail::unsupported("futex calls belong to the concurrent model"))
            }
            Terminator::CoreCall { target: None, .. }
            | Terminator::SysrootCall { target: None, .. }
            | Terminator::Unsupported => {
                Err(FaultDetail::unsupported("unmodeled Profile v2 MIR terminator"))
            }
        }
    }

    /// Write `val` to an unprojected local of the active frame
    /// (`writePlaceV2`).
    pub(super) fn write_local_v2(
        &mut self,
        tys: &[Ty],
        local: u32,
        val: Val,
        config: &EvalConfig,
    ) -> Result<(), FaultDetail> {
        let ty = tys
            .get(local as usize)
            .ok_or_else(|| FaultDetail::unsupported("call destination local out of bounds"))?;
        let (locals, mut moved, mem) = self.active_parts();
        let view = moved.as_view();
        let dest = resolve_place_dest_v2(tys, locals, view, mem, local, &[], ty, config.endian)?;
        write_place_dest_v2(locals, &mut moved, mem, &dest, ty, val, config.endian)
    }

    /// Run a pinned `core::num` call in one step, without a frame
    /// (`evalTerminatorV2`'s `.sysrootCall` arm).
    #[allow(clippy::too_many_arguments)]
    fn eval_sysroot_call_v2(
        &mut self,
        program: &Program,
        body: &Body,
        op: SysrootNumOp,
        args: &[Operand],
        dst_local: u32,
        dst_projection: &[ProjectionElem],
        target: u32,
        unwind: UnwindAction,
        config: &EvalConfig,
    ) -> Result<StepOutcome, FaultDetail> {
        let tys = body.local_tys.as_slice();
        let callee = sysroot_num_body(op);
        let op_ty = Ty::Int(op.ty);
        let admitted = call_unwind_allowed_v2(program.panic, unwind)
            && (target as usize) < body.blocks.len()
            && move_definitely_disjoint(args, dst_local, dst_projection)
            && tys.get(dst_local as usize).is_some_and(|ty| ty.structural_eq(&op_ty))
            && call_args_match_body(tys, args, callee.param_tys().unwrap_or_default());
        if !admitted {
            return Err(FaultDetail::unsupported(
                "core::num call site rejected by Profile v2 static admission",
            ));
        }
        let (locals, mut moved, mem) = self.active_parts();
        let typed_args = eval_arg_operands_v2(tys, locals, &mut moved, mem, args, config.endian)?;
        let [(_, lhs), (_, rhs)] = typed_args.as_slice() else {
            return Err(FaultDetail::unsupported("core::num call expects two operands"));
        };
        let val = eval_bin_op(sysroot_num_bin_op(op.kind), lhs, rhs)?;
        self.write_local_v2(tys, dst_local, val, config)?;
        Ok(self.jump(target, format!("sysroot_call({:?})", op.kind)))
    }

    fn read_return_local_v2(&self, ret_ty: &Ty, config: &EvalConfig) -> Result<Val, FaultDetail> {
        let idx = self.frames.len() - 1;
        let moved =
            MoveView { locals: &self.moved_locals_per_frame[idx], bytes: &self.move_deinit_bytes };
        let (class, reason) = match self.frames[idx].locals.first() {
            Some(LocalSlot::Immediate { val: Some(v) }) => return Ok(v.clone()),
            Some(LocalSlot::Immediate { val: None }) => {
                (uninit_class(moved.locals, 0), "returning with uninitialized _0")
            }
            Some(LocalSlot::PartialTuple { .. } | LocalSlot::MovedEnum { .. }) => {
                (UbClass::MoveDeinitLocalRead, "returning with a partially moved _0")
            }
            Some(LocalSlot::Dead) => (UbClass::DeadLocalAccess, "returning with dead _0"),
            Some(LocalSlot::Indirect { place }) => {
                match load_indirect(&self.mem, config.endian, ret_ty, *place, true)? {
                    Some(v) => return Ok(v),
                    None => (
                        moved.uninit_indirect_local(0, *place, ret_ty, true),
                        "returning with uninitialized indirect _0",
                    ),
                }
            }
            None => return Err(FaultDetail::unsupported("frame missing return local _0")),
        };
        Err(FaultDetail::undefined_classified(class, reason))
    }

    fn return_from_root_v2(
        &self,
        ret_ty: &Ty,
        ret_val: Val,
        config: &EvalConfig,
    ) -> Result<StepOutcome, FaultDetail> {
        if self.frames[0].return_to.is_some() {
            return Err(FaultDetail::unsupported(
                "root frame cannot carry a return_to continuation",
            ));
        }
        if has_escaping_rodata_ptr(&self.caller_mem, &self.mem, ret_ty, &ret_val) {
            return Err(FaultDetail::unsupported(
                "returning a pointer into callee .rodata is unsupported",
            ));
        }
        if !refs_stay_in_caller_mem(&self.caller_mem, ret_ty, &ret_val) {
            const REASON: &str = "returned reference escapes callee stack frame";
            // A reference to zero bytes of a dead local is valid in Rust
            // (`returnFaultV2`).
            let find = |aid| self.caller_mem.allocations.iter().find(|a| a.alloc_id == aid);
            let held = Held::one(&self.mem, config.endian, ret_ty, &ret_val);
            return Err(if held.has_stale_empty_ref_in(find) {
                FaultDetail::unsupported(REASON)
            } else {
                FaultDetail::undefined_classified(UbClass::StackRefEscaped, REASON)
            });
        }
        self.check_returned_refs_v2(ret_ty, &ret_val, config)?;
        let frame_allocs = self.frames[0]
            .locals
            .iter()
            .filter_map(|slot| match slot {
                LocalSlot::Indirect { place } => Some(place.alloc_id),
                _ => None,
            })
            .collect();
        Ok(StepOutcome::Done(TerminalOut::Returned {
            ret: ret_val,
            caller_mem: self.mem.extract_return_memory(&self.caller_mem, &frame_allocs),
        }))
    }

    /// Check that returned references are valid and that no two of them allow
    /// conflicting accesses.
    fn check_returned_refs_v2(
        &self,
        ret_ty: &Ty,
        ret_val: &Val,
        config: &EvalConfig,
    ) -> Result<(), FaultDetail> {
        let (tys, vals) = (core::slice::from_ref(ret_ty), core::slice::from_ref(ret_val));
        refs_valid_in_mem(&self.mem, config.endian, ret_ty, ret_val)?;
        if values_disjoint(&self.mem, config.endian, tys, vals) {
            Ok(())
        } else {
            Err(FaultDetail::undefined_classified(
                UbClass::OverlappingMutRefsReturned,
                "returned references violate mutable-borrow disjointness",
            ))
        }
    }

    /// `Trusted.MirSemantics.evalReturnToCallerV2`.
    fn return_to_caller_v2(
        &mut self,
        program: &Program,
        ret_ty: &Ty,
        ret_val: Val,
        config: &EvalConfig,
    ) -> Result<StepOutcome, FaultDetail> {
        let frame_idx = self.frames.len() - 1;
        self.deallocate_frame_locals_v2(frame_idx)?;
        // The callee's locals are gone, so a reference to one is invalid here.
        self.check_returned_refs_v2(ret_ty, &ret_val, config)?;
        let Some(CallReturnTarget { block_idx: Some(target), dst_local, dst_projection }) =
            self.frames[frame_idx].return_to.clone()
        else {
            return Err(FaultDetail::unsupported("callee frame has no return continuation"));
        };
        let caller = &self.frames[frame_idx - 1];
        let caller_body = program
            .bodies
            .get(caller.def_id)
            .ok_or_else(|| FaultDetail::unsupported("caller def_id out of bounds"))?;
        let result = caller_body
            .blocks
            .get(caller.block_idx)
            .filter(|bb| caller.stmt_idx == bb.statements.len() && dst_projection.is_empty())
            .and_then(call_result);
        let Some((result, _)) = result else {
            return Err(FaultDetail::unsupported("caller frame is not at a modeled call"));
        };
        // `step_v2` restores the active frame after a fault, so the callee's is
        // put back before one.
        let callee = (self.frames.pop(), self.moved_locals_per_frame.pop());
        let old_caller = self.frames[frame_idx - 1].locals.clone();
        let old_caller_moved = self.moved_locals_per_frame[frame_idx - 1].clone();
        let resumed = match &result {
            CallResult::Fold(term) => {
                self.resume_iterator_v2(program, caller_body, term, ret_val, config)
            }
            CallResult::Cursor(call)
                if call.site.dst_local == dst_local
                    && call.site.dst_projection.is_empty()
                    && call.site.target.map(|b| b as usize) == Some(target)
                    && callee.0.as_ref().is_some_and(|frame| frame.def_id == call.callee) =>
            {
                call.resume(self, program, caller_body, ret_val, config)
            }
            CallResult::Cursor(_) => Err(FaultDetail::unsupported("invalid cursor continuation")),
            _ => self.write_call_result_v2(caller_body, dst_local, &result, ret_val, config).map(
                |()| {
                    let frame = self.active_frame();
                    frame.block_idx = target;
                    frame.stmt_idx = 0;
                    StepOutcome::Stepped { summary: format!("return(->bb{target})") }
                },
            ),
        };
        // A checked sum can abort on return from its mapper. Terminal
        // steps roll back too, so put back both frames before returning.
        if !matches!(resumed, Ok(StepOutcome::Stepped { .. })) {
            self.frames[frame_idx - 1].locals = old_caller;
            self.moved_locals_per_frame[frame_idx - 1] = old_caller_moved;
            self.frames.extend(callee.0);
            self.moved_locals_per_frame.extend(callee.1);
        }
        resumed
    }

    /// Write what a call produced to its destination in the active frame.
    fn write_call_result_v2(
        &mut self,
        caller_body: &Body,
        dst_local: u32,
        result: &CallResult<'_>,
        returned: Val,
        config: &EvalConfig,
    ) -> Result<(), FaultDetail> {
        if let CallResult::IntoBox { pointee } = result {
            return self.finish_box_clone_v2(pointee, dst_local, &returned, config);
        }
        let val = result.of(returned)?;
        self.write_local_v2(&caller_body.local_tys, dst_local, val, config)
    }

    fn pop_frames_v2(&mut self, keep: usize) {
        self.frames.truncate(keep);
        self.moved_locals_per_frame.truncate(keep);
    }

    fn deallocate_frame_locals_v2(&mut self, frame_idx: usize) -> Result<(), FaultDetail> {
        for slot in &self.frames[frame_idx].locals {
            deallocate_local(&mut self.mem, &mut self.move_deinit_bytes, slot)?;
        }
        Ok(())
    }

    /// Start unwinding out of the active frame's terminator
    /// (`Trusted.MirSemantics.evalUnwindPanicV2`).
    pub(super) fn eval_unwind_panic_v2(
        &mut self,
        program: &Program,
        body: &Body,
        unwind: UnwindAction,
        context: &str,
    ) -> Result<StepOutcome, FaultDetail> {
        if program.has_local_panic_handler {
            return Err(FaultDetail::unsupported(format!(
                "{context} with a crate-local #[panic_handler] is unsupported"
            )));
        }
        match (program.panic, unwind) {
            (PanicStrategy::Abort, UnwindAction::Cleanup { .. }) => Err(FaultDetail::unsupported(
                format!("{context} under -Cpanic=abort cannot enter UnwindAction::Cleanup"),
            )),
            (PanicStrategy::Abort, _) | (_, UnwindAction::Terminate) => Ok(StepOutcome::Aborted {
                caller_mem: self.mem.extract_caller_memory(&self.caller_mem),
            }),
            (PanicStrategy::Unwind, UnwindAction::Unreachable) => Err(FaultDetail::undefined(
                format!("{context} unwound into UnwindAction::Unreachable"),
            )),
            (PanicStrategy::Unwind, UnwindAction::Continue) => {
                self.leave_frame_unwinding_v2(program)
            }
            (PanicStrategy::Unwind, UnwindAction::Cleanup { block }) => {
                check_cleanup_target(body, block, context)?;
                Ok(self.jump(block, format!("unwind_cleanup(->bb{block})")))
            }
        }
    }

    /// Retire the active frame and unwind through its callers
    /// (`Trusted.MirSemantics.propagateUnwindV2`).
    fn leave_frame_unwinding_v2(&mut self, program: &Program) -> Result<StepOutcome, FaultDetail> {
        let mut idx = self.frames.len() - 1;
        loop {
            self.deallocate_frame_locals_v2(idx)?;
            if idx == 0 {
                return Ok(StepOutcome::Done(TerminalOut::Unwound {
                    caller_mem: self.mem.extract_return_memory(&self.caller_mem, &BTreeSet::new()),
                }));
            }
            idx -= 1;
            let caller = &self.frames[idx];
            let caller_body = program
                .bodies
                .get(caller.def_id)
                .ok_or_else(|| FaultDetail::unsupported("caller def_id out of bounds"))?;
            let call = caller_body
                .blocks
                .get(caller.block_idx)
                .filter(|bb| caller.stmt_idx == bb.statements.len())
                .and_then(call_result);
            let Some((result, unwind)) = call else {
                return Err(FaultDetail::unsupported("caller frame is not at a modeled call"));
            };
            let mut freed_box = None;
            if let (CallResult::IntoBox { pointee }, Some(target)) =
                (&result, self.frames[idx + 1].return_to.as_ref())
            {
                freed_box = Some(target.dst_local);
                free_unfinished_box(&mut self.mem, &self.frames[idx], target.dst_local, pointee)?;
            }
            match unwind {
                UnwindAction::Cleanup { block } => {
                    check_cleanup_target(caller_body, block, "call")?;
                    self.pop_frames_v2(idx + 1);
                    if let Some(local) = freed_box {
                        self.frames[idx].locals[local as usize] =
                            LocalSlot::Immediate { val: None };
                    }
                    return Ok(self.jump(block, format!("unwind_cleanup(->bb{block})")));
                }
                UnwindAction::Terminate => {
                    return Ok(StepOutcome::Aborted {
                        caller_mem: self.mem.extract_caller_memory(&self.caller_mem),
                    });
                }
                UnwindAction::Unreachable => {
                    return Err(FaultDetail::undefined(
                        "call unwound into UnwindAction::Unreachable",
                    ));
                }
                UnwindAction::Continue => {}
            }
        }
    }
}

pub(super) fn check_live_destination(locals: &[LocalSlot], local: u32) -> Result<(), FaultDetail> {
    match locals.get(local as usize) {
        None => Err(FaultDetail::unsupported("call destination local out of bounds")),
        Some(LocalSlot::Dead) => Err(FaultDetail::undefined_classified(
            UbClass::DeadLocalAccess,
            "write to dead destination local",
        )),
        Some(_) => Ok(()),
    }
}

fn check_cleanup_target(body: &Body, block: u32, context: &str) -> Result<(), FaultDetail> {
    match body.blocks.get(block as usize) {
        Some(bb) if bb.cleanup => Ok(()),
        _ => Err(FaultDetail::unsupported(format!(
            "{context} UnwindAction::Cleanup target bb{block} is missing or not a cleanup block"
        ))),
    }
}
