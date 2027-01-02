// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Calls of Profile v2 that reach a captured body: directly, through a
//! comparison or clone wrapper, a function pointer, or a vtable. Matches
//! `Trusted.MirSemantics.Step.CallsTermV2`.

mod cursor;

use alloc::{collections::BTreeSet, format, vec, vec::Vec};

use cursor::CursorCall;

use super::{
    CallReturnTarget, EvalConfig, FrameState, LocalSlot, MachineState, ReadSlotVal, StepOutcome,
    admission_v2::body_call_admitted_v2,
    call_in_place_args_v2, eval_arg_operands_v2, eval_operand_to_slot_v2,
    heap_v2::{alloc_box, fill_box, free_box},
    init_locals, local_is_indirect_v2, move_definitely_disjoint,
    options_v2::{MapOr, is_option_enum, select_option_map_or},
    step_v2::{call_unwind_allowed_v2, check_live_destination},
};
use crate::{
    ir::{
        AbiKind, Block, Body, CallVia, Mutability, Operand, Program, ProjectionElem, Terminator,
        Ty, UnwindAction,
    },
    memory::{
        Held, MemPlace, MemoryState, TargetEndian, args_fault, layout_of_ty, load_indirect,
        refs_valid_in_mem_list, values_disjoint, values_fault,
    },
    value::{
        FaultDetail, OrderingVal, PtrVal, UbClass, Val, check_args_match, check_val,
        is_owned_data_ty_v2, mentions_dyn_v2,
    },
};

mod iterators;

type Checked<T = ()> = Result<T, FaultDetail>;

fn unsupported(reason: &'static str) -> FaultDetail {
    FaultDetail::unsupported(reason)
}

/// What every call terminator has: its arguments, its destination, and where
/// it continues.
#[derive(Clone, Copy)]
pub(super) struct CallSite<'a> {
    pub(super) args: &'a [Operand],
    pub(super) dst_local: u32,
    pub(super) dst_projection: &'a [ProjectionElem],
    pub(super) target: Option<u32>,
    pub(super) unwind: UnwindAction,
}

/// How the value that a callee returns becomes the value of the call.
pub(super) enum CallResult<'a> {
    Same,
    /// A callback result advances an iterator in the suspended caller.
    Fold(&'a Terminator),
    IndexSome,
    MappedSome,
    Cursor(CursorCall<'a>),
    GuardSome,
    /// `!=` calls `eq`.
    Negated,
    /// `<`, `<=`, `>` and `>=` call `partial_cmp`.
    Ordering {
        greater: bool,
        or_equal: bool,
    },
    /// `Box::clone` calls `T::clone` and fills the buffer that it allocated.
    IntoBox {
        pointee: &'a Ty,
    },
}

/// The kind of call at the end of `bb`, and its unwind action, or `None` if
/// `bb` does not end in a call of a captured body (`callerUnwindInfoV2`).
pub(super) fn call_result(bb: &Block) -> Option<(CallResult<'_>, UnwindAction)> {
    Some(match &bb.terminator {
        Terminator::Call { unwind, .. }
        | Terminator::CallIndirect { unwind, .. }
        | Terminator::VtableCall { unwind, .. } => (CallResult::Same, *unwind),
        Terminator::CallNe { unwind, .. } => (CallResult::Negated, *unwind),
        Terminator::CallVia { via, callee, args, dst_local, dst_projection, target, unwind } => {
            let result = match via {
                CallVia::RefPartialEq { negate: false }
                | CallVia::OptionMapOr
                | CallVia::OptionNoneOr => CallResult::Same,
                CallVia::PathCollect { .. }
                | CallVia::OptionInsertWith
                | CallVia::ResultInspectErr
                | CallVia::BoundMap
                | CallVia::ResultAndThen => CallResult::Cursor(CursorCall {
                    via,
                    callee: *callee as usize,
                    site: CallSite {
                        args,
                        dst_local: *dst_local,
                        dst_projection,
                        target: *target,
                        unwind: *unwind,
                    },
                }),
                CallVia::RefPartialEq { negate: true } => CallResult::Negated,
                CallVia::PartialOrd { greater, or_equal } => {
                    CallResult::Ordering { greater: *greater, or_equal: *or_equal }
                }
                CallVia::BoxClone { pointee } => CallResult::IntoBox { pointee },
                CallVia::OptionMap => CallResult::MappedSome,
                CallVia::BoolThen => CallResult::GuardSome,
                CallVia::MapNext | CallVia::ChainNext { .. } => CallResult::IndexSome,
                CallVia::WindowsAll
                | CallVia::CollectMap
                | CallVia::ExtendMap
                | CallVia::MappedSum
                | CallVia::PrefixCount => CallResult::Fold(&bb.terminator),
            };
            (result, *unwind)
        }
        _ => return None,
    })
}

impl CallResult<'_> {
    /// The value that the call writes to its destination.
    pub(super) fn of(&self, returned: Val) -> Checked<Val> {
        Ok(match (self, returned) {
            (Self::Same, val) => val,
            // The only immediate map result is a usize. Both a record
            // and a lease guard use the captured layout of the outer enum.
            (Self::MappedSome, val @ Val::Tuple(_)) | (Self::GuardSome, val) => {
                Val::AdtVal { variant: 1, payload: alloc::boxed::Box::new(Val::Tuple(vec![val])) }
            }
            (Self::IndexSome, val) | (Self::MappedSome, val @ Val::Scalar(_)) => {
                Val::OptionVal(Some(alloc::boxed::Box::new(val)))
            }
            (Self::Negated, Val::Bool(eq)) => Val::Bool(!eq),
            (Self::Ordering { greater, or_equal }, Val::AdtVal { variant, payload }) => {
                match (variant, payload.as_ref()) {
                    (0, Val::Tuple(fields)) if fields.is_empty() => Val::Bool(false),
                    (1, Val::Tuple(fields)) => match fields.as_slice() {
                        [Val::Ordering(OrderingVal::Less)] => Val::Bool(!*greater),
                        [Val::Ordering(OrderingVal::Equal)] => Val::Bool(*or_equal),
                        [Val::Ordering(OrderingVal::Greater)] => Val::Bool(*greater),
                        _ => return Err(unsupported("partial_cmp returned an unmodeled value")),
                    },
                    _ => return Err(unsupported("partial_cmp returned an unmodeled value")),
                }
            }
            _ => return Err(unsupported("callee returned a value of another type")),
        })
    }
}

/// The `Box` that a `Box::clone` in progress allocated for its destination.
fn unfinished_box(slot: Option<&LocalSlot>) -> Checked<PtrVal> {
    match slot {
        Some(LocalSlot::Immediate { val: Some(Val::BoxPtr { ptr, len: None }) }) => Ok(*ptr),
        _ => Err(unsupported("Box::clone lost the box that it fills")),
    }
}

/// Free the box that a `Box::clone` in frame `caller`, whose `T::clone`
/// unwinds, allocated for `dst_local` (`cleanupBoxCloneOnUnwindV2`).
pub(super) fn free_unfinished_box(
    mem: &mut MemoryState,
    caller: &FrameState,
    dst_local: u32,
    pointee: &Ty,
) -> Checked {
    let ptr = unfinished_box(caller.locals.get(dst_local as usize))?;
    free_box(mem, pointee, ptr)
}

const fn abi_admitted(abi: AbiKind) -> bool {
    matches!(abi, AbiKind::Rust | AbiKind::C { unwind: false } | AbiKind::System { unwind: false })
}

/// Whether two types have layouts that differ. Calling a function through a
/// pointer of the wrong signature is undefined in that case
/// (`fnPtrSigCheckV2`).
fn layouts_differ(lhs: &Ty, rhs: &Ty) -> bool {
    matches!((layout_of_ty(lhs, true), layout_of_ty(rhs, true)), (Some(l), Some(r)) if l != r)
}

fn callee_body(program: &Program, callee: usize) -> Checked<&Body> {
    let body = program.bodies.get(callee).ok_or_else(|| unsupported("callee is out of bounds"))?;
    if body_call_admitted_v2(body) {
        Ok(body)
    } else {
        Err(FaultDetail::unsupported(format!(
            "callee '{}' fails Profile v2 static admission",
            body.identity
        )))
    }
}

fn signature(body: &Body) -> Checked<(&Ty, &[Ty])> {
    body.return_ty()
        .zip(body.param_tys())
        .ok_or_else(|| unsupported("callee argument count exceeds locals"))
}

fn args_match(args: &[(Ty, Val)], params: &[Ty]) -> bool {
    args.len() == params.len() && args.iter().zip(params).all(|((ty, _), p)| ty.structural_eq(p))
}

/// Fail with `fault` unless the values are valid and may be held at the same
/// time.
fn check_held_together(
    mem: &MemoryState,
    endian: TargetEndian,
    tys: &[Ty],
    vals: &[Val],
    fault: fn(Held<'_>, FaultDetail) -> FaultDetail,
) -> Checked {
    let held = Held { mem, endian, tys, vals };
    refs_valid_in_mem_list(mem, endian, tys, vals).map_err(|err| fault(held, err))?;
    if values_disjoint(mem, endian, tys, vals) {
        Ok(())
    } else {
        let overlap = FaultDetail::undefined_classified(
            UbClass::InvalidReferenceProduced,
            "overlapping mutable reference arguments in a call",
        );
        Err(fault(held, overlap))
    }
}

impl MachineState {
    /// Check the operands and destination of a call of a captured body and
    /// return the destination's type.
    fn admit_call_v2<'a>(
        &self,
        program: &Program,
        body: &'a Body,
        operands: &[Operand],
        site: CallSite<'_>,
    ) -> Checked<&'a Ty> {
        if site.target.is_none() {
            return Err(unsupported("call of a captured body without a return target"));
        }
        if !call_unwind_allowed_v2(program.panic, site.unwind) {
            return Err(unsupported(
                "call with UnwindAction::Cleanup under -Cpanic=abort is unsupported",
            ));
        }
        let locals = self.frames.last().map_or(&[][..], |frame| &frame.locals);
        if !move_definitely_disjoint(operands, site.dst_local, site.dst_projection)
            || call_in_place_args_v2(locals, operands)
            || local_is_indirect_v2(locals, site.dst_local)
        {
            return Err(unsupported(
                "call operands or destination may alias in place in Profile v2",
            ));
        }
        body.local_tys
            .get(site.dst_local as usize)
            .ok_or_else(|| unsupported("call destination local out of bounds"))
    }

    fn call_args_v2(
        &mut self,
        body: &Body,
        site: CallSite<'_>,
        config: &EvalConfig,
    ) -> Checked<Vec<(Ty, Val)>> {
        let args = self.take_operands_v2(body, site, config)?;
        check_live_destination(&self.active_frame().locals, site.dst_local)?;
        Ok(args)
    }

    // Some adapters validate the moved arguments before checking
    // destination liveness. Keep the order of faults in CallsTermV2.
    fn take_operands_v2(
        &mut self,
        body: &Body,
        site: CallSite<'_>,
        config: &EvalConfig,
    ) -> Checked<Vec<(Ty, Val)>> {
        let (locals, mut moved, mem) = self.active_parts();
        eval_arg_operands_v2(&body.local_tys, locals, &mut moved, mem, site.args, config.endian)
    }

    /// Check `args` against the parameters of body `callee` and push a frame
    /// for it. The caller stays at its call terminator until the callee returns
    /// or unwinds.
    fn enter_callee_v2(
        &mut self,
        callee: usize,
        callee_body: &Body,
        args: Vec<(Ty, Val)>,
        site: CallSite<'_>,
        config: &EvalConfig,
    ) -> Checked<StepOutcome> {
        let (_, params) = signature(callee_body)?;
        let types_match = args_match(&args, params);
        let vals: Vec<Val> = args.into_iter().map(|(_, val)| val).collect();
        if !types_match || !check_args_match(&vals, params, true) {
            return Err(unsupported("call arguments disagree with callee parameter types"));
        }
        check_held_together(&self.mem, config.endian, params, &vals, args_fault)?;
        self.frames.push(FrameState {
            def_id: callee,
            block_idx: 0,
            stmt_idx: 0,
            locals: init_locals(callee_body, &vals),
            sysroot_op: None,
            return_to: Some(CallReturnTarget {
                block_idx: site.target.map(|block| block as usize),
                dst_local: site.dst_local,
                dst_projection: Vec::new(),
            }),
        });
        self.moved_locals_per_frame.push(BTreeSet::new());
        Ok(StepOutcome::Stepped { summary: format!("call(body_{callee})") })
    }

    /// Enter the callee of a direct call, or of `!=` through `eq`
    /// (`evalCallV2`).
    pub(super) fn eval_call_v2(
        &mut self,
        program: &Program,
        body: &Body,
        callee: usize,
        site: CallSite<'_>,
        config: &EvalConfig,
    ) -> Checked<StepOutcome> {
        let dst_ty = self.admit_call_v2(program, body, site.args, site)?;
        let callee_body = callee_body(program, callee)?;
        if !signature(callee_body)?.0.structural_eq(dst_ty) {
            return Err(unsupported("call destination type disagrees with callee return type"));
        }
        let args = self.call_args_v2(body, site, config)?;
        self.enter_callee_v2(callee, callee_body, args, site, config)
    }

    /// Call through a wrapper of the standard library (`evalCallViaV2`).
    pub(super) fn eval_call_via_v2(
        &mut self,
        program: &Program,
        body: &Body,
        via: &CallVia,
        callee: usize,
        site: CallSite<'_>,
        config: &EvalConfig,
    ) -> Checked<StepOutcome> {
        let endian = config.endian;
        let dst_ty = self.admit_call_v2(program, body, site.args, site)?;
        let callee_body = callee_body(program, callee)?;
        let (ret_ty, params) = signature(callee_body)?;
        let signature_ok = match via {
            CallVia::RefPartialEq { .. } => *ret_ty == Ty::Bool && *dst_ty == Ty::Bool,
            CallVia::PartialOrd { .. } => {
                is_option_enum(ret_ty, &Ty::Ordering) && *dst_ty == Ty::Bool
            }
            CallVia::BoxClone { pointee } => {
                ret_ty.structural_eq(pointee)
                    && matches!(dst_ty, Ty::Box { pointee: p } if p.structural_eq(pointee))
                    && !pointee.is_unsized()
                    && is_owned_data_ty_v2(pointee)
            }
            CallVia::PathCollect { .. }
            | CallVia::OptionInsertWith
            | CallVia::ResultInspectErr
            | CallVia::BoundMap
            | CallVia::ResultAndThen => {
                let call = CursorCall { via, callee, site };
                return call.start(self, program.panic, body, callee_body, dst_ty, config);
            }
            CallVia::OptionMapOr
            | CallVia::OptionMap
            | CallVia::OptionNoneOr
            | CallVia::BoolThen => {
                let args = self.call_args_v2(body, site, config)?;
                let selected = if matches!(via, CallVia::BoolThen) {
                    super::options_v2::select_bool_then(ret_ty, params, dst_ty, &args)?
                } else if matches!(via, CallVia::OptionMap | CallVia::OptionNoneOr) {
                    super::options_v2::select_option_callback(
                        &self.mem,
                        endian,
                        matches!(via, CallVia::OptionNoneOr),
                        ret_ty,
                        params,
                        dst_ty,
                        &args,
                    )?
                } else {
                    select_option_map_or(ret_ty, params, dst_ty, &args)?
                };
                return match selected {
                    MapOr::Call(inner) => {
                        self.enter_callee_v2(callee, callee_body, inner, site, config)
                    }
                    MapOr::Default(value) => {
                        // A skipped callback still consumes the captured lease.
                        if let (CallVia::BoolThen, [_, (ty, v)]) = (via, args.as_slice()) {
                            crate::memory::refs_valid_in_mem(&self.mem, endian, ty, v)?;
                        }
                        let target =
                            site.target.ok_or_else(|| unsupported("callback without target"))?;
                        self.write_local_v2(&body.local_tys, site.dst_local, value, config)?;
                        let op = match via {
                            CallVia::BoolThen => "bool_then",
                            CallVia::OptionMap => "option_map",
                            CallVia::OptionNoneOr => "option_none_or",
                            _ => "option_map_or",
                        };
                        Ok(self.jump(target, format!("{op}(->bb{target})")))
                    }
                };
            }
            CallVia::WindowsAll
            | CallVia::CollectMap
            | CallVia::MapNext
            | CallVia::ChainNext { .. }
            | CallVia::ExtendMap
            | CallVia::MappedSum
            | CallVia::PrefixCount => {
                let call = iterators::Adapter { body, site, callee, callback: callee_body, dst_ty };
                return call.start(self, program, via, config);
            }
        };
        if !signature_ok {
            return Err(unsupported("wrapper call disagrees with its callee's signature"));
        }
        let args = self.call_args_v2(body, site, config)?;
        let (tys, vals): (Vec<Ty>, Vec<Val>) = args.iter().cloned().unzip();
        let shared = |ty: &Ty| match ty {
            Ty::Ref { mutability: Mutability::Shared, pointee } => Some(pointee.as_ref().clone()),
            _ => None,
        };
        let inner_args = match (via, tys.as_slice(), vals.as_slice()) {
            (CallVia::PartialOrd { .. }, [lhs, rhs], _) => {
                if shared(lhs).is_none() || !lhs.structural_eq(rhs) || mentions_dyn_v2(lhs) {
                    return Err(unsupported("comparison of values that are not behind `&T`"));
                }
                args
            }
            (CallVia::RefPartialEq { .. }, [_, _], _) => {
                check_held_together(&self.mem, endian, &tys, &vals, values_fault)?;
                let mut inner_args = Vec::with_capacity(args.len());
                for (ty, val) in &args {
                    let inner_ty = shared(ty).filter(|inner| shared(inner).is_some());
                    let (Some(inner_ty), Val::Ptr(ptr)) = (inner_ty, val) else {
                        return Err(unsupported("comparison of values that are not behind `&&T`"));
                    };
                    let inner = self.load_thin(&inner_ty, *ptr, endian)?;
                    inner_args.push((inner_ty, inner));
                }
                inner_args
            }
            (CallVia::BoxClone { pointee }, [arg_ty], [Val::Ptr(ptr)]) => {
                let Some(box_ty @ Ty::Box { .. }) = shared(arg_ty) else {
                    return Err(unsupported("Box::clone of a value that is not behind `&Box`"));
                };
                if !box_ty.structural_eq(dst_ty) {
                    return Err(unsupported("Box::clone of another box type"));
                }
                check_held_together(&self.mem, endian, &tys, &vals, values_fault)?;
                let Val::BoxPtr { ptr, len: None } = self.load_thin(&box_ty, *ptr, endian)? else {
                    return Err(unsupported("Box::clone of an unsized box"));
                };
                // The new box exists before `T::clone` runs, and is freed if
                // that unwinds.
                let new = Val::BoxPtr { ptr: alloc_box(&mut self.mem, pointee)?, len: None };
                self.write_local_v2(&body.local_tys, site.dst_local, new, config)?;
                let pointee_ref =
                    Ty::Ref { mutability: Mutability::Shared, pointee: pointee.clone().into() };
                vec![(pointee_ref, Val::Ptr(ptr))]
            }
            _ => return Err(unsupported("wrapper call with unmodeled arguments")),
        };
        self.enter_callee_v2(callee, callee_body, inner_args, site, config)
    }

    /// Load the `ty` that a checked thin reference points to.
    fn load_thin(&self, ty: &Ty, ptr: PtrVal, endian: TargetEndian) -> Checked<Val> {
        ptr.alloc_id
            .map(|alloc_id| MemPlace { alloc_id, offset: ptr.offset_bytes })
            .and_then(|place| load_indirect(&self.mem, endian, ty, place, true).transpose())
            .unwrap_or_else(|| Err(FaultDetail::undefined("reference to uninitialized memory")))
    }

    /// Call through a function pointer (`evalCallIndirectV2`).
    pub(super) fn eval_call_indirect_v2(
        &mut self,
        program: &Program,
        body: &Body,
        abi: AbiKind,
        func: &Operand,
        site: CallSite<'_>,
        config: &EvalConfig,
    ) -> Checked<StepOutcome> {
        if !abi_admitted(abi) {
            return Err(unsupported("call through a pointer to a function with an unwinding ABI"));
        }
        let operands: Vec<Operand> = [func].into_iter().chain(site.args).cloned().collect();
        let dst_ty = self.admit_call_v2(program, body, &operands, site)?;
        let (locals, mut moved, mem) = self.active_parts();
        let func =
            eval_operand_to_slot_v2(&body.local_tys, locals, &mut moved, mem, func, config.endian)?;
        let func = match func {
            (_, ReadSlotVal::Uninit(class)) => {
                return Err(FaultDetail::undefined_classified(
                    class,
                    "call through an uninitialized function pointer",
                ));
            }
            (Ty::FnPtr { .. }, ReadSlotVal::Init(func)) => func,
            _ => return Err(unsupported("call through a value that is not a function pointer")),
        };
        let args = self.call_args_v2(body, site, config)?;
        let callee = match func {
            Val::Ptr(PtrVal { alloc_id: Some(0), offset_bytes: next @ 1.., .. }) => next - 1,
            _ => return Err(FaultDetail::undefined("call through a pointer to no function")),
        };
        let callee = callee as usize;
        let callee_body = callee_body(program, callee)?;
        match (abi.is_rust(), callee_body.abi.is_rust()) {
            _ if abi == callee_body.abi => {}
            (true, false) | (false, true) => {
                return Err(FaultDetail::undefined("call through a pointer of another ABI"));
            }
            _ => return Err(unsupported("call between two foreign ABIs")),
        }
        let (ret_ty, params) = signature(callee_body)?;
        if !ret_ty.structural_eq(dst_ty) || !args_match(&args, params) {
            let differ = layouts_differ(ret_ty, dst_ty)
                || args.len() != params.len()
                || args.iter().zip(params).any(|((ty, _), param)| layouts_differ(ty, param));
            return Err(if differ {
                FaultDetail::undefined("call through a pointer of another signature")
            } else {
                unsupported("call through a pointer of another signature with the same layout")
            });
        }
        self.enter_callee_v2(callee, callee_body, args, site, config)
    }

    /// Call a method of a trait object (`evalVtableCallV2`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn eval_vtable_call_v2(
        &mut self,
        program: &Program,
        body: &Body,
        trait_id: u32,
        slot_idx: usize,
        site: CallSite<'_>,
        config: &EvalConfig,
    ) -> Checked<StepOutcome> {
        let dst_ty = self.admit_call_v2(program, body, site.args, site)?;
        let mut args = self.call_args_v2(body, site, config)?;
        let receiver = match args.first() {
            Some((Ty::Ref { mutability, pointee }, Val::DynPtr { ptr, vtable })) => {
                match pointee.as_ref() {
                    Ty::DynTrait { trait_id: id } if *id == trait_id => {
                        Some((*mutability, *ptr, *vtable))
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        let Some((mutability, ptr, vtable)) = receiver else {
            return Err(unsupported("trait method called on another receiver"));
        };
        let (tys, vals): (Vec<Ty>, Vec<Val>) = args.iter().cloned().unzip();
        check_held_together(&self.mem, config.endian, &tys, &vals, args_fault)?;
        let method = self
            .mem
            .vtable(vtable)
            .and_then(|vt| {
                let method = vt.methods.iter().find(|m| m.slot_idx == slot_idx)?;
                Some((method.callee, method.requires_mut, vt.concrete_ty.clone()))
            })
            .filter(|(_, requires_mut, _)| !requires_mut || mutability == Mutability::Mut);
        let Some((callee, requires_mut, concrete)) = method else {
            return Err(FaultDetail::undefined("vtable has no such method for the receiver"));
        };
        let callee_body = callee_body(program, callee)?;
        if !signature(callee_body)?.0.structural_eq(dst_ty) {
            return Err(unsupported("call destination type disagrees with callee return type"));
        }
        let mutability = if requires_mut { Mutability::Mut } else { Mutability::Shared };
        args[0] = (Ty::Ref { mutability, pointee: concrete.into() }, Val::Ptr(ptr));
        self.enter_callee_v2(callee, callee_body, args, site, config)
    }

    /// Fill the box of a `Box::clone` in the active frame with the clone of its
    /// contents (`storeBoxCloneResultV2`).
    pub(super) fn finish_box_clone_v2(
        &mut self,
        pointee: &Ty,
        dst_local: u32,
        val: &Val,
        config: &EvalConfig,
    ) -> Checked {
        if !check_val(val, pointee, true) {
            return Err(unsupported("clone returned a value of another type"));
        }
        let (locals, mut moved, mem) = self.active_parts();
        let ptr = unfinished_box(locals.get(dst_local as usize))?;
        fill_box(mem, &mut moved, config.endian, pointee, ptr, val)
    }
}
