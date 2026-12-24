// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Panics whose message shows scalars, such as `assert_ne!(dest, src)` and
//! `panic!("bad index {i}")`, and what they do before they panic.
//!
//! The panicking function passes references to these values on. The panic
//! runtime reads the values when it formats the message for the panic hook or
//! the payload, which is before it unwinds or aborts. For integers, `bool`, and
//! `char`, the formatting code is in `core`. It reads the value, and it does
//! nothing else that the program could notice. A reference forwards to the
//! value behind it: "`$tr::fmt(&**self, f)`". A failed `assert_eq!` or
//! `assert_ne!` calls `assert_failed` with references to both sides, and
//! `assert_failed_inner` shows them as "`{left:?}`" and "`{right:?}`".
//! https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/fmt/mod.rs#L2867-L2882
//! https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/panicking.rs#L384-L395
//! https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/panicking.rs#L421-L445
//! https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/std/src/panicking.rs#L776-L840
//!
//! So the lowered program copies each value to a new local and then panics
//! like `core::panicking::panic`. The copy faults in `Trusted.MirSemantics` if
//! the value is uninitialized or invalid, just as reading it is undefined
//! behavior. If a panic hook does not format the message, the copies are
//! stricter than the program.

use std::collections::{HashMap, HashSet};

use rustc_middle::mir::{
    self,
    interpret::{GlobalAlloc, Scalar},
};
use rustc_middle::ty::{self, Mutability, TyCtxt, TypingEnv};
use rustc_span::Spanned;

use super::{core_def_path, direct_core_call_callee, is_core_option, panic_format::is_str_constant};
use crate::extract::{closures::ClosureTemps, rvalues, types};
use crate::mir_shared::read_rodata_static;
use crate::{extract::Result, ir};

/// The message of a panic whose own message is not a literal. The model does
/// not look at the text of a message.
const MESSAGE: &str = "panic with a formatted message";

/// Something that happens before a panic.
#[derive(Clone, Debug)]
pub(crate) enum PanicStep<'tcx> {
    /// The storage of a local that other blocks use, too, begins.
    StorageLive(mir::Local),
    /// The storage of such a local ends.
    StorageDead(mir::Local),
    /// This operand is copied to a new local. It is a scalar that the message
    /// shows, or a reference that leads to one.
    Copy(ty::Ty<'tcx>, mir::Operand<'tcx>),
    /// What the reference in a new local points to is copied to another one.
    /// The number says how many new locals came before the first of the two.
    CopyBehind(ty::Ty<'tcx>, usize),
}

/// A panic and what happens before it, from the first block that only builds
/// its message.
#[derive(Clone, Debug)]
pub(crate) struct PanicSequence<'tcx> {
    pub(crate) steps: Vec<PanicStep<'tcx>>,
    pub(crate) panic: ir::Terminator,
}

impl<'tcx> PanicSequence<'tcx> {
    /// The statements for `steps`, with the new locals in `temps`.
    ///
    /// This can only fail if there are too many locals. Each step starts from
    /// an argument or from a local that another block uses, and capture refuses
    /// a body if it does not support the type of such a local, with everything
    /// in it. The new locals hold scalars and references to scalars.
    pub(in crate::extract) fn statements(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        temps: &mut ClosureTemps<'tcx>,
    ) -> Result<Vec<ir::Statement>> {
        let mut new_locals = Vec::new();
        for step in &self.steps {
            let (ty, operand) = match step {
                PanicStep::StorageLive(local) => {
                    let local = local.as_u32();
                    temps.push_prelude_stmts([ir::Statement::StorageLive { local }]);
                    continue;
                }
                PanicStep::StorageDead(local) => {
                    let local = local.as_u32();
                    temps.push_prelude_stmts([ir::Statement::StorageDead { local }]);
                    continue;
                }
                PanicStep::Copy(ty, operand) => (ty, rvalues::operand(tcx, typing_env, operand)?),
                PanicStep::CopyBehind(ty, reference) => {
                    let local = new_locals[*reference];
                    let place = ir::Place { local, projection: vec![ir::PlaceElem::Deref] };
                    (ty, ir::Operand::CopyPlace { place })
                }
            };
            new_locals.push(temps.push(types::ty(tcx, *ty)?, operand)?);
        }
        Ok(temps.take_prelude())
    }
}

/// The operand that stands for a message that is not a literal.
fn message_operand() -> ir::Operand {
    ir::Operand::Constant {
        ty: ir::Ty::Ref { mutability: ir::Mutability::Shared, pointee: Box::new(ir::Ty::Str) },
        lit: ir::ConstLit::RodataRef {
            bytes: MESSAGE.bytes().map(|byte| ir::RodataByte::Init { byte }).collect(),
            align_log2: 0,
            offset_bytes: 0,
            slice_len: Some(MESSAGE.len()),
        },
    }
}

/// What happens before the panic at the end of `blocks`, each of which jumps
/// to the next one, and the message of the panic. There is no answer if the
/// message shows something other than scalars, or if the blocks do something
/// that this code does not expect.
///
/// `only_here` has the locals that only blocks with an erased panic message
/// use. The steps leave out what happens to these.
pub(super) fn steps_before_panic<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    only_here: &[bool],
    blocks: &[mir::BasicBlock],
) -> Option<(Vec<PanicStep<'tcx>>, ir::Operand)> {
    let mut trace = Trace {
        tcx,
        typing_env,
        body,
        only_here,
        values: HashMap::new(),
        assigned: HashSet::new(),
        unread: Vec::new(),
        steps: Vec::new(),
        new_locals: 0,
        literal: None,
    };
    for &block in blocks {
        let data = &body.basic_blocks[block];
        for stmt in &data.statements {
            trace.statement(&stmt.kind)?;
        }
        match &data.terminator.as_ref()?.kind {
            mir::TerminatorKind::Goto { .. }
            | mir::TerminatorKind::FalseEdge { .. }
            | mir::TerminatorKind::FalseUnwind { .. } => {}
            mir::TerminatorKind::Call { func, args, destination, target: Some(_), .. } => {
                trace.constructor(func, args, destination)?;
            }
            mir::TerminatorKind::Call { func, args, target: None, .. } => {
                trace.panic(func, args)?;
            }
            _ => return None,
        }
    }
    // The lowered program does not create the references. It is only the same
    // as creating them if it reads what they point to.
    let message = trace.literal.unwrap_or_else(message_operand);
    trace.unread.is_empty().then_some((trace.steps, message))
}

/// A value that the blocks of a panic message compute.
#[derive(Clone, PartialEq)]
enum Value<'tcx> {
    /// A constant, or a scalar that a step reads. Formatting it, or what a
    /// reference in it points to, reads no memory that the program can change
    /// (see [`Trace::constant`]).
    Known,
    /// A shared reference to a local of the message.
    RefLocal(mir::Local),
    /// A new shared reference to a place that other blocks use, too.
    RefPlace(mir::Place<'tcx>),
    /// A shared reference that a step copies to this new local.
    RefCopy(usize),
    /// A tuple, an array, an `Option`, or an `AssertKind`.
    Aggregate(Vec<Value<'tcx>>),
    /// A `core::fmt::rt::Argument` that shows a value of this type through this
    /// reference.
    Argument(ty::Ty<'tcx>, Box<Value<'tcx>>),
    /// A `core::fmt::Arguments` with this reference to an array of `Argument`s.
    Arguments(Box<Value<'tcx>>),
    /// A `core::fmt::Arguments` for this string constant.
    Literal(ir::Operand),
}

struct Trace<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &'a mir::Body<'tcx>,
    only_here: &'a [bool],
    /// The values of the locals of the message that are initialized and live.
    values: HashMap<mir::Local, Value<'tcx>>,
    assigned: HashSet<mir::Local>,
    /// References whose targets no step reads yet.
    unread: Vec<Value<'tcx>>,
    steps: Vec<PanicStep<'tcx>>,
    /// How many new locals the steps have so far.
    new_locals: usize,
    /// The literal in the message, if there is one.
    literal: Option<ir::Operand>,
}

impl<'tcx> Trace<'_, 'tcx> {
    fn statement(&mut self, kind: &mir::StatementKind<'tcx>) -> Option<()> {
        match kind {
            mir::StatementKind::StorageLive(local) if !self.only_here[local.as_usize()] => {
                self.steps.push(PanicStep::StorageLive(*local));
            }
            mir::StatementKind::StorageDead(local) if !self.only_here[local.as_usize()] => {
                self.steps.push(PanicStep::StorageDead(*local));
            }
            mir::StatementKind::StorageLive(_) => {}
            mir::StatementKind::StorageDead(local) => {
                self.values.remove(local);
            }
            mir::StatementKind::Assign(assign) => {
                let (place, rvalue) = &**assign;
                let value = self.rvalue(rvalue)?;
                self.assign(place, value)?;
            }
            mir::StatementKind::Nop
            | mir::StatementKind::FakeRead(_)
            | mir::StatementKind::AscribeUserType(..)
            | mir::StatementKind::Coverage(_)
            | mir::StatementKind::ConstEvalCounter
            | mir::StatementKind::BackwardIncompatibleDropHint { .. } => {}
            _ => return None,
        }
        Some(())
    }

    /// Give a local of the message its only value. Other blocks, such as those
    /// that run while the panic unwinds, never see it.
    fn assign(&mut self, place: &mir::Place<'tcx>, value: Value<'tcx>) -> Option<()> {
        let local = place.as_local()?;
        let is_first = self.assigned.insert(local);
        (self.only_here[local.as_usize()] && is_first).then(|| {
            self.values.insert(local, value);
        })
    }

    fn rvalue(&mut self, rvalue: &mir::Rvalue<'tcx>) -> Option<Value<'tcx>> {
        match rvalue {
            mir::Rvalue::Use(operand, _) => self.operand(operand),
            mir::Rvalue::Ref(_, mir::BorrowKind::Shared, place) => self.reference(*place),
            mir::Rvalue::Aggregate(kind, operands) => {
                let is_expected = match **kind {
                    mir::AggregateKind::Tuple | mir::AggregateKind::Array(_) => true,
                    mir::AggregateKind::Adt(def, _, _, _, None) => {
                        is_core_option(self.tcx, def)
                            || core_def_path(self.tcx, def).as_deref()
                                == Some("core::panicking::AssertKind")
                    }
                    _ => false,
                };
                let fields = operands.iter().map(|operand| self.operand(operand));
                fields.collect::<Option<_>>().filter(|_| is_expected).map(Value::Aggregate)
            }
            _ => None,
        }
    }

    /// An operand of an assignment. For a local of the message, a move is the
    /// same as a copy, because MIR does not read the local again: "You should
    /// not emit MIR that may attempt a subsequent second load of this place
    /// without first re-initializing it." For any other local, the step has the
    /// move.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1310-L1327
    fn operand(&mut self, operand: &mir::Operand<'tcx>) -> Option<Value<'tcx>> {
        let place = match operand {
            mir::Operand::Constant(constant) => return self.constant(constant.const_),
            mir::Operand::Copy(place) | mir::Operand::Move(place) => *place,
            mir::Operand::RuntimeChecks(_) => return None,
        };
        if self.only_here[place.local.as_usize()] {
            let mut value = self.values.get(&place.local)?;
            for elem in place.projection {
                let (mir::ProjectionElem::Field(field, _), Value::Aggregate(fields)) =
                    (elem, value)
                else {
                    return None;
                };
                value = fields.get(field.as_usize())?;
            }
            return Some(value.clone());
        }
        // The storage of this place can end before the message is formatted, so
        // this copies a reference, too.
        let ty = place.ty(self.body, self.tcx).ty;
        if !is_scalar(ty) && !matches!(ty.kind(), ty::Ref(_, _, Mutability::Not)) {
            return None;
        }
        let copy = self.copy(ty, operand)?;
        Some(if is_scalar(ty) { Value::Known } else { self.unread(Value::RefCopy(copy)) })
    }

    /// A constant. rustc checks that it is valid, together with what a
    /// reference in it points to. MIR names a static by a constant pointer to
    /// it, which is checked here: the static must be one that always holds the
    /// value of its initializer.
    ///
    /// No other constant leads to a static. Capture refuses a body if one of
    /// its `required_consts`, such as a `const` item or an associated constant,
    /// does. This includes the constants in the fragments that rustc promotes:
    /// "Collect `required_consts` *before* promotion". And the argument for a
    /// const parameter is a value without an address.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/lib.rs#L460-L462
    fn constant(&self, constant: mir::Const<'tcx>) -> Option<Value<'tcx>> {
        if let mir::Const::Val(mir::ConstValue::Scalar(Scalar::Ptr(ptr, _)), _) = constant
            && let GlobalAlloc::Static(def) = self.tcx.global_alloc(ptr.provenance.alloc_id())
        {
            read_rodata_static(self.tcx, def).ok()?;
        }
        Some(Value::Known)
    }

    fn reference(&mut self, place: mir::Place<'tcx>) -> Option<Value<'tcx>> {
        if !self.only_here[place.local.as_usize()] {
            return self.is_plain(place).then(|| self.unread(Value::RefPlace(place)));
        }
        let value = self.values.get(&place.local)?;
        match (place.projection.as_slice(), value) {
            ([], _) => Some(Value::RefLocal(place.local)),
            // Nothing checks what a constant raw pointer points to.
            _ if !self.body.local_decls[place.local].ty.is_ref() => None,
            // A reborrow points to where the original does.
            (
                [mir::ProjectionElem::Deref],
                Value::Known | Value::RefPlace(_) | Value::RefCopy(_),
            ) => Some(value.clone()),
            ([mir::ProjectionElem::Deref], Value::RefLocal(target)) => {
                self.values.contains_key(target).then(|| value.clone())
            }
            _ => None,
        }
    }

    /// Whether `place` is a local, what a reference points to, or a field of
    /// one of these. This leaves out raw pointers, enums, and unions.
    fn is_plain(&self, place: mir::Place<'tcx>) -> bool {
        place.iter_projections().all(|(base, elem)| {
            let ty = base.ty(self.body, self.tcx).ty;
            match elem {
                mir::ProjectionElem::Deref => matches!(ty.kind(), ty::Ref(..)),
                mir::ProjectionElem::Field(..) => match ty.kind() {
                    ty::Tuple(_) => true,
                    ty::Adt(adt, _) => adt.is_struct(),
                    _ => false,
                },
                _ => false,
            }
        })
    }

    /// The arguments of a call. This leaves out other locals than those of the
    /// message, since a call can leave a moved one uninitialized.
    fn arguments(&mut self, args: &[Spanned<mir::Operand<'tcx>>]) -> Option<Vec<Value<'tcx>>> {
        let values = args.iter().map(|arg| {
            let is_message = |place: mir::Place<'tcx>| self.only_here[place.local.as_usize()];
            arg.node.place().is_none_or(is_message).then(|| self.operand(&arg.node))?
        });
        values.collect()
    }

    /// A call that builds a part of the message.
    fn constructor(
        &mut self,
        func: &mir::Operand<'tcx>,
        args: &[Spanned<mir::Operand<'tcx>>],
        destination: &mir::Place<'tcx>,
    ) -> Option<()> {
        let values = self.arguments(args)?;
        let (owner, name, shown) = message_constructor(self.tcx, func)?;
        let value = match (owner.as_str(), name.as_str(), &values[..], shown) {
            ("core::fmt::Arguments", "from_str" | "from_str_nonconst", [Value::Known], None) => {
                let text = &args.first()?.node;
                text.constant()?;
                let text = rvalues::operand(self.tcx, self.typing_env, text).ok()?;
                is_str_constant(&text).then_some(Value::Literal(text))?
            }
            ("core::fmt::Arguments", "new", [Value::Known, arguments], None) => {
                Value::Arguments(Box::new(arguments.clone()))
            }
            // The others do more than store the reference: `from_usize` reads
            // it and can panic, and `new_pointer` shows an address.
            (
                "core::fmt::rt::Argument",
                "new_display" | "new_debug" | "new_octal" | "new_lower_hex" | "new_upper_hex"
                | "new_binary" | "new_lower_exp" | "new_upper_exp",
                [reference],
                Some(ty),
            ) => Value::Argument(ty, Box::new(reference.clone())),
            _ => return None,
        };
        self.assign(destination, value)
    }

    /// The call that panics.
    fn panic(
        &mut self,
        func: &mir::Operand<'tcx>,
        args: &[Spanned<mir::Operand<'tcx>>],
    ) -> Option<()> {
        let args = self.arguments(args)?;
        let (_, generic_args, path) = direct_core_call_callee(self.tcx, func)?;
        let mut types = generic_args.types();
        match (path.as_str(), &args[..], types.next(), types.next()) {
            ("core::panicking::panic_fmt", [message], None, None) => self.show_message(message),
            (
                "core::panicking::panic_display" | "core::panicking::unreachable_display",
                [value],
                Some(ty),
                None,
            ) => self.show(ty, value),
            (
                "core::panicking::assert_failed",
                [_kind, left, right, message],
                Some(left_ty),
                Some(right_ty),
            ) => {
                self.show_message(message)?;
                self.show(left_ty, left)?;
                self.show(right_ty, right)
            }
            _ => None,
        }
    }

    /// Read what formatting reads for an `Arguments` or an `Option` of one.
    fn show_message(&mut self, message: &Value<'tcx>) -> Option<()> {
        match message {
            Value::Literal(text) => {
                self.literal = Some(text.clone());
                Some(())
            }
            Value::Aggregate(fields) => fields.iter().try_for_each(|m| self.show_message(m)),
            Value::Arguments(arguments) => {
                let Value::RefLocal(array) = &**arguments else { return None };
                let Value::Aggregate(arguments) = self.values.get(array)?.clone() else {
                    return None;
                };
                arguments.iter().try_for_each(|argument| match argument {
                    Value::Argument(ty, reference) => self.show(*ty, reference),
                    _ => None,
                })
            }
            _ => None,
        }
    }

    /// Read what formatting reads for a value of type `ty` behind `reference`.
    fn show(&mut self, ty: ty::Ty<'tcx>, reference: &Value<'tcx>) -> Option<()> {
        self.unread.retain(|unread| unread != reference);
        match (*ty.kind(), reference) {
            (ty::Ref(_, behind, _), Value::Known) => self.show(behind, &Value::Known),
            (ty::Ref(_, behind, _), Value::RefLocal(local)) => {
                let value = self.values.get(local)?.clone();
                self.show(behind, &value)
            }
            (ty::Ref(_, behind, _), Value::RefPlace(place)) if place.projection.is_empty() => {
                self.show(behind, &Value::RefPlace(self.tcx.mk_place_deref(*place)))
            }
            // The formatting code of any other type can be the user's.
            _ if !is_scalar(ty) => None,
            (_, Value::Known) => Some(()),
            (_, Value::RefLocal(local)) => {
                matches!(self.values.get(local)?, Value::Known).then_some(())
            }
            (_, Value::RefPlace(place)) => {
                self.copy(ty, &mir::Operand::Copy(*place)).map(|_| ())
            }
            (_, Value::RefCopy(reference)) => {
                self.steps.push(PanicStep::CopyBehind(ty, *reference));
                self.new_locals += 1;
                Some(())
            }
            _ => None,
        }
    }

    /// Copy a scalar or a reference to a new local. Return its number.
    fn copy(&mut self, ty: ty::Ty<'tcx>, operand: &mir::Operand<'tcx>) -> Option<usize> {
        self.is_plain(operand.place()?).then(|| {
            self.steps.push(PanicStep::Copy(ty, operand.clone()));
            self.new_locals += 1;
            self.new_locals - 1
        })
    }

    fn unread(&mut self, reference: Value<'tcx>) -> Value<'tcx> {
        self.unread.push(reference.clone());
        reference
    }
}

fn is_scalar(ty: ty::Ty<'_>) -> bool {
    matches!(ty.kind(), ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_))
}

/// The inherent function of a type in sysroot `core` that `func` names: the
/// path of the type, the name of the function, and the function's type
/// argument.
fn message_constructor<'tcx>(
    tcx: TyCtxt<'tcx>,
    func: &mir::Operand<'tcx>,
) -> Option<(String, rustc_span::Symbol, Option<ty::Ty<'tcx>>)> {
    let (callee, args, _) = direct_core_call_callee(tcx, func)?;
    let owner = tcx.impl_of_assoc(callee)?;
    if tcx.impl_opt_trait_ref(owner).is_some() {
        return None;
    }
    let ty::Adt(adt, _) = *tcx.type_of(owner).instantiate_identity().skip_norm_wip().kind() else {
        return None;
    };
    Some((core_def_path(tcx, adt.did())?, tcx.item_name(callee), args.types().next()))
}
