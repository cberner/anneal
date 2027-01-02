-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_semantics
module
prelude
public import Init.NotationExtra
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Ops
public import Trusted.MirSemantics.Enum
public import Trusted.MirSemantics.Memory
public import Trusted.MirSemantics.Bytes
public import Trusted.MirSemantics.TreeBorrows

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

variable [ByteOrder]
variable [tp : TargetLayoutProfile]

/-!
# Machine State and Entry Initialization (`Trusted.MirSemantics.State`)

Execution frame and machine state types (`FrameState`, `State`), choice
admissibility (`ValidChoice`), storage-marker bounds checks, and entry
initialization (`initState`) for $M_{\text{anneal}}$.
-/

/-- Active execution frame of $M_{\text{anneal}}$, corresponding to
`rustc_const_eval::interpret::Frame`
(`compiler/rustc_const_eval/src/interpret/stack.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`).

- `defId`: index into `Program.bodies` when `sysrootOp? = none`.
- `sysrootOp?`: when `some op`, this frame executes the pinned `core::num`
  sysroot primitive `sysrootNumBody op` rather than a body in `Program.bodies`.
- `retDst?` / `retTarget?`: caller return destination and continuation block for
  non-root callee frames (`none` on the root entry frame). -/
structure FrameState where
  defId : DefId
  blockIdx : BasicBlockId
  stmtIdx : Nat
  locals : List LocalSlot
  sysrootOp? : Option SysrootNumOp := none
  retDst? : Option Place := none
  retTarget? : Option BasicBlockId := none

/-- Running machine state of $M_{\text{anneal}}$: the active execution
frames, caller-visible memory, and the byte-level memory holding the stack
allocations of locals that have been moved into memory (`LocalSlot.indirect`).
`initState` builds the entry state, so `State` has no synthetic pre-entry
variant. -/
structure State where
  frames : List FrameState
  callerMem : CallerMemory := ⟨[]⟩
  mem : MemoryState

/-- Admissible demonic choice predicate at state `s`. -/
noncomputable def ValidChoice (_p : Program) (_s : State) (c : Choice) : Prop :=
  c = 0

/-- Whether statement `stmt` is a `StorageLive` or `StorageDead` marker for
`localId`. -/
noncomputable def stmtHasStorageMarker (localId : LocalId) :
    StatementKind → Bool
  | .storageLive id | .storageDead id => Nat.beq id localId
  | _ => false

/-- Whether any basic block in `body` contains a `StorageLive` or `StorageDead`
annotation for `localId`.

Corresponds to `always_storage_live_locals` in
`compiler/rustc_mir_dataflow/src/impls/storage_liveness.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "Some locals have no `StorageLive` or `StorageDead` statements within the
> entire MIR body. These locals are implicitly allocated for the full duration
> of the function."
> (`compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
> `8144389c895da997dbdecaa635e41d6a50be6ffd`)

and `Miri.Interpreter.CallMachine.alwaysLiveVarsAndTemps`: locals without any
`StorageLive`/`StorageDead` annotation in the body are live for the entire
function activation, whereas annotated non-argument locals start `.dead`. -/
noncomputable def hasStorageAnnotation (body : Body) (localId : LocalId) :
    Bool :=
  body.basicBlocks.any (fun bb =>
    bb.statements.any (stmtHasStorageMarker localId))

/-- Check that every `StorageLive` and `StorageDead` local index in `body` is
strictly less than `body.locals.length`, matching the entry check in
`Miri.Interpreter.CallMachine.alwaysLiveVarsAndTemps`. -/
noncomputable def storageAnnotationsInBounds (body : Body) : Bool :=
  let numLocals := body.locals.length
  body.basicBlocks.all (fun bb =>
    bb.statements.all (fun stmt =>
      match stmt with
      | .storageLive id | .storageDead id => Nat.blt id numLocals
      | _ => true))

/-- Check that every unprojected `Assign(dst, Discriminant(src))` in `body`
whose `src` has an admitted fieldless enum type `.enum ety` (or the type
`core::cmp::Ordering`) and whose `dst` is in bounds has destination type
`.int ety.discrWidth ety.discrSigned` (`.int .i8 true` for `Ordering`, whose
discriminant type is its `#[repr(i8)]`),
matching `rustc`'s MIR well-typedness invariant for `Rvalue::Discriminant`
(`compiler/rustc_const_eval/src/interpret/step.rs` and
`compiler/rustc_const_eval/src/interpret/discriminant.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "Discriminant(place) => {
>     let op = self.eval_place_to_op(*place, None)?;
>     let variant = self.read_discriminant(&op)?;
>     let discr = self.discriminant_for_variant(op.layout.ty, variant)?;
>     self.write_immediate(*discr, &dest)?;
> }"
> (`compiler/rustc_const_eval/src/interpret/step.rs`, `rust-lang/rust`
> `8144389c895da997dbdecaa635e41d6a50be6ffd`)

Because `write_immediate` does not re-check the destination local's `MirTy`
signedness against `op.layout.ty.discriminant_ty(tcx)` (relying on `rustc`'s
MIR typechecker), rejecting ill-typed `Discriminant` destinations statically
at entry keeps both $M_{\text{anneal}}$ and $M_{\text{ref}}$ fail-closed. -/
noncomputable def discriminantTypesValid (body : Body) : Bool :=
  body.basicBlocks.all (fun bb =>
    bb.statements.all (fun stmt =>
      match stmt with
      | .assign dst rv =>
        match rv with
        | .discriminant src =>
          if dst.projection.isEmpty && src.projection.isEmpty then
            match getElem? body.locals src.localId with
            | some srcTy =>
              match srcTy with
              | .enum ety =>
                match getElem? body.locals dst.localId with
                | some dstTy =>
                  if enumAdmitted ety then
                    MirTy.beq dstTy (.int ety.discrWidth ety.discrSigned)
                  else
                    true
                | none => true
              | .ordering =>
                match getElem? body.locals dst.localId with
                | some dstTy => MirTy.beq dstTy (.int .i8 true)
                | none => true
              | _ => true
            | none => true
          else
            true
        | _ => true
      | _ => true))

/-- Check that every `.assert cond ...` terminator in `body` whose condition
is an unprojected in-bounds local or constant literal has type `.bool`,
matching `rustc`'s MIR validator check for `TerminatorKind::Assert` in
`compiler/rustc_mir_transform/src/validate.rs` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "TerminatorKind::Assert { cond, .. } => {
>     let cond_ty = cond.ty(&self.body.local_decls, self.tcx);
>     if cond_ty != self.tcx.types.bool {
>         self.fail(
>             location,
>             format!(
>                 \"encountered non-boolean condition of type {cond_ty} in
>                 `Assert` terminator\"
>             ),
>         );
>     }
> }" -/
noncomputable def assertConditionTypesValid (body : Body) : Bool :=
  body.basicBlocks.all (fun bb =>
    match bb.terminator with
    | .assert cond _ _ _ _ =>
      match cond with
      | .copy p | .move p =>
        if p.projection.isEmpty then
          match getElem? body.locals p.localId with
          | some condTy => MirTy.beq condTy .bool
          | none => true
        else
          true
      | .constant c => MirTy.beq c.ty .bool
    | _ => true)

/-- Profile v2 extension of `discriminantTypesValid`, additionally checking
that `Rvalue.discriminant` on `.option _` writes to `.int .isize true`. -/
noncomputable def discriminantTypesValidV2 (body : Body) : Bool :=
  discriminantTypesValid body &&
  body.basicBlocks.all (fun bb =>
    bb.statements.all (fun stmt =>
      match stmt with
      | .assign dst (.discriminant src) =>
        if dst.projection.isEmpty && src.projection.isEmpty then
          match getElem? body.locals src.localId with
          | some (.option _) =>
            match getElem? body.locals dst.localId with
            | some dstTy => MirTy.beq dstTy (.int .isize true)
            | none => true
          | _ => true
        else
          true
      | _ => true))

/-- Check that every unprojected `Assign(dst, Cast(IntToInt, _, castTy))` in
`body` whose `dst` is in bounds has destination type `castTy`, matching
`rustc`'s MIR well-typedness invariant that an assignment's place and rvalue
have the same type (`StatementKind::Assign` in
`compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "Assignments in which the types of the place and rvalue differ are not
> well-formed."

`Miri.Interpreter.Cast.cast` resolves the cast target layout from `castTy`
only when it differs from the destination type, and `write_immediate` does
not re-check the destination type, so rejecting ill-typed casts statically at
entry keeps both $M_{\text{anneal}}$ and $M_{\text{ref}}$ fail-closed. -/
noncomputable def castTypesValid (body : Body) : Bool :=
  body.basicBlocks.all (fun bb =>
    bb.statements.all (fun stmt =>
      match stmt with
      | .assign dst rv =>
        match rv with
        | .cast .intToInt _ castTy =>
          if dst.projection.isEmpty then
            match getElem? body.locals dst.localId with
            | some dstTy => MirTy.beq dstTy castTy
            | none => true
          else
            true
        | _ => true
      | _ => true))

/-- Pinned left-homogeneity of `Trusted.MirAst.BinOp`, matching
`Miri.MIR.BinOp.leftHomogeneous` and `binop_left_homogeneous` in
`compiler/rustc_const_eval/src/util/mod.rs` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> /// Classify whether an operator is "left-homogeneous", i.e., the LHS has the
> /// same type as the result.

The arms below list the same `true`/`false` partition of operators as that
function's `match`. -/
noncomputable def binOpLeftHomogeneous : BinOp → Bool
  | .add | .addUnchecked | .sub | .subUnchecked | .mul | .mulUnchecked
  | .div | .rem | .bitXor | .bitAnd | .bitOr | .offset
  | .shl | .shlUnchecked | .shr | .shrUnchecked => true
  | .addWithOverflow | .subWithOverflow | .mulWithOverflow
  | .eq | .ne | .lt | .le | .gt | .ge | .cmp => false

/-- Pinned right-homogeneity of `Trusted.MirAst.BinOp`, matching
`Miri.MIR.BinOp.rightHomogeneous` and `binop_right_homogeneous` in
`compiler/rustc_const_eval/src/util/mod.rs` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> /// Classify whether an operator is "right-homogeneous", i.e., the RHS has the
> /// same type as the LHS.

The arms below list the same `true`/`false` partition of operators as that
function's `match`. -/
noncomputable def binOpRightHomogeneous : BinOp → Bool
  | .add | .addUnchecked | .addWithOverflow | .sub | .subUnchecked
  | .subWithOverflow | .mul | .mulUnchecked | .mulWithOverflow | .div | .rem
  | .bitXor | .bitAnd | .bitOr | .eq | .ne | .lt | .le | .gt | .ge
  | .cmp => true
  | .offset | .shl | .shlUnchecked | .shr | .shrUnchecked => false

/-- Pinned homogeneity of `Trusted.MirAst.UnOp` (operand and result share a
type), matching `Miri.MIR.UnOp.homogeneous`. `rustc` has no `util` helper
for unary operators; the rule is `UnOp::ty` in
`compiler/rustc_middle/src/mir/statement.rs` (`rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> UnOp::Not | UnOp::Neg => arg_ty,
> UnOp::PtrMetadata => arg_ty.pointee_metadata_ty_or_projection(tcx), -/
noncomputable def unOpHomogeneous : UnOp → Bool
  | .not | .neg => true
  | .ptrMetadata => false

/-- Check whether an unprojected, in-bounds local operand agrees structurally
with `expected` (leaving constants and projected/out-of-bounds operands
unconstrained). -/
noncomputable def localOperandMatchesTy (locals : List MirTy)
    (opnd : Operand) (expected : MirTy) : Bool :=
  match opnd with
  | .copy p | .move p =>
    if p.projection.isEmpty then
      match getElem? locals p.localId with
      | some srcTy => MirTy.beq srcTy expected
      | none => true
    else
      true
  | .constant _ => true

/-- Resolve the declared `MirTy` of `opnd` when it is an unprojected in-bounds
local or a constant operand. -/
noncomputable def operandTy? (locals : List MirTy) : Operand → Option MirTy
  | .copy p | .move p =>
    if p.projection.isEmpty then getElem? locals p.localId else none
  | .constant c => some c.ty

/-- Check that every unprojected, in-bounds `Assign(dst, rv)` operand whose
layout hint `Miri` caches directly via `known` (`Use`, `BinaryOp`, `UnaryOp` in
`Miri.Interpreter.Rvalue.evalRvalueIntoPlace`) agrees with the declared local
type, matching `rustc`'s MIR well-typedness invariant
(`StatementKind::Assign` in `compiler/rustc_middle/src/mir/syntax.rs`). -/
noncomputable def assignTypesValid (body : Body) : Bool :=
  body.basicBlocks.all (fun bb =>
    bb.statements.all (fun stmt =>
      match stmt with
      | .assign dst rv =>
        if dst.projection.isEmpty then
          match getElem? body.locals dst.localId with
          | none => true
          | some dstTy =>
            match rv with
            | .use opnd => localOperandMatchesTy body.locals opnd dstTy
            | .binaryOp op lhs rhs =>
              let lhsOk : Bool :=
                if binOpLeftHomogeneous op then
                  localOperandMatchesTy body.locals lhs dstTy
                else
                  true
              let rhsOk : Bool :=
                if binOpRightHomogeneous op then
                  match operandTy? body.locals lhs with
                  | none => true
                  | some lTy => localOperandMatchesTy body.locals rhs lTy
                else
                  true
              lhsOk && rhsOk
            | .unaryOp op opnd =>
              if unOpHomogeneous op then
                localOperandMatchesTy body.locals opnd dstTy
              else
                true
            | _ => true
        else
          true
      | _ => true))

/-- Underlying MIR binary operator implemented by each `SysrootNumKind`. -/
noncomputable def sysrootNumBinOp : SysrootNumKind → BinOp
  | .uncheckedAdd => .addUnchecked
  | .uncheckedSub => .subUnchecked
  | .uncheckedMul => .mulUnchecked
  | .wrappingAdd => .add
  | .wrappingSub => .sub
  | .wrappingMul => .mul

/-- Pinned synthetic MIR `Body` for a verified `core::num` sysroot call
(`_0 = binOp(copy _1, copy _2); return`). Matched 1:1 against `core`'s
`tcx.instance_mir` by `anneal-rustc-capture` and loaded into both
$M_{\text{anneal}}$ and $M_{\text{ref}}$ (`dispatch.loadMir`). The source is
`library/core/src/num/uint_macros.rs` (`int_macros.rs` for signed types) in
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`, e.g.:

> pub const unsafe fn unchecked_add(self, rhs: Self) -> Self {
>     assert_unsafe_precondition!(
>         check_language_ub,
>         concat!(stringify!($SelfT), "::unchecked_add cannot overflow"),
> ...
>     // SAFETY: this is guaranteed to be safe by the caller.
>     unsafe {
>         intrinsics::unchecked_add(self, rhs)
>     }
> }

> pub const fn wrapping_add(self, rhs: Self) -> Self {
>     intrinsics::wrapping_add(self, rhs)
> }

The `assert_unsafe_precondition!` branch is dead under capture's flags (UB
checks off; see `verify_sysroot_num_call` in `anneal-rustc-capture`), so the
body reduces to the intrinsic. `unchecked_*` keeps its UB contract through
`.addUnchecked`/`.subUnchecked`/`.mulUnchecked`, which fault `.undefined` on
overflow, and is marked `isUnsafe`. -/
noncomputable def sysrootNumBody (op : SysrootNumOp) : Body :=
  let ty : MirTy := .int op.width op.signed
  let isUnsafe : Bool :=
    match op.kind with
    | .uncheckedAdd | .uncheckedSub | .uncheckedMul => true
    | .wrappingAdd | .wrappingSub | .wrappingMul => false
  {
    identity := "core::num::sysroot"
    isUnsafe := isUnsafe
    argumentCount := 2
    locals := [ty, ty, ty]
    basicBlocks := [{
      statements := [
        .assign ⟨0, []⟩ (.binaryOp (sysrootNumBinOp op.kind)
          (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
      ]
      terminator := .return_
      cleanup := false
    }]
  }

/-- Resolve the `Body` currently executing in `frame` (`sysrootNumBody op` when
`frame.sysrootOp? = some op`, otherwise `p.bodies[frame.defId]`). -/
noncomputable def activeFrameBody (p : Program) (frame : FrameState) :
    Option Body :=
  match frame.sysrootOp? with
  | some op => some (sysrootNumBody op)
  | none => getElem? p.bodies frame.defId

/-- Membership test on a `List Nat` without emitting `._unsafe_rec`. -/
noncomputable def natListContains (x : Nat) : List Nat → Bool
  | [] => false
  | y :: rest => Nat.beq x y || natListContains x rest

/-- Collect the caller places moved by a call's argument list. -/
noncomputable def movePlaceList : List Operand → List Place
  | [] => []
  | .move p :: rest => p :: movePlaceList rest
  | _ :: rest => movePlaceList rest

/-- Pairwise disjointness and empty-projection check across moved argument
places and the call destination place, matching `moveDefinitelyDisjoint` in
`Miri.Interpreter.Call`. -/
noncomputable def placesDisjointAux (seen : List LocalId) : List Place → Bool
  | [] => true
  | p :: rest =>
    if !p.projection.isEmpty || natListContains p.localId seen then
      false
    else
      placesDisjointAux (p.localId :: seen) rest

/-- Pairwise local-disjointness of `.move` call arguments and `dst`, matching
`move_definitely_disjoint` in `eval_callee_and_args`
(`compiler/rustc_const_eval/src/interpret/step.rs`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> // We only have to care about `Move` arguments.
> ...
> if place.is_indirect_first_projection() {
>     // An indirect in-place argument could alias with anything else...
>     break 'move_definitely_disjoint false;
> }
> if !previous_locals.insert(place.local) {
>     // This local is the base for two arguments! They might overlap.
>     break 'move_definitely_disjoint false;
> }

`rustc` then forces possibly-aliasing moved arguments into memory. Profile
version 1 has no in-memory argument passing, so `callTargetAdmitted` requires
this check to succeed and also rejects every projected moved place or
destination. -/
noncomputable def moveDefinitelyDisjoint (args : List Operand) (dst : Place) :
    Bool :=
  placesDisjointAux [] (movePlaceList args ++ [dst])

/-- Static type and constant admissibility of call arguments `args` against
callee parameter types `paramTys`. -/
noncomputable def callArgsMatchBody (bodyLocals : List MirTy) :
    List Operand → List MirTy → Bool
  | [], [] => true
  | opnd :: restArgs, paramTy :: restParams =>
    let argOk : Bool :=
      match opnd with
      | .copy place | .move place =>
        if !place.projection.isEmpty then
          false
        else
          match getElem? bodyLocals place.localId with
          | some argTy => MirTy.beq argTy paramTy
          | none => false
      | .constant c =>
        MirTy.beq c.ty paramTy &&
          match evalConstLit c.ty c.lit with
          | .ok _ => true
          | .error _ => false
    argOk && callArgsMatchBody bodyLocals restArgs restParams
  | _, _ => false

/-- Static admissibility of a single call site inside `body` against resolved
`calleeBody`. It statically over-approximates the dynamic checks that `rustc`
performs when it builds the callee frame (`init_stack_frame` and
`pass_argument` in `compiler/rustc_const_eval/src/interpret/call.rs`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> /// Initialize a single callee argument, checking the types for compatibility.

Here argument, parameter, destination and return types must be identical
supported scalar or unit types, not merely ABI-compatible, and the argument
count must equal the callee's `argumentCount`. -/
noncomputable def callTargetAdmitted (body : Body) (bb : BasicBlock)
    (calleeBody : Body) (args : List Operand) (dst : Place)
    (target : Option BasicBlockId) (unwind : UnwindAction) : Bool :=
  !bb.cleanup &&
    (match unwind with | .cleanup _ => false | _ => true) &&
    (match target with
     | none => true
     | some tgt => Nat.blt tgt body.basicBlocks.length) &&
    dst.projection.isEmpty &&
    moveDefinitelyDisjoint args dst &&
    Nat.beq args.length calleeBody.argumentCount &&
    Nat.blt calleeBody.argumentCount calleeBody.locals.length &&
    (match getElem? body.locals dst.localId, getElem? calleeBody.locals 0 with
     | some dstTy, some retTy =>
       isSupportedScalarOrUnitTy dstTy && MirTy.beq dstTy retTy
     | _, _ => false) &&
    callArgsMatchBody body.locals args
      ((calleeBody.locals.drop 1).take calleeBody.argumentCount)

/-- Check that every `.call` and `.sysrootCall` terminator in `body` resolves
to a valid target body with matching signature, disjoint moved places and
destination, valid return block, and non-cleanup unwind action.

A `.call` target must also be a safe function (`isUnsafe = false`). Calling an
`unsafe fn` is sound only if the caller establishes the callee's safety
contract, and $M_{\text{anneal}}$ executes the callee's MIR without checking
the callee's `Specs.safety` at the call site, so a caller could otherwise be
verified while violating a contract that the callee's MIR does not enforce.
Such programs fail closed at `initState`. The pinned `core::num` bodies behind
`.sysrootCall` are exempt: their only safety contract (no overflow for
`unchecked_*`) is enforced by `.addUnchecked`/`.subUnchecked`/`.mulUnchecked`
faulting `.undefined`. -/
noncomputable def callsAdmitted (p : Program) (body : Body) : Bool :=
  body.basicBlocks.all (fun bb =>
    match bb.terminator with
    | .call callee args dst target unwind =>
      match getElem? p.bodies callee with
      | none => false
      | some calleeBody =>
        !calleeBody.isExternal &&
          !calleeBody.isUnsafe &&
          callTargetAdmitted body bb calleeBody args dst target unwind
    | .sysrootCall op args dst target unwind =>
      callTargetAdmitted body bb (sysrootNumBody op) args dst target unwind
    | _ => true)

/-- Whether `body` contains any `.call` or `.sysrootCall` terminator. -/
noncomputable def bodyHasAnyCall (body : Body) : Bool :=
  body.basicBlocks.any (fun bb =>
    match bb.terminator with
    | .call _ _ _ _ _ | .sysrootCall _ _ _ _ _ => true
    | _ => false)

/-- Single-body static admission predicate for `(p, body)`. -/
noncomputable def singleBodyStaticAdmitted (p : Program) (body : Body) : Bool :=
  Nat.beq p.pointerWidthBits 64 &&
    Nat.beq p.mirProfileVersion 1 &&
    !stringIsEmpty body.identity &&
    !body.isExternal &&
    !body.basicBlocks.isEmpty &&
    Nat.blt body.argumentCount body.locals.length &&
    storageAnnotationsInBounds body &&
    discriminantTypesValid body &&
    castTypesValid body &&
    assertConditionTypesValid body &&
    body.locals.all isSupportedScalarOrUnitTy &&
    callsAdmitted p body

/-- Static admission predicate for bodies participating in a calling program
(`singleBodyStaticAdmitted` plus `assignTypesValid`). -/
noncomputable def callBodyStaticAdmitted (p : Program) (body : Body) : Bool :=
  singleBodyStaticAdmitted p body && assignTypesValid body

/-- Whenever `body` contains any call terminator, require `assignTypesValid` on
`body` and require every body in `p.bodies` to satisfy
`callBodyStaticAdmitted p` so caller and transitive callees are all admitted at
entry. -/
noncomputable def allCallBodiesStaticAdmitted (p : Program) (body : Body) :
    Bool :=
  if bodyHasAnyCall body then
    assignTypesValid body && p.bodies.all (callBodyStaticAdmitted p)
  else
    true

/-- Initialize the local slots of `body` at function entry (`idx = 0 ..
body.locals.length - 1`), matching `Miri.Interpreter.CallMachine` (`pushRaw`,
`alwaysLiveVarsAndTemps`, `pushDone`) and
`compiler/rustc_const_eval/src/interpret/stack.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "self.storage_live(mir::RETURN_PLACE)?;
> let body = self.body();
> let always_live = always_storage_live_locals(body);
> for local in body.vars_and_temps_iter() {
>     if always_live.contains(local) {
>         self.storage_live(local)?;
>     }
> }"
> (`compiler/rustc_const_eval/src/interpret/stack.rs`, `rust-lang/rust`
> `8144389c895da997dbdecaa635e41d6a50be6ffd`)

- `_0` (return place): `liveUninitSlot ty`.
- `_1 .. _argumentCount` (parameters): `.immediate (some arg)`.
- `> argumentCount`: `.dead` if `hasStorageAnnotation body idx`, else
  `liveUninitSlot ty`. -/
noncomputable def initLocalsLoop (body : Body) (args : List Val) :
    Nat → List MirTy → List LocalSlot
  | _, [] => []
  | idx, ty :: rest =>
      let slot : LocalSlot :=
        if Nat.beq idx 0 then
          liveUninitSlot ty
        else if Nat.ble idx body.argumentCount then
          match getElem? args (idx - 1) with
          | some v => .immediate (some v)
          | none => .dead
        else if hasStorageAnnotation body idx then
          .dead
        else
          liveUninitSlot ty
      slot :: initLocalsLoop body args (idx + 1) rest

/-- Entry initialization (`initState p q`):
Validates the 64-bit target layout (`p.pointerWidthBits = 64`), the MIR
semantic profile version (`p.mirProfileVersion = 1`; see
`Trusted.MirAst.Program`), entry body existence, non-empty basic blocks,
in-bounds storage annotations, well-typed `Discriminant` and `Cast`
destinations, supported local types, empty `callerMem`, and
well-typed `q.args`. Returns `.error .unsupported` if any static/entry
precondition fails. The entry state's memory is `entryMemory`. -/
noncomputable def initState (p : Program) (q : Query) :
    Except FaultKind State :=
  if !Nat.beq p.pointerWidthBits 64 || !Nat.beq p.mirProfileVersion 1 then
    .error .unsupported
  else if !q.callerMem.allocations.isEmpty then
    .error .unsupported
  else
    match getElem? p.bodies p.entryDefId with
    | none => .error .unsupported
    | some body =>
      if body.isExternal || body.basicBlocks.isEmpty then
        .error .unsupported
      else if !Nat.blt body.argumentCount body.locals.length then
        .error .unsupported
      else if !storageAnnotationsInBounds body then
        .error .unsupported
      else if !discriminantTypesValid body then
        .error .unsupported
      else if !castTypesValid body then
        .error .unsupported
      else if !assertConditionTypesValid body then
        .error .unsupported
      else if !body.locals.all isSupportedScalarOrUnitTy then
        .error .unsupported
      else if !callsAdmitted p body then
        .error .unsupported
      else if !allCallBodiesStaticAdmitted p body then
        .error .unsupported
      else
        let paramTys := (body.locals.drop 1).take body.argumentCount
        if !checkArgsMatch q.args paramTys then
          .error .unsupported
        else
          let locals := initLocalsLoop body q.args 0 body.locals
          let frame : FrameState := {
            defId := p.entryDefId
            blockIdx := 0
            stmtIdx := 0
            locals := locals
          }
          .ok {
            frames := [frame]
            callerMem := q.callerMem
            mem := entryMemory
          }

/-- Profile v2 entry initialization (`initStateV2 p q`):
Validates `p.pointerWidthBits = tp.ptrBits`, `p.mirProfileVersion = 2`, caller
memory allocation invariants (`validCallerMemory q.callerMem`), Profile v2 local
types (including direct byte views), argument types (`checkArgsMatchV2`), and
reference validity + mutable-borrow disjointness (`refsValidInMemList`,
`spansPairwiseDisjoint`).

`initStateV2` does not re-check the restrictions on mixing reference and
raw-pointer locals (`bodyMixesRefsAndRawPtrsV2`, defined later here).
`BodyVerifiedV2` requires `BodyStaticAdmittedV2`, which includes that check,
before it says anything about executions. -/
noncomputable def initStateV2 (p : Program) (q : Query) :
    Except FaultKind State :=
  if !Nat.beq p.pointerWidthBits tp.ptrBits || !Nat.beq p.mirProfileVersion 2 then
    .error .unsupported
  else if !validCallerMemory q.callerMem then
    .error .unsupported
  else
    match getElem? p.bodies p.entryDefId with
    | none => .error .unsupported
    | some body =>
      if body.isExternal || body.basicBlocks.isEmpty then
        .error .unsupported
      else if !Nat.blt body.argumentCount body.locals.length then
        .error .unsupported
      else if !storageAnnotationsInBounds body then
        .error .unsupported
      else if !discriminantTypesValidV2 body then
        .error .unsupported
      else if !castTypesValid body then
        .error .unsupported
      else if !assertConditionTypesValid body then
        .error .unsupported
      else if !(body.locals.all isSupportedV2LocalTy ||
          byteViewLocalsV2 body.argumentCount body.locals ||
          prefixLocalsV2 body.argumentCount body.locals) then
        .error .unsupported
      else if !((p.vtables.isEmpty && body.vtables.isEmpty) ||
          vtableDescListBeq body.vtables p.vtables) then
        .error .unsupported
      else
        let paramTys := (body.locals.drop 1).take body.argumentCount
        if !checkArgsMatchV2 q.args paramTys then
          .error .unsupported
        else
          let entryMem := entryMemoryForArgsV2 q.callerMem paramTys q.args
          if !(if !tyListHasDynV2 paramTys then
                refsValidInMemList entryMem paramTys q.args
               else
                refsValidInMemListWithVTables body.vtables entryMem paramTys q.args) ||
              !spansPairwiseDisjoint
                (if !tyListHasDynV2 paramTys then
                  valueAccessSpansList entryMem paramTys q.args
                 else
                  valueAccessSpansListWithVTables body.vtables entryMem paramTys q.args) then
            .error .undefined
          else
            let locals := initLocalsLoop body q.args 0 body.locals
            let frame : FrameState := {
              defId := p.entryDefId
              blockIdx := 0
              stmtIdx := 0
              locals := locals
            }
            .ok {
              frames := [frame]
              callerMem := q.callerMem
              mem := entryMem
            }

mutual
  /-- Return `true` when `ty` is a reference, a `Box` (which the aliasing
  models treat like a unique reference), or a `Vec` (whose buffer pointer is
  `Unique` too), or an option, range, tuple, struct, or fixed-size array
  containing one. In Profile v2, no body that holds one of these may also hold a
  raw pointer (`bodyMixesRefsAndRawPtrsV2`), so none can reach the handle bytes
  of a `Vec`. Kept exhaustive over `MirTy` so adding new aggregate/container
  constructors forces updating reference tracking. -/
  noncomputable def tyHasRefV2 : MirTy → Bool
    | .ref _ _ => true
    | .array elem _ => tyHasRefV2 elem
    | .option e | .rangeTo e | .rangeFrom e | .range e => tyHasRefV2 e
    | .box _ => true
    | .tuple fs => tyListHasRefV2 fs
    | .struct_ _ fs | .adtEnum _ fs => tyListHasRefV2 fs
    | .union_ _ fs => tyListHasRefV2 fs
    | .recAdt _ defn => tyHasRefV2 defn
    | .unsafeCell p => tyHasRefV2 p
    | .atomic _ => false
    | .vec _ => true
    -- A back edge is under a `Box` or `Vec` of its binder, already counted.
    | .bool
    | .int _ _
    | .nonZero _ _
    | .float _
    | .simd _ _ _
    | .unit
    | .never
    | .char
    | .ordering
    | .enum _
    | .rawPtr _ _
    | .slice _
    | .str
    | .recSelf _
    | .dynTrait _
    | .dynMetadata _
    | .fmtFormatter | .opaqueBoxedError | .opaquePanicLocation | .opaqueHandle _
    | .fnDef _
    | .fnPtr _
    | .unsupported => false

  noncomputable def tyListHasRefV2 : List MirTy → Bool
    | [] => false
    | t :: ts => tyHasRefV2 t || tyListHasRefV2 ts
end

/-- Return `true` when projection element `e` reads local `lid` (an `.index`
projection's index local). -/
noncomputable def projElemMentionsLocalV2 (lid : LocalId) :
    ProjectionElem → Bool
  | .index i => Nat.beq i lid
  | .deref | .field _ _ | .constantIndex _ _ _ | .subslice _ _ _
  | .downcast _ | .unsupported =>
    false

/-- Return `true` when `p` accesses local `lid`, as its base local or as the
index local of an `.index` projection. -/
noncomputable def placeMentionsLocalV2 (lid : LocalId) (p : Place) : Bool :=
  Nat.beq p.localId lid || p.projection.any (projElemMentionsLocalV2 lid)

/-- Return `true` when `opnd` reads or moves from local `lid`. -/
noncomputable def operandMentionsLocalV2 (lid : LocalId) : Operand → Bool
  | .copy p | .move p => placeMentionsLocalV2 lid p
  | .constant _ => false

/-- Return `true` when any operand in `ops` mentions local `lid`. -/
noncomputable def operandListMentionsLocalV2 (lid : LocalId) :
    List Operand → Bool
  | [] => false
  | op :: ops =>
    operandMentionsLocalV2 lid op || operandListMentionsLocalV2 lid ops

/-- Return `true` when `rv` mentions local `lid` in any operand or place. -/
noncomputable def rvalueMentionsLocalV2 (lid : LocalId) : Rvalue → Bool
  | .use op | .useRetag op | .unaryOp _ op | .cast _ op _
  | .reifyFnPtr _ op _
  | .repeat_ op _ _ | .aggregateRangeTo _ op | .aggregateRangeFrom _ op
  | .aggregateUnion _ _ op =>
    operandMentionsLocalV2 lid op
  | .binaryOp _ lhs rhs =>
    operandMentionsLocalV2 lid lhs || operandMentionsLocalV2 lid rhs
  | .discriminant p | .ref _ p | .addressOf _ p | .fakeAddressOf p =>
    placeMentionsLocalV2 lid p
  | .aggregateRange _ startOp endOp =>
    operandMentionsLocalV2 lid startOp || operandMentionsLocalV2 lid endOp
  | .aggregateRawPtr _ _ dataOp metaOp =>
    operandMentionsLocalV2 lid dataOp || operandMentionsLocalV2 lid metaOp
  | .aggregateOption _ _ (some op) => operandMentionsLocalV2 lid op
  | .aggregateOption _ _ none | .aggregateOrdering _ => false
  | .aggregateTuple ops | .aggregateArray _ ops | .aggregateStruct _ ops
  | .aggregateAdtEnum _ _ ops =>
    operandListMentionsLocalV2 lid ops
  | .unsupported => false

/-- Return `true` when `term` mentions local `lid` in any operand or
destination place. -/
noncomputable def terminatorMentionsLocalV2 (lid : LocalId) :
    TerminatorKind → Bool
  | .goto _ | .return_ | .unreachable | .unwindResume | .unsupported => false
  | .switchInt discr _ => operandMentionsLocalV2 lid discr
  | .assert cond _ _ _ _ => operandMentionsLocalV2 lid cond
  | .call _ args dst _ _ | .coreCall _ args dst _ _
  | .sysrootCall _ args dst _ _ | .callNe _ args dst _ _
  | .callVia _ _ args dst _ _ | .vtableCall _ _ args dst _ _
  | .osSync _ args dst _ _ =>
    operandListMentionsLocalV2 lid args || placeMentionsLocalV2 lid dst
  | .callIndirect _ func args dst _ _ =>
    operandMentionsLocalV2 lid func ||
      operandListMentionsLocalV2 lid args ||
      placeMentionsLocalV2 lid dst
  | .drop place _ _ => placeMentionsLocalV2 lid place

/-- IntoIter owns the original vector. Its private position counts
consumed pairs. Only the whole cursor can be moved or dropped. -/
noncomputable def isPairCursorTb : MirTy → Bool
  | .struct_ ⟨id, 32, 3, [0, 24]⟩ [.vec elem, .int .isize false] =>
    sliceIteratorIdV2 id && isBytePairTb elem
  | _ => false

/-- The private adapter layouts are the same in both modes. Only the
stored pair type has a mode-specific representation. -/
noncomputable def isBufferCursorTb := isBufferCursorWith isBytePairTb

/-- A private Map on a whole usize slice stores the slice loan and
the mapper's single shared struct borrow. Capture verifies the closure
identity and the unobservable cursor's size and alignment.
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/core/src/iter/adapters/map.rs:61-65
> pub struct Map<I, F> {
>     pub(crate) iter: I,
>     f: F,
-/
noncomputable def isIndexMapTb : MirTy → Bool
  | .struct_ ⟨id, 24, 3, [0, 16]⟩ [.ref .shared (.slice (.int .isize false)),
      .struct_ ⟨env, 8, 3, [0]⟩ [.ref .shared (.struct_ _ _)]] =>
    sliceIteratorIdV2 id && Nat.ble env 4294967295
  | _ => false


/-- Logical states for Iter<u8>, Zip and TakeWhile. The first two
fields of Zip denote the two slice iterators. Its actual length and
index are private. TakeWhile starts with its flag clear and stores the
identity of a zero-sized predicate. We admit no projected uses. -/
noncomputable def isByteIterTb : MirTy → Bool
  | .struct_ ⟨id, 16, 3, [0]⟩ [.ref .shared (.slice (.int .i8 false))] =>
    sliceIteratorIdV2 id
  | _ => false

noncomputable def isByteZipTb : MirTy → Bool
  | .struct_ ⟨id, 48, 3, [0, 16]⟩ [.ref .shared (.slice (.int .i8 false)),
      .ref .shared (.slice (.int .i8 false))] => sliceIteratorIdV2 id
  | _ => false

noncomputable def isPrefixCursorTb : MirTy → Bool
  | .struct_ ⟨id, 56, 3, [0, 16, 32]⟩ [.ref .shared (.slice (.int .i8 false)),
      .ref .shared (.slice (.int .i8 false)), .struct_ ⟨_, 0, 0, []⟩ []] =>
    sliceIteratorIdV2 id
  | _ => false

noncomputable def isPrivateIteratorTy (ty : MirTy) : Bool :=
  isScalarIteratorState ty || isOwnedKeyCursor ty || isFrameCursor ty || isPairCursorV2 ty || isPairCursorTb ty ||
    isRingCursorV2 ty || isEntryMapV2 ty || isBoundCursorV2 ty ||
    isChildMapV2 ty || isChildChainV2 false ty || isChildChainV2 true ty ||
    isSharedRecordCursor ty || isRecordIntoIter ty || isPathCursor ty ||
    isPathZip ty || isRangeMapV2 ty ||
    isBufferCursorTb ty || isBufferCursorV2 ty || isIndexMapTb ty ||
    isPrefixCursorTb ty

/-- Mirror capture's closed use list for a local cursor or its mutable
borrow. Only whole moves and reborrows can propagate the private state.
The generic mention checks include index locals and projected destinations. -/
noncomputable def iteratorLocalV2 : MirTy → Bool
  | .ref .mut t => isPrivateIteratorTy t
  | t => isPrivateIteratorTy t

noncomputable def iteratorStmtValidV2 (tys : List MirTy) (lid : LocalId) :
    StatementKind → Bool
  | .assign dst rv =>
    if placeMentionsLocalV2 lid dst || rvalueMentionsLocalV2 lid rv then
      dst.projection.isEmpty &&
        (match getElem? tys dst.localId with
         | some t => iteratorLocalV2 t
         | none => false) &&
        match rv with
        | .use (.move src) | .useRetag (.move src) => src.projection.isEmpty
        | .ref .mut src =>
          match src.projection with
          | [] | [.deref] => true
          | _ => false
        | _ => false
    else true
  | .placeMention p => !placeMentionsLocalV2 lid p || p.projection.isEmpty
  | .intrinsicAssume op => !operandMentionsLocalV2 lid op
  | .intrinsicCopyNonoverlapping _ s d n => !operandListMentionsLocalV2 lid [s, d, n]
  | .setDiscriminant p _ => !placeMentionsLocalV2 lid p
  | .storageLive _ | .storageDead _ | .nop => true
  | .unsupported => false

noncomputable def iteratorTermValidV2 (ty : MirTy) (lid : LocalId)
    (term : TerminatorKind) : Bool :=
  !terminatorMentionsLocalV2 lid term ||
    match term with
    | .coreCall op args dst _ _ =>
      dst.projection.isEmpty &&
        args.all (fun arg => match arg with
          | .move p | .copy p => p.projection.isEmpty
          | .constant _ => true) &&
        match op with
        | .sliceIter | .sliceChunksExact | .sliceEnumerate | .sliceZip
        | .sliceIntoIter | .sliceNext | .sliceWindows
        | .sliceTake | .sliceMap | .iterChain | .sliceTakeWhile | .vecIntoIter
        | .vecIntoIterRev | .vecIntoIterNextBack
        | .vecIntoIterNext | .vecCollectOwned => true
        | _ => false
    | .call _ [.move ⟨it, []⟩, k, v, n] dst (some _) _ =>
      isPairMapV2 ty && Nat.beq lid it && !placeMentionsLocalV2 lid dst &&
        !operandListMentionsLocalV2 lid [k, v, n]
    | .callVia (.pathCollect mapper name) _ [.move ⟨id, []⟩] dst (some _) _ =>
      Nat.beq lid id && dst.projection.isEmpty && !Nat.beq lid dst.localId &&
        !stringIsEmpty name && isFrameCursor ty && (match ty with
          | .struct_ _ [_, .fnDef stored] => Nat.beq mapper stored
          | _ => false)
    | .callVia .collectMap _ [.move ⟨id, []⟩] dst (some _) _ =>
      Nat.beq lid id && dst.projection.isEmpty && !Nat.beq lid dst.localId &&
        (isEntryMapV2 ty || isRangeMapV2 ty || isBoundCursorV2 ty)
    | .callVia (.chainNext _) _ [.move ⟨id, []⟩] dst (some _) _ =>
      Nat.beq lid id && dst.projection.isEmpty && !Nat.beq lid dst.localId &&
        (match ty with | .ref .mut it => isChildChainV2 true it | _ => false)
    | .callVia .mapNext _ [.move ⟨id, []⟩] dst (some _) _ =>
      Nat.beq lid id && dst.projection.isEmpty && !Nat.beq lid dst.localId &&
        (match ty with | .ref .mut it => isPairMapV2 it | _ => false)
    | .call _ [arg] dst (some _) _ =>
      isEntryMapV2 ty && Nat.beq dst.localId lid && dst.projection.isEmpty &&
        !operandMentionsLocalV2 lid arg
    | .callVia .prefixCount _ [.move ⟨id, []⟩] dst _ _ =>
      Nat.beq lid id && dst.projection.isEmpty && !Nat.beq lid dst.localId &&
        isPrefixCursorTb ty
    | .callVia .extendMap _ [.move ⟨recv, []⟩, .move ⟨id, []⟩] dst _ _ =>
      Nat.beq lid id && !Nat.beq recv lid && dst.projection.isEmpty &&
        !Nat.beq lid dst.localId && isRangeMapV2 ty
    | .callVia .mappedSum _ [.move ⟨id, []⟩] dst _ _ =>
      Nat.beq lid id && dst.projection.isEmpty && !Nat.beq lid dst.localId &&
        (isBufferCursorTb ty || isBufferCursorV2 ty || isIndexMapTb ty)
    | .callVia .windowsAll _ [.move ⟨id, []⟩, f] dst _ _
    | .callVia .windowsAll _ [.copy ⟨id, []⟩, f] dst _ _ =>
      Nat.beq lid id && dst.projection.isEmpty && !Nat.beq lid dst.localId &&
        !operandMentionsLocalV2 lid f
    | .drop p _ _ => p.projection.isEmpty &&
      (isPairCursorTb ty || isPairCursorV2 ty || isRecordIntoIter ty || isPathCursor ty)
    | _ => false

mutual
  /-- Capture only introduces a cursor at the top level of a local, or
  behind one mutable borrow. Reject hidden cursors in aggregate types
  before looking for uses of whole locals. -/
  noncomputable def containsIteratorV2 : MirTy → Bool
    | .struct_ l fs =>
      isPrivateIteratorTy (.struct_ l fs) || fieldsContainIteratorV2 fs
    | .tuple fs | .union_ _ fs | .adtEnum _ fs => fieldsContainIteratorV2 fs
    | .ref _ t | .rawPtr _ t | .slice t | .array t _ | .vec t | .box t
    | .rangeTo t | .rangeFrom t | .range t | .option t | .recAdt _ t
    | .unsafeCell t | .atomic t => containsIteratorV2 t
    | _ => false

  noncomputable def fieldsContainIteratorV2 : List MirTy → Bool
    | [] => false
    | t :: ts => containsIteratorV2 t || fieldsContainIteratorV2 ts
end

/-- The only returned cursor is the private entry map produced by
its factory. All uses must leave the cursor representation sealed. -/
noncomputable def iteratorUsesValidFromV2 (body : Body) : Nat → List MirTy → Bool
  | _, [] => true
  | lid, t :: ts =>
    (!containsIteratorV2 t ||
      (iteratorLocalV2 t && (Nat.blt body.argumentCount lid ||
        (Nat.beq lid 1 && isPairMapV2 t && isPlannerBody body.argumentCount body.locals) ||
        (Nat.beq lid 0 && Nat.beq body.argumentCount 1 && isEntryMapV2 t)) &&
        body.basicBlocks.all (fun bb =>
        bb.statements.all (iteratorStmtValidV2 body.locals lid) &&
          iteratorTermValidV2 t lid bb.terminator))) &&
      iteratorUsesValidFromV2 body (lid + 1) ts

noncomputable def bodyIteratorUsesValidV2 (body : Body) : Bool :=
  iteratorUsesValidFromV2 body 0 body.locals

mutual
  /-- Return `true` when `p` holds for a struct type in `ty`, or in the type
  that a pointer in it leads to. -/
  noncomputable def tyHasStructV2 (p : MirTy → Bool) : MirTy → Bool
    | .struct_ l fs => p (.struct_ l fs) || tyListHasStructV2 p fs
    | .tuple fs | .union_ _ fs | .adtEnum _ fs => tyListHasStructV2 p fs
    | .ref _ t | .rawPtr _ t | .slice t | .array t _ | .vec t | .box t
    | .rangeTo t | .rangeFrom t | .range t | .option t | .recAdt _ t
    | .unsafeCell t | .atomic t => tyHasStructV2 p t
    | _ => false

  noncomputable def tyListHasStructV2 (p : MirTy → Bool) : List MirTy → Bool
    | [] => false
    | t :: ts => tyHasStructV2 p t || tyListHasStructV2 p ts
end

/-- Return `true` when only the library may make a value of type `ty` or get to
its bytes: it is the private state of an iterator, or an `Enumerate`, whose
count the loops that capture runs for `Iterator::fold` and `Iterator::count`
rely on. -/
noncomputable def isLibraryIteratorV2 (ty : MirTy) : Bool :=
  isIteratorStateV2 ty || isEnumerateV2 ty

/-- Return `true` when a value of type `ty` holds the private state of an
iterator or an `Enumerate` (`isLibraryIteratorV2`), or a pointer in it leads to
one. -/
noncomputable def holdsIteratorStateV2 : MirTy → Bool :=
  tyHasStructV2 isLibraryIteratorV2

/-- Return `true` when a body may use a place of type `ty` only as a whole: it
is the private state of an iterator, or a union that holds one. A field of such
a union shows the bytes of the state in another field, or is a state that was
built from other bytes. -/
noncomputable def hidesIteratorStateV2 (ty : MirTy) : Bool :=
  isIteratorStateV2 ty ||
    match ty with
    | .union_ _ _ => holdsIteratorStateV2 ty
    | _ => false

/-- The type of the place that `ps` projects out of a place of type `ty`, or
`none` when it is a part of a place that `hidesIteratorStateV2` keeps whole. A
`.field` projection with another type than the field's faults on execution
(`projectOneElemV2`, `projectMemoryLayoutV2`, `stepProjectedTyV2`), so its own
type is taken here. -/
noncomputable def projectOpaqueTyV2 : MirTy → List ProjectionElem → Option MirTy
  | ty, [] => some ty
  | ty, p :: ps =>
    if hidesIteratorStateV2 ty then none
    else
      match p, ty with
      | .deref, .ref _ t | .deref, .rawPtr _ t | .deref, .box t
      | .index _, .array t _ | .index _, .slice t
      | .constantIndex _ _ _, .array t _ | .constantIndex _ _ _, .slice t
      | .field _ t, _ => projectOpaqueTyV2 t ps
      | .subslice _ _ _, .array t _ | .subslice _ _ _, .slice t =>
        projectOpaqueTyV2 (.slice t) ps
      | .downcast _, _ => projectOpaqueTyV2 ty ps
      | _, _ => none

/-- The type of `p`, unless it is a part of the state of an iterator or of a
union that holds one. -/
noncomputable def opaquePlaceTyV2 (locals : List MirTy) (p : Place) :
    Option MirTy :=
  match getElem? locals p.localId with
  | some ty => projectOpaqueTyV2 ty p.projection
  | none => none

/-- The type of `op`, unless `opaquePlaceTyV2` has none for its place, or it is
a constant that holds the state of an iterator. -/
noncomputable def opaqueOperandTyV2 (locals : List MirTy) :
    Operand → Option MirTy
  | .copy p | .move p => opaquePlaceTyV2 locals p
  | .constant c => if holdsIteratorStateV2 c.ty then none else some c.ty

/-- Return `true` when `ty` is known and holds no private iterator state. -/
noncomputable def isIteratorFreeV2 : Option MirTy → Bool
  | some ty => !holdsIteratorStateV2 ty
  | none => false

/-- Return `true` when `ops` are the fields of a new `Enumerate`, whose count is
the constant 0. -/
noncomputable def startsAtZeroV2 : List Operand → Bool
  | [_, .constant ⟨_, .scalar bits⟩] => Nat.beq bits.toNat 0
  | _ => false

/-- Return `true` when `rv` neither reads nor builds the private state of an
iterator: it projects no field of one, builds none from its fields, takes no
raw pointer or cast of a type that holds one, and builds no union that holds
one, nor one from it. Moves, copies, borrows, and other aggregates that hold a
whole iterator keep it opaque.

The library's methods do project the fields of an `Enumerate`, and `enumerate`
makes one (`library/core/src/iter/adapters/enumerate.rs:23-25`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub(in crate::iter) const fn new(iter: I) -> Enumerate<I> {
>     Enumerate { iter, count: 0 }
> }"

So `rv` may build one with the count 0 only. -/
noncomputable def rvalueIteratorsOpaqueV2 (locals : List MirTy) :
    Rvalue → Bool
  | .use op | .useRetag op | .unaryOp _ op | .repeat_ op _ _
  | .aggregateRangeTo _ op | .aggregateRangeFrom _ op
  | .aggregateOption _ _ (some op) =>
    (opaqueOperandTyV2 locals op).isSome
  | .binaryOp _ a b | .aggregateRange _ a b =>
    (opaqueOperandTyV2 locals a).isSome && (opaqueOperandTyV2 locals b).isSome
  | .cast _ op ty | .reifyFnPtr _ op ty =>
    isIteratorFreeV2 (opaqueOperandTyV2 locals op) && !holdsIteratorStateV2 ty
  | .discriminant p | .ref _ p => (opaquePlaceTyV2 locals p).isSome
  | .addressOf _ p | .fakeAddressOf p =>
    isIteratorFreeV2 (opaquePlaceTyV2 locals p)
  | .aggregateStruct ty ops =>
    !isIteratorStateV2 ty && (!isEnumerateV2 ty || startsAtZeroV2 ops) &&
      ops.all (fun op => (opaqueOperandTyV2 locals op).isSome)
  | .aggregateTuple ops | .aggregateArray _ ops | .aggregateAdtEnum _ _ ops =>
    ops.all (fun op => (opaqueOperandTyV2 locals op).isSome)
  | .aggregateUnion ty _ op =>
    !holdsIteratorStateV2 ty && isIteratorFreeV2 (opaqueOperandTyV2 locals op)
  | .aggregateRawPtr ty _ data metadata =>
    !holdsIteratorStateV2 ty &&
      isIteratorFreeV2 (opaqueOperandTyV2 locals data) &&
      isIteratorFreeV2 (opaqueOperandTyV2 locals metadata)
  | .aggregateOption _ _ none | .aggregateOrdering _ => true
  | .unsupported => false

/-- `rvalueIteratorsOpaqueV2` for a statement. An untyped copy would show the
bytes of an iterator. -/
noncomputable def stmtIteratorsOpaqueV2 (locals : List MirTy) :
    StatementKind → Bool
  | .assign dst rv =>
    (opaquePlaceTyV2 locals dst).isSome && rvalueIteratorsOpaqueV2 locals rv
  | .placeMention p | .setDiscriminant p _ => (opaquePlaceTyV2 locals p).isSome
  | .intrinsicAssume op => (opaqueOperandTyV2 locals op).isSome
  | .intrinsicCopyNonoverlapping ty src dst count =>
    !holdsIteratorStateV2 ty &&
      [src, dst, count].all (fun op => (opaqueOperandTyV2 locals op).isSome)
  | .storageLive _ | .storageDead _ | .nop => true
  | .unsupported => false

/-- Return `true` when the contract of `op` is an operation of an iterator with
private state, or moves a value of any type as a whole. Only Tree Borrows runs
the others that have iterators, such as `.sliceTake`. -/
noncomputable def coreCallTakesIteratorV2 : CoreCallOp → Bool
  | .sliceIter | .sliceIntoIter | .sliceEnumerate | .sliceZip
  | .sliceChunksExact | .sliceWindows | .sliceNext | .iterator _
  | .sliceTake | .sliceMap | .iterChain | .sliceTakeWhile | .vecIntoIter
  | .vecIntoIterRev | .vecIntoIterNextBack | .vecIntoIterNext | .vecCollectOwned
  | .memReplace _ | .memSwap _ | .optionTake _ | .optionUnwrap _ => true
  | _ => false

/-- `rvalueIteratorsOpaqueV2` for a terminator. Of the contracts, only those
in `coreCallTakesIteratorV2` may take or return private iterator state.
`.unsupported` ends a block that capture has left out, such as one that formats
the message of a panic. An execution that reaches it faults, so it shows
nothing. -/
noncomputable def termIteratorsOpaqueV2 (locals : List MirTy) :
    TerminatorKind → Bool
  | .coreCall op args dst _ _ =>
    if coreCallTakesIteratorV2 op then
      (opaquePlaceTyV2 locals dst).isSome &&
        args.all (fun arg => (opaqueOperandTyV2 locals arg).isSome)
    else
      isIteratorFreeV2 (opaquePlaceTyV2 locals dst) &&
        args.all (fun arg => isIteratorFreeV2 (opaqueOperandTyV2 locals arg))
  | .call _ args dst _ _ | .sysrootCall _ args dst _ _ | .callNe _ args dst _ _
  | .callVia _ _ args dst _ _ | .vtableCall _ _ args dst _ _
  | .osSync _ args dst _ _ =>
    (opaquePlaceTyV2 locals dst).isSome &&
      args.all (fun arg => (opaqueOperandTyV2 locals arg).isSome)
  | .callIndirect _ func args dst _ _ =>
    (opaquePlaceTyV2 locals dst).isSome &&
      (func :: args).all (fun arg => (opaqueOperandTyV2 locals arg).isSome)
  | .switchInt op _ | .assert op _ _ _ _ => (opaqueOperandTyV2 locals op).isSome
  | .drop p _ _ => (opaquePlaceTyV2 locals p).isSome
  | .goto _ | .return_ | .unreachable | .unwindResume | .unsupported => true

/-- Return `true` when `op` is a constant that holds the private state of an
iterator. Its type need not be that of a local. -/
noncomputable def isIteratorConstV2 : Operand → Bool
  | .constant c => holdsIteratorStateV2 c.ty
  | .copy _ | .move _ => false

/-- Return `true` when an operand of `rv` is such a constant. -/
noncomputable def rvalueHasIteratorConstV2 : Rvalue → Bool
  | .use op | .useRetag op | .unaryOp _ op | .cast _ op _ | .reifyFnPtr _ op _
  | .repeat_ op _ _ | .aggregateRangeTo _ op | .aggregateRangeFrom _ op
  | .aggregateUnion _ _ op | .aggregateOption _ _ (some op) =>
    isIteratorConstV2 op
  | .binaryOp _ a b | .aggregateRange _ a b | .aggregateRawPtr _ _ a b =>
    isIteratorConstV2 a || isIteratorConstV2 b
  | .aggregateTuple ops | .aggregateArray _ ops | .aggregateStruct _ ops
  | .aggregateAdtEnum _ _ ops => ops.any isIteratorConstV2
  | .ref _ _ | .addressOf _ _ | .fakeAddressOf _ | .discriminant _
  | .aggregateOption _ _ none | .aggregateOrdering _ | .unsupported => false

/-- Return `true` when a statement or the terminator of `bb` has such a
constant. -/
noncomputable def blockHasIteratorConstV2 (bb : BasicBlock) : Bool :=
  bb.statements.any (fun stmt =>
    match stmt with
    | .assign _ rv => rvalueHasIteratorConstV2 rv
    | .intrinsicAssume op => isIteratorConstV2 op
    | .intrinsicCopyNonoverlapping _ src dst count =>
      [src, dst, count].any isIteratorConstV2
    | .storageLive _ | .storageDead _ | .nop | .placeMention _
    | .setDiscriminant _ _ | .unsupported => false) ||
  match bb.terminator with
  | .coreCall _ args _ _ _ | .call _ args _ _ _ | .sysrootCall _ args _ _ _
  | .callNe _ args _ _ _ | .callVia _ _ args _ _ _ | .vtableCall _ _ args _ _ _
  | .osSync _ args _ _ _ => args.any isIteratorConstV2
  | .callIndirect _ func args _ _ _ => (func :: args).any isIteratorConstV2
  | .switchInt op _ | .assert op _ _ _ _ => isIteratorConstV2 op
  | .drop _ _ _ | .goto _ | .return_ | .unreachable | .unwindResume
  | .unsupported => false

/-- Return `true` when `body` treats the private state of every iterator that
its locals hold or lead to (`isIteratorStateV2`) as an opaque value, and starts
the count of every `Enumerate` at 0. This is the rule of the sequential model.
Tree Borrows keeps the state of an iterator in a local of its own
(`bodyIteratorUsesValidV2`).

- An external stub has no body that could show how it uses an iterator, so its
  signature may not have any.
- An iterator that owns its items (`isOwningIteratorV2`) may not cross a
  function boundary. The checks of arguments and results need a state that
  claims exactly the items that are left. That of a `vec::IntoIter` or
  `vec::Drain` claims none, and that of an `array::IntoIter` also claims those
  that it has returned.
- A parameter may not have an `Enumerate` or a `ChunksExact`
  (`isCountingIteratorV2`). The checks of arguments admit every count and width,
  so a claim about the function would cover states that no caller has.

Every state of the other adapters is one that a caller can make. `skip` and
`take` get any number, and `Chain`, `Fuse`, and `Flatten` consist of iterators
in progress and of `None` for those that are used up. -/
noncomputable def bodyIteratorsOpaqueV2 (body : Body) : Bool :=
  !(tyListHasStructV2 isLibraryIteratorV2 body.locals ||
      body.basicBlocks.any blockHasIteratorConstV2) ||
    !body.isExternal &&
      !tyListHasStructV2 isOwningIteratorV2
        (body.locals.take (body.argumentCount + 1)) &&
      !tyListHasStructV2 isCountingIteratorV2
        ((body.locals.drop 1).take body.argumentCount) &&
      body.basicBlocks.all (fun bb =>
        bb.statements.all (stmtIteratorsOpaqueV2 body.locals) &&
          termIteratorsOpaqueV2 body.locals bb.terminator)

/-- Check static well-typedness of `.fakeAddressOf src` into unprojected local
`dstId`: `src` must be `⟨baseId, [.deref]⟩` with `baseId != dstId`,
`locals[baseId]?` must be `.ref _ pt` or `.rawPtr _ pt` with
`!isOverflowPairTy pt`, and `locals[dstId]?` must be `.rawPtr .shared pt`. -/
noncomputable def fakeAddressOfTypesMatchV2 (locals : List MirTy)
    (dstId : LocalId) (src : Place) : Bool :=
  !Nat.beq src.localId dstId &&
    match src.projection with
    | [.deref] =>
      match getElem? locals src.localId, getElem? locals dstId with
      | some (.ref _ pt), some dstTy
      | some (.rawPtr _ pt), some dstTy =>
        !isOverflowPairTy pt && MirTy.beq dstTy (.rawPtr .shared pt)
      | _, _ => false
    | _ => false

/-- Return `true` when `stmt` is an unprojected `.fakeAddressOf` assignment to
local `lid`. -/
noncomputable def stmtAssignsFakeAddressOfToV2 (lid : LocalId) :
    StatementKind → Bool
  | .assign dst rv =>
    match rv with
    | .fakeAddressOf _ => Nat.beq dst.localId lid && dst.projection.isEmpty
    | _ => false
  | _ => false

/-- Check that `stmt` uses candidate fake-metadata local `lid` exclusively as
a well-typed unprojected `.fakeAddressOf (*base)` destination (`base != lid`)
or as an unprojected `.unaryOp .ptrMetadata` operand (into a destination other
than `lid`), plus `StorageLive`/`StorageDead` markers and `PlaceMention`s of
places that do not mention `lid`. -/
noncomputable def stmtRespectsFakePtrMetadataLocalV2 (locals : List MirTy)
    (lid : LocalId) : StatementKind → Bool
  | .assign dst rv =>
    if placeMentionsLocalV2 lid dst then
      dst.projection.isEmpty &&
        match rv with
        | .fakeAddressOf src => fakeAddressOfTypesMatchV2 locals lid src
        | _ => false
    else if rvalueMentionsLocalV2 lid rv then
      match rv with
      | .unaryOp .ptrMetadata opnd =>
        match opnd with
        | .copy p | .move p => Nat.beq p.localId lid && p.projection.isEmpty
        | .constant _ => false
      | _ => false
    else
      true
  -- A `PlaceMention` evaluates its place, so it may not read the local.
  | .placeMention p => !placeMentionsLocalV2 lid p
  -- Statement intrinsics evaluate their operands, so they may not read the
  -- fake-metadata local.
  | .intrinsicAssume cond => !operandMentionsLocalV2 lid cond
  | .intrinsicCopyNonoverlapping _ src dst count =>
    !operandMentionsLocalV2 lid src && !operandMentionsLocalV2 lid dst &&
      !operandMentionsLocalV2 lid count
  | .setDiscriminant p _ => !placeMentionsLocalV2 lid p
  | .storageLive _ | .storageDead _ | .nop | .unsupported => true

/-- Return `true` when local `lid` of `body` is a compiler-synthesized
`RawPtrKind::FakeForPtrMetadata` temporary:
1. `lid > body.argumentCount` (neither `_0` nor a caller parameter);
2. `body.locals[lid]? = some (.rawPtr .shared pt)` (top-level `*const` local);
3. at least one statement in `body` assigns `.fakeAddressOf` to `⟨lid, []⟩`;
4. every statement and terminator in `body` uses `lid` exclusively as an
   unprojected `.fakeAddressOf (*base)` destination (`base != lid`) or as an
   unprojected `.unaryOp .ptrMetadata` operand (never dereferenced, reborrowed,
   cast, offset, copied elsewhere, passed to calls, or returned). -/
noncomputable def isFakePtrMetadataLocalV2 (body : Body)
    (lid : LocalId) : Bool :=
  Nat.blt body.argumentCount lid &&
    match getElem? body.locals lid with
    | some (.rawPtr .shared _) =>
      body.basicBlocks.any (fun bb =>
        bb.statements.any (stmtAssignsFakeAddressOfToV2 lid)) &&
        body.basicBlocks.all (fun bb =>
          bb.statements.all
            (stmtRespectsFakePtrMetadataLocalV2 body.locals lid) &&
            !terminatorMentionsLocalV2 lid bb.terminator)
    | _ => false

/-- Check that every `.fakeAddressOf` rvalue in `body` assigns into an
unprojected local satisfying `isFakePtrMetadataLocalV2 body dst.localId` (even
in bodies without reference locals). -/
noncomputable def bodyFakeAddressOfValidV2 (body : Body) : Bool :=
  body.basicBlocks.all (fun bb =>
    bb.statements.all (fun stmt =>
      match stmt with
      | .assign dst rv =>
        match rv with
        | .fakeAddressOf _ =>
          dst.projection.isEmpty && isFakePtrMetadataLocalV2 body dst.localId
        | _ => true
      | _ => true))

/-- Loop over `locals` starting at index `idx`, returning `true` if any local
contains a raw pointer (`tyHasRawPtrV2`) and is not a metadata-only
`FakeForPtrMetadata` temporary (`isFakePtrMetadataLocalV2`). -/
noncomputable def bodyHasRawPtrLocalLoopV2 (body : Body) :
    Nat → List MirTy → Bool
  | _, [] => false
  | idx, ty :: rest =>
    (tyHasRawPtrV2 ty && !isFakePtrMetadataLocalV2 body idx) ||
      bodyHasRawPtrLocalLoopV2 body (idx + 1) rest

/-- Loop over `locals` starting at index `idx`, returning `true` if any local
contains a raw pointer outside a transaction loan or constructor
(`tyHasRawPtrTb`, including behind
`&StructWithRawPtr`) and is not a metadata-only `FakeForPtrMetadata` temporary
(`isFakePtrMetadataLocalV2`). -/
noncomputable def bodyHasRawPtrLocalLoopTb (body : Body) :
    Nat → List MirTy → Bool
  | _, [] => false
  | idx, ty :: rest =>
    (tyHasRawPtrTb ty && !isTxnLocal ty && !isFakePtrMetadataLocalV2 body idx) ||
      bodyHasRawPtrLocalLoopTb body (idx + 1) rest

/-- Return `true` when `body` declares any non-`FakeForPtrMetadata` local
containing an exposed raw pointer directly or behind a reference.
The private Arc slot is never projected and is still tagged. -/
noncomputable def bodyHasRawPtrLocalTb (body : Body) : Bool :=
  bodyHasRawPtrLocalLoopTb body 0 body.locals

/-- The private slot of a byte Arc, with a reserved synthetic identity.
The layout profile is checked by isByteArcTb at validation and use. -/
noncomputable def byteArcSlotTb (ty : MirTy) : Bool :=
  MirTy.beq ty (.struct_ ⟨8589934593, 16, 3, [0]⟩
    [.rawPtr .shared (.slice (.int .i8 false))])

/-- The only raw slot belongs to a byte Arc behind shared references.
The only heap handle is the return value. -/
noncomputable def tbArcCopyLocals : List MirTy → Bool
  | [.vec (.int .i8 false), .ref .shared (.struct_ _ (page :: rest)),
      a, b, c, d, .ref .shared recv, .range (.int .isize false),
      .ref .shared (.range (.int .isize false))] =>
    match page with
    | .struct_ _ (slot :: siblings) =>
      byteArcSlotTb slot && MirTy.beq recv page &&
        siblings.all (fun t => !tyHasRawPtrTb t && !tyHasHeapHandleTb t && !tyHasRefV2 t) &&
        rest.all (fun t => match t with
          | .unit | .range (.int .isize false) => true
          | _ => false) &&
        [a, b, c, d].all (fun t => MirTy.beq t (.ref .shared (.slice (.int .i8 false))))
    | _ => false
  | _ => false

/-- Neither source nor destination may access the return slot.
An index projection could read a separate local, so exclude it too. -/
def tbArcCopySetup : StatementKind → Bool
  | .storageLive i | .storageDead i => Nat.blt 1 i
  | .assign ⟨i, []⟩ (.ref .shared ⟨j, [.deref]⟩)
  | .assign ⟨i, []⟩ (.ref .shared ⟨j, [.deref, .field _ _]⟩) =>
    Nat.blt 1 i && Nat.blt 0 j
  | _ => false

/-- A fresh copy into the return slot after the final slice operation.
At no point can a live Vec be observed by the body. No statement
after its initialization may borrow it, read it, or access the page.
Capture also checks the immutable callee graph and excludes callers. -/
noncomputable def tbArcCopyResult (body : Body) : Bool :=
  Nat.beq body.argumentCount 1 && tbArcCopyLocals body.locals &&
    match body.basicBlocks with
    | [a, b, c, d, e] =>
      !e.cleanup && [a, b, c, d].all (fun bb => !bb.cleanup && bb.statements.all tbArcCopySetup) &&
        e.statements.all (fun s => match s with
          | .storageDead i => Nat.blt 1 i
          | _ => false) &&
        match a.terminator, b.terminator, c.terminator, d.terminator, e.terminator with
        | .call _ [.move ⟨6, []⟩] ⟨5, []⟩ (.some 1) .unreachable,
          .coreCall .rangeClone [.move ⟨8, []⟩] ⟨7, []⟩ (.some 2) .unreachable,
          .coreCall (.sliceIndexRange .shared (.int .i8 false))
            [.move ⟨4, []⟩, .move ⟨7, []⟩] ⟨3, []⟩ (.some 3) .unreachable,
          .coreCall .sliceToVecBytes [.move ⟨2, []⟩] ⟨0, []⟩ (.some 4) .unreachable,
          .return_ => true
        | _, _, _, _, _ => false
    | _ => false

/-- A directional range query observes only two shared bound fields
and a borrowed entry. The raw slot is private to the entry's byte Arc.
No caller, indirect call, writable alias or opaque service call can be
combined with this exception at capture. -/
noncomputable def tbBoundOwner (t : MirTy) : Bool :=
  match boundPayload t with
  | some (.vec (.int .i8 false)) => true
  | _ => false

noncomputable def tbBoundQueryTypes : List MirTy → Bool
  | .bool :: .ref .shared (.struct_ _ fields) :: entry :: .enum _ :: rest =>
    match entry with
    | .ref .shared (.struct_ _ (.struct_ _ (slot :: siblings) :: parts)) =>
      let inert := fun t => !tyHasRawPtrTb t && !tyHasHeapHandleTb t &&
        !tyHasRefV2 t && !tyContainsUnsafeCellOrAtomic t
      byteArcSlotTb slot &&
        siblings.all inert &&
        parts.all (fun t => match t with
          | .unit | .range (.int .isize false) => true
          | _ => false) &&
        Nat.beq (fields.filter tbBoundOwner).length 2 &&
        fields.all (fun t => tbBoundOwner t || inert t) &&
        rest.all (fun t => match t with
          | .bool | .int _ _ | .ordering | .unit => true
          | .ref .shared inner =>
            MirTy.beq t entry || tbBoundOwner inner || isBorrowedKey t
          | _ => isBorrowedBound t)
    | _ => false
  | _ => false

def tbBoundQueryStatement : StatementKind → Bool
  | .storageLive _ | .storageDead _ | .nop | .placeMention _ => true
  | .assign ⟨_, []⟩ (.ref .shared _)
  | .assign ⟨_, []⟩ (.use _)
  | .assign ⟨_, []⟩ (.useRetag _)
  | .assign ⟨_, []⟩ (.discriminant _) => true
  | _ => false

noncomputable def tbBoundQuery (body : Body) : Bool :=
  Nat.beq body.argumentCount 3 && !body.isUnsafe && !body.isExternal &&
    tbBoundQueryTypes body.locals &&
    body.basicBlocks.all (fun bb => !bb.cleanup &&
      bb.statements.all tbBoundQueryStatement &&
      match bb.terminator with
      | .goto _ | .switchInt _ _ | .return_ | .unreachable => true
      | .call _ _ ⟨_, []⟩ _ _
      | .coreCall .boundAsRef _ ⟨_, []⟩ _ _
      | .coreCall .boundMapBytes _ ⟨_, []⟩ _ _
      | .coreCall (.orderingTest _) _ ⟨_, []⟩ _ _ => true
      | _ => false)

mutual
  /-- Whether `ty` has a raw pointer in it or behind it, not counting the one in
  a byte `Arc` (`byteArcSlotTb`). Capture refuses every place that leads into an
  `Arc` ("projection through a private Arc handle"), so a body gets at the bytes
  only with the methods of `Arc`, which safe code may call. -/
  noncomputable def tyHasRawPtrOutsideArcTb : MirTy → Bool
    | .ref _ t => tyHasRawPtrOutsideArcTb t
    | .struct_ l fs =>
      !byteArcSlotTb (.struct_ l fs) && tyListHasRawPtrOutsideArcTb fs
    | .adtEnum _ vs => tyListHasRawPtrOutsideArcTb vs
    | t => tyHasRawPtrTb t

  noncomputable def tyListHasRawPtrOutsideArcTb : List MirTy → Bool
    | [] => false
    | t :: ts => tyHasRawPtrOutsideArcTb t || tyListHasRawPtrOutsideArcTb ts
end

/-- Whether `body` has a local with a raw pointer (`bodyHasRawPtrLocalTb`) that
it can use, that is, one outside of a byte `Arc`. A transaction (`isTxnLocal`)
is not such a local, although the `Arc` in it has a raw pointer. The model
refuses every other raw pointer in a body with a transaction, and on the stack
together with one (`canary_run_end_transaction`). An operand of `ptr::read` can
be the pointer in that `Arc` itself, which needs no local. Only capture refuses
this, because it is a place that leads into an `Arc`. -/
noncomputable def bodyUsesRawPtrTb (body : Body) : Bool :=
  bodyHasRawPtrLocalTb body && body.locals.any tyHasRawPtrOutsideArcTb

/-- Whether `body` has unsafe code that can break the references of a caller.
That code does something with references that the borrow checker cannot check:

- It has a local with a raw pointer in it or behind it that it can use
  (`bodyUsesRawPtrTb`). Every body has one that goes from a raw pointer to a
  reference with `&*p`, or that calls a library function with a pointer that it
  has computed. This is so no matter how it got the pointer, for example with
  `&raw`, `UnsafeCell::get`, or from an integer.
- It makes a slice with `slice::from_raw_parts` or `from_raw_parts_mut`. The
  pointer can be a constant, which needs no local.
- It converts to a type with a reference, `Box`, or `Vec` with `transmute`, or
  to one with a function pointer. The signature of that can promise another
  lifetime than the function.

A program that capture admits has no other way to do that, and every claim is
about such a program. A union has no references (`isSupportedV2DataTy`). Of the
unsafe functions of the library, the model has only these that need no raw
pointer: `get_unchecked`, which gives a part of its slice,
`MaybeUninit::assume_init` and its variants, which need a union, `zeroed`, whose
value has no references here, and operations on numbers and vectors. It has none
for the other ways that Rust has, such as `NonNull::as_mut`, `Box::leak`,
`Vec::set_len`, `ManuallyDrop::take`, `transmute_copy`, and statics whose value
can change, and capture refuses them. Whoever adds one must count it here. The
capture tests named after this definition list them. -/
noncomputable def bodyMayBreakRefsTb (body : Body) : Bool :=
  bodyUsesRawPtrTb body ||
    body.basicBlocks.any (fun bb =>
      (match bb.terminator with
        | .coreCall (.sliceFromRawParts _) _ _ _ _ => true
        | .coreCall (.sliceFromRawPartsMut _) _ _ _ _ => true
        | _ => false) ||
        bb.statements.any (fun stmt =>
          match stmt with
          | .assign _ (.cast .transmute _ ty) =>
            tyHasRefV2 ty || tyHasFnPtrV2 ty
          | _ => false))

/-- Whether `p` has a body that can break the references of a caller. The claims
about such a program are about watched runs (`Trusted.Framework.ofRunsTb`). -/
noncomputable def programMayBreakRefsTb (p : Program) : Bool :=
  p.bodies.any bodyMayBreakRefsTb

/-- Whether `ty` is an owner of memory next to which a run may not use raw
pointers. No body with one runs while a body with a type that leads to such an
owner is on the stack (`handlesClosedTb`). These are:

- a `Box`, whose pointer is retagged like a unique reference,
- an owner whose fields the model does not know,
- a `Vec` whose elements have references or are such owners,
- a type of the library that has a `Vec` and promises more about it than the
  checks of `tbEndRun` ask. Capture gives each of these an id outside of the
  ranges for the structs of a program (`StructIdRangeV2`), such as a `String`, a
  `VecDeque`, and a `vec::IntoIter`,
- a `vec::Drain` (`drainItemV2`), which borrows a `Vec` and repairs it only when
  it is dropped. Capture still refuses it under Tree Borrows,
- a byte `Cow`, which can own such a `Vec` too. -/
noncomputable def isClosedOwnerTb : MirTy → Bool
  | .box _ | .opaqueBoxedError | .opaqueHandle _ => true
  | .vec elem => !isOwnedDataTyV2 elem
  | .struct_ l fs =>
    !(StructIdRangeV2.plain.has l.id || StructIdRangeV2.vectorView.has l.id) &&
        tyListHasHeapHandleV2 fs ||
      (drainItemV2 (.struct_ l fs)).isSome
  | ty => isByteCow ty

/-- Whether `ty` is or reaches an owner as in `isClosedOwnerTb`. -/
noncomputable def tyHasBoxTb : MirTy → Bool :=
  tyReachesTb isClosedOwnerTb

/-- Whether the raw pointers of `user` may not be next to the `Vec`s and `Box`es
that `owner` can reach.

A `Vec` of plain data is not retagged and may be next to raw pointers. Capture
checks its layout, so a raw pointer that reaches the handle has the effect that
it has in the compiled program. Every operation on the `Vec` checks the handle
again (`readVecFromRef`, `refValidInMemTb`), and `tbEndRun` checks those of the
caller. A raw pointer to a sibling field can reach any other owner too, and the
model does not check those, so they stay closed (`tyHasBoxTb`). The pointer in a
byte `Arc` (`byteArcSlotTb`) leads to memory that has other owners. Nothing
checks it at the end, so next to one all of them stay closed. -/
noncomputable def handlesClosedTb (owner user : Body) : Bool :=
  owner.locals.any tyHasBoxTb || user.locals.any (tyReachesTb byteArcSlotTb)

/-- Whether `body` has a raw pointer to a slice whose elements own a heap buffer
(`tyHasHandleSlicePtrV2`) for more than to read the length of a slice. The list
has the type of each local with such a pointer, and `()` for every other one. -/
noncomputable def bodyUsesHandleSlicePtrTb (body : Body) : Bool :=
  bodyHasRawPtrLocalLoopTb body 0
    (body.locals.map fun ty => if tyHasHandleSlicePtrV2 ty then ty else .unit)

/-- Check for a local reaching an owned handle or a raw slice pointer
to stored handles, together with a non-`FakeForPtrMetadata` raw pointer
(`bodyHasRawPtrLocalTb`) that may not be next to it (`handlesClosedTb`), or
that leads to stored handles itself (`bodyUsesHandleSlicePtrTb`). Profile v3
Tree Borrows rejects this combination fail-closed so sibling-field raw pointers
cannot observe or corrupt what the model does not check. A single terminal copy
from an immutable page is safe because no heap handle can be observed.
A range predicate can only borrow immutable owners and entries.
The slice check also covers the reserved layout for pairs of borrowed
byte slices. They carry no `Vec` or `Box` for the ownership walk to find. -/
noncomputable def bodyMixesHeapHandleAndRawPtrTb (body : Body) : Bool :=
  (body.locals.any tyHasHeapHandleTb || tyListHasHandleSlicePtrV2 body.locals) &&
    bodyHasRawPtrLocalTb body &&
    (handlesClosedTb body body || bodyUsesHandleSlicePtrTb body) &&
    !tbArcCopyResult body && !tbBoundQuery body

/-- Return `true` when any `VTableDesc` concrete receiver type in `vtables`
reaches a `Vec`/`Box` heap handle (`tyHasHeapHandleTb`). Used by Profile v3
Tree Borrows to prevent bodies with raw pointers from aliasing erased heap
handles behind `&dyn Trait` / `&mut dyn Trait`. -/
noncomputable def vtablesHaveHeapHandleTb (vtables : List VTableDesc) : Bool :=
  vtables.any (fun vt => tyHasHeapHandleTb vt.concreteTy)

/-- Return `true` when `body` declares any non-`FakeForPtrMetadata` raw-pointer
local (including raw pointers nested inside tuples or arrays). -/
noncomputable def bodyHasRawPtrLocalV2 (body : Body) : Bool :=
  bodyHasRawPtrLocalLoopV2 body 0 body.locals

/-- Return `true` when `op` is a constant function pointer (`ConstLit.fnPtr`),
which evaluates to a reified pointer with reserved symbolic provenance
`some 0`. -/
noncomputable def operandIsFnPtrConstV2 : Operand → Bool
  | .constant ⟨_, .fnPtr _⟩ => true
  | _ => false

/-- Return `true` when evaluating `rv` can produce a function pointer that
carries provenance: `Rvalue.reifyFnPtr`, a constant function pointer operand,
or a `transmute` into a type containing `MirTy.fnPtr` (decoding copies the
source bytes' provenance into the function pointer). Every other way of
obtaining a function pointer value copies one that already exists. -/
noncomputable def rvalueHasFnPtrProvSourceV2 : Rvalue → Bool
  | .reifyFnPtr _ _ _ => true
  | .cast .transmute op ty => tyHasFnPtrV2 ty || operandIsFnPtrConstV2 op
  | .use op | .useRetag op | .unaryOp _ op | .cast _ op _
  | .repeat_ op _ _ | .aggregateRangeTo _ op | .aggregateRangeFrom _ op
  | .aggregateUnion _ _ op =>
    operandIsFnPtrConstV2 op
  | .binaryOp _ lhs rhs =>
    operandIsFnPtrConstV2 lhs || operandIsFnPtrConstV2 rhs
  | .aggregateRange _ startOp endOp =>
    operandIsFnPtrConstV2 startOp || operandIsFnPtrConstV2 endOp
  | .aggregateRawPtr _ _ dataOp metaOp =>
    operandIsFnPtrConstV2 dataOp || operandIsFnPtrConstV2 metaOp
  | .aggregateOption _ _ (some op) => operandIsFnPtrConstV2 op
  | .aggregateTuple ops | .aggregateArray _ ops | .aggregateStruct _ ops
  | .aggregateAdtEnum _ _ ops =>
    ops.any operandIsFnPtrConstV2
  | .discriminant _ | .ref _ _ | .addressOf _ _ | .fakeAddressOf _
  | .aggregateOption _ _ none | .aggregateOrdering _ | .unsupported => false

/-- Return `true` when a call writing its result to `dst` may store a
provenance-carrying function pointer: the type of `dst`'s base local, or of
that local's pointee when `dst` writes through it, contains `MirTy.fnPtr`. -/
noncomputable def callDstHasFnPtrV2 (locals : List MirTy) (dst : Place) : Bool :=
  match getElem? locals dst.localId with
  | some (.rawPtr _ pt) | some (.ref _ pt) => tyHasFnPtrV2 pt
  | some ty => tyHasFnPtrV2 ty
  | none => false

/-- Return `true` when `term` can introduce a provenance-carrying function
pointer into the body: a constant function pointer operand, or a call whose
destination may hold a function pointer (`callDstHasFnPtrV2`). -/
noncomputable def terminatorHasFnPtrProvSourceV2 (locals : List MirTy) :
    TerminatorKind → Bool
  | .call _ args dst _ _ | .coreCall _ args dst _ _
  | .sysrootCall _ args dst _ _ | .callNe _ args dst _ _
  | .callVia _ _ args dst _ _ | .vtableCall _ _ args dst _ _
  | .osSync _ args dst _ _ =>
    args.any operandIsFnPtrConstV2 || callDstHasFnPtrV2 locals dst
  | .callIndirect _ func args dst _ _ =>
    operandIsFnPtrConstV2 func || args.any operandIsFnPtrConstV2 ||
      callDstHasFnPtrV2 locals dst
  | .switchInt discr _ => operandIsFnPtrConstV2 discr
  | .assert cond _ _ _ _ => operandIsFnPtrConstV2 cond
  | .goto _ | .return_ | .unreachable | .unwindResume | .drop _ _ _
  | .unsupported => false

/-- Return `true` when `body` can obtain a function pointer carrying
provenance (a reified pointer with reserved symbolic provenance `some 0`, or a
data pointer transmuted to a function pointer): from a parameter whose type
contains `MirTy.fnPtr`, from an rvalue (`rvalueHasFnPtrProvSourceV2`), or from a
terminator (`terminatorHasFnPtrProvSourceV2`). -/
noncomputable def bodyHasFnPtrProvSourceV2 (body : Body) : Bool :=
  ((body.locals.drop 1).take body.argumentCount).any tyHasFnPtrV2 ||
    body.basicBlocks.any (fun bb =>
      bb.statements.any (fun stmt =>
        match stmt with
        | .assign _ rv => rvalueHasFnPtrProvSourceV2 rv
        | _ => false) ||
      terminatorHasFnPtrProvSourceV2 body.locals bb.terminator)

/-- Whether the return type of `body` contains a function pointer. -/
noncomputable def bodyReturnsFnPtrV2 (body : Body) : Bool :=
  match body.locals with
  | ret :: _ => tyHasFnPtrV2 ret
  | [] => false

/-- Only storage markers may accompany the checked assignments. They do
not access the referent. The interpreter still executes them and checks
liveness. -/
noncomputable def arrayAccessStmtsV2 (bb : BasicBlock) : List StatementKind :=
  bb.statements.filter (fun s =>
    match s with
    | .storageLive _ | .storageDead _ => false
    | _ => true)

/-- The sole reference parameter is reborrowed and unsized, and local `q`
gets its element pointer. Both pinned slice methods preserve the data pointer
(rust-lang/rust `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`,
`library/core/src/slice/mod.rs:726-760`):

> "self as *const [T] as *const T"
> "self as *mut [T] as *mut T" -/
noncomputable def arrayAccessBorrowV2 (q : Nat) (m : Mutability) (elem : MirTy)
    (borrow : BasicBlock) : Bool :=
  let init :=
    match arrayAccessStmtsV2 borrow with
    | [.assign ⟨a, []⟩ (.ref k ⟨1, [.deref]⟩),
       .assign ⟨b, []⟩ (.cast .unsize (.move ⟨c, []⟩) ty)] =>
      Nat.beq a (q + 2) && Nat.beq b (q + 1) && Nat.beq c a &&
        Mutability.beq k m && MirTy.beq ty (.ref m (.slice elem))
    | _ => false
  let source :=
    match borrow.terminator with
    | .coreCall op [.move ⟨a, []⟩] ⟨b, []⟩ (some 1) .continue_ =>
      Nat.beq a (q + 1) && Nat.beq b q &&
        match op, m with
        | .sliceAsPtr e, .shared | .sliceAsMutPtr e, .mut => MirTy.beq e elem
        | _, _ => false
    | _ => false
  init && source

/-- Check every local use in the prefix, including the cast. -/
noncomputable def arrayAccessPrefixV2 (p : Nat) (m : Mutability) (elem : MirTy)
    (borrow cast : BasicBlock) : Bool :=
  arrayAccessBorrowV2 (p + 1) m elem borrow &&
    (arrayAccessStmtsV2 cast).isEmpty &&
    match cast.terminator with
    | .coreCall (.ptrCast k) [.move ⟨a, []⟩] ⟨b, []⟩ (some 2) .continue_ =>
      Mutability.beq k m && Nat.beq a (p + 1) && Nat.beq b p
    | _ => false

/-- The cast pointer is used once. A store requires a mutable source
and the by-value argument, never bytes obtained through another pointer. -/
noncomputable def arrayAccessUseV2 (p : Nat) (m : Mutability) (value : MirTy)
    (access : BasicBlock) : Bool :=
  match m, access.terminator with
  | .shared, .coreCall (.ptrReadUnaligned .shared t)
      [.move ⟨a, []⟩] ⟨0, []⟩ (some 3) .continue_ =>
    (arrayAccessStmtsV2 access).isEmpty && Nat.beq a p && MirTy.beq t value
  | .mut, .coreCall (.ptrWriteUnaligned t)
      [.move ⟨a, []⟩, .move ⟨b, []⟩] ⟨0, []⟩ (some 3) .continue_ =>
    Nat.beq a p && Nat.beq b (p + 4) && MirTy.beq t value &&
      match arrayAccessStmtsV2 access with
      | [.assign ⟨c, []⟩ (.use (.copy ⟨2, []⟩))] => Nat.beq c b
      | _ => false
  | _, _ => false

/-- The modeled NEON memory intrinsics, as the vector type of each access
with the element type and length of the array it covers. `.shared` stands for
the loads `vld1q_u8` and `vld1q_u64`, `.mut` for the store `vst1q_u64`.
rust-lang/rust `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`, under
`library/stdarch/crates/core_arch/src/`,
`aarch64/neon/generated.rs:10097,10163,24878` and
`arm_shared/neon/mod.rs:83,101`:

> "pub unsafe fn vld1q_u8(ptr: *const u8) -> uint8x16_t {"
> "pub unsafe fn vld1q_u64(ptr: *const u64) -> uint64x2_t {"
> "pub unsafe fn vst1q_u64(ptr: *mut u64, a: uint64x2_t) {"
> "pub struct uint8x16_t(16 x pub(crate) u8);"
> "pub struct uint64x2_t(2 x pub(crate) u64);" -/
noncomputable def neonTransferV2 : Mutability → MirTy → Option (MirTy × Nat)
  | .shared, .simd (.int .i8 false) 16 4 => some (.int .i8 false, 16)
  | _, .simd (.int .i64 false) 2 4 => some (.int .i64 false, 2)
  | _, _ => none

/-- The NEON form of the fragment below. Its intrinsics take the element
pointer, so no block casts it and the temporaries start with that pointer. -/
noncomputable def neonArrayAccessV2 (body : Body) : Bool :=
  match body.locals, body.basicBlocks with
  | ret :: .ref m (.array elem n) :: rest, [borrow, access, done] =>
    let p := body.argumentCount + 1
    let temps := [MirTy.rawPtr m elem, .ref m (.slice elem),
      .ref m (.array elem n)]
    let value := match m, rest with
      | .mut, v :: _ => v
      | _, _ => ret
    let sigOk := match m with
      | .shared => Nat.beq body.argumentCount 1 && MirTy.beqList rest temps
      | .mut => Nat.beq body.argumentCount 2 && MirTy.beq ret .unit &&
          MirTy.beqList rest (value :: (temps ++ [value]))
    let sizeOk := match neonTransferV2 m value with
      | some (e, k) => MirTy.beq elem e && Nat.beq n k
      | none => false
    let use := match m, access.terminator with
      | .shared, .coreCall (.neonLd1 t)
          [.move ⟨a, []⟩] ⟨0, []⟩ (some 2) .continue_ =>
        (arrayAccessStmtsV2 access).isEmpty && Nat.beq a p &&
          MirTy.beq t value
      | .mut, .coreCall (.neonSt1 t)
          [.move ⟨a, []⟩, .move ⟨b, []⟩] ⟨0, []⟩ (some 2) .continue_ =>
        Nat.beq a p && Nat.beq b (p + 3) && MirTy.beq t value &&
          match arrayAccessStmtsV2 access with
          | [.assign ⟨c, []⟩ (.use (.copy ⟨2, []⟩))] => Nat.beq c b
          | _ => false
      | _, _ => false
    sigOk && sizeOk && !(borrow.cleanup || access.cleanup || done.cleanup) &&
      arrayAccessBorrowV2 p m elem borrow && use &&
      (arrayAccessStmtsV2 done).isEmpty &&
      match done.terminator with | .return_ => true | _ => false
  | _, _ => false

/-- A closed, straight-line fragment for one unaligned access to an
entire integer array. The array and the transferred integer or integer
vector have equal byte sizes. Pointee validity, liveness, mutability and
initialization remain dynamic obligations. Only the reference needs the
array's alignment. The final access uses alignment one.

The pinned temporary order after the parameters is the cast pointer,
element pointer, slice borrow, array reborrow, then the store value if
present. No further locals, calls, exits or pointer escapes are admitted.
A body of three blocks must have the form `neonArrayAccessV2` checks. -/
noncomputable def singleArrayAccessV2 (body : Body) : Bool :=
  match body.locals, body.basicBlocks with
  | ret :: .ref m (.array (.int w s) n) :: rest, [borrow, cast, access, done] =>
    let elem := MirTy.int w s
    let arr := MirTy.array elem n
    let value := match m, rest with
      | .mut, v :: _ => v
      | _, _ => ret
    let temps := [MirTy.rawPtr m value, .rawPtr m elem, .ref m (.slice elem),
      .ref m arr]
    let sigOk := match m with
      | .shared => Nat.beq body.argumentCount 1 && MirTy.beqList rest temps
      | .mut => Nat.beq body.argumentCount 2 && MirTy.beq ret .unit &&
          MirTy.beqList rest (value :: (temps ++ [value]))
    let bitsOk := match value with
      | .int _ _ | .simd (.int _ _) _ _ => true
      | _ => false
    let p := body.argumentCount + 1
    sigOk && bitsOk && !(borrow.cleanup || cast.cleanup || access.cleanup ||
        done.cleanup) && (arrayAccessStmtsV2 done).isEmpty &&
      (match done.terminator with | .return_ => true | _ => false) &&
      arrayAccessPrefixV2 p m elem borrow cast &&
      arrayAccessUseV2 p m value access &&
      match layoutOfTyV2 arr, layoutOfTyV2 value with
      | some a, some v => Nat.blt 0 a.size && Nat.beq a.size v.size
      | _, _ => false
  | _, [_, _, _] => neonArrayAccessV2 body
  | _, _ => false

/-- Return `true` for prohibited mixing of references and raw pointers.

Profile v2 has no general dynamic aliasing model. The Rust Reference
(`src/behavior-considered-undefined.md:36-39`, `rust-lang/reference`
`ad35aca481751a06afeb23820a672b0f3b11a476`) lists as undefined behavior:

> "* Breaking the pointer aliasing rules. The exact aliasing rules are not
>   determined yet, but here is an outline of the general principles: `&T`
>   must point to memory that is not mutated while they are live (except for
>   data inside an [`UnsafeCell<U>`]), and `&mut T` must point to memory that
>   is not read or written by any pointer not derived from the reference and
>   that no other reference points to while they are live."

Rather than approximate these rules, Profile v2 admits only bodies that
cannot create or use conflicting references themselves. Every value a body
creates lives in a local of its type, so a body without real raw-pointer locals
creates references only from other references. The borrow checker then rules
out conflicting uses, since Profile v2 has no `UnsafeCell`. A `*const` local
used exclusively for `RawPtrKind::FakeForPtrMetadata` + `UnOp::PtrMetadata`
(`isFakePtrMetadataLocalV2`) never incurs a retag in Miri and can never be
dereferenced, reborrowed, cast, offset, or escaped, so exempting it cannot
derive references from raw pointers or access referenced memory through raw
pointers. A body without reference locals creates no references at all.
`singleArrayAccessV2` admits one further case. The raw pointer derives from
the sole array reference and transfers exactly its span. A shared borrow
permits only a read. The mutable case has no other access to the referent
during the derivation or write. The reference outlives the pointer, which
cannot escape. All other mixtures remain rejected.

A `Box<P>` local counts as a reference (`tyHasRefV2`). The aliasing models
retag a `Box` like a unique reference, so a body that also had raw-pointer
locals could derive a raw pointer from the box and use it after the box is
moved or through a cast to `*mut P`, which is undefined behavior that
Profile v2 would not detect. The only `Box` dereference cast is therefore
`boxAsRef`, which yields a validated `&P`. A `Vec<T>` local counts as a
reference too: its buffer pointer is `Unique`, and a body reaches the buffer
only through the contracts in `AllocContracts`, which check the buffer on
every use and return references rather than raw pointers. A body owning a
`Vec` or `Box` therefore has no raw-pointer locals through which to read the
model-internal handle bytes, and raw pointers to `Vec` or `Box` handles are
not admitted local types (`isSupportedV2LocalTy`), so no body can derive an
alias of a heap buffer from raw pointers. The one exception is a `*const [T]` of
such handles (`tyHasHandleSlicePtrV2`). It counts as a reference itself, so a
body may have it only to read the length of a slice.

A local that holds or leads to the private state of an iterator or an
`Enumerate` (`isLibraryIteratorV2`) counts as a reference as well. The logical
fields of the state of an `array::IntoIter` are plain data, but do not lie where
the library has its own. A raw pointer to the field next to it in a struct would
reach them. One could also change the count of an `Enumerate`.

This does not cover the aliasing permission of raw-pointer arguments: a
raw-pointer-only body that writes through a `*mut` argument the caller derived
from a live `&T` is undefined behavior that Profile v2 does not detect. Callers
must pass raw pointers whose provenance permits the accesses the body makes,
which receipts record as an assumption.

A source of provenance-carrying function pointers (`bodyHasFnPtrProvSourceV2`)
counts as a reference too. Raw-addressing a function-pointer local, or
dereferencing a raw pointer to a function pointer, is otherwise admitted
(`tyHasPtrOrRefLeafV2` excludes `MirTy.fnPtr`), so integer bits can round-trip
through a function pointer. If the body could also obtain a reified pointer
(reserved symbolic provenance `some 0`, offset `callee + 1`), it could store
that pointer in raw-addressable memory and read the bytes back as an integer,
observing the symbolic body index instead of the address Miri reports. With
no such source, every function pointer a raw-pointer body stores comes from
provenance-free bits.

Those bits need not be the address of a function, so a body with raw-pointer
locals may not return a function pointer (`bodyReturnsFnPtrV2`). Safe code could
call it (`transmuteMakesFnPtrV2`). The body has no references, and the machine
runs the functions that it calls. This also refuses an unsafe function that
returns a function pointer which it reads through a raw pointer of its caller.

The body can still write a function pointer to the memory of its caller through
a raw pointer, under another type than the caller reads there: after a cast of
the pointer, or as bytes. No check of the body can tell which type the caller
has for that memory, so receipts say that a claim does not cover this. -/
noncomputable def bodyMixesRefsAndRawPtrsV2 (body : Body) : Bool :=
  tyListHasHandleSlicePtrV2 body.locals && bodyHasRawPtrLocalV2 body ||
  (tyListHasRefV2 body.locals || bodyHasFnPtrProvSourceV2 body ||
      bodyReturnsFnPtrV2 body ||
      tyListHasStructV2 isLibraryIteratorV2 body.locals) &&
    bodyHasRawPtrLocalV2 body && !singleArrayAccessV2 body

/-- Accept a shared byte slot alone or beside a cached reader or
transaction receiver. The entry checks also cover the referent's
span, including any hidden transaction loans. All three cases check
the slot and referent in refValidInMem.
The one nested result is the shared slot of a borrowed Bound with
the matching sole receiver. Like borrowBoundV2, check both payloads.
The slot must belong to caller memory. The key behind it is checked
by refValidInMem and keySlotRootsV2. No external stub gets either
exception. -/
noncomputable def bodyHasNestedRefSignatureV2 (body : Body) : Bool :=
  match body.isExternal, body.argumentCount, body.locals with
  | false, 1, ret :: .ref .shared (.ref .shared (.slice (.int .i8 false))) :: _ =>
    tyHasNestedRefV2 ret
  | false, 1, ret :: .ref .shared (.adtEnum l vs) :: _ =>
    tyHasNestedRefV2 ret &&
      !(match boundPayload (.adtEnum l vs), boundPayload ret with
        | some key, some (.ref .shared inner) => isBorrowedKey key && MirTy.beq key inner
        | _, _ => false)
  | false, n, ret :: recv :: rest =>
    if (isTxnRef recv && Nat.blt 0 n) || (Nat.beq n 2 && isCachedReaderV2 recv) then
      tyHasNestedRefV2 ret || (rest.take (n - 1)).any (fun t => match t with
        | .ref .shared (.ref .shared (.slice (.int .i8 false))) => false
        | _ => tyHasNestedRefV2 t)
    else tyListHasNestedRefV2 (body.locals.take (n + 1))
  | _, _, _ => tyListHasNestedRefV2 (body.locals.take (body.argumentCount + 1))

/-- Return `true` when the return type of `body` holds a reference to a place
that holds references (`tyHasRefToHolderV2`). `BodyStaticAdmittedV2` and
`bodyCallAdmittedV2` reject such a body: `refsStayInCallerMem` and
`hasEscapingRodataPtr` look only at the references in the returned value, so a
reference into the popped frame could escape behind one of them. A shared
reference to a `Cow` or `Bound` of a key is admitted. No parameter lets a body
store a reference in one, so the key was there before the call.

Parameters may hold such references. The entry and call checks follow them
(`refsValidInMemList`, `valueAccessSpansList`, `followedTreeOkV2`), and
`LeavesCallersSafeV2` covers a reference that the body stores through one. -/
noncomputable def bodyReturnsNestedRefV2 (body : Body) : Bool :=
  match body.locals with
  | [] => false
  | ret :: args =>
    tyHasRefToHolderV2 ret ||
    -- Only the matching receiver of Bound::as_ref can supply the
    -- additional reference to a borrowed key slot.
    match boundPayload ret with
    | some (.ref .shared key) =>
      isBorrowedKey key && !(Nat.beq body.argumentCount 1 && match args with
        | .ref .shared src :: _ =>
          match boundPayload src with
          | some k => MirTy.beq k key
          | none => false
        | _ => false)
    | _ => false

mutual
  /-- Return `true` when a value of type `ty` holds an `UnsafeCell` or an atomic
  with a reference or an owned heap buffer in it. -/
  noncomputable def tyHasPtrInCellV2 : MirTy → Bool
    | .unsafeCell t | .atomic t => tyHasRefLeafV2 t || tyHasHeapHandleV2 t
    | .option t | .array t _ | .recAdt _ t => tyHasPtrInCellV2 t
    | .tuple fs | .struct_ _ fs | .union_ _ fs | .adtEnum _ fs =>
      tyListHasPtrInCellV2 fs
    | _ => false

  noncomputable def tyListHasPtrInCellV2 : List MirTy → Bool
    | [] => false
    | t :: ts => tyHasPtrInCellV2 t || tyListHasPtrInCellV2 ts
end

/-- Return `true` when a parameter of `body` holds a reference or an owned heap
buffer in a cell (`tyHasPtrInCellV2`). `BodyStaticAdmittedV2` and
`bodyCallAdmittedV2` reject such a body, because the checks of its arguments do
not follow the pointers in a cell (`valueAccessSpansList`, `ownedTreeOkV2`).
Capture for this machine has no type with a cell. -/
noncomputable def bodyTakesPtrInCellV2 (body : Body) : Bool :=
  tyListHasPtrInCellV2 ((body.locals.drop 1).take body.argumentCount)

/-! ## Tree Borrows Machine State, Reborrow & Entry Initialization

Profile v3 (`mirProfileVersion = 3`, `MirProfileV3Tb`) overlays Tree Borrows
aliasing state (`MiriTbState`, per-local `TbTagVal` trees, stored `MemPtrTag`
entries, and per-allocation root tags) onto `FrameState` and `MemoryState`
without altering `State` or `FrameState`, keeping Profile v1 and Profile v2
proofs definitionally intact. -/

-- Re-export `TbTypeMeta` (defined in `Trusted.MirAst.Body` for `Body.tbMeta`)
-- under `Trusted.MirSemantics`.
export Trusted.MirAst (TbTypeMeta)

/-- Program-level Tree Borrows metadata overrides indexed by `DefId`. Entries
in `bodyMeta` override the corresponding body's embedded `Body.tbMeta` (used by
differential and negative-control canaries); when `bodyMeta` omits a `DefId`
(including `MirProfileV3Tb`'s `{ bodyMeta := [] }`), execution reads
`Body.tbMeta` directly. -/
structure TbProgramMeta where
  bodyMeta : List (DefId × TbTypeMeta) := []

/-- Lookup `TbTypeMeta` for `defId` in an explicit `progMeta.bodyMeta`
override list, falling back to `fallback` (typically `body.tbMeta`). -/
noncomputable def lookupBodyTbMeta (defId : DefId) (fallback : TbTypeMeta) :
    List (DefId × TbTypeMeta) → TbTypeMeta
  | [] => fallback
  | (d, m) :: rest =>
    if Nat.beq d defId then m else lookupBodyTbMeta defId fallback rest

/-- Lookup `MiriTypeFacts` for `lid`, defaulting to `Freeze + Unpin`. -/
noncomputable def lookupLocalFacts (lid : LocalId) :
    List (LocalId × MiriTypeFacts) → MiriTypeFacts
  | [] => { isFreeze := true }
  | (i, f) :: rest =>
    if Nat.beq i lid then f else lookupLocalFacts lid rest

/-- Lookup `MiriTypeFacts` for field `fieldIdx` of struct `structId`,
defaulting to `Freeze + Unpin`. -/
noncomputable def lookupStructFieldFacts (structId fieldIdx : Nat) :
    List ((Nat × Nat) × MiriTypeFacts) → MiriTypeFacts
  | [] => { isFreeze := true }
  | ((sid, fi), f) :: rest =>
    if Nat.beq sid structId && Nat.beq fi fieldIdx then f
    else lookupStructFieldFacts structId fieldIdx rest

/-- Lookup explicit unsized pointee byte size (e.g. `&dyn Tr`) for `lid`.
Temporary seam superseded by `VTableDesc.size` in the `D3-A`/`D3-B` Join PR. -/
noncomputable def lookupPointeeSize (lid : LocalId) :
    List (LocalId × Nat) → Option Nat
  | [] => none
  | (i, sz) :: rest =>
    if Nat.beq i lid then some sz else lookupPointeeSize lid rest

/-- State of a suspended callback contract, private to its caller.
A borrowed map callback holds the outer call's shared loans.
The outer mutable borrow survives each invocation of the predicate
(`CallVia.windowsAll`). For mapped sums, only the borrowed mapper
needs storage. Its stack slot lives for the entire fold. -/
inductive IteratorFoldTb where
  | inspect (fid : Nat) (slot : MemPlace)
  | insert (fid : Nat) (ty : MirTy) (ptr : PtrVal) (tag : TbTagVal)
  | path (vec : Val) (tag : TbTagVal) (index : Nat)
  | optionMap (frameId : Nat)
  | boundMap (frameId variant : Nat)
  | mapNext (fid : Nat)
  | chainNext (fid : Nat) (callee : DefId)
  | collect (cursor : Val) (tags : TbTagVal) (env : MemPlace) (elem : MirTy) (vec : Val)
  | windows (frameId : Nat) (ty : MirTy) (cursor : PtrVal)
      (tag : TbTagVal) (envTy : MirTy)
  | mapped (ty : MirTy) (cursor : Val) (tag : TbTagVal) (index total : Nat)
  | extend (fid : Nat) (elem : MirTy) (ptr : PtrVal) (tag : TbTagVal)
      (env : MemPlace) (index stop : Nat)
  | borrowedMap (ty : MirTy) (cursor : Val) (tag : TbTagVal)
      (env : MemPlace) (index total : Nat)
  | zipPrefix (ty : MirTy) (cursor : Val) (tag : TbTagVal) (index : Nat) (pair : MemPlace)

/-- Stack frame carrying Tree Borrows protector `frameId` and per-local
provenance tag trees parallel to `frame.locals`. A caller can suspend at
a single terminator while the callback executes ordinary MIR. -/
structure FrameTb where
  mkState ::
  frameId : Nat
  frame : FrameState
  localTags : List TbTagVal
  pending : Option IteratorFoldTb := none

/-- Enter a frame with no suspended iterator call. -/
def FrameTb.mk (frameId : Nat) (frame : FrameState)
    (localTags : List TbTagVal) : FrameTb :=
  { frameId := frameId, frame := frame, localTags := localTags }

/-- Whether the machine watches a run. Then it keeps the arguments of the run
(`StateTb.run`). At the end, it is `.unsupported` if the run has done something
that is undefined behavior for a safe caller, or if safe code of the caller
could go on to cause some (`tbEndRun`). To find out, it gives some pointers of
the caller tags of their own at the start (`tbTrackPointers`), and the caller
some references (`tbWitness`). No step of the run fails or succeeds because of
them.

Like the byte order, this is a parameter of the machine. `unwatchedRuns` is the
default for statements about runs. A claim about a program chooses it by the
bodies of the program (`Trusted.Framework.ofRunsTb`). -/
class RunWatch where
  watched : Bool

@[reducible] def unwatchedRuns : RunWatch := ⟨false⟩

@[reducible] def watchedRuns : RunWatch := ⟨true⟩

/-- The runs that the claims about `p` speak of. They are watched if `p` has a
body that can break the references of a caller (`programMayBreakRefsTb`). A
specification that states a law with the relations of the machine has to use
these runs, too. The auditor checks this (`verifySpecMachine` in
`trusted/audit/TrustedBoundary/SpecLint.lean`). -/
@[reducible] noncomputable def runsOfTb (p : Program) : RunWatch :=
  match programMayBreakRefsTb p with
  | false => unwatchedRuns
  | true => watchedRuns

/-- What a watched run keeps: its arguments with their types and tags, the tags
of the pointers that were in memory at its start (`memTags`), the type metadata
of its first body, whether that is an `unsafe fn`, and whether it has entered a
body that can break references (`bodyMayBreakRefsTb`) and one with raw pointers
(`bodyUsesRawPtrTb`). `tracked` are the tags that the run gave to pointers of
its caller, each with its allocation (`tbTrackPointers`). `witnesses` are
references that the caller has meanwhile to its allocations, in the same form
(`tbWitness`). The end of the run needs all this (`tbCallerSafe`). `fnPtrs` says
whether the program can read a function pointer (`programHasFnPtrTb`), and
`madeFnPtrs` and `unsafeFnPtrs` which ones it makes (`programFnPtrsTb`,
`programUnsafeFnPtrsTb`). In a run that is not watched, this stays as it is by
default in `StateTb`. -/
structure TbRun where
  argTys : List MirTy := []
  args : List Val := []
  argTags : List TbTagVal := []
  memTags : List MemPtrTag := []
  tmeta : TbTypeMeta := { localFacts := [] }
  isUnsafe : Bool := false
  mayBreakRefs : Bool := false
  tracked : List (AllocId × Nat) := []
  fnPtrs : Bool := false
  madeFnPtrs : List (Nat × Nat) := []
  unsafeFnPtrs : List (Nat × Nat) := []
  rawPtrsUsed : Bool := false
  witnesses : List (AllocId × Nat) := []

/-- Whole-machine state under Tree Borrows execution (`MirProfileV3Tb`). -/
structure StateTb where
  frames : List FrameTb
  nextFrameId : Nat
  nextTag : Nat
  tbState : MiriTbState
  memTags : List MemPtrTag
  allocRootTags : List (AllocId × Nat)
  callerMem : CallerMemory := ⟨[]⟩
  mem : MemoryState
  exposedTags : List (AllocId × Nat) := []
  /-- A run that is not watched does not know which types the program has. So
  the model assumes that it can read a function pointer. -/
  run : TbRun := { fnPtrs := true }

/-- Initialize local tag slots from explicit pre-reborrowed `argTags`. -/
noncomputable def tbInitCallLocalTags (argCount : Nat)
    (argTags : List TbTagVal) : Nat → List MirTy → List TbTagVal
  | _, [] => []
  | idx, _ :: rest =>
    let tv : TbTagVal :=
      if Nat.beq idx 0 then .none
      else if Nat.ble idx argCount then (getElem? argTags (idx - 1)).getD .none
      else .none
    tv :: tbInitCallLocalTags argCount argTags (idx + 1) rest

/-- Register root `.unique` borrow trees for every allocation in `allocs` not
yet present in `st.tbState.allocTrees`. -/
noncomputable def tbRegisterMissingAllocs (st : StateTb) :
    List Allocation → StateTb
  | [] => st
  | a :: rest =>
    let st1 :=
      match miriFindAllocTree? a.allocId st.tbState.allocTrees with
      | Option.some _ => st
      | Option.none =>
        let rTag := st.nextTag
        { st with
          nextTag := rTag + 1
          tbState := miriInitAllocTree st.tbState a.allocId rTag a.bytes.length
          allocRootTags := (a.allocId, rTag) :: st.allocRootTags }
    tbRegisterMissingAllocs st1 rest

/-- Execute a Tree Borrows memory access `[off, off + size)` on `(aid?, tagOpt)`
matching Miri's `MachineHooks.memory_read`/`memory_write`. No-op on unbacked
ZST pointers (`aid? = none`). -/
noncomputable def tbAccessMem (st : StateTb) (aid? : Option AllocId)
    (tagOpt : Option Nat) (off size : Nat) (kind : MiriAccessKind) :
    Except FaultKind StateTb :=
  match aid? with
  | Option.none => .ok st
  | Option.some aid =>
    match tagOpt with
    | Option.none => .error .undefined
    | Option.some tag =>
      match miriPerformRangedAccess st.tbState aid tag off size kind
          .visitChildrenOfAccessed with
      | .ok tb' => .ok { st with tbState := tb' }
      | .err _ _ => .error .undefined

/-- Byte size covered by a pointee type and optional dynamic length or
`pointeeSizes` metadata. -/
noncomputable def tbPointeeSize (pt : MirTy) (lenOpt ptSizeOpt : Option Nat) : Option Nat :=
  match ptSizeOpt with
  | Option.some sz => Option.some sz
  | Option.none =>
    match pt, lenOpt with
    | .str, Option.some len => Option.some len
    | .slice elem, Option.some len => (layoutOfTyV2 elem).map (fun lay => len * lay.size)
    | _, _ => if isUnsizedTy pt then Option.none else (layoutOfTyV2 pt).map (·.size)

/-- Resolve dynamic pointee byte size for `(traitId, vtId)` from `vtables`,
failing closed with `none` when `vtId` is out of bounds or
`vt.traitId ≠ traitId`. -/
noncomputable def tbDynPointeeSize (vtables : List VTableDesc)
    (traitId vtId : Nat) : Option Nat :=
  match getElem? vtables vtId with
  | Option.none => Option.none
  | Option.some vt =>
    if Nat.beq vt.traitId traitId then Option.some vt.size else Option.none

/-- Effective `MiriTypeFacts` for reborrowing `.ref reqMut pointee` under Tree
Borrows: maps `RetagPermV2.sharedReadWrite` (shared `&dyn Trait`) to
`isFreeze := false` (`MiriPerm.cell`, preventing spurious freezing across a
trait-object boundary) unless `facts.isDynTrait` is already set explicitly by
`TbTypeMeta`. -/
noncomputable def tbDynRetagFacts (reqMut : Mutability) (pointee : MirTy)
    (facts : MiriTypeFacts) : MiriTypeFacts :=
  match retagPermOfRefV2 reqMut pointee with
  | .sharedReadWrite =>
    if facts.isDynTrait then facts
    else { facts with isFreeze := false, isDynTrait := true }
  | .unique | .frozen => facts

/-- Core single-pointer Tree Borrows reborrow helper shared across `&T`,
`&mut T`, `&[T]`, `&dyn Trait`, `Box<T>`, and `Vec<T>`. -/
noncomputable def tbReborrowOnePtr (st : StateTb) (frameIdOpt : Option Nat)
    (mode : MiriRetagMode) (implicitWrites : Bool) (rk : MiriRefKind)
    (isBox : Bool) (p : PtrVal) (tval : TbTagVal) (facts : MiriTypeFacts)
    (sz : Nat) : Except FaultKind (StateTb × TbTagVal) :=
  match p.allocId with
  | Option.none => .ok (st, .ptrTag Option.none)
  | Option.some aid =>
    match tbExtractPtrTag? tval with
    | Option.none => .error .undefined
    | Option.some pTag =>
      let newTag := st.nextTag
      match miriReborrowTagRanged st.mem st.tbState frameIdOpt aid newTag pTag
          rk isBox mode implicitWrites facts p.offsetBytes.toNat sz with
      | .err _ _ => .error .undefined
      | .ok (tb', actualTag) =>
        let nxt := if Nat.beq actualTag newTag then newTag + 1 else st.nextTag
        .ok ({ st with tbState := tb', nextTag := nxt },
          .ptrTag (Option.some actualTag))

/-- True iff `facts` carries only default `MiriTypeFacts` (required on
composites without a single distinguished pointee). -/
def tbFactsIsDefault (f : MiriTypeFacts) : Bool :=
  f.isFreeze && f.isUnpin && f.isUnsafeUnpin && f.freezeSpans.isEmpty && !f.isDynTrait

/-- Nested immediate Options around one pointer share its local freeze
map. Capture checks the same pointee facts as for the bare value in
inspect_local_tb_facts. A chain of Some borrows at the same offsets
as a bare pointer. No second field can share that map. -/
def tbOptionFactsOk (inner : MirTy) (facts : MiriTypeFacts) : Bool :=
  tbFactsIsDefault facts ||
    (!facts.isDynTrait && match inner with
    | .ref _ _ | .box _ => true
    | .option rest => tbOptionFactsOk rest facts
    | _ => false)

mutual
  /-- Structural core of `tbReborrowVal`, recursing strictly on `val : Val`
  (never well-founded recursion, keeping kernel `whnf` fast). -/
  noncomputable def tbReborrowValCore (vtables : List VTableDesc)
      (sff : List ((Nat × Nat) × MiriTypeFacts))
      (frameIdOpt : Option Nat) (mode : MiriRetagMode) (implicitWrites : Bool)
      (val : Val) (st : StateTb) (ty : MirTy) (tval : TbTagVal)
      (facts : MiriTypeFacts) (ptSizeOpt : Option Nat) :
      Except FaultKind (StateTb × TbTagVal) :=
    if !tyHasRefV2 ty then .ok (st, tval)
    else
      let badMeta := ptSizeOpt.isSome || !tbFactsIsDefault facts
      match val, ty with
      | .ptr p, .ref reqMut pt | .slicePtr p _, .ref reqMut pt =>
        let lenOpt := match val with | .slicePtr _ len => Option.some len.toNat | _ => Option.none
        match tbPointeeSize pt lenOpt ptSizeOpt with
        | Option.none => .error .unsupported
        | Option.some sz =>
          let rk := if Mutability.beq reqMut .mut then .mutable else .shared
          tbReborrowOnePtr st frameIdOpt mode implicitWrites rk false p tval facts sz
      | .dynPtr p vtId, .ref reqMut (.dynTrait traitId) =>
        match tbDynPointeeSize vtables traitId vtId with
        | Option.none => .error .undefined
        | Option.some vtSz =>
          let szOk := match ptSizeOpt with
            | Option.none => true
            | Option.some explicitSz => Nat.beq explicitSz vtSz
          if !szOk then .error .undefined
          else
            let rk := if Mutability.beq reqMut .mut then .mutable else .shared
            let effFacts := tbDynRetagFacts reqMut (.dynTrait traitId) facts
            tbReborrowOnePtr st frameIdOpt mode implicitWrites rk false p tval effFacts vtSz
      | .boxPtr p optLen, .box pt =>
        match tbPointeeSize pt (optLen.map UInt64.toNat) ptSizeOpt with
        | Option.none => .error .unsupported
        | Option.some sz =>
          tbReborrowOnePtr st frameIdOpt mode implicitWrites .mutable true p tval facts sz
      | .vec _ _ _, .vec _ => if badMeta then .error .unsupported else .ok (st, tval)
      | .optionVal Option.none, .option inner =>
        if ptSizeOpt.isSome || !tbOptionFactsOk inner facts then .error .unsupported
        else .ok (st, .none)
      | .optionVal (Option.some iv), .option inner =>
        if ptSizeOpt.isSome || !tbOptionFactsOk inner facts then .error .unsupported
        else match tbReborrowValCore vtables sff frameIdOpt mode implicitWrites iv st inner
            (match tval with | .some x => x | _ => .none) facts Option.none with
          | .error k => .error k | .ok (st1, it') => .ok (st1, .some it')
      | .tuple vs, .tuple ts =>
        if badMeta then .error .unsupported
        else match tbReborrowValList vtables sff frameIdOpt mode implicitWrites vs st ts
            (match tval with | .seq x => x | _ => []) facts with
          | .error k => .error k | .ok (st1, tvs') => .ok (st1, .seq tvs')
      | .tuple vs, .struct_ lay ts =>
        if badMeta then .error .unsupported
        else match tbReborrowStructFields vtables sff frameIdOpt mode implicitWrites lay.id 0 vs st ts
            (match tval with | .seq x => x | _ => []) with
          | .error k => .error k | .ok (st1, tvs') => .ok (st1, .seq tvs')
      | .tuple vs, .recAdt id defn =>
        if badMeta then .error .unsupported
        else match unfoldRecV2 id defn with
          | .struct_ lay ts => match tbReborrowStructFields vtables sff frameIdOpt mode implicitWrites
              lay.id 0 vs st ts (match tval with | .seq x => x | _ => []) with
            | .error k => .error k | .ok (st1, tvs') => .ok (st1, .seq tvs')
          | _ => .error .unsupported
      | .array vs, .array elem _ =>
        if badMeta then .error .unsupported
        else match tbReborrowValArray vtables sff frameIdOpt mode implicitWrites vs st elem
            (match tval with | .seq x => x | _ => []) facts with
          | .error k => .error k | .ok (st1, tvs') => .ok (st1, .seq tvs')
      | .adtVal vi pv, .adtEnum _ variants =>
        if badMeta then .error .unsupported
        else match getElem? variants vi with
          | Option.none => .error .unsupported
          | Option.some vTy => match tbReborrowValCore vtables sff frameIdOpt mode implicitWrites pv st vTy
              (match tval with | .some x => x | _ => .none) facts Option.none with
            | .error k => .error k | .ok (st1, pt') => .ok (st1, .some pt')
      | .adtVal vi pv, .recAdt id defn =>
        if badMeta then .error .unsupported
        else match unfoldRecV2 id defn with
          | .adtEnum _ variants => match getElem? variants vi with
            | Option.none => .error .unsupported
            | Option.some vTy => match tbReborrowValCore vtables sff frameIdOpt mode implicitWrites pv st vTy
                (match tval with | .some x => x | _ => .none) facts Option.none with
              | .error k => .error k | .ok (st1, pt') => .ok (st1, .some pt')
          | _ => .error .unsupported
      | _, _ => .error .unsupported

  noncomputable def tbReborrowValList (vtables : List VTableDesc)
      (sff : List ((Nat × Nat) × MiriTypeFacts))
      (frameIdOpt : Option Nat) (mode : MiriRetagMode) (implicitWrites : Bool) :
      List Val → StateTb → List MirTy → List TbTagVal → MiriTypeFacts →
        Except FaultKind (StateTb × List TbTagVal)
    | v :: vs, st, t :: ts, tvals, facts =>
      match tbReborrowValCore vtables sff frameIdOpt mode implicitWrites v st t (tvals.headD .none) facts Option.none with
      | .error k => .error k
      | .ok (st1, tv') => match tbReborrowValList vtables sff frameIdOpt mode implicitWrites vs st1 ts tvals.tail facts with
        | .error k => .error k | .ok (st2, rest') => .ok (st2, tv' :: rest')
    | [], st, [], _, _ => .ok (st, [])
    | _, _, _, _, _ => .error .unsupported

  noncomputable def tbReborrowStructFields (vtables : List VTableDesc)
      (sff : List ((Nat × Nat) × MiriTypeFacts))
      (frameIdOpt : Option Nat) (mode : MiriRetagMode) (implicitWrites : Bool)
      (structId : Nat) :
      Nat → List Val → StateTb → List MirTy → List TbTagVal →
        Except FaultKind (StateTb × List TbTagVal)
    | idx, v :: vs, st, t :: ts, tvals =>
      let fFacts := lookupStructFieldFacts structId idx sff
      match tbReborrowValCore vtables sff frameIdOpt mode implicitWrites v st t (tvals.headD .none) fFacts Option.none with
      | .error k => .error k
      | .ok (st1, tv') =>
        match tbReborrowStructFields vtables sff frameIdOpt mode implicitWrites structId (idx + 1) vs st1 ts tvals.tail with
        | .error k => .error k | .ok (st2, rest') => .ok (st2, tv' :: rest')
    | _, [], st, [], _ => .ok (st, [])
    | _, _, _, _, _ => .error .unsupported

  noncomputable def tbReborrowValArray (vtables : List VTableDesc)
      (sff : List ((Nat × Nat) × MiriTypeFacts))
      (frameIdOpt : Option Nat) (mode : MiriRetagMode) (implicitWrites : Bool) :
      List Val → StateTb → MirTy → List TbTagVal → MiriTypeFacts →
        Except FaultKind (StateTb × List TbTagVal)
    | v :: vs, st, elem, tvals, facts =>
      match tbReborrowValCore vtables sff frameIdOpt mode implicitWrites v st elem (tvals.headD .none) facts Option.none with
      | .error k => .error k
      | .ok (st1, tv') => match tbReborrowValArray vtables sff frameIdOpt mode implicitWrites vs st1 elem tvals.tail facts with
        | .error k => .error k | .ok (st2, rest') => .ok (st2, tv' :: rest')
    | [], st, _, _, _ => .ok (st, [])
end

/-- Perform a Tree Borrows reborrow over `(ty, val, tval)` matching `mode`,
`facts`, optional `vtables` (resolving `VTableDesc.size` and
`RetagPermV2.sharedReadWrite` for `&dyn Trait` / `&mut dyn Trait`), and
optional per-struct-field `sff`. Fast-paths tag-free values via `!tyHasRefV2`,
recurses structurally on `val` into options, tuples, structs, arrays, payload
enums (`.adtEnum`), and recursive ADTs (`.recAdt`), and fails closed with
`.error .unsupported` on any unmatched reference-bearing `(ty, val)` shape. -/
noncomputable def tbReborrowVal (st : StateTb) (frameIdOpt : Option Nat)
    (mode : MiriRetagMode) (implicitWrites : Bool) (ty : MirTy) (val : Val)
    (tval : TbTagVal) (facts : MiriTypeFacts) (ptSizeOpt : Option Nat)
    (vtables : List VTableDesc := [])
    (sff : List ((Nat × Nat) × MiriTypeFacts) := []) :
    Except FaultKind (StateTb × TbTagVal) :=
  if !tyHasRefV2 ty then
    .ok (st, tval)
  else
    tbReborrowValCore vtables sff frameIdOpt mode implicitWrites val st ty tval facts
      ptSizeOpt

mutual
  /-- Field type admitted inside a Profile v3 TB struct:
  - a raw pointer to a heap-handle-free admitted Profile v2 pointee (e.g.
    `WriteBackOnDrop { copy: T, slf: *mut Unalign<T> }`);
  - a reference to a heap-handle-free `Freeze` Profile v2 pointee, a
    sized-no-ref slice, `str`, or a nested struct or payload enum whose fields
    satisfy this predicate in turn (e.g. `InflateStream { state: &mut State }`
    and `State { head: Option<&mut gz_header> }`), never a reference to a
    reference or raw pointer;
  - heap-handle-free Profile v2 owned data;
  - a nested struct, a fixed-size array of structs, or a payload enum of
    payload structs, provided it contains no `.unsafeCell` or `.atomic` and
    its fields satisfy this predicate in turn.

  A reference field is a memory-resident reference: Tree Borrows tracks its
  tag in `memTags` like a raw-pointer field, and `FnEntry` retags of a
  reference to the enclosing aggregate stay shallow (`tbReborrowValCore`
  reborrows only the outer pointer, matching Miri), so caller-side aliasing
  of the nested reference is an assumption
  (`DisclosedGap.callerNestedRefAliasing`).

  Nested aggregates must be `Freeze` because Tree Borrows execution takes
  freeze facts from `TbProgramMeta`, whose missing entries default to
  `isFreeze := true` (`lookupLocalFacts`, `lookupStructFieldFacts`). Profile
  v3 capture lowers `UnsafeCell<T>` to a plain `.struct_`, which this
  predicate cannot tell apart, so capture also refuses nested aggregates
  containing one (`Ty::has_interior_mutability_tb` in `rustc-capture`). By
  induction on the field type, every admitted field is free of `Vec`/`Box`
  handles. -/
  noncomputable def isSupportedTbStructFieldTy : MirTy → Bool
    | .ref .shared (.opaqueHandle l) => opaqueHandleAdmitted l
    | .rawPtr _ (.slice elem) => isSizedNoRefV2Ty elem && !tyHasHeapHandleV2 elem
    | .rawPtr _ pt => isSupportedV2PointeeTy pt && !tyHasHeapHandleV2 pt
    | .ref _ (.slice (.range (.int .isize false)))
    | .ref _ (.range (.int .isize false)) => true
    | .ref _ (.slice elem) => isSizedNoRefV2Ty elem && !tyHasHeapHandleV2 elem
    | .ref _ .str => true
    | .ref _ (.struct_ l fs) =>
      !tyListContainsUnsafeCellOrAtomic fs &&
        (isSupportedV2PointeeTy (.struct_ l fs) &&
            !tyHasHeapHandleV2 (.struct_ l fs) ||
          isSupportedTbStructFieldListTy fs)
    | .ref _ (.adtEnum l vs) =>
      !tyListContainsUnsafeCellOrAtomic vs &&
        (isSupportedV2PointeeTy (.adtEnum l vs) &&
            !tyHasHeapHandleV2 (.adtEnum l vs) ||
          isSupportedTbVariantListTy vs)
    | .ref _ (.ref _ _) | .ref _ (.rawPtr _ _) => false
    | .ref _ pt =>
      isSupportedV2PointeeTy pt && !tyHasHeapHandleV2 pt &&
        !tyContainsUnsafeCellOrAtomic pt
    | .struct_ l fs =>
      isOwnedDataTyV2 (.struct_ l fs) && !tyHasHeapHandleV2 (.struct_ l fs) ||
        !tyListContainsUnsafeCellOrAtomic fs && isSupportedTbStructFieldListTy fs
    | .array (.struct_ l fs) n =>
      isOwnedDataTyV2 (.array (.struct_ l fs) n) &&
          !tyHasHeapHandleV2 (.array (.struct_ l fs) n) ||
        !tyListContainsUnsafeCellOrAtomic fs && isSupportedTbStructFieldListTy fs
    | .adtEnum l vs =>
      isOwnedDataTyV2 (.adtEnum l vs) && !tyHasHeapHandleV2 (.adtEnum l vs) ||
        !tyListContainsUnsafeCellOrAtomic vs && isSupportedTbVariantListTy vs
    | ty => isOwnedDataTyV2 ty && !tyHasHeapHandleV2 ty

  /-- Every type in the list satisfies `isSupportedTbStructFieldTy`. -/
  noncomputable def isSupportedTbStructFieldListTy : List MirTy → Bool
    | [] => true
    | f :: fs =>
      isSupportedTbStructFieldTy f && isSupportedTbStructFieldListTy fs

  /-- Every variant is a payload struct whose fields satisfy
  `isSupportedTbStructFieldTy`. -/
  noncomputable def isSupportedTbVariantListTy : List MirTy → Bool
    | [] => true
    | .struct_ _ fs :: vs =>
      isSupportedTbStructFieldListTy fs && isSupportedTbVariantListTy vs
    | _ :: _ => false
end

/-- Structs whose fields satisfy `isSupportedTbStructFieldTy`. -/
noncomputable def isSupportedTbStructTy : MirTy → Bool
  | .struct_ _ fs => fs.all isSupportedTbStructFieldTy
  | _ => false

/-- Pointee admitted behind a Profile v3 TB reference or raw-pointer local: an
`isSupportedTbStructTy` struct, a payload enum admitted as a TB struct field
(e.g. `Option<&mut T>` lowered to `.adtEnum`), or a raw pointer or reference
admitted as a TB struct field, so a pointer-to-pointer local is exactly two
pointers deep (`*mut *mut T`, `&mut *const T`, `&mut &mut T`). -/
noncomputable def isSupportedTbPointeeTy : MirTy → Bool
  | .rawPtr m pt => isSupportedTbStructFieldTy (.rawPtr m pt)
  | .ref m pt => isSupportedTbStructFieldTy (.ref m pt)
  | .adtEnum l vs => isSupportedTbStructFieldTy (.adtEnum l vs)
  | ty => isSupportedTbStructTy ty

mutual
  /-- Mixed owners may contain vectors and shared views. Only byte pairs
  and byte Cows can carry borrows into a vector. A replacement leaf
  owns its upper bound, a spliced child its optional separator. Keep
  both out of the raw pointee grammar, in which no type has a handle. A raw
  pointer to another field can still reach the handle (`handlesClosedTb`). -/
  noncomputable def isBufferOwnerTb : MirTy → Bool
    | .opaqueBoxedError | .opaqueHandle _ => true
    | .vec elem => isBytePairTb elem || isByteCow elem || isSplicedChild elem ||
      isPageBoundV2 elem ||
      (isOwnedDataTyV2 elem && !tyHasHeapHandleV2 elem &&
        !tyHasRawPtrTb elem && !tyContainsUnsafeCellOrAtomic elem)
    | .struct_ l fs => isSplicedChild (.struct_ l fs) ||
      (tyListHasHeapHandleV2 fs && bufferFieldsTb fs)
    | .adtEnum _ vs => tyListHasHeapHandleV2 vs && bufferVariantsTb vs
    | _ => false

  noncomputable def bufferFieldsTb : List MirTy → Bool
    | [] => true
    | f :: fs =>
      (if tyHasHeapHandleV2 f then isBufferOwnerTb f
       else match f with
       | .ref .shared (.slice (.int .i8 false)) => true
       | .ref .shared (.opaqueHandle l) => opaqueHandleAdmitted l
       | .ref .shared pt =>
         isOwnedDataTyV2 pt && !tyHasHeapHandleV2 pt &&
           !tyHasRawPtrTb pt && !tyContainsUnsafeCellOrAtomic pt
       | _ => isOwnedDataTyV2 f && !tyHasRawPtrTb f &&
         !tyContainsUnsafeCellOrAtomic f) && bufferFieldsTb fs

  noncomputable def bufferVariantsTb : List MirTy → Bool
    | [] => true
    | .struct_ _ fs :: vs => bufferFieldsTb fs && bufferVariantsTb vs
    | _ :: _ => false
end

/-- Only capture's dedicated vector views carry this id prefix.
A view has an inert shared referent alongside a visible vector. -/
noncomputable def isVectorViewTb : MirTy → Bool
  | .struct_ l fs =>
    Nat.ble 17179869184 l.id && Nat.blt l.id 21474836480 &&
    isBufferOwnerTb (.struct_ l fs) &&
    (fs.any fun f => match f with
      | .vec e => isIntegerRecordTb e || isBytePairTb e || isByteCow e
      | _ => false) &&
    (fs.any fun f => match f with
      | .ref .shared (.struct_ h []) =>
        Nat.ble 12884901888 h.id && Nat.blt h.id 17179869184
      | _ => false)
  | _ => false

/-- A mutable owner with two service fields, as in isServiceBufferV2.
Tree Borrows keeps the stored pairs in the ordinary tuple namespace. -/
noncomputable def isServiceBufferTb : MirTy → Bool
  | .struct_ l fs =>
    let borrowed := fun t => match t with
      | MirTy.vec e => isBytePairTb e || isByteCow e
      | _ => false
    let data := fs.take (fs.length - 2)
    Nat.ble l.id 4294967295 && isBufferOwnerTb (.struct_ l fs) &&
      Nat.ble 2 fs.length && (fs.drop data.length).all isServiceFieldV2 &&
      Nat.beq (data.filter borrowed).length 1 &&
      data.all (fun t => isOwnedDataTyV2 t || borrowed t)
  | _ => false

noncomputable def isBufferRefTb : Mutability → MirTy → Bool
  | .mut, .vec e => isBytePairTb e || isByteCow e || isSplicedChild e || isPageBoundV2 e
  | .mut, pt => isPairCursorTb pt || isBufferCursorTb pt || isVectorViewTb pt ||
    isServiceBufferTb pt || isTxnRecord pt || isTableOwner pt || isEntryMapperEnv pt
  | .shared, .slice e => isByteCow e || isBytePairTb e
  | .shared, pt => isBufferOwnerTb pt || isTxnRecord pt || isTableOwner pt ||
    (arcServiceLayout pt).isSome

/-- A borrowed pair of byte references yields &&u8 for each bound
field. The two forwarding impls take one more reference. Admit this
shared local without widening struct fields or raw pointees. -/
noncomputable def isTripleByteRefTb : Mutability → MirTy → Bool
  | .shared, .ref .shared (.ref .shared (.int .i8 false)) => true
  | _, _ => false

/-- The seek callback holds split field borrows, including the key
under a position reference. Neither the key nor the path capacity is
visible from the outer pointer alone. The fetch callback holds shared
fields. Use the same typed loan checks as the sequential profile. -/
noncomputable def isCursorLoanRefTb : MirTy → Bool
  | .ref .mut t => isSeekEnv t || isFetchEnv t
  | .ref .shared t => isFetchEnv t
  | _ => false

/-- Whether `ty` is a struct with a pointer that need not be at a multiple of
the size of a pointer, because the struct is `#[repr(packed)]`.

An access through such a field can write halves of two other pointers, and so
can put one together from parts of others. The result is no pointer
(`compiler/rustc_middle/src/mir/interpret/allocation/provenance_map.rs:204`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`): "Scan all
fragments, and ensure their indices, provenance, and bytes match." For pointers
to data, the tags of Tree Borrows show that. The address of a function has no
tag, and its bytes do not say which function they belong to
(`Rvalue.reifyFnPtr`), so that parts of two addresses can look like a whole one.
Pointers of all kinds count, because a raw pointer can access the address of a
function as one to data. -/
noncomputable def tyPacksPointerTb : MirTy → Bool
  | .struct_ l ts =>
    Nat.blt l.alignLog2 tp.ptrAlignLog2 &&
      (tyListHasRefV2 ts || ts.any tyHasRawPtrV2 || tyListHasFnPtrV2 ts)
  | _ => false

/-- Profile v3 Tree Borrows local type admission: extends
`isSupportedV2LocalTy`, apart from the places that only the sequential
Profile v2 model follows (`tyNeedsRefHolderV2`), with
`isSupportedTbStructTy` structs, payload enums
admitted as TB struct fields (such as `Option<&mut T>` and `Option<*mut T>`
lowered to `.adtEnum`), mixed buffer owners, and private iterator locals.
References can also borrow through `isBufferRefTb`. An Option can carry
an admitted reference or raw pointer (including a pointer to a slot),
a vector of borrowed data, a borrowed aggregate, or another such Option.
The vector uses the existing handle layout. Borrowed payloads without
an enum layout remain immediate values.
Raw pointers still require heap-handle-free pointees, except to read the length
of a slice (`tyHasHandleSlicePtrV2`), preserving Profile v2's `Vec`/`Box` handle
encapsulation invariant.
No such type may reach a packed struct with a pointer (`tyPacksPointerTb`). -/
noncomputable def isSupportedTbLocalTy (ty : MirTy) : Bool :=
  !tyReachesTb tyPacksPointerTb ty &&
  (isStatusRef ty || isFailureRef ty || opaqueErrorStorageOkV2 false ty &&
  (isSupportedV2LocalTy ty && !tyNeedsRefHolderV2 ty ||
     isBufferOwnerTb ty || isBufferCursorTb ty || isTxnLocal ty ||
    isRecordCursorLocal ty || isQueryRef ty || isSeekEnv ty || isCursorLoanRefTb ty ||
    isBranchEnvV2 ty || isBranchCallbackV2 ty || isRangeMapV2 ty ||
    isOwnedKeyCursor ty || isFrameCursor ty || isBoundCursorV2 ty || isChildCursorV2 ty ||
    isChildOptionV2 ty || isChildViewV2 ty ||
    match ty with
    | .tuple [a, _] => isBoundComparison ty && isSupportedTbStructFieldTy a
    | .struct_ _ _ => isSupportedTbStructTy ty
    | .adtEnum _ _ => isSupportedTbStructFieldTy ty
    | .option elem =>
      match elem with
      | .ref _ _ | .rawPtr _ _ | .vec _ | .struct_ _ _ | .adtEnum _ _ | .option _ =>
        !isOwnedDataTyV2 elem && isSupportedTbLocalTy elem
      | _ => false
    | .ref _ (.range (.int .isize false)) => true
    | .ref m pt =>
      isSupportedTbPointeeTy pt || isBufferRefTb m pt || isTripleByteRefTb m pt ||
        (Mutability.beq m .mut && isPathZip pt) ||
        (Mutability.beq m .shared && isCursorOption pt)
    | .rawPtr .shared (.slice (.range (.int .isize false))) => true
    | .rawPtr _ pt => isSupportedTbPointeeTy pt && !tyHasHeapHandleV2 pt
    | _ => false))

/-- A pointee admitted only under Tree Borrows (`isSupportedTbPointeeTy`)
behind a reference that Profile v2 does not already admit as a local, or that
it admits by following the references in the pointee (`tyNeedsRefHolderV2`),
which Tree Borrows retags do not. Two-level Profile v2 references (`& &T`)
keep `refValidInMem`'s checks under `refValidInMemTb`. -/
noncomputable def isTbOnlyPointeeTy (reqMut : Mutability) (pointee : MirTy) : Bool :=
  (isSupportedTbPointeeTy pointee || isBufferRefTb reqMut pointee ||
    isTripleByteRefTb reqMut pointee) &&
    (!isSupportedV2LocalTy (.ref reqMut pointee) ||
      tyNeedsRefHolderV2 (.ref reqMut pointee))

/-- Check liveness, bounds, optional alignment, and optional mutability of
allocation `aid` at `[off, off + size)`. -/
noncomputable def checkRefAllocTb (m : MemoryState) (aid : AllocId)
    (off size : Nat) (alignLog2? : Option Nat) (reqMut : Mutability) :
    Except FaultKind Allocation :=
  match findAllocation aid m.allocations with
  | Option.none => .error (spanFaultV2 Option.none off size)
  | Option.some a =>
    let alignOk :=
      match alignLog2? with
      | Option.none => true
      | Option.some al => isAligned a off al
    if !a.live || !isInBounds a off size || !alignOk then
      .error (spanFaultV2 (Option.some a) off size)
    else if Mutability.beq reqMut .mut && Nat.blt 0 size &&
        !Mutability.beq a.mutability .mut then
      .error .undefined
    else .ok a

/-- Return `true` iff `[off, off + sz)` overlaps a `frozen = false` span. -/
noncomputable def tbSpansHaveUnfrozen (off sz : Nat)
    (spans : List MiriFreezeSpan) : Bool :=
  spans.any (fun sp =>
    !sp.frozen && Nat.blt 0 sz && Nat.blt 0 sp.size &&
      Nat.blt off (sp.offset + sp.size) && Nat.blt sp.offset (off + sz))

/-- Return `true` iff `[off, off + sz)` overlaps a `frozen = true` span. -/
noncomputable def tbSpansHaveFrozen (off sz : Nat)
    (spans : List MiriFreezeSpan) : Bool :=
  spans.any (fun sp =>
    sp.frozen && Nat.blt 0 sz && Nat.blt 0 sp.size &&
      Nat.blt off (sp.offset + sp.size) && Nat.blt sp.offset (off + sz))

/-- Validate `count` contiguous `chunkSize`-byte elements from `baseOff`. -/
noncomputable def tbRefArrayChunksValid
    (check : Nat → List AllocByte → Except FaultKind Unit)
    (chunkSize : Nat) :
    Nat → Nat → List AllocByte → Except FaultKind Unit
  | 0, _, _ => .ok ()
  | n + 1, off, bs =>
    match check off (bs.take chunkSize) with
    | .error k => .error k
    | .ok () =>
      tbRefArrayChunksValid check chunkSize n (off + chunkSize)
        (bs.drop chunkSize)

/-- The checked Arc<[u8], Global> handle on the pinned 64-bit layout.
The private slot preserves NonNull's allocation provenance and metadata.
It points at ArcInner, so it is never itself the returned slice. -/
noncomputable def isByteArcTb (ty : MirTy) : Bool :=
  Nat.beq tp.ptrBytes 8 && Nat.beq tp.ptrAlignLog2 3 &&
    byteArcSlotTb ty

/-- Size of the dynamically sized repr(C) ArcInner, including tail padding.
See byte_arc_ty for rustc's checks on the header and data offset. -/
def tbByteArcSize (n : UInt64) : Nat :=
  16 + Nat.div (n.toNat + 7) 8 * 8

/-- A live Arc keeps the strong count nonzero and one implicit weak count.
The weak counter may also hold usize::MAX while locked. These are validity
conditions, not loads by the program or assumptions of unique ownership.
"the implicit weak reference (present whenever any strong references
are alive)" (rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/sync.rs:1998-2002,3341-3346). -/
noncomputable def tbByteArcValid (m : MemoryState) (p : PtrVal) (n : UInt64) : Bool :=
  let sz := tbByteArcSize n
  let validCount (bs : List AllocByte) :=
    !anyByteHasProv bs &&
      match initBytes? bs with
      | Option.none => false
      | Option.some raw => Nat.blt 0 (decodeUInt profileV2TargetEndian raw)
  match p.allocId with
  | Option.none => false
  | Option.some aid =>
    IntWidth.beq p.width .isize && !Nat.beq aid 0 &&
      Nat.blt (p.offsetBytes.toNat + sz) isizeMaxBytes &&
      match readBytes m ⟨aid, p.offsetBytes.toNat⟩ sz 3 with
      | .error _ => false
      | .ok bs =>
        Nat.beq bs.length sz && validCount (bs.take 8) &&
          validCount ((bs.drop 8).take 8) &&
          (initBytes? ((bs.drop 16).take n.toNat)).isSome

mutual
  /-- Follow inline struct fields and the active variant only. The
  reserved handle's NonNull word must decode with uniform provenance,
  its length must be provenance-free, and the pointed-to allocation
  must contain the counts and initialized byte slice. References are
  checked separately by tbEntryNestedRefsValid. -/
  noncomputable def tbArcFieldsValid (m : MemoryState) :
      MirTy → Val → List AllocByte → Bool
    | .struct_ l fs, .tuple vs, bs =>
      if Nat.beq l.id 8589934593 then
        isByteArcTb (.struct_ l fs) && !anyByteHasProv ((bs.drop 8).take 8) &&
          match vs with
          | [.slicePtr p n] => tbByteArcValid m p n
          | _ => false
      else tbArcFieldListValid m fs vs l.fieldOffsets bs
    | .adtEnum _ vs, .adtVal i x, bs => tbArcVariantValid m vs i x bs
    | _, _, _ => true

  noncomputable def tbArcFieldListValid (m : MemoryState) :
      List MirTy → List Val → List Nat → List AllocByte → Bool
    | [], [], [], _ => true
    | t :: ts, v :: vs, off :: offs, bs =>
      tbArcFieldsValid m t v (bs.drop off) && tbArcFieldListValid m ts vs offs bs
    | _, _, _, _ => false

  noncomputable def tbArcVariantValid (m : MemoryState) :
      List MirTy → Nat → Val → List AllocByte → Bool
    | [], _, _, _ => false
    | t :: _, 0, v, bs => tbArcFieldsValid m t v bs
    | _ :: ts, i + 1, v, bs => tbArcVariantValid m ts i v bs
end

/-- Decode and validate fully-frozen pointee bytes `bs` at type `ty`. -/
noncomputable def tbDecodeOwnedValid (m : MemoryState) (isMut : Bool)
    (visited : List AllocId) (ty : MirTy) (bs : List AllocByte) :
    Except FaultKind Unit :=
  match decodeValV2 profileV2TargetEndian ty bs with
  | .ok (Option.some decVal) =>
    if tbArcFieldsValid m ty decVal bs then recOwnedValidFromV2 m isMut visited ty decVal
    else .error .undefined
  | .ok Option.none => .error .undefined
  | .error k => .error k

mutual
  /-- Pointee-byte validation under Tree Borrows freeze spans: skips byte
  decoding for `.unsafeCell`, `.atomic`, and every `frozen = false` span,
  while preserving `decodeValV2` + `recOwnedValidFromV2` on frozen spans. -/
  noncomputable def tbRefBytesValidWithSpans (m : MemoryState) (isMut : Bool)
      (visited : List AllocId) (spans : List MiriFreezeSpan)
      (baseOff sz : Nat) : MirTy → List AllocByte → Except FaultKind Unit
    | .unsafeCell _, _ => .ok ()
    | .atomic _, _ => .ok ()
    -- A service token is fully initialized even on non-frozen spans.
    | .opaqueHandle l, bs => tbDecodeOwnedValid m isMut visited (.opaqueHandle l) bs
    | .struct_ l fs, bs =>
      if !tbSpansHaveFrozen baseOff sz spans then .ok ()
      else if !tbSpansHaveUnfrozen baseOff sz spans &&
          !tyContainsUnsafeCellOrAtomic (.struct_ l fs) then
        tbDecodeOwnedValid m isMut visited (.struct_ l fs) bs
      else
        tbRefStructFieldsValidWithSpans m isMut visited spans baseOff bs
          l.fieldOffsets fs
    | .array elem len, bs =>
      if !tbSpansHaveFrozen baseOff sz spans then .ok ()
      else if !tbSpansHaveUnfrozen baseOff sz spans &&
          !tyContainsUnsafeCellOrAtomic elem then
        tbDecodeOwnedValid m isMut visited (.array elem len) bs
      else
        match layoutOfTyV2 elem with
        | Option.none => .error .unsupported
        | Option.some eLay =>
          tbRefArrayChunksValid
            (fun off chunk =>
              tbRefBytesValidWithSpans m isMut visited spans off eLay.size
                elem chunk)
            eLay.size len baseOff bs
    | .recAdt id defn, bs =>
      if !tbSpansHaveFrozen baseOff sz spans then .ok ()
      else if !tbSpansHaveUnfrozen baseOff sz spans &&
          !tyContainsUnsafeCellOrAtomic (.recAdt id defn) then
        tbDecodeOwnedValid m isMut visited (.recAdt id defn) bs
      else
        tbRefBytesValidWithSpans m isMut visited spans baseOff sz defn bs
    | ty, bs =>
      if !tbSpansHaveFrozen baseOff sz spans ||
          tbSpansHaveUnfrozen baseOff sz spans ||
          tyContainsUnsafeCellOrAtomic ty then
        .ok ()
      else
        tbDecodeOwnedValid m isMut visited ty bs

  noncomputable def tbRefStructFieldsValidWithSpans (m : MemoryState)
      (isMut : Bool) (visited : List AllocId) (spans : List MiriFreezeSpan)
      (baseOff : Nat) (bs : List AllocByte) :
      List Nat → List MirTy → Except FaultKind Unit
    | [], [] => .ok ()
    | off :: offs, f :: fs =>
      match layoutOfTyV2 f with
      | Option.none => .error .unsupported
      | Option.some fLay =>
        match tbRefBytesValidWithSpans m isMut visited spans (baseOff + off)
            fLay.size f ((bs.drop off).take fLay.size) with
        | .error k => .error k
        | .ok () =>
          tbRefStructFieldsValidWithSpans m isMut visited spans baseOff bs
            offs fs
    | _, _ => .error .unsupported
end

/-- Validate opaque thin-pointer bounds, liveness, alignment, and mutability
without decoding pointee bytes (for `.unsafeCell` and `.atomic`). -/
noncomputable def tbCheckOpaquePtrValid (m : MemoryState)
    (reqMut : Mutability) (lay : LayoutData) (p : PtrVal) :
    Except FaultKind Unit :=
  match p.allocId with
  | Option.none =>
    if Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
        !Nat.beq (Nat.mod p.offsetBytes.toNat (Nat.pow 2 lay.alignLog2)) 0
        then
      .error .undefined
    else .ok ()
  | Option.some aid =>
    match checkRefAllocTb m aid p.offsetBytes.toNat lay.size
        (Option.some lay.alignLog2) reqMut with
    | .error k => .error k
    | .ok _ => .ok ()

/-- Decode the initialized prefix of a vector or a shared Cow slice.
Use element layouts, since a borrowed Cow's inactive bytes may be
uninitialized. A bytewise initialization check would reject padding. -/
noncomputable def tbBufferElements (m : MemoryState) (elem : MirTy)
    (p : PtrVal) (len : UInt64) : Except FaultKind (List Val) :=
  match layoutOfTyV2 elem with
  | Option.none => .error .unsupported
  | Option.some lay =>
    match sliceRefRawCheck m false lay.size lay.alignLog2 p len with
    | .error k => .error k
    | .ok Option.none => if Nat.beq len.toNat 0 then .ok [] else .error .undefined
    | .ok (Option.some a) =>
      decodeElemsV2 elem a.bytes lay.size p.offsetBytes.toNat len.toNat

/-- A shared slice must also contain live, disjoint owned byte buffers.
As with other references, entry and return check the nested borrows. -/
noncomputable def tbBufferSliceValid (m : MemoryState) (elem : MirTy)
    (p : PtrVal) (len : UInt64) : Except FaultKind Unit :=
  match tbBufferElements m elem p len with
  | .error k => .error k
  | .ok vs =>
    match recAllValsV2 (fun vis v =>
        recOwnedValidAtV2 m false (m.allocations.length + 2) vis elem v)
        (match p.allocId with | Option.some aid => [aid] | Option.none => []) vs with
    | .error k => .error k
    | .ok _ => .ok ()

/-- Validate reference validity under Tree Borrows: delegates `.dynTrait`
pointees to `refValidInMemWithVTables vtables`, accepts synthetic
`pointeeSizes` when `facts.isDynTrait = true`, treats `.unsafeCell` and
`.atomic` bytes as opaque, skips byte decoding on `frozen = false` freeze
spans, accepts `isTbOnlyPointeeTy` structs, payload enums, raw pointers, and
references, and delegates all other pointees to `refValidInMem`. An `Option` of
a reference that is not a payload enum has a layout only in the sequential
model (`isOptionOfRefV2`), so this one has no reference to it, whatever `facts`
says.

The check is shallow, like Miri's retag-time validity check: references
stored inside the pointee are decoded but not followed. Entry and return
validity additionally follow them (`tbEntryNestedRefsValid`). -/
noncomputable def refValidInMemTb (m : MemoryState) (reqMut : Mutability)
    (pointee : MirTy) (v : Val) (facts : MiriTypeFacts)
    (ptSizeOpt : Option Nat) (vtables : List VTableDesc := []) :
    Except FaultKind Unit :=
  match pointee with
  | .dynTrait _ => refValidInMemWithVTables vtables m reqMut pointee v
  | _ =>
  match isOptionOfRefV2 pointee with
  | true => .error .unsupported
  | false =>
  if isTxnRef (.ref reqMut pointee) || isServiceArcRef (.ref reqMut pointee) then
    if !tbFactsIsDefault facts || ptSizeOpt.isSome then .error .unsupported
    else refValidInMem m reqMut pointee v
  else if facts.isDynTrait then
    match v, tbPointeeSize pointee Option.none ptSizeOpt with
    | .ptr p, Option.some sz | .slicePtr p _, Option.some sz =>
      match p.allocId with
      | Option.none =>
        if Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 sz then
          .error .undefined
        else .ok ()
      | Option.some aid =>
        match checkRefAllocTb m aid p.offsetBytes.toNat sz
            Option.none reqMut with
        | .error k => .error k
        | .ok _ => .ok ()
    | _, _ => refValidInMem m reqMut pointee v
  else match pointee with
  | .slice e =>
    if Mutability.beq reqMut .shared && (isByteCow e || isBytePairTb e) then
      match v with
      | .slicePtr p len => tbBufferSliceValid m e p len
      | _ => .error .unsupported
    else refValidInMem m reqMut pointee v
  | .unsafeCell _ | .atomic _ =>
    match v, layoutOfTyV2 pointee with
    | .ptr p, Option.some lay => tbCheckOpaquePtrValid m reqMut lay p
    | _, _ => .error .unsupported
  | _ =>
    if (!facts.isFreeze || !facts.freezeSpans.isEmpty) &&
        (isSupportedV2PointeeTy pointee || isOwnedDataTyV2 pointee ||
          isTbOnlyPointeeTy reqMut pointee) then
      match v, layoutOfTyV2 pointee with
      | .ptr p, Option.some lay =>
        match miriNormalizeFreezeSpans lay.size facts with
        | Option.none => .error .undefined
        | Option.some spans =>
          let isMut := Mutability.beq reqMut .mut
          match p.allocId with
          | Option.none =>
            if Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
                !Nat.beq
                  (Nat.mod p.offsetBytes.toNat (Nat.pow 2 lay.alignLog2))
                  0 then
              .error .undefined
            else
              tbRefBytesValidWithSpans m isMut [] spans 0 lay.size
                pointee []
          | Option.some aid =>
            match checkRefAllocTb m aid p.offsetBytes.toNat lay.size
                (Option.some lay.alignLog2) reqMut with
            | .error k => .error k
            | .ok a =>
              tbRefBytesValidWithSpans m isMut [aid] spans 0 lay.size
                pointee ((a.bytes.drop p.offsetBytes.toNat).take lay.size)
      | _, _ => refValidInMem m reqMut pointee v
    else if !isSupportedV2PointeeTy pointee && !isOwnedDataTyV2 pointee &&
        isTbOnlyPointeeTy reqMut pointee then
      match v, layoutOfTyV2 pointee with
      | .ptr p, Option.some lay =>
        let isMut := Mutability.beq reqMut .mut
        let spans := [{ offset := 0, size := lay.size, frozen := true }]
        let checkBytes (visited : List AllocId) (bs : List AllocByte) :=
          if tyContainsUnsafeCellOrAtomic pointee then
            tbRefBytesValidWithSpans m isMut visited spans 0 lay.size
              pointee bs
          else tbDecodeOwnedValid m isMut visited pointee bs
        match p.allocId with
        | Option.none =>
          if Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
              !Nat.beq
                (Nat.mod p.offsetBytes.toNat (Nat.pow 2 lay.alignLog2))
                0 then
            .error .undefined
          else checkBytes [] []
        | Option.some aid =>
          match checkRefAllocTb m aid p.offsetBytes.toNat lay.size
              (Option.some lay.alignLog2) reqMut with
          | .error k => .error k
          | .ok a =>
            checkBytes [aid]
              ((a.bytes.drop p.offsetBytes.toNat).take lay.size)
      | _, _ => .error .unsupported
    else refValidInMem m reqMut pointee v

mutual
  noncomputable def refsValidInMemTbCore (vtables : List VTableDesc)
      (sff : List ((Nat × Nat) × MiriTypeFacts))
      (m : MemoryState) : Val → MirTy → MiriTypeFacts → Except FaultKind Unit
    | v, .ref reqMut pt, facts => refValidInMemTb m reqMut pt v facts Option.none vtables
    | .dynPtr _ vtId, .rawPtr _ (.dynTrait traitId), _ =>
      match tbDynPointeeSize vtables traitId vtId with
      | Option.some _ => .ok () | Option.none => .error .undefined
    | _, .rawPtr _ (.dynTrait _), _ => .error .unsupported
    | .dynMeta vtId, .dynMetadata traitId, _ =>
      match tbDynPointeeSize vtables traitId vtId with
      | Option.some _ => .ok () | Option.none => .error .undefined
    | _, .dynMetadata _, _ => .error .unsupported
    | .optionVal (Option.some iv), .option inner, facts =>
      refsValidInMemTbCore vtables sff m iv inner facts
    | .optionVal Option.none, .option _, _ => .ok ()
    | v, .vec elem, _ => ownedValidInMem m true (.vec elem) v
    | v, .box pt, _ => ownedValidInMem m true (.box pt) v
    | .tuple vs, .tuple ts, _ => refsValidInMemTbList vtables sff m vs ts
    | .tuple vs, .struct_ lay ts, _ => refsValidInMemTbStructFields vtables sff m lay.id 0 vs ts
    | .array vs, .array elem n, _ =>
      if tyHasHeapHandleV2 elem then ownedValidInMem m true (.array elem n) (.array vs)
      else refsValidInMemTbArray vtables sff m vs elem
    | v, .recAdt id defn, _ => ownedValidInMem m true (.recAdt id defn) v
    | .adtVal vi pv, .adtEnum l vs, _ =>
      -- Payload enums carrying references or raw pointers (`Result<&T, E>`,
      -- or `Option<&mut T>` / `Option<*mut T>` lowered to `.adtEnum` under
      -- Profile v3) validate only the active variant's payload. Owned-data
      -- enums keep the owned-buffer walk, which skips reference leaves.
      if isRefEnumTyV2 (.adtEnum l vs) ||
          (!isOwnedDataTyV2 (.adtEnum l vs) &&
            (isSupportedTbStructFieldTy (.adtEnum l vs) ||
              isBufferOwnerTb (.adtEnum l vs))) then
        match getElem? vs vi with
        | Option.some vTy => refsValidInMemTbCore vtables sff m pv vTy { isFreeze := true }
        | Option.none => .error .unsupported
      else ownedValidInMem m true (.adtEnum l vs) (.adtVal vi pv)
    | _, ty, _ => if !tyHasRefV2 ty && !tyHasDynV2 ty then .ok () else .error .unsupported

  noncomputable def refsValidInMemTbList (vtables : List VTableDesc)
      (sff : List ((Nat × Nat) × MiriTypeFacts))
      (m : MemoryState) : List Val → List MirTy → Except FaultKind Unit
    | v :: vs, t :: ts => match refsValidInMemTbCore vtables sff m v t { isFreeze := true } with
      | .error k => .error k | .ok () => refsValidInMemTbList vtables sff m vs ts
    | [], [] => .ok () | _, _ => .error .unsupported

  noncomputable def refsValidInMemTbStructFields (vtables : List VTableDesc)
      (sff : List ((Nat × Nat) × MiriTypeFacts))
      (m : MemoryState) (structId : Nat) :
      Nat → List Val → List MirTy → Except FaultKind Unit
    | idx, v :: vs, t :: ts =>
      let fFacts := lookupStructFieldFacts structId idx sff
      match refsValidInMemTbCore vtables sff m v t fFacts with
      | .error k => .error k
      | .ok () => refsValidInMemTbStructFields vtables sff m structId (idx + 1) vs ts
    | _, [], [] => .ok () | _, _, _ => .error .unsupported

  noncomputable def refsValidInMemTbArray (vtables : List VTableDesc)
      (sff : List ((Nat × Nat) × MiriTypeFacts))
      (m : MemoryState) : List Val → MirTy → Except FaultKind Unit
    | v :: vs, elem => match refsValidInMemTbCore vtables sff m v elem { isFreeze := true } with
      | .error k => .error k | .ok () => refsValidInMemTbArray vtables sff m vs elem
    | [], _ => .ok ()
end

/-- Validate references, heap handles, and `VTableDesc`-backed trait objects /
`DynMetadata` in `v : ty` under Tree Borrows, preserving `.error .unsupported`
vs `.error .undefined` on nested composites and failing closed on non-default
composite metadata. -/
noncomputable def refsValidInMemTb (m : MemoryState) (ty : MirTy) (v : Val)
    (facts : MiriTypeFacts) (ptSizeOpt : Option Nat)
    (vtables : List VTableDesc := [])
    (sff : List ((Nat × Nat) × MiriTypeFacts) := []) : Except FaultKind Unit :=
  -- A moved byte Arc is an inline record with a private raw pointer,
  -- not a Rust reference. Check the backing allocation at argument and
  -- return boundaries before the reference-free fast path. An immediate
  -- Val.slicePtr carries a UInt64 length, so there are no metadata
  -- bytes with provenance here. Loads from memory still check the
  -- original bytes in tbDecodeOwnedValid. For a type that is no struct
  -- or enum, tbArcFieldsValid is true. Not evaluating it then keeps
  -- proofs about raw pointers small. Capture refuses an Arc in any
  -- other container ("Arc<[u8]> requires a shared reference").
  let badArc := match ty with
    | .struct_ _ _ | .adtEnum _ _ => !tbArcFieldsValid m ty v []
    | _ => false
  if badArc then .error .undefined
  else if !tyHasRefV2 ty && !tyHasDynV2 ty then .ok ()
  else match ty with
    | .ref reqMut pt => refValidInMemTb m reqMut pt v facts ptSizeOpt vtables
    | .rawPtr _ (.dynTrait traitId) =>
      match v with
      | .dynPtr _ vtId =>
        match tbDynPointeeSize vtables traitId vtId with
        | Option.some _ => .ok () | Option.none => .error .undefined
      | _ => .error .unsupported
    | .dynMetadata traitId =>
      match v with
      | .dynMeta vtId =>
        match tbDynPointeeSize vtables traitId vtId with
        | Option.some _ => .ok () | Option.none => .error .undefined
      | _ => .error .unsupported
    | .box _ =>
      if ptSizeOpt.isSome || facts.isDynTrait then .error .unsupported
      else ownedValidInMem m true ty v
    | .option inner =>
      if ptSizeOpt.isSome || !tbOptionFactsOk inner facts then .error .unsupported
      else refsValidInMemTbCore vtables sff m v ty facts
    | _ =>
      if ptSizeOpt.isSome || !tbFactsIsDefault facts then .error .unsupported
      else refsValidInMemTbCore vtables sff m v ty { isFreeze := true }

/-- Decode the pointee of a validated thin reference `v` to `pt` from `m`
(`none` for a provenance-free pointer, which `refValidInMemTb` admits only for
zero-sized pointees). Uninitialized or undecodable pointee bytes are
`.undefined`. -/
noncomputable def tbLoadRefPointee (m : MemoryState) (pt : MirTy) (v : Val) :
    Except FaultKind (Option Val) :=
  match v, layoutOfTyV2 pt with
  | .ptr p, Option.some lay =>
    match p.allocId with
    | Option.none => .ok Option.none
    | Option.some aid =>
      match findAllocation aid m.allocations with
      | Option.none => .error .undefined
      | Option.some a =>
        match decodeValV2 profileV2TargetEndian pt
            ((a.bytes.drop p.offsetBytes.toNat).take lay.size) with
        | .ok (Option.some dv) => .ok (Option.some dv)
        | .ok Option.none => .error .undefined
        | .error k => .error k
  | _, _ => .error .unsupported

mutual
  /-- Reference nesting depth of `ty`: `1 + depth pt` for `.ref _ pt`, the
  maximum over aggregate components, and `0` otherwise. A type whose depth is
  at least `2` stores a reference behind a reference (`&&T`,
  `&mut StructWithRef`). It bounds how often `tbNestedRefsValidAt` follows a
  stored reference, since each step moves to a proper pointee type. -/
  noncomputable def tyRefNestDepthTb : MirTy → Nat
    | .ref _ pt => tyRefNestDepthTb pt + 1
    | .struct_ _ fs | .tuple fs | .adtEnum _ fs => tyListRefNestDepthTb fs
    | .array elem _ | .option elem => tyRefNestDepthTb elem
    | _ => 0

  noncomputable def tyListRefNestDepthTb : List MirTy → Nat
    | [] => 0
    | t :: ts => Nat.max (tyRefNestDepthTb t) (tyListRefNestDepthTb ts)
end

mutual
  /-- Walk a value `v : ty` structurally on `v`, and at every reference
  (`.ref reqMut pt`) validate it with `refValidInMemTb` (default facts) when
  `validateRefs` holds and, when `pt` stores references in turn, decode the
  pointee (`tbLoadRefPointee`) and hand it to `follow`. Only the active variant
  of a payload enum is inspected. -/
  noncomputable def tbNestedRefsWalk (m : MemoryState) (validateRefs : Bool)
      (follow : MirTy → Val → Except FaultKind Unit) :
      MirTy → Val → Except FaultKind Unit
    | .ref reqMut pt, v =>
      let here : Except FaultKind Unit :=
        if validateRefs then
          refValidInMemTb m reqMut pt v { isFreeze := true } Option.none
        else .ok ()
      match here with
      | .error k => .error k
      | .ok () =>
        if !tyHasRefV2 pt then .ok ()
        else match tbLoadRefPointee m pt v with
          | .error k => .error k
          | .ok Option.none => .ok ()
          | .ok (Option.some dv) => follow pt dv
    | .struct_ _ fs, .tuple vs | .tuple fs, .tuple vs =>
      tbNestedRefsWalkList m validateRefs follow fs vs
    | .option elem, .optionVal (some inner) =>
      tbNestedRefsWalk m validateRefs follow elem inner
    | .array elem _, .array vs => tbNestedRefsWalkArray m validateRefs follow elem vs
    | .adtEnum _ variants, .adtVal vi pv =>
      match getElem? variants vi with
      | Option.some vTy => tbNestedRefsWalk m validateRefs follow vTy pv
      | Option.none => .error .undefined
    | _, _ => .ok ()

  noncomputable def tbNestedRefsWalkList (m : MemoryState) (validateRefs : Bool)
      (follow : MirTy → Val → Except FaultKind Unit) :
      List MirTy → List Val → Except FaultKind Unit
    | t :: ts, v :: vs =>
      match tbNestedRefsWalk m validateRefs follow t v with
      | .error k => .error k
      | .ok () => tbNestedRefsWalkList m validateRefs follow ts vs
    | [], [] => .ok ()
    | _, _ => .error .undefined

  noncomputable def tbNestedRefsWalkArray (m : MemoryState) (validateRefs : Bool)
      (follow : MirTy → Val → Except FaultKind Unit) (elem : MirTy) :
      List Val → Except FaultKind Unit
    | v :: vs =>
      match tbNestedRefsWalk m validateRefs follow elem v with
      | .error k => .error k
      | .ok () => tbNestedRefsWalkArray m validateRefs follow elem vs
    | [] => .ok ()
end

/-- Validate every reference stored in a decoded pointee value `v : ty`, and,
transitively, the references stored in their pointees, following at most
`fuel` references deep (structural on `fuel`). Fuel `tyRefNestDepthTb ty`
always suffices, so cyclic caller pointer graphs (`a.next = &b`,
`b.next = &a`) terminate without being cut short. -/
noncomputable def tbNestedRefsValidAt (m : MemoryState) :
    Nat → MirTy → Val → Except FaultKind Unit
  | 0 => fun _ _ => .error .unsupported
  | fuel + 1 => tbNestedRefsWalk m true (tbNestedRefsValidAt m fuel)

/-- Follow every reference in an entry or return value `v : ty` (whose own
validity `refsValidInMemTb` has already checked) into its pointee, and
validate the references stored there, transitively (`tbNestedRefsValidAt`).

Rust requires a reference to point to a valid value, and the references in
that value are part of it, so `ValidEntryArgsTbWith` assumes them, and
`ValidMirReturnValTbWith` checks them, transitively. This keeps a returned
`&'a &'a T` or `&'a mut StructWithRef<'a>` from carrying a reference into a
deallocated callee frame. Execution itself retags and validates only the
outer reference (`tbRetagParamsLoop`, `refValidInMemTb`), matching Miri. -/
noncomputable def tbEntryNestedRefsValid (m : MemoryState) (ty : MirTy)
    (v : Val) : Except FaultKind Unit :=
  tbNestedRefsWalk m false (tbNestedRefsValidAt m (tyRefNestDepthTb ty)) ty v

/-- Vectors of byte pairs and byte Cows can carry shared references
inside their initialized elements. Check those references against the
actual memory and include their spans in the disjointness check. Owned
buffers already contribute their own spans through valueAccessSpans. -/
noncomputable def tbBufferBorrowSpans (m : MemoryState) (e : MirTy)
    (p : PtrVal) (len : UInt64) :
    Except FaultKind (List (Bool × AllocId × Nat × Nat)) :=
  match tbBufferElements m e p len with
  | .error k => .error k
  | .ok vs =>
    -- Check only the embedded references here. The owner walk has
    -- already checked each active Vec with the enclosing permission.
    -- A shared Cow slice permits a read-only owned buffer.
    match tbNestedRefsWalkArray m true (tbNestedRefsValidAt m (tyRefNestDepthTb e)) e vs with
    | .error k => .error k
    | .ok () => .ok ((refAccessSpansArray e vs).filter (fun s => !s.1))

mutual
  noncomputable def tbOwnerBorrowSpans (m : MemoryState) :
      MirTy → Val → Except FaultKind (List (Bool × AllocId × Nat × Nat))
    | .vec e, .vec p _ len =>
      if isByteCow e || isBytePairTb e then tbBufferBorrowSpans m e p len
      else .ok []
    | .ref .shared (.slice e), .slicePtr p len =>
      if isByteCow e || isBytePairTb e then tbBufferBorrowSpans m e p len else .ok []
    | .ref _ pt, v =>
      -- A transaction can also receive a heap-free shared reader.
      -- Compare its backing slice with the root and release buffer,
      -- even when only a zero-length loan identifies the allocation.
      if !(isBufferOwnerTb pt || isReadViewV2 pt || isSharedOptionV2 pt) then .ok []
      else match tbLoadRefPointee m pt v with
        | .error k => .error k
        | .ok Option.none => .error .undefined
        | .ok (Option.some dv) =>
          match tbOwnerBorrowSpans m pt dv with
          | .ok more => .ok ((refAccessSpans pt dv).filter (fun s => !s.1) ++ more)
          | .error k => .error k
    | .struct_ _ fs, .tuple vs | .tuple fs, .tuple vs =>
      tbOwnerBorrowSpanList m fs vs
    | .option elem, .optionVal (some inner) => tbOwnerBorrowSpans m elem inner
    | .adtEnum _ variants, .adtVal i pv => tbVariantBorrowSpans m variants i pv
    | _, _ => .ok []

  noncomputable def tbVariantBorrowSpans (m : MemoryState) :
      List MirTy → Nat → Val → Except FaultKind (List (Bool × AllocId × Nat × Nat))
    | t :: _, 0, v => tbOwnerBorrowSpans m t v
    | _ :: ts, i + 1, v => tbVariantBorrowSpans m ts i v
    | [], _, _ => .error .undefined

  noncomputable def tbOwnerBorrowSpanList (m : MemoryState) :
      List MirTy → List Val → Except FaultKind (List (Bool × AllocId × Nat × Nat))
    | t :: ts, v :: vs =>
      match tbOwnerBorrowSpans m t v with
      | .error k => .error k
      | .ok here =>
        match tbOwnerBorrowSpanList m ts vs with
        | .error k => .error k
        | .ok rest => .ok (here ++ rest)
    | [], [] => .ok []
    | _, _ => .error .undefined
end

/-- Validate references and follow references stored behind them. -/
noncomputable def tbRefsValidList (tmeta : TbTypeMeta) (m : MemoryState)
    (idx : Nat) (tys : List MirTy) (vs : List Val)
    (vtables : List VTableDesc := []) : Bool :=
  match tys, vs with
  | ty :: tys, v :: vs =>
    let okHere := match refsValidInMemTb m ty v (lookupLocalFacts idx tmeta.localFacts)
        (lookupPointeeSize idx tmeta.pointeeSizes) vtables tmeta.structFieldFacts with
      | .ok () =>
        if Nat.ble (tyRefNestDepthTb ty) 1 then true
        else match tbEntryNestedRefsValid m ty v with
          | .ok () => true | .error _ => false
      | .error _ => false
    -- The split loans require concrete layouts even if a synthetic
    -- outer size would suffice for a shallow retag.
    let checked := !isCursorLoanRefTb ty ||
      (tbFactsIsDefault (lookupLocalFacts idx tmeta.localFacts) &&
        (lookupPointeeSize idx tmeta.pointeeSizes).isNone &&
        refsValidInMemList m [ty] [v])
    okHere && checked && tbRefsValidList tmeta m (idx + 1) tys vs vtables
  | [], [] => true | _, _ => false

mutual
  /-- The reference data that a step of the sequential model may follow in Tree
  Borrows: references, structs of them, and an `Option` of one that is not a
  payload enum. `isRefDataTyV2` has more: payload enums with references, the
  states of iterators, and references to ranges. Tree Borrows has no such check
  for any of these. -/
  noncomputable def isRefDataTyTb : MirTy → Bool
    | .ref _ (.slice elem) => isSizedNoRefV2Ty elem || isOwnedDataTyV2 elem
    | .ref _ .str => true
    | .ref _ .fmtFormatter | .ref _ (.range _) => false
    | .ref _ pt => isNestedRefInnerPointeeV2 pt || isRefDataTyTb pt
    | .option (.ref m pt) => isOptionRefPointeeV2 pt && isRefDataTyTb (.ref m pt)
    | .struct_ l fs =>
      !isScalarIteratorState (.struct_ l fs) && isRefDataTyListTb fs
    | ty => isOwnedDataTyV2 ty && !tyHasHeapHandleV2 ty

  noncomputable def isRefDataTyListTb : List MirTy → Bool
    | [] => true
    | t :: ts => isRefDataTyTb t && isRefDataTyListTb ts
end

/-- `isRefHolderTyV2` for Tree Borrows (`isRefDataTyTb`). -/
noncomputable def isRefHolderTyTb : MirTy → Bool
  | .ref m pt => isRefDataTyTb (.ref m pt)
  | .option (.ref m pt) => isRefDataTyTb (.option (.ref m pt))
  | .struct_ l fs =>
    tyListHasPtrOrRefLeafV2 fs && isRefDataTyTb (.struct_ l fs)
  | _ => false

/-- Return `true` when the sequential model follows the references in a place of
type `pt` that a reference leads to (`isRefHolderTyV2`), and Tree Borrows does
not (`isRefHolderTyTb`). -/
noncomputable def isUnfollowedPlaceTb (pt : MirTy) : Bool :=
  isRefHolderTyV2 pt && !isRefHolderTyTb pt

mutual
  /-- Return `true` when `hideUnfollowedRefsTb` changes `ty`. -/
  noncomputable def hasUnfollowedRefsTb : MirTy → Bool
    | .ref _ t => isUnfollowedPlaceTb t
    | .option t | .array t _ | .unsafeCell t => hasUnfollowedRefsTb t
    | .tuple ts | .struct_ _ ts => listHasUnfollowedRefsTb ts
    | .adtEnum l vs =>
      tyNeedsRefHolderV2 (.adtEnum l vs) || listHasUnfollowedRefsTb vs
    | _ => false

  noncomputable def listHasUnfollowedRefsTb : List MirTy → Bool
    | [] => false
    | t :: ts => hasUnfollowedRefsTb t || listHasUnfollowedRefsTb ts
end

mutual
  /-- `ty` as Tree Borrows shows it to a step of the sequential model that
  judges a value by the references behind it. An `UnsafeCell` hides what that
  model follows and Tree Borrows does not:
  - A reference to a place that Tree Borrows does not follow
    (`isUnfollowedPlaceTb`) has no check at all, because `refValidInMem` has
    none for a cell around such a place. So the step is unsupported.
  - A payload enum with its variants in cells is none with references any more
    (`isRefHolderTyV2`), so `refsValidInMem` does not look at those. The places
    that they cover still count for an overlap (`refAccessSpans`), but nothing
    behind them does, because `nestedOwnedWalkSpansV2` has no arm for a cell.
    That leaves out the references stored there, which Tree Borrows does not
    follow, and the buffer of a `Vec` or a `Box` there. No local has such an
    enum with a reference to a type that owns a buffer (`isSupportedTbLocalTy`).

  Any other reference keeps the verdict of the sequential check: if it is not
  valid, the step is undefined in both models. -/
  noncomputable def hideUnfollowedRefsTb : MirTy → MirTy
    | .ref m t =>
      if isUnfollowedPlaceTb t then .ref m (.unsafeCell t) else .ref m t
    | .option t => .option (hideUnfollowedRefsTb t)
    | .array t n => .array (hideUnfollowedRefsTb t) n
    | .unsafeCell t => .unsafeCell (hideUnfollowedRefsTb t)
    | .tuple ts => .tuple (hideUnfollowedRefsListTb ts)
    | .struct_ l ts => .struct_ l (hideUnfollowedRefsListTb ts)
    | .adtEnum l vs =>
      if tyNeedsRefHolderV2 (.adtEnum l vs) then
        .adtEnum l ((hideUnfollowedRefsListTb vs).map .unsafeCell)
      else .adtEnum l (hideUnfollowedRefsListTb vs)
    | ty => ty

  noncomputable def hideUnfollowedRefsListTb : List MirTy → List MirTy
    | [] => []
    | t :: ts => hideUnfollowedRefsTb t :: hideUnfollowedRefsListTb ts
end

/-- Return `true` when an argument of type `ty` holds a `Vec` or `Box` handle,
or a reference that leads to one. The buffers of such arguments must be disjoint
also without implicit writes. -/
noncomputable def tyReachesHeapTb (ty : MirTy) : Bool :=
  tyHasHeapHandleV2 ty || tyHasNestedHeapHandleV2 (storedRefsAsRawV2 false ty) ||
    isTxnRef ty || isServiceArcRef ty || isCursorLoanRefTb ty

/-- Check the embedded byte views of mixed owners as well as ordinary
references. The ownership walk records the buffers of a vector, but
not the borrowed fields of its initialized elements. Compare those
shared roots to the same forest, including at length zero. A dangling
empty view without an allocation id contributes no root. This is the
profile's allocation-level ownership rule, separate from byte overlap
and the dynamic Tree Borrows rules. -/
noncomputable def entryRefsValidTb (tmeta : TbTypeMeta) (m : MemoryState)
    (idx : Nat) (tys : List MirTy) (vs : List Val)
    (vtables : List VTableDesc := []) : Bool :=
  tbRefsValidList tmeta m idx tys vs vtables &&
    match tbOwnerBorrowSpanList m tys vs with
    | .error _ => false
    | .ok [] => true
    | .ok borrowed =>
      match ownedRootsListWithVTablesV2 vtables m tys vs with
      | Option.none => false
      | Option.some roots =>
        borrowed.all (fun s =>
          roots.all (ownedRootPairOkV2 (false, Option.some s.2.1, [])))

/-- Extract mutable/shared access spans for `spansPairwiseDisjoint` under Tree
Borrows, without following stored references (`storedRefsAsRawV2`). Shared
`&UnsafeCell<T>` and `&dyn Trait`
(`RetagPermV2.sharedReadWrite`) overlap is permitted by `spanDisjoint`, while
`&mut UnsafeCell<T>` and `&mut dyn Trait` stay pairwise disjoint; only `!Unpin`
(`!(facts.isUnpin && facts.isUnsafeUnpin)`) exempts mutable spans while
retaining shared spans so they still conflict with `Unpin` `&mut` parameters.
-/
noncomputable def tbEntryValueSpans (tmeta : TbTypeMeta) (m : MemoryState)
    (idx : Nat) (tys : List MirTy) (vs : List Val)
    (vtables : List VTableDesc := []) :
    List (Bool × AllocId × Nat × Nat) :=
  match tys, vs with
  | ty :: tys, v :: vs =>
    let facts := lookupLocalFacts idx tmeta.localFacts
    let spans := match ty, v, lookupPointeeSize idx tmeta.pointeeSizes with
      | .ref reqMut _, .ptr p, Option.some sz | .ref reqMut _, .slicePtr p _, Option.some sz =>
        match p.allocId with
        | Option.some aid => [(Mutability.beq reqMut .mut, aid, p.offsetBytes.toNat, sz)]
        | Option.none => []
      | _, _, _ =>
        if tyHasRefToHolderV2 ty then
          valueAccessSpansWithVTables vtables m (storedRefsAsRawV2 false ty) v
        else valueAccessSpansWithVTables vtables m ty v
    let here := if facts.isUnpin && facts.isUnsafeUnpin then spans else spans.filter (fun s => !s.1)
    let borrowed := match tbOwnerBorrowSpans m ty v with
      | .ok more => more
      | .error _ => [] -- rejected by entryRefsValidTb
    let txn := if isTxnRef ty || isServiceArcRef ty || isCursorLoanRefTb ty then
        addByteViewSpanV2 m (ty, v) [] else []
    txn ++ here ++ borrowed ++ tbEntryValueSpans tmeta m (idx + 1) tys vs vtables
  | _, _ => []

/-- Retag all call/entry arguments `[1..=argCount]` under `frameIdOpt` with
`.fnEntry` protectors using `tmeta` and `vtables`. -/
noncomputable def tbRetagParamsLoop (tmeta : TbTypeMeta) (st : StateTb)
    (frameIdOpt : Option Nat) (idx : Nat)
    (tys : List MirTy) (vs : List Val) (tvs : List TbTagVal)
    (vtables : List VTableDesc := []) :
    Except FaultKind (StateTb × List TbTagVal) :=
  match tys, vs, tvs with
  | ty :: tys, v :: vs, tv :: tvs =>
    match tbReborrowVal st frameIdOpt .fnEntry tmeta.implicitWrites ty v tv
        (lookupLocalFacts idx tmeta.localFacts) (lookupPointeeSize idx tmeta.pointeeSizes)
        vtables tmeta.structFieldFacts with
    | .error k => .error k
    | .ok (st1, tv') => match tbRetagParamsLoop tmeta st1 frameIdOpt (idx + 1) tys vs tvs vtables with
      | .error k => .error k | .ok (st2, rest') => .ok (st2, tv' :: rest')
  | [], [], [] => .ok (st, []) | _, _, _ => .error .unsupported

/-- `Some` payload byte offset inside `Option<inner>`, matching
`encodeValV2`/`decodeValV2` (`0` for niche refs/`Box`/`Vec` including ZST
elements, `2^align` for direct-tag payloads). -/
noncomputable def tbOptionSomeOffset : MirTy → Option Nat
  | .ref _ _ | .box _ | .vec _ => Option.some 0
  | .bool | .unit => Option.none
  | inner =>
    if !isOptionPayloadSupportedV2 inner then Option.none
    else (layoutOfTyV2 inner).map (fun lay => Nat.pow 2 lay.alignLog2)

/-- Seed `memTags` across `rem` consecutive elements of a caller-supplied
slice or `Vec` buffer at `(aid, off)`. -/
noncomputable def tbSeedEntrySliceElems
    (seedOne : AllocId → Nat → MirTy → List MemPtrTag → List MemPtrTag)
    (aid : AllocId) (elem : MirTy) (elemSize : Nat) :
    Nat → Nat → List MemPtrTag → List MemPtrTag
  | 0, _, acc => acc
  | rem + 1, off, acc =>
    let acc1 := seedOne aid off elem acc
    tbSeedEntrySliceElems seedOne aid elem elemSize rem (off + elemSize) acc1

mutual
  /-- Record root-stamped `MemPtrTag` entries for provenance-bearing raw
  pointers, references, and heap handles (`Box`/`Vec`) inside a decoded
  caller-supplied pointee at `(aid, baseOff)`, invoking `seedNested` into the
  pointees of stored references and inner owned heap allocations when their
  pointee/element types carry references, pointers, or handles. Only the
  active variant of a payload enum is inspected. -/
  noncomputable def tbSeedPointeePtrTags (roots : List (AllocId × Nat))
      (seedNested : AllocId → Nat → MirTy → List MemPtrTag → List MemPtrTag)
      (aid baseOff : Nat) (val : Val) (ty : MirTy) (acc : List MemPtrTag) :
      List MemPtrTag :=
    let seedSlice (elem : MirTy) (p : PtrVal) (len : UInt64) (accIn : List MemPtrTag) :=
      if tyHasRawPtrTb elem || tyHasHeapHandleV2 elem || isBytePairTb elem then
        match p.allocId, layoutOfTyV2 elem with
        | Option.some tAid, Option.some lay =>
          tbSeedEntrySliceElems seedNested tAid elem lay.size len.toNat p.offsetBytes.toNat accIn
        | _, _ => accIn
      else accIn
    let stampRoot (targetAid : AllocId) (off : Nat) (accIn : List MemPtrTag) :=
      match tbLookupRootTag targetAid roots with
      | Option.some t => { allocId := aid, byteOffset := off, tag := t } :: accIn
      | Option.none => accIn
    match val, ty with
    | .ptr p, .rawPtr _ _ | .slicePtr p _, .rawPtr _ _ | .dynPtr p _, .rawPtr _ _ =>
      match p.allocId with
      | Option.some targetAid => stampRoot targetAid baseOff acc
      | Option.none => acc
    -- A reference stored in the pointee (`InflateStream.state: &mut State`)
    -- gets its target's root tag, like a raw pointer, and its own pointee is
    -- seeded in turn when it stores references, raw pointers, or handles, so
    -- `(*(*strm).state).head` resolves a tag at every level.
    | .ptr p, .ref _ pt =>
      match p.allocId with
      | Option.none => acc
      | Option.some targetAid =>
        let acc1 := stampRoot targetAid baseOff acc
        if tyHasRefV2 pt || tyHasRawPtrTb pt || tyHasHeapHandleV2 pt then
          seedNested targetAid p.offsetBytes.toNat pt acc1
        else acc1
    | .slicePtr p _, .ref _ _ =>
      match p.allocId with
      | Option.some targetAid => stampRoot targetAid baseOff acc
      | Option.none => acc
    | .boxPtr p optLen, .box pt =>
      match p.allocId with
      | Option.none => acc
      | Option.some targetAid =>
        let acc1 := stampRoot targetAid baseOff acc
        match pt, optLen with
        | .slice elem, Option.some len => seedSlice elem p len acc1
        | _, _ =>
          if tyHasRawPtrTb pt || tyHasHeapHandleV2 pt then
            seedNested targetAid p.offsetBytes.toNat pt acc1
          else acc1
    | .vec p _ len, .vec elem =>
      match p.allocId with
      | Option.none => acc
      | Option.some targetAid => seedSlice elem p len (stampRoot targetAid (baseOff + vecPtrOffsetV2) acc)
    | .tuple vs, .struct_ l fs =>
      tbSeedPointeeFieldTags roots seedNested aid baseOff vs fs l.fieldOffsets acc
    | .tuple vs, .recAdt id defn =>
      match unfoldRecV2 id defn with
      | .struct_ l fs => tbSeedPointeeFieldTags roots seedNested aid baseOff vs fs l.fieldOffsets acc
      | _ => acc
    | .array vs, .array elem _ =>
      match layoutOfTyV2 elem with
      | Option.some lay => tbSeedPointeeArrayTags roots seedNested aid baseOff elem lay.size vs acc
      | Option.none => acc
    | .optionVal (Option.some iv), .option inner =>
      match tbOptionSomeOffset inner with
      | Option.some someOff => tbSeedPointeePtrTags roots seedNested aid (baseOff + someOff) iv inner acc
      | Option.none => acc
    | .adtVal vi pv, .adtEnum _ vs =>
      match getElem? vs vi with
      | Option.some vTy => tbSeedPointeePtrTags roots seedNested aid baseOff pv vTy acc
      | Option.none => acc
    | .adtVal vi pv, .recAdt id defn =>
      match unfoldRecV2 id defn with
      | .adtEnum _ vs =>
        match getElem? vs vi with
        | Option.some vTy => tbSeedPointeePtrTags roots seedNested aid baseOff pv vTy acc
        | Option.none => acc
      | _ => acc
    | _, _ => acc

  noncomputable def tbSeedPointeeFieldTags (roots : List (AllocId × Nat))
      (seedNested : AllocId → Nat → MirTy → List MemPtrTag → List MemPtrTag)
      (aid baseOff : Nat) :
      List Val → List MirTy → List Nat → List MemPtrTag → List MemPtrTag
    | v :: vs, f :: fs, off :: offs, acc =>
      tbSeedPointeeFieldTags roots seedNested aid baseOff vs fs offs
        (tbSeedPointeePtrTags roots seedNested aid (baseOff + off) v f acc)
    | _, _, _, acc => acc

  noncomputable def tbSeedPointeeArrayTags (roots : List (AllocId × Nat))
      (seedNested : AllocId → Nat → MirTy → List MemPtrTag → List MemPtrTag)
      (aid baseOff : Nat) (elem : MirTy) (elemSize : Nat) :
      List Val → List MemPtrTag → List MemPtrTag
    | v :: vs, acc =>
      tbSeedPointeeArrayTags roots seedNested aid (baseOff + elemSize) elem
        elemSize vs
        (tbSeedPointeePtrTags roots seedNested aid baseOff v elem acc)
    | [], acc => acc
end

/-- Decode one entry pointee at `(aid, off)` with fuel `fuel` (matching
`recOwnedValidAtV2`) and seed root-stamped `MemPtrTag` entries for raw
pointers, stored references, and nested `Box`/`Vec` heap handles inside `pt`.
`visited` holds the pointee locations already entered on the current path, so
a cyclic caller pointer graph (`a.next = &b`, `b.next = &a`) is entered once
per path rather than until the fuel runs out. Skipping a location only omits
tags, and a dereference through a pointer slot without a tag faults
(`tbLookupMemTag`), so the cut can never grant access. -/
noncomputable def tbSeedDecodedPointeeAt (roots : List (AllocId × Nat))
    (m : MemoryState) :
    Nat → List (AllocId × Nat) → AllocId → Nat → MirTy → List MemPtrTag →
      List MemPtrTag
  | 0, _, _, _, _, acc => acc
  | fuel + 1, visited, aid, off, pt, acc =>
    if visited.any (fun x => Nat.beq x.1 aid && Nat.beq x.2 off) then acc
    else
      match layoutOfTyV2 pt, findAllocation aid m.allocations with
      | Option.some lay, Option.some a =>
        let sliceBytes := (a.bytes.drop off).take lay.size
        match decodeValV2 profileV2TargetEndian pt sliceBytes with
        | .ok (Option.some decVal) =>
          tbSeedPointeePtrTags roots
            (tbSeedDecodedPointeeAt roots m fuel ((aid, off) :: visited))
            aid off decVal pt acc
        | _ => acc
      | _, _ => acc

mutual
  /-- Seed `memTags` for a caller-supplied entry argument value `(val, ty)`,
  covering `.ref`/`.rawPtr` pointees (including pointees that store
  references, such as `&mut StructWithRef`), slices, `VTableDesc` concrete
  trait-object pointees, owned `.box`/`.vec` heap allocations, and composite
  entry values.

  Stored references get their target allocation's root tag, not a tag
  derived from the caller's own borrow of them, so the body may use them
  with the caller's full permission: caller-side aliasing of references
  behind references is assumed (`DisclosedGap.callerNestedRefAliasing`), as
  it is for raw pointers (`DisclosedGap.callerRawPtrAliasing`). But the run may
  not write to a place that the caller reaches through such a reference and
  shares (`tbReadOnlyKept`). -/
  noncomputable def tbSeedEntryValMemTags (vtables : List VTableDesc)
      (roots : List (AllocId × Nat)) (m : MemoryState) (fuel : Nat)
      (val : Val) (ty : MirTy) (acc : List MemPtrTag) : List MemPtrTag :=
    let seedOne := tbSeedDecodedPointeeAt roots m fuel []
    let seedSlice (elem : MirTy) (p : PtrVal) (len : UInt64) :=
      if tyHasRawPtrTb elem || tyHasHeapHandleV2 elem || isBytePairTb elem then
        match p.allocId, layoutOfTyV2 elem with
        | Option.some aid, Option.some lay =>
          tbSeedEntrySliceElems seedOne aid elem lay.size len.toNat p.offsetBytes.toNat acc
        | _, _ => acc
      else acc
    match val, ty with
    | .ptr p, .ref _ pt | .ptr p, .rawPtr _ pt =>
      if tyHasRefV2 pt || tyHasRawPtrTb pt || tyHasHeapHandleV2 pt then
        match p.allocId with | Option.some aid => seedOne aid p.offsetBytes.toNat pt acc | Option.none => acc
      else acc
    | .dynPtr p vtId, .ref _ (.dynTrait tid) | .dynPtr p vtId, .rawPtr _ (.dynTrait tid) =>
      match getElem? vtables vtId with
      | Option.some vt =>
        if Nat.beq vt.traitId tid && (tyHasRawPtrTb vt.concreteTy || tyHasHeapHandleV2 vt.concreteTy) then
          match p.allocId with
          | Option.some aid => seedOne aid p.offsetBytes.toNat vt.concreteTy acc
          | Option.none => acc
        else acc
      | Option.none => acc
    | .slicePtr p len, .ref _ (.slice elem) | .slicePtr p len, .rawPtr _ (.slice elem)
    | .vec p _ len, .vec elem => seedSlice elem p len
    | .boxPtr p optLen, .box pt =>
      match p.allocId, pt, optLen with
      | Option.some _, .slice elem, Option.some len => seedSlice elem p len
      | Option.some aid, _, _ =>
        if tyHasRawPtrTb pt || tyHasHeapHandleV2 pt then seedOne aid p.offsetBytes.toNat pt acc else acc
      | Option.none, _, _ => acc
    | .optionVal (Option.some iv), .option inner => tbSeedEntryValMemTags vtables roots m fuel iv inner acc
    | .tuple vs, .tuple ts | .tuple vs, .struct_ _ ts => tbSeedEntryMemTagsList vtables roots m fuel vs ts acc
    | .tuple vs, .recAdt id defn =>
      match unfoldRecV2 id defn with
      | .struct_ _ ts => tbSeedEntryMemTagsList vtables roots m fuel vs ts acc
      | _ => acc
    | .array vs, .array elem _ => tbSeedEntryMemTagsArray vtables roots m fuel elem vs acc
    | .adtVal vi pv, .adtEnum _ vs =>
      match getElem? vs vi with
      | Option.some vTy => tbSeedEntryValMemTags vtables roots m fuel pv vTy acc
      | Option.none => acc
    | .adtVal vi pv, .recAdt id defn =>
      match unfoldRecV2 id defn with
      | .adtEnum _ vs =>
        match getElem? vs vi with
        | Option.some vTy => tbSeedEntryValMemTags vtables roots m fuel pv vTy acc
        | Option.none => acc
      | _ => acc
    | _, _ => acc

  noncomputable def tbSeedEntryMemTagsList (vtables : List VTableDesc)
      (roots : List (AllocId × Nat)) (m : MemoryState) (fuel : Nat) :
      List Val → List MirTy → List MemPtrTag → List MemPtrTag
    | v :: vs, ty :: tys, acc =>
      tbSeedEntryMemTagsList vtables roots m fuel vs tys
        (tbSeedEntryValMemTags vtables roots m fuel v ty acc)
    | _, _, acc => acc

  noncomputable def tbSeedEntryMemTagsArray (vtables : List VTableDesc)
      (roots : List (AllocId × Nat)) (m : MemoryState) (fuel : Nat) (elem : MirTy) :
      List Val → List MemPtrTag → List MemPtrTag
    | v :: vs, acc =>
      tbSeedEntryMemTagsArray vtables roots m fuel elem vs
        (tbSeedEntryValMemTags vtables roots m fuel v elem acc)
    | [], acc => acc
end

/-- Seed `memTags` for caller-supplied entry parameters whose pointees or
owned heap buffers contain raw pointers or heap handles (e.g.
`&mut WriteBackOnDrop`, `*mut WriteBackOnDrop`, `&Box<T>`, `Box<Box<T>>`),
stamping each provenance-bearing pointer with its target allocation's root
tag. Multiple stored references can point into disjoint parts of the same
allocation. Budget at least the reference depth even for a tiny heap. -/
noncomputable def tbSeedEntryMemTags (roots : List (AllocId × Nat))
    (m : MemoryState) (tys : List MirTy) (vs : List Val)
    (acc : List MemPtrTag) (vtables : List VTableDesc := []) : List MemPtrTag :=
  let fuel := Nat.max (m.allocations.length + 2) (tyListRefNestDepthTb tys)
  tbSeedEntryMemTagsList vtables roots m fuel vs tys acc

/-- Whether `ty` is the type of a reference. -/
noncomputable def tyIsRefTb : MirTy → Bool
  | .ref _ _ => true
  | _ => false

/-- Whether a value of type `ty` leads to a reference that is stored in memory:
behind another reference, or in the buffer of a `Vec` or `Box`. -/
noncomputable def tyStoresRefTb (ty : MirTy) : Bool :=
  tyReachesTb (fun ty => match ty with
    | .ref _ pt | .vec pt | .box pt => tyReachesTb tyIsRefTb pt
    | _ => false) ty

/-- Whether a run of `body` with arguments of the types `tys` gives the pointers
of its caller tags of their own (`tbTrackPointers`). It must if one of them can
have the root tag of an allocation that also has other bytes. Each reference
that the caller passes gets a tag of its own anyway (`tbRetagParamsLoop`),
except a mutable one to a type that is not `Unpin`. A reference or raw pointer
that is stored in memory does not, nor does a raw pointer that the caller
passes. What a trait object hides can store both.

The pointer in a `Vec` or `Box` does not count, because its buffer is an
allocation of its own. (`asksPlainVecsTb` is about a `Vec` without a buffer.)
Nor do raw pointers if the function is unsafe, because the end of its run asks
nothing about them (`tbPointersKept`). -/
noncomputable def tbNeedsTracking (body : Body) (tmeta : TbTypeMeta)
    (tys : List MirTy) : Bool :=
  let pinned (facts : MiriTypeFacts) : Bool :=
    !(facts.isUnpin && facts.isUnsafeUnpin)
  !body.isUnsafe && tys.any tyHasRawPtrOutsideArcTb ||
    tys.any tyStoresRefTb || tyListHasDynV2 tys ||
    tmeta.localFacts.any (fun x => pinned x.2) ||
    tmeta.structFieldFacts.any (fun x => pinned x.2)

/-- Whether an argument of type `ty` can lead to a place that the caller shares
with others and that the machine lets the run write to all the same. That is so
for a place behind a reference in memory, whose tag permits every access, and
for the buffer of a `Vec` or `Box` behind a shared reference: the reference does
not restrict the pointer in it. -/
noncomputable def tyNeedsWitnessTb (ty : MirTy) : Bool :=
  tyStoresRefTb ty || tyReachesTb (fun ty => match ty with
    | .ref .shared pt => tyHasHeapHandleTb pt
    | _ => false) ty

/-- A tag for a pointer that has the tag `tag`: a new one if that is the root
tag of an allocation. The new one is made from the root tag. It permits every
access, and no other access takes that away (`MiriPerm.cell`), so a run goes on
in the same way with either of them. But the borrow tree records for which bytes
the run uses the new one (`tbOnlyUsed`).

A pointer to freed memory keeps the root tag. No tag permits to use a byte
there. But an access of 0 bytes is fine, and the machine asks for a tag even
then (`tbAccessMem`).

A live allocation that has a borrow tree with a root tag of its own always gets
a new tag if the tags in the tree are below `nextTag`
(`canary_run_end_track_tag`). That this is so when a run starts is an argument,
not a theorem: `tbRegisterMissingAllocs` gives each allocation of the caller a
tree with a new root tag, and every new tag raises `nextTag`. There is an answer
for the other case only because this has to give one. -/
noncomputable def tbTrackTag (st : StateTb) (tag : Nat) : StateTb × Nat :=
  match st.allocRootTags.filter (fun x => Nat.beq x.2 tag) with
  | (aid, _) :: _ =>
    if !miriIsAllocLiveIn aid st.mem.allocations then (st, tag)
    else
      let (st, new) :=
        match tbReborrowOnePtr st Option.none .default_ false .shared false
            ⟨Option.some aid, 0, .isize⟩ (.ptrTag (Option.some tag))
            { isFreeze := false } 0 with
        | .ok (st, .ptrTag (Option.some new)) => (st, new)
        | _ => (st, tag)
      ({ st with run := { st.run with
          tracked := (aid, new) :: st.run.tracked } }, new)
  | [] => (st, tag)

mutual
  /-- `tbTrackTag` for each pointer in a value. -/
  noncomputable def tbTrackVal (st : StateTb) : TbTagVal → StateTb × TbTagVal
    | .ptrTag (Option.some tag) =>
      let (st, tag) := tbTrackTag st tag
      (st, .ptrTag (Option.some tag))
    | .some tag =>
      let (st, tag) := tbTrackVal st tag
      (st, .some tag)
    | .seq tags =>
      let (st, tags) := tbTrackVals st tags
      (st, .seq tags)
    | tag => (st, tag)

  noncomputable def tbTrackVals (st : StateTb) :
      List TbTagVal → StateTb × List TbTagVal
    | [] => (st, [])
    | tag :: tags =>
      let (st, tag) := tbTrackVal st tag
      let (st, tags) := tbTrackVals st tags
      (st, tag :: tags)
end

/-- Give each pointer that the run gets from its caller, as an argument or in
memory, a tag that no other pointer has (`tbTrackTag`). The end of the run can
then tell which of them the run used for what (`tbPointersKept`). -/
noncomputable def tbTrackPointers (st : StateTb) : StateTb :=
  let (st, argTags) := tbTrackVals st st.run.argTags
  let (st, memTags) := st.run.memTags.foldr (fun slot (st, slots) =>
    let (st, tag) := tbTrackTag st slot.tag
    (st, { slot with tag := tag } :: slots)) (st, [])
  { st with
    memTags := memTags
    run := { st.run with argTags := argTags, memTags := memTags } }

/-- Give the caller of the run a shared reference to the allocation `a`, which
stands for those that safe code can have to parts of it. It has the size 0, so
that the machine does not count it as an access. It permits to read each byte
all the same, until something writes this byte through another pointer
(`tbReadOnlyKept`). If the allocation permits none, the caller gets none. That
is so for freed memory, where it has no place either. -/
noncomputable def tbWitness (st : StateTb) (a : Allocation) : StateTb :=
  match tbReborrowOnePtr st Option.none .default_ false .shared false
      ⟨Option.some a.allocId, 0, .isize⟩
      (.ptrTag (tbLookupRootTag a.allocId st.allocRootTags))
      { isFreeze := true } 0 with
  | .ok (st, .ptrTag (Option.some tag)) =>
    { st with run := { st.run with
        witnesses := (a.allocId, tag) :: st.run.witnesses } }
  | _ => st

/-- Record that a run enters `body`. The caller of this adds the frame. A body
that uses raw pointers can always break references (`bodyMayBreakRefsTb`). -/
noncomputable def tbEnterBody (body : Body) (st : StateTb) : StateTb :=
  if !bodyMayBreakRefsTb body then st
  else { st with run := { st.run with
    mayBreakRefs := true
    rawPtrsUsed := st.run.rawPtrsUsed || bodyUsesRawPtrTb body } }

/-- Whether `ty` is the type of a function pointer. -/
noncomputable def tyIsFnPtrTb : MirTy → Bool
  | .fnPtr _ => true
  | _ => false

/-- Whether a body of the program `p` has a local whose type is or reaches that
of a function pointer. If none has, no place can be read as one. -/
noncomputable def programHasFnPtrTb (p : Program) : Bool :=
  p.bodies.any (fun b => b.locals.any (tyReachesTb tyIsFnPtrTb))

/-- The operands of `rv`. -/
noncomputable def rvalueOperands : Rvalue → List Operand
  | .use op | .useRetag op | .unaryOp _ op | .cast _ op _
  | .repeat_ op _ _ | .aggregateRangeTo _ op | .aggregateRangeFrom _ op
  | .aggregateUnion _ _ op | .reifyFnPtr _ op _
  | .aggregateOption _ _ (some op) => [op]
  | .binaryOp _ a b | .aggregateRange _ a b | .aggregateRawPtr _ _ a b => [a, b]
  | .aggregateTuple ops | .aggregateArray _ ops | .aggregateStruct _ ops
  | .aggregateAdtEnum _ _ ops => ops
  | .discriminant _ | .ref _ _ | .addressOf _ _ | .fakeAddressOf _
  | .aggregateOption _ _ none | .aggregateOrdering _ | .unsupported => []

/-- The operands of `term`. -/
noncomputable def terminatorOperands : TerminatorKind → List Operand
  | .call _ args _ _ _ | .coreCall _ args _ _ _ | .sysrootCall _ args _ _ _
  | .callNe _ args _ _ _ | .callVia _ _ args _ _ _
  | .vtableCall _ _ args _ _ _ | .osSync _ args _ _ _ => args
  | .callIndirect _ func args _ _ _ => func :: args
  | .switchInt op _ | .assert op _ _ _ _ => [op]
  | .goto _ | .return_ | .unreachable | .unwindResume | .drop _ _ _
  | .unsupported => []

/-- The function pointers that `p` makes, by a conversion of a function item
(`Rvalue.reifyFnPtr`) or as a constant. Each is the `id` of its type
`MirTy.fnPtr id`, and its offset into the reserved allocation `0`, which is one
more than the index of the body (`ConstLit.fnPtr`). Capture checks that each
function has the signature of that type. -/
noncomputable def programFnPtrsTb (p : Program) : List (Nat × Nat) :=
  let constants (ops : List Operand) : List (Nat × Nat) :=
    ops.filterMap fun op => match op with
      | .constant ⟨.fnPtr id, .fnPtr callee⟩ => some (id, callee + 1)
      | _ => none
  p.bodies.flatMap fun b => b.basicBlocks.flatMap fun bb =>
    constants (terminatorOperands bb.terminator) ++
      bb.statements.flatMap fun stmt => match stmt with
        | .assign _ (.reifyFnPtr callee _ (.fnPtr id)) => [(id, callee + 1)]
        | .assign _ rv => constants (rvalueOperands rv)
        | _ => []

/-- The conversions in `p` of a pointer to a safe function into one to an
`unsafe fn` with the same signature (`CastKind.unsafeFnPointer`), as the `id` of
each type `MirTy.fnPtr id`. This leaves out one whose operand is a part of a
local or behind a pointer. -/
noncomputable def programUnsafeFnPtrsTb (p : Program) : List (Nat × Nat) :=
  p.bodies.flatMap fun b => b.basicBlocks.flatMap fun bb =>
    bb.statements.filterMap fun stmt => match stmt with
      | .assign _ (.cast .unsafeFnPointer op (.fnPtr to)) =>
        let source := match op with
          | .copy ⟨local_, []⟩ | .move ⟨local_, []⟩ => getElem? b.locals local_
          | .constant c => some c.ty
          | _ => none
        match source with
        | some (.fnPtr from_) => some (from_, to)
        | _ => none
      | _ => none

/-- Entry state initialization under Tree Borrows (`mirProfileVersion = 3`):
registers root borrow trees for caller allocations, seeds `memTags` for
raw-pointer-bearing entry struct pointees, opens root `FnEntry` frame
`frameId := 1`, stamps caller pointers, and retags entry parameters respecting
`TbProgramMeta` and `p.vtables`. If the run is watched (`RunWatch`), this then
records what the end of the run needs (`TbRun`). -/
noncomputable def initStateTbWith [runs : RunWatch] (p : Program) (progMeta : TbProgramMeta)
    (q : Query) : Except FaultKind StateTb :=
  if !Nat.beq p.pointerWidthBits 64 || !Nat.beq p.mirProfileVersion 3 then
    .error .unsupported
  else if !validCallerMemory q.callerMem then
    .error .unsupported
  else
    match getElem? p.bodies p.entryDefId with
    | Option.none => .error .unsupported
    | Option.some body =>
      if body.isExternal || body.basicBlocks.isEmpty ||
          !Nat.blt body.argumentCount body.locals.length ||
          !storageAnnotationsInBounds body ||
          !discriminantTypesValidV2 body ||
          !castTypesValid body ||
          !assertConditionTypesValid body ||
          (body.locals.any isTxnLocal && !transactionLocalsWith isServiceBufferTb body.argumentCount body.locals) ||
          !body.locals.all isSupportedTbLocalTy ||
          bodyMixesHeapHandleAndRawPtrTb body then
        .error .unsupported
      else if !((p.vtables.isEmpty && body.vtables.isEmpty) ||
            vtableDescListBeq body.vtables p.vtables) ||
          (bodyHasRawPtrLocalTb body && vtablesHaveHeapHandleTb p.vtables) then
        .error .unsupported
      else
        let paramTys := (body.locals.drop 1).take body.argumentCount
        if !checkArgsMatchV2 q.args paramTys then .error .unsupported
        else
          let tbEntryMem := entryMemoryForArgsV2 q.callerMem paramTys q.args
          let entryMeta := lookupBodyTbMeta p.entryDefId body.tbMeta progMeta.bodyMeta
          -- A zero-capacity vector can still carry an allocation id.
          -- Apply the same ownership condition as ValidEntryArgsTbWith
          -- before seeding tags, even if every byte span is empty.
          if !entryRefsValidTb entryMeta tbEntryMem 1 paramTys q.args p.vtables ||
              !ownedTreeOkWithVTablesV2 p.vtables tbEntryMem paramTys q.args then
            .error .undefined
          else if (entryMeta.implicitWrites ||
              paramTys.any tyReachesHeapTb ||
              (tyListHasDynV2 paramTys && vtablesHaveHeapHandleTb p.vtables)) &&
              !spansPairwiseDisjoint
                (tbEntryValueSpans entryMeta tbEntryMem 1 paramTys q.args p.vtables) then
            .error .undefined
          else
            let baseSt : StateTb :=
              { frames := [], nextFrameId := 1, nextTag := 1,
                tbState := { frames := [], allocTrees := [] }, memTags := [],
                allocRootTags := [], callerMem := q.callerMem, mem := tbEntryMem }
            let stAllocs := tbRegisterMissingAllocs baseSt tbEntryMem.allocations
            let seededTags := tbSeedEntryMemTags stAllocs.allocRootTags tbEntryMem paramTys q.args [] p.vtables
            match miriBeginFrame stAllocs.tbState 1 with
            | .err _ _ => .error .undefined
            | .ok tbBegin =>
              let stFrame : StateTb :=
                { stAllocs with nextFrameId := 2, tbState := tbBegin, memTags := seededTags }
              let rawArgTags := q.args.map (tbStampValFromRoots stFrame.allocRootTags)
              match tbRetagParamsLoop entryMeta stFrame (Option.some 1) 1 paramTys q.args rawArgTags p.vtables with
              | .error k => .error k
              | .ok (stRetagged, argTags') =>
                let locals := initLocalsLoop body q.args 0 body.locals
                let lTags := tbInitCallLocalTags body.argumentCount argTags' 0 body.locals
                let rootFrame : FrameState :=
                  { defId := p.entryDefId, blockIdx := 0, stmtIdx := 0, locals := locals }
                match runs with
                | ⟨false⟩ => .ok { stRetagged with frames := [FrameTb.mk 1 rootFrame lTags] }
                | ⟨true⟩ =>
                  let st : StateTb := { stRetagged with run := {
                    argTys := paramTys, args := q.args, argTags := argTags'
                    memTags := stRetagged.memTags, tmeta := entryMeta
                    isUnsafe := body.isUnsafe
                    fnPtrs := programHasFnPtrTb p
                    madeFnPtrs := programFnPtrsTb p
                    unsafeFnPtrs := programUnsafeFnPtrsTb p } }
                  let st := if tbNeedsTracking body entryMeta paramTys then
                    tbTrackPointers st else st
                  let st := if paramTys.any tyNeedsWitnessTb then
                    q.callerMem.allocations.foldl tbWitness st else st
                  let lTags := tbInitCallLocalTags body.argumentCount
                    st.run.argTags 0 body.locals
                  .ok { tbEnterBody body st with
                    frames := [FrameTb.mk 1 rootFrame lTags] }


mutual
  /-- Record pointer tags from `(val, tval)` of type `ty` at `(aid, baseOff)`.
  -/
  noncomputable def tbRecordValTags (aid baseOff : Nat) (ty : MirTy)
      (val : Val) (tval : TbTagVal) (tags : List MemPtrTag) : List MemPtrTag :=
    match val, ty with
    | _, .ref _ _ | _, .rawPtr _ _ | _, .box _ =>
      match tval with
      | .ptrTag (Option.some t) => { allocId := aid, byteOffset := baseOff, tag := t } :: tags
      | _ => tags
    | _, .vec _ =>
      match tval with
      | .ptrTag (Option.some t) =>
        { allocId := aid, byteOffset := baseOff + vecPtrOffsetV2, tag := t } :: tags
      | _ => tags
    | .tuple vs, .struct_ l fs =>
      match tval with
      | .seq ts => tbRecordFieldTags aid baseOff vs fs l.fieldOffsets ts tags
      | _ => tags
    | .tuple vs, .recAdt id defn =>
      match unfoldRecV2 id defn, tval with
      | .struct_ l fs, .seq ts => tbRecordFieldTags aid baseOff vs fs l.fieldOffsets ts tags
      | _, _ => tags
    | .array vs, .array elem _ =>
      match tval, layoutOfTyV2 elem with
      | .seq ts, Option.some elemLay => tbRecordArrayTags aid baseOff elem elemLay.size vs ts tags
      | _, _ => tags
    | .optionVal (Option.some iv), .option inner =>
      match tval, tbOptionSomeOffset inner with
      | .some it, Option.some someOff => tbRecordValTags aid (baseOff + someOff) inner iv it tags
      | _, _ => tags
    | .adtVal vi pv, .adtEnum _ vs =>
      match tval, getElem? vs vi with
      | .some it, Option.some vTy => tbRecordValTags aid baseOff vTy pv it tags
      | _, _ => tags
    | .adtVal vi pv, .recAdt id defn =>
      match unfoldRecV2 id defn, tval with
      | .adtEnum _ vs, .some it =>
        match getElem? vs vi with
        | Option.some vTy => tbRecordValTags aid baseOff vTy pv it tags
        | Option.none => tags
      | _, _ => tags
    | _, _ => tags

  noncomputable def tbRecordFieldTags (aid baseOff : Nat) :
      List Val → List MirTy → List Nat → List TbTagVal →
        List MemPtrTag → List MemPtrTag
    | v :: vs, f :: fs, off :: offs, t :: ts, tags =>
      tbRecordFieldTags aid baseOff vs fs offs ts
        (tbRecordValTags aid (baseOff + off) f v t tags)
    | _, _, _, _, tags => tags

  noncomputable def tbRecordArrayTags (aid baseOff : Nat) (elem : MirTy)
      (elemSize : Nat) :
      List Val → List TbTagVal → List MemPtrTag → List MemPtrTag
    | v :: vs, t :: ts, tags =>
      tbRecordArrayTags aid (baseOff + elemSize) elem elemSize vs ts
        (tbRecordValTags aid baseOff elem v t tags)
    | _, _, tags => tags
end

mutual
  /-- Reconstruct `TbTagVal` for decoded `val` of type `ty` at `(aid, baseOff)`
  from `memTags`. -/
  noncomputable def tbReadValTags (aid baseOff : Nat) (ty : MirTy) (val : Val)
      (tags : List MemPtrTag) : TbTagVal :=
    match val, ty with
    | _, .ref _ _ | _, .rawPtr _ _ | _, .box _ => .ptrTag (tbLookupMemTag aid baseOff tags)
    | _, .vec _ => .ptrTag (tbLookupMemTag aid (baseOff + vecPtrOffsetV2) tags)
    | .tuple vs, .struct_ l fs => .seq (tbReadFieldTags aid baseOff vs fs l.fieldOffsets tags)
    | .tuple vs, .recAdt id defn =>
      match unfoldRecV2 id defn with
      | .struct_ l fs => .seq (tbReadFieldTags aid baseOff vs fs l.fieldOffsets tags)
      | _ => .none
    | .array vs, .array elem _ =>
      match layoutOfTyV2 elem with
      | Option.some elemLay => .seq (tbReadArrayTags aid baseOff elem elemLay.size vs tags)
      | Option.none => .none
    | .optionVal (Option.some iv), .option inner =>
      match tbOptionSomeOffset inner with
      | Option.some someOff => .some (tbReadValTags aid (baseOff + someOff) inner iv tags)
      | Option.none => .none
    | .adtVal vi pv, .adtEnum _ vs =>
      match getElem? vs vi with
      | Option.some vTy => .some (tbReadValTags aid baseOff vTy pv tags)
      | Option.none => .none
    | .adtVal vi pv, .recAdt id defn =>
      match unfoldRecV2 id defn with
      | .adtEnum _ vs =>
        match getElem? vs vi with
        | Option.some vTy => .some (tbReadValTags aid baseOff vTy pv tags)
        | Option.none => .none
      | _ => .none
    | _, _ => .none

  noncomputable def tbReadFieldTags (aid baseOff : Nat) :
      List Val → List MirTy → List Nat → List MemPtrTag → List TbTagVal
    | v :: vs, f :: fs, off :: offs, tags =>
      tbReadValTags aid (baseOff + off) f v tags ::
        tbReadFieldTags aid baseOff vs fs offs tags
    | _, _, _, _ => []

  noncomputable def tbReadArrayTags (aid baseOff : Nat) (elem : MirTy)
      (elemSize : Nat) : List Val → List MemPtrTag → List TbTagVal
    | v :: vs, tags =>
      tbReadValTags aid baseOff elem v tags ::
        tbReadArrayTags aid (baseOff + elemSize) elem elemSize vs tags
    | _, _ => []
end


/-- Whether every byte in `bs` carries no pointer provenance
(`OFFSET_IS_ADDR = false` CTFE check for non-pointer scalar/length words). -/
noncomputable def tbBytesHaveNoProv (bs : List AllocByte) : Bool :=
  bs.all (fun b => match b with | .init _ (Option.some _) => false | _ => true)

mutual
  /-- Check CTFE `OFFSET_IS_ADDR = false` provenance rule (`Bytes.lean:210`) on
  bytes decoded as `(ty, val)`: non-pointer scalar, discriminant, `Vec`
  capacity/length, and fat-pointer length bytes must carry no provenance. -/
  noncomputable def tbValBytesProvOk (bytes : List AllocByte) (val : Val)
      (ty : MirTy) : Bool :=
    if !tyHasRefV2 ty && !tyHasRawPtrTb ty && !tyHasDynV2 ty && !tyHasFnPtrV2 ty then
      tbBytesHaveNoProv bytes
    else
      match val, ty with
      | .slicePtr _ _, .ref _ _ | .slicePtr _ _, .rawPtr _ _
      | .boxPtr _ (Option.some _), .box _ =>
        tbBytesHaveNoProv ((bytes.drop 8).take 8)
      | .dynPtr _ _, .ref _ (.dynTrait _) | .dynPtr _ _, .rawPtr _ (.dynTrait _)
      | .dynMeta _, .dynMetadata _ =>
        true
      | .ptr _, .ref _ _ | .ptr _, .rawPtr _ _ | .ptr _, .fnPtr _
      | .boxPtr _ Option.none, .box _ =>
        true
      | .tuple vs, .tuple fs => tbTupleBytesProvOk bytes 0 vs fs
      | .vec _ _ _, .vec _ =>
        tbBytesHaveNoProv (bytes.take 8) && tbBytesHaveNoProv ((bytes.drop vecLenOffsetV2).take 8)
      | .tuple vs, .struct_ l fs => tbFieldBytesProvOk bytes vs fs l.fieldOffsets
      | .tuple vs, .recAdt id defn =>
        match unfoldRecV2 id defn with
        | .struct_ l fs => tbFieldBytesProvOk bytes vs fs l.fieldOffsets
        | _ => false
      | .array vs, .array elem _ =>
        match layoutOfTyV2 elem with
        | Option.some lay => tbArrayBytesProvOk bytes 0 elem lay.size vs
        | Option.none => false
      | .optionVal Option.none, .option inner =>
        match inner with
        | .ref _ _ | .box _ | .vec _ => tbBytesHaveNoProv (bytes.take 8)
        | _ =>
          match tbOptionSomeOffset inner with
          | Option.some someOff => tbBytesHaveNoProv (bytes.take someOff)
          | Option.none => tbBytesHaveNoProv bytes
      | .optionVal (Option.some iv), .option inner =>
        match tbOptionSomeOffset inner, layoutOfTyV2 inner with
        | Option.some someOff, Option.some lay =>
          (Nat.beq someOff 0 || tbBytesHaveNoProv (bytes.take someOff)) &&
            tbValBytesProvOk ((bytes.drop someOff).take lay.size) iv inner
        | _, _ => false
      | .adtVal vi pv, .adtEnum l vs =>
        match getElem? vs vi with
        | Option.some vTy =>
          (!adtVariantTaggedV2 l vi ||
            tbBytesHaveNoProv ((bytes.drop l.tagOffset).take (intLayout l.tagWidth).size)) &&
            tbValBytesProvOk bytes pv vTy
        | Option.none => false
      | .adtVal vi pv, .recAdt id defn =>
        match unfoldRecV2 id defn with
        | .adtEnum l vs =>
          match getElem? vs vi with
          | Option.some vTy =>
            (!adtVariantTaggedV2 l vi ||
              tbBytesHaveNoProv ((bytes.drop l.tagOffset).take (intLayout l.tagWidth).size)) &&
              tbValBytesProvOk bytes pv vTy
          | Option.none => false
        | _ => false
      | _, _ => tbBytesHaveNoProv bytes

  noncomputable def tbFieldBytesProvOk (bytes : List AllocByte) :
      List Val → List MirTy → List Nat → Bool
    | v :: vs, f :: fs, off :: offs =>
      match layoutOfTyV2 f with
      | Option.some lay =>
        tbValBytesProvOk ((bytes.drop off).take lay.size) v f &&
          tbFieldBytesProvOk bytes vs fs offs
      | Option.none => false
    | [], [], _ => true
    | _, _, _ => false

  noncomputable def tbArrayBytesProvOk (bytes : List AllocByte) (off : Nat)
      (elem : MirTy) (elemSize : Nat) : List Val → Bool
    | v :: vs =>
      tbValBytesProvOk ((bytes.drop off).take elemSize) v elem &&
        tbArrayBytesProvOk bytes (off + elemSize) elem elemSize vs
    | [] => true

  noncomputable def tbTupleBytesProvOk (bytes : List AllocByte) (off : Nat) :
      List Val → List MirTy → Bool
    | v :: vs, f :: fs =>
      match layoutOfTyV2 f with
      | Option.some lay =>
        let align := Nat.pow 2 lay.alignLog2
        let alignedOff :=
          if Nat.beq align 0 then off
          else Nat.mul (Nat.div (off + align - 1) align) align
        tbValBytesProvOk ((bytes.drop alignedOff).take lay.size) v f &&
          tbTupleBytesProvOk bytes (alignedOff + lay.size) vs fs
      | Option.none => false
    | [], [] => true
    | _, _ => false
end

/-- Verify CTFE `OFFSET_IS_ADDR = false` provenance discipline on memory bytes
at `(aid, off, sz)` decoded into `val` of type `ty`. -/
noncomputable def tbCheckMemProvOk (m : MemoryState) (aid off sz : Nat)
    (ty : MirTy) (val : Val) : Bool :=
  match findAllocation aid m.allocations with
  | Option.none => false
  | Option.some a => tbValBytesProvOk ((a.bytes.drop off).take sz) val ty

end Trusted.MirSemantics

end
