-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Shape
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.Args
public import Anneal.AutoV2.Aggregate
public import Anneal.AutoV2.Hazard
public import Anneal.AutoV2.Stmt
public import Anneal.AutoV2.Branch
public import Anneal.AutoV2.NoRef
public import Anneal.AutoV2.Spans
public import Anneal.AutoV2.MutSpans
public import Anneal.AutoV2.CallArgs
public import Anneal.AutoV2.Entry
public import Anneal.AutoV2.CoreScalar
public import Anneal.AutoV2.Core
public import Anneal.AutoV2.Panic

public section

/-!
# The checker (`Anneal.AutoV2.Check`)

A certificate describes the frame on entry to each block of a body.
`acceptAll` runs every block from its description and checks that the
description of each successor covers the result. It accepts a set of bodies
that is closed under calls, so a call only has to provide valid arguments.

Anything that the checker does not know makes it answer `false`.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics

/-- Descriptions of the frame on entry to each block; `none` for a block that
cannot be reached. -/
abbrev Cert := List (Option (List AS))

/-- Certificates of a set of bodies. -/
abbrev Certs := List (DefId × Cert)

/-- The certificate of body `d`. -/
@[expose] noncomputable def certOf : Certs → DefId → Option Cert
  | [], _ => none
  | (e, C) :: S, d => if Nat.beq e d then some C else certOf S d

/-- The certificate describes a frame `st` that arrives at block `t`. -/
@[expose] noncomputable def covers (C : Cert) (st : List AS)
    (t : BasicBlockId) : Bool :=
  match Trusted.MirSemantics.getElem? C t with
  | some (some st') => leState st st'
  | _ => false

/-- `covers` for every edge. -/
@[expose] noncomputable def coversAll (C : Cert) : List Edge → Bool
  | [] => true
  | (t, st) :: es => covers C st t && coversAll C es

/-- The local's storage is live. -/
@[expose] noncomputable def isLiveSlot (st : List AS) (k : LocalId) : Bool :=
  match Trusted.MirSemantics.getElem? st k with
  | some .raw | some (.val _) | some (.cell _) => true
  | _ => false

/-- `!`. -/
@[expose] def isNeverTy : MirTy → Bool
  | .never => true
  | _ => false

/-- A failed assertion is a safe outcome. -/
@[expose] noncomputable def assertMayFail (E : Env) (msg : AssertKind)
    (uw : UnwindAction) : Bool :=
  assertMsgMayPanicV2 msg E.overflowChecks && panicOk E uw

/-- The edge of a core call that returns, if a rule applies to `st`. -/
@[expose] noncomputable def tryCoreCall (E : Env) (tys : List MirTy)
    (st : List AS) (op : CoreCallOp) (args : List Operand) (dst : Place)
    (t : BasicBlockId) (uw : UnwindAction) : Option Edge :=
  match dst.projection, Trusted.MirSemantics.getElem? tys dst.localId,
      absArgs tys st args with
  | [], some dstTy, some (as, st1) =>
    match absCore st1 op as dstTy with
    | some r =>
      if coreAdmitted st op args dst && isLiveSlot st1 dst.localId &&
          (!r.panics || panicOk E uw) then
        match absStore r.st dst.localId dstTy r.ret with
        | some st2 => some (t, st2)
        | none => none
      else none
    | none => none
  | _, _, _ => none

/-- The edge of a core call that returns. -/
@[expose] noncomputable def absCoreCall (E : Env) (tys : List MirTy)
    (st : List AS) (op : CoreCallOp) (args : List Operand) (dst : Place)
    (t : BasicBlockId) (uw : UnwindAction) : Option Edge :=
  match tryCoreCall E tys st op args dst t uw with
  | some e => some e
  | none => tryCoreCall E tys (noTables st) op args dst t uw

/-- Edges of a terminator that stays in its body. -/
@[expose] noncomputable def absTerm (E : Env) (tys : List MirTy)
    (st : List AS) : TerminatorKind → Option (List Edge)
  | .goto t => some [(t, st)]
  | .switchInt discr targets =>
    match absOperand tys st discr with
    | some (ty, a, st1) => switchEdges st1 ty a targets
    | none => none
  | .assert cond expected msg t uw =>
    match absOperand tys st cond with
    | some (ty, a, st1) =>
      if isBoolTy ty && ((refineBool st1 a (!expected)).isNone ||
          assertMayFail E msg uw) then
        some (edge t (refineBool st1 a expected))
      else none
    | none => none
  | .coreCall op args dst (some t) uw =>
    match absCoreCall E tys st op args dst t uw with
    | some e => some [e]
    | none => none
  | _ => none

/-- A call into the panic runtime with a constant message. -/
@[expose] noncomputable def panicCallOk (E : Env) (tys : List MirTy)
    (st : List AS) (args : List Operand) (dst : Place) (uw : UnwindAction) :
    Bool :=
  match dst.projection, Trusted.MirSemantics.getElem? tys dst.localId,
      args with
  | [], some ty, [.constant c] =>
    isNeverTy ty && isLiveSlot st dst.localId && panicOk E uw && strConstOk c
  | _, _, _ => false

/-- The value returned from local 0 contains no reference. -/
@[expose] noncomputable def returnOk (tys : List MirTy) (st : List AS) :
    Bool :=
  match Trusted.MirSemantics.getElem? tys 0,
      Trusted.MirSemantics.getElem? st 0 with
  | some ty, some (.val a) => isNoRefTy ty && a.isFree
  | some ty, some (.cell a) => isNoRefTy ty && a.isFree
  | _, _ => false

/-- The operand is a constant or reads a local that is not in memory. -/
@[expose] noncomputable def argInSlot (st : List AS) : Operand → Bool
  | .constant _ => true
  | .copy p | .move p => isValSlot st p.localId

/-- The semantics accepts a call to this body. -/
@[expose] noncomputable def calleeOk (E : Env) (callee : Body) : Bool :=
  bodyCallAdmittedV2 callee &&
    ((E.vtables.isEmpty && callee.vtables.isEmpty) ||
      vtableDescListBeq callee.vtables E.vtables)

/-- Arguments of types `ts` can be passed to `callee`: they contain only shared
references, or a single `&mut`, and none is a reference to a view of a byte
slice. A callee that zips a slice that it may write can only be an entry
point. -/
@[expose] noncomputable def argTysOk (callee : Body) (ts : List MirTy) :
    Bool :=
  !zips callee && (MirTy.beqList ts (paramTys callee) &&
    ((isSharedTys ts || oneMut ts) && !ts.any isByteViewRefV2) &&
    isRetagTys ts && !tyListHasDynV2 ts)

/-- The edge taken when a call to another body returns. -/
@[expose] noncomputable def absCall (E : Env) (tys : List MirTy)
    (st : List AS) (callee : DefId) (args : List Operand) (dst : Place)
    (t : BasicBlockId) (uw : UnwindAction) : Option Edge :=
  match dst.projection, Trusted.MirSemantics.getElem? tys dst.localId,
      Trusted.MirSemantics.getElem? E.bodies callee, absArgs tys st args with
  | [], some dstTy, some cb, some (as, st1) =>
    match Trusted.MirSemantics.getElem? cb.locals 0, callTys st1 as with
    | some retTy, some ts =>
      if unwindOk E.panicStrategy uw && moveDefinitelyDisjoint args dst &&
          args.all (argInSlot st) && isImmSlot st dst.localId &&
          isImmSlot st1 dst.localId && calleeOk E cb &&
          MirTy.beq retTy dstTy && argTysOk cb ts then
        some (t, setSlot dst.localId (.val .any) st1)
      else none
    | _, _ => none
  | _, _, _, _ => none

/-- The certificate covers everything that can follow a terminator. -/
@[expose] noncomputable def acceptTerm (E : Env) (S : Certs) (C : Cert)
    (tys : List MirTy) (st : List AS) (term : TerminatorKind) : Bool :=
  match term with
  | .return_ => returnOk tys st
  | .call callee args dst (some t) uw =>
    (certOf S callee).isSome &&
      match absCall E tys st callee args dst t uw with
      | some (t, st') => covers C st' t
      | none => false
  | .coreCall .panicAbort args dst none uw => panicCallOk E tys st args dst uw
  | term =>
    match absTerm E tys st term with
    | some es => coversAll C es
    | none => false

/-- Run the statements `ss` from `st`, then the terminator. -/
@[expose] noncomputable def acceptFrom (E : Env) (S : Certs) (C : Cert)
    (tys : List MirTy) (term : TerminatorKind) :
    List StatementKind → List AS → Bool
  | [], st => acceptTerm E S C tys st term
  | s :: ss, st =>
    match absStmt tys st s with
    | some st' => acceptFrom E S C tys term ss st'
    | none => false

/-- Every block with a description is accepted from it. -/
@[expose] noncomputable def acceptBlocks (E : Env) (S : Certs) (C : Cert)
    (tys : List MirTy) : Cert → List BasicBlock → Bool
  | [], [] => true
  | c :: cs, bb :: bbs =>
    (match c with
      | none => true
      | some st =>
        !bb.cleanup && acceptFrom E S C tys bb.terminator bb.statements st) &&
      acceptBlocks E S C tys cs bbs
  | _, _ => false

/-- A body is accepted with certificate `C`, assuming that the bodies in `S`
are safe to call. -/
@[expose] noncomputable def acceptBody (E : Env) (S : Certs) (d : DefId)
    (C : Cert) : Bool :=
  match Trusted.MirSemantics.getElem? E.bodies d with
  | none => false
  | some body =>
    body.locals.all isSupportedV2LocalTy &&
      (match Trusted.MirSemantics.getElem? body.locals 0 with
        | some ty => isNoRefTy ty
        | none => false) &&
      covers C (entryState body) 0 &&
      acceptBlocks E S C body.locals C body.basicBlocks

/-- Every body in `S` is accepted. -/
@[expose] noncomputable def acceptAll (E : Env) (S : Certs) : Bool :=
  S.all (fun p => acceptBody E S p.1 p.2)

end Anneal.AutoV2
