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
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.Args
public import Anneal.AutoV2.Aggregate
public import Anneal.AutoV2.Stmt
public import Anneal.AutoV2.Branch
public import Anneal.AutoV2.Entry
public import Anneal.AutoV2.Panic
public import Anneal.AutoV2.Check
public import Anneal.AutoV2.EntryArgs
public import Anneal.AutoV2.Verify

public section

/-!
# Certificate inference (`Anneal.AutoV2.Infer`)

`certify` computes certificates for a body and every body that it calls. It
runs each block from the description on entry and joins the results where
control flow meets, until nothing changes. Nothing here is trusted by the
soundness theorem: `acceptAll` checks the result.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics

/-- A description of what both `a` and `b` describe. -/
@[expose] def joinSimple : AV → AV → AV
  | .apart, .apart => .apart
  | _, _ => .any

/-- `a`, which describes more than `old` does, but without a range that grew
from more than one number. In a loop that adds to a number, the range would grow
in each round. -/
@[expose] noncomputable def widen (old : AV) : AV → AV :=
  AV.rec (motive := fun _ => AV → AV) id id (fun _ _ _ => id) (fun _ _ => id)
    (fun lo hi a =>
      match a with
      | .range lo' hi' =>
        if Nat.beq lo hi || (Nat.beq lo lo' && Nat.beq hi hi') then a else .any
      | _ => a)
    (fun _ => id) (fun _ _ _ _ _ => id) (fun _ => id) (fun _ => id)
    (fun _ _ _ => id) (fun _ => id) (fun _ _ => id)
    (fun _ _ f g a => match a with | .pair b c => .pair (f b) (g c) | _ => a)
    (fun _ => id) old

/-- A description of every slot that `s` or `t` describes, if there is one. -/
@[expose] noncomputable def joinAS (s t : AS) : AS :=
  if leAS s t then t
  else if leAS t s then
    match t, s with
    | .val a, .val b => .val (widen a b)
    | .cell a, .cell b => .cell (widen a b)
    | .either a, .either b => .either (widen a b)
    | _, _ => s
  else
    match s, t with
    | .val a, .val b => if a.isFree && b.isFree then .val .any else .raw
    | .cell a, .cell b => .cell (joinSimple a b)
    | .val a, .cell b | .cell b, .val a | .val a, .either b
    | .either b, .val a =>
      if a.isFree then .either (joinSimple a b) else .junk
    | .cell a, .either b | .either a, .cell b | .either a, .either b =>
      .either (joinSimple a b)
    | _, _ => .junk

/-- `joinAS` for frames. -/
@[expose] noncomputable def joinState : List AS → List AS → List AS
  | s :: st, t :: st' => joinAS s t :: joinState st st'
  | [], _ | _ :: _, [] => []

/-- The frame after a list of statements. -/
@[expose] noncomputable def runStmts (tys : List MirTy) :
    List StatementKind → List AS → Option (List AS)
  | [], st => some st
  | s :: ss, st =>
    match absStmt tys st s with
    | some st' => runStmts tys ss st'
    | none => none

/-- Edges out of a block that starts with frame `st`. -/
@[expose] noncomputable def blockEdges (E : Env) (tys : List MirTy)
    (bb : BasicBlock) (st : List AS) : List Edge :=
  match runStmts tys bb.statements st with
  | none => []
  | some st' =>
    match bb.terminator with
    | .call callee args dst (some t) uw =>
      match absCall E tys st' callee args dst t uw with
      | some e => [e]
      | none => []
    | term =>
      match absTerm E tys st' term with
      | some es => es
      | none => []

/-- A block's description, and whether it changed since the block ran. -/
abbrev Work := List (Bool × Option (List AS))

/-- Record that a frame `st` arrives at block `t`. -/
@[expose] noncomputable def arrive (st : List AS) : BasicBlockId → Work → Work
  | _, [] => []
  | 0, (dirty, o) :: ws =>
    (match o with
      | none => (true, some st)
      | some old =>
        if leState st old then (dirty, some old)
        else (true, some (joinState st old))) :: ws
  | t + 1, w :: ws => w :: arrive st t ws

/-- `arrive` for every edge. -/
@[expose] noncomputable def arriveAll : List Edge → Work → Work
  | [], ws => ws
  | (t, st) :: es, ws => arriveAll es (arrive st t ws)

/-- Find the first block that has to run again, and mark it as done. -/
@[expose] noncomputable def nextDirty : List BasicBlock → Work →
    Option (BasicBlock × List AS × Work)
  | bb :: bbs, (dirty, o) :: ws =>
    match dirty, o with
    | true, some st => some (bb, st, (false, some st) :: ws)
    | _, _ =>
      match nextDirty bbs ws with
      | some (b, st, ws') => some (b, st, (dirty, o) :: ws')
      | none => none
  | _, _ => none

/-- Run blocks until nothing changes, at most `fuel` times. -/
@[expose] noncomputable def fixpoint (E : Env) (tys : List MirTy)
    (bbs : List BasicBlock) : Nat → Work → Work
  | 0, ws => ws
  | fuel + 1, ws =>
    match nextDirty bbs ws with
    | none => ws
    | some (bb, st, ws') =>
      fixpoint E tys bbs fuel (arriveAll (blockEdges E tys bb st) ws')

/-- Nothing is known about any block but the first. -/
@[expose] noncomputable def initWork (st : List AS) : List BasicBlock → Work
  | [] => []
  | _ :: bbs => (true, some st) :: bbs.map (fun _ => (false, none))

/-- The certificate of a body. -/
@[expose] noncomputable def infer (E : Env) (body : Body) : Cert :=
  (fixpoint E body.locals body.basicBlocks (16 * body.basicBlocks.length + 16)
    (initWork (entryState body) body.basicBlocks)).map (fun w => w.2)

/-- Bodies called by a list of blocks. -/
@[expose] def callees : List BasicBlock → List DefId
  | [] => []
  | bb :: bbs =>
    match bb.terminator with
    | .call callee _ _ _ _ => callee :: callees bbs
    | _ => callees bbs

/-- Certificates for the bodies in `todo` and everything they call. -/
@[expose] noncomputable def certifyLoop (E : Env) : Nat → List DefId → Certs →
    Certs
  | 0, _, S => S
  | _, [], S => S
  | fuel + 1, d :: todo, S =>
    if (certOf S d).isSome then certifyLoop E fuel todo S
    else
      match Trusted.MirSemantics.getElem? E.bodies d with
      | none => certifyLoop E fuel todo S
      | some body =>
        certifyLoop E fuel (callees body.basicBlocks ++ todo)
          ((d, infer E body) :: S)

/-- Certificates for body `d` and everything it calls. -/
@[expose] noncomputable def certify (E : Env) (d : DefId) : Certs :=
  certifyLoop E 1024 [d] []

/-- Everything that `safe_auto` needs to know about body `d` of `p`. -/
@[expose] noncomputable def autoCheck (p : Program) (d : DefId) : Bool :=
  match Trusted.MirSemantics.getElem? p.bodies d with
  | none => false
  | some body =>
    BodyStaticAdmittedV2 p body && entryOk body &&
      (certOf (certify (envOf p) d) d).isSome &&
      acceptAll (envOf p) (certify (envOf p) d)

/-- Body `d` of `p` is safe for every valid argument. Prove `h` with
`by decide +kernel`. -/
theorem safe_auto {p : Program} {d : DefId} {body : Body} {pre : Query → Prop}
    (hBody : Trusted.MirSemantics.getElem? p.bodies d = some body)
    (h : autoCheck p d = true) : BodyVerifiedV2 p d body pre := by
  unfold autoCheck at h
  rw [hBody] at h
  dsimp only at h
  have h3 := Anneal.InitLemmas.bool_and_left h
  have h2 := Anneal.InitLemmas.bool_and_left h3
  exact bodyVerified_of_accept hBody (Anneal.InitLemmas.bool_and_left h2)
    (Anneal.InitLemmas.bool_and_right h3)
    (Anneal.InitLemmas.bool_and_right h2) (Anneal.InitLemmas.bool_and_right h)

end Anneal.AutoV2
