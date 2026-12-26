-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TbTrace
import Anneal.MirWp.Scalars

namespace TbTrace
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

abbrev Slots := List LocalSlot
abbrev Tags := List TbTagVal
abbrev slot (v : Val) := LocalSlot.immediate (some v)
abbrev tag (t : Nat) := TbTagVal.ptrTag (some t)

-- An integer operand carries neither a reference nor a heap handle.
-- Check that once here. Otherwise each use reduces the validation
-- of a complete machine state through all preceding local updates.
theorem useInt {w : IntWidth} {sg : Bool} {dst : Option Nat}
    {st : StateTb} {tys : List MirTy} {ls ys : Slots} {ts us : Tags}
    {op : Operand} {tm : TbTypeMeta} {vt : List VTableDesc} {v : Val}
    (read : evalOperandToSlotTb tys ls ts st op =
      .ok (.int w sg, some v, .none, ys, us, st)) :
    evalRvalueTb tm dst tys ls ts st (.int w sg) (.use op) vt =
        .ok (v, .none, ys, us, st) := by
  dsimp only [evalRvalueTb]
  rw [read]
  cases w <;> cases sg <;> rfl

-- The proof supplies the result of the RHS, including all spills and
-- reborrows. Only the final store can use this immediate destination.
noncomputable def put (id : Nat) (xs : Slots) (ts : Tags) (v : Val) (tv : TbTagVal) :
    Option (Slots × Tags) :=
  match Trusted.MirSemantics.getElem? xs id with
  | some (.immediate _) =>
    match Trusted.MirSemantics.setElem? xs id (slot v),
        Trusted.MirSemantics.setElem? ts id tv with
    | some ys, some us => some (ys, us)
    | _, _ => none
  | _ => none

theorem put_sound {xs ys : Slots} {ts us : Tags} {i : Nat}
    {v : Val} {tv : TbTagVal} {ty : MirTy} {s : StateTb}
    (ok : checkValV2 v ty = true)
    (h : put i xs ts v tv = some (ys, us)) :
    writePlaceDestTb xs ts s ⟨.local i, none⟩ ty v tv = .ok (ys, us, s) := by
  unfold put at h
  cases he : Trusted.MirSemantics.getElem? xs i with
  | none => rw [he] at h; cases h
  | some x =>
    rw [he] at h
    cases x with
    | immediate old =>
      dsimp only at h
      cases hx : Trusted.MirSemantics.setElem? xs i (slot v) with
      | none => rw [hx] at h; cases h
      | some xs' =>
        rw [hx] at h
        cases ht : Trusted.MirSemantics.setElem? ts i tv with
        | none => rw [ht] at h; cases h
        | some ts' =>
          rw [ht] at h
          cases h
          unfold slot at hx
          unfold writePlaceDestTb writePlaceDestV2
          rw [ok, ite_bool_false (b := !true) rfl]
          dsimp only
          rw [he, hx, ht]
    | _ => cases h

variable {p : Program} {mi : TbProgramMeta} {post : TerminalOut → Prop}
  {stop : StateTb → Prop} {s : StateTb} {f : FrameTb} {rest : List FrameTb}
  {b : Body} {bb : BasicBlock} {i : Nat} {rv : Rvalue} {ty : MirTy} {v : Val}
  {tv : TbTagVal} {xs ys : Slots} {ts us : Tags}

noncomputable abbrev facts (mi : TbProgramMeta) (f : FrameTb) (b : Body) :=
  lookupBodyTbMeta f.frame.defId b.tbMeta mi.bodyMeta

-- Long traces split adjacent calls to steps with dsimp only. Reducing
-- frame projections here and at jumps saves the operand checks from
-- expanding all the preceding local updates again.
def advance (f : FrameTb) (rest : List FrameTb) (s : StateTb)
    (xs : Slots) (ts : Tags) : StateTb :=
  { s with frames := { f with frame := { f.frame with
      stmtIdx := f.frame.stmtIdx + 1, locals := xs }, localTags := ts } :: rest }

theorem assign (head : s.frames = f :: rest)
    (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (stmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.assign ⟨i, []⟩ rv))
    (dest : placeStaticTyV2 b.locals ⟨i, []⟩ = some ty)
    (rhs : evalRvalueTb (facts mi f b) (some i) b.locals f.frame.locals
      f.localTags s ty rv b.vtables = .ok (v, tv, xs, ts, s₁))
    (ok : checkValV2 v ty = true)
    (saved : put i xs ts v tv = some (ys, us))
    (safe : checkAssignCopyHazardV2 b.locals f.frame.locals s.mem
      (.local i) ty rv = .ok ())
    (next : Chain p mi post stop (advance f rest s₁ ys us)) : Chain p mi post stop s := by
  refine .step ?_ next
  unfold facts at rhs
  simp only [evalStepTbWith, evalStepTbWithState, head, body, block, stmt,
    evalStatementTb, dest, resolvePlaceDestTb, List.isEmpty,
    ite_prop_true True.intro, rhs, put_sound ok saved, safe]
  rfl

def jump (f : FrameTb) (rest : List FrameTb) (s : StateTb) (target : Nat)
    (xs : Slots) (ts : Tags) : StateTb :=
  { s with frames := { f with frame := { f.frame with
      blockIdx := target, stmtIdx := 0, locals := xs }, localTags := ts } ::
      rest }

theorem core {op : CoreCallOp} {args : List Operand} {target : Nat}
    {values : List (MirTy × Val)} {tags : Tags} {s₂ : StateTb} {m : MemoryState}
    {aa : UnwindAction} {r : MiriTypeFacts} {old : Option Val}
    (head : s.frames = f :: rest)
    (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (last : f.frame.stmtIdx = bb.statements.length)
    (term : bb.terminator = .coreCall op args ⟨i, []⟩ (some target) aa)
    (admitted : coreCallOperandsAdmittedV2 f.frame.locals op args
      ⟨i, []⟩ = true)
    (place : (!moveDefinitelyDisjoint args ⟨i, []⟩ ||
      callInPlaceArgsV2 f.frame.locals args ||
      localIsIndirectV2 f.frame.locals i) = false)
    (dest : Trusted.MirSemantics.getElem? b.locals i = some ty)
    (actual : evalArgOperandsTb b.locals f.frame.locals f.localTags s args =
      .ok (values, tags, xs, ts, s₁))
    (live : Trusted.MirSemantics.getElem? xs i = some (.immediate old))
    (recv : tbCoreRecvFacts (facts mi f b) args values = .ok r)
    (call : execCoreCallTb (facts mi f b) i r s₁ op values tags ty b.vtables =
      (.ok v m, tv, s₂)) (same : s₂.mem = m)
    (ok : checkValV2 v ty = true)
    (saved : put i xs ts v tv = some (ys, us))
    (next : Chain p mi post stop (jump f rest s₂ target ys us)) :
    Chain p mi post stop s := by
  refine .step ?_ next
  have atEnd : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      none := by
    rw [last]
    induction bb.statements with
    | nil => rfl
    | cons _ _ ih => exact ih
  have len : Nat.beq f.frame.stmtIdx bb.statements.length = true := by
    rw [last]
    exact Nat.beq_refl _
  have run := put_sound (s := s₂) ok saved
  subst m
  unfold facts at call recv
  simp only [evalStepTbWith, evalStepTbWithState, head, body, block, atEnd,
    len, ite_prop_true True.intro, term, evalTerminatorTb, List.isEmpty,
    admitted, Bool.not_true, Bool.or_self, place,
    ite_bool_false (b := false) rfl, dest, actual, live, recv, call,
    writePlaceTb, resolvePlaceDestTb, run]
  rfl

end TbTrace

namespace LeafSlice
open Trusted.MirAst Trusted.MirSemantics TbTrace

variable {i : Nat} {ls : Slots} {ts : TbTrace.Tags}

-- Append stores copies in locals 177 through 180. Reduce each list update
-- one cons at a time so the kernel need not unfold a stack of nested matches.
theorem setLive {α : Type} {xs : List α} {old : α}
    (live : Trusted.MirSemantics.getElem? xs i = some old) (v : α) :
    Trusted.MirSemantics.setElem? xs i v = some (xs.set i v) := by
  induction xs generalizing i with
  | nil => cases live
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ j =>
      rw [Trusted.MirSemantics.setElem?, ih live]
      rfl

theorem putLive {old : Option Val} {prev tv : TbTagVal} {v : Val}
    (live : Trusted.MirSemantics.getElem? ls i = some (.immediate old))
    (tagged : Trusted.MirSemantics.getElem? ts i = some prev) :
    put i ls ts v tv = some (ls.set i (slot v), ts.set i tv) := by
  rw [put, live, setLive live, setLive tagged]

end LeafSlice
