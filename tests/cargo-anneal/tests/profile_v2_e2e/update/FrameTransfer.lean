-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FrameTransferSpec
import Init.Data.List.TakeDrop
import Init.RCases

namespace Update.Frame
open Spec Dispatch Trusted.MirAst

private theorem twice (op : CoreCallOp) : twin (twin op) = op := by
  induction op using twin.fun_cases with
  | case1 => rfl
  | case2 => rfl
  | case3 op h g =>
    rw [twin.eq_3 op h g, twin.eq_3 op h g]

private theorem independent (op : CoreCallOp) (args : List Data) :
    External (twin op) args = External op args := by
  induction op using twin.fun_cases with
  | case1 => rfl
  | case2 => rfl
  | case3 op h g => rw [twin.eq_3 op h g]

private def rewriteCall : TerminatorKind → TerminatorKind
  | .coreCall op ops ⟨dst, []⟩ (some k) .unreachable =>
    .coreCall (twin op) ops ⟨dst, []⟩ (some k) .unreachable
  | term => term

private theorem responds (t : Regs) (term : TerminatorKind) (a : Input) :
    respond t (rewriteCall term) (other a) = respond t term a := by
  induction term using rewriteCall.fun_cases with
  | case1 op ops dst k =>
    cases a with
    | core name args v =>
      have eq : (twin op = twin name) = (op = name) := by
        apply propext
        exact ⟨fun h => (twice op).symm.trans ((congrArg twin h).trans (twice name)),
          congrArg twin⟩
      rw [other, rewriteCall, respond, respond, eq, independent]
    | _ => rfl
  | case2 term h =>
    rw [rewriteCall.eq_2 term h]
    cases a with
    | core name args v =>
      rw [other, respond, respond] <;>
        first | exact fun _ _ _ _ _ _ _ eq _ => h _ _ _ _ eq
              | exact fun _ _ _ _ _ _ _ eq => nomatch eq
              | exact fun _ _ _ _ eq => nomatch eq
    | _ => rfl

-- Each block supplies both its ordinary step and the raw terminator
-- used to consume external replies. Do not erase any argument.
private def view (f : TerminatorKind → TerminatorKind) (b : BasicBlock) :=
  ((fun s => (statements s b.statements).bind fun t => Dispatch.finish t b.terminator),
    (fun s => statements s b.statements), b.cleanup, f b.terminator)

private def redirect (byte : Bool) (b : BasicBlock) :=
  { b with terminator := Dispatch.relocate (back (if byte then byteSlots else wordSlots)) b.terminator }

private def raw (byte : Bool) :=
  if byte then WriteMir.body_99 else WriteMir.body_137

private def Same (byte : Bool) (a b : List BasicBlock) :=
  a.map (view rewriteCall) = b.map (view id ∘ redirect byte)

private theorem join {byte : Bool} {a b : List BasicBlock}
    (front : Same byte (a.take 100) (b.take 100)) (rest : Same byte (a.drop 100) (b.drop 100)) :
    Same byte a b := by
  unfold Same at front rest
  have all := congr (congrArg (fun x y => x ++ y) front) rest
  simpa only [Same, ← List.map_append, List.take_append_drop] using all

private def Suffix (byte : Bool) (i : Nat) :=
  Same byte ((Direct.Path.insert byte).basicBlocks.drop i)
    ((raw byte).basicBlocks.drop i)

private def Part (byte : Bool) (i : Nat) :=
  Same byte (((Direct.Path.insert byte).basicBlocks.drop i).take 100)
    (((raw byte).basicBlocks.drop i).take 100)

private theorem glue {byte i} (one : Part byte i) (tail : Suffix byte (i+100)) :
    Suffix byte i := by
  refine join one ?_
  rw [List.drop_drop, List.drop_drop]
  exact tail

private theorem word0 : Part false 0 := by rfl
private theorem word100 : Part false 100 := by rfl
private theorem word200 : Part false 200 := by rfl
private theorem word300 : Part false 300 := by rfl
private theorem word400 : Suffix false 400 := by rfl
private theorem bytes0 : Part true 0 := by rfl
private theorem bytes100 : Part true 100 := by rfl
private theorem bytes200 : Part true 200 := by rfl
private theorem bytes300 : Part true 300 := by rfl
private theorem bytes400 : Suffix true 400 := by rfl

private def Paired (a b : Body) :=
  a.basicBlocks.map (view rewriteCall) = b.basicBlocks.map (view id)

private theorem paired (byte : Bool) :
    Paired (Direct.Path.insert byte) (insertTB byte) := by
  have full : Suffix byte 0 := by
    cases byte
    · exact glue word0 (glue word100 (glue word200 (glue word300 word400)))
    · exact glue bytes0 (glue bytes100 (glue bytes200 (glue bytes300 bytes400)))
  simp only [Suffix, List.drop_zero, Same] at full
  have eq : (insertTB byte).basicBlocks = (raw byte).basicBlocks.map (redirect byte) := by
    cases byte <;> rfl
  unfold Paired
  rw [eq, List.map_map]
  exact full

private theorem atBlock {a b : Body} (matchAll : Paired a b) (pc : Nat) (s : Regs) :
    step a pc s = step b pc s ∧ ∀ x, resume a pc s x = resume b pc s (other x) := by
  have h := congrArg (fun xs => xs[pc]?) matchAll
  simp only [List.getElem?_map] at h
  cases left : a.basicBlocks[pc]? with
  | none =>
    cases right : b.basicBlocks[pc]? with
    | none =>
      refine ⟨?_, fun x => ?_⟩
      · rw [step, step, left, right]
      · rw [resume, resume, left, right]
        rfl
    | some r => rw [left, right] at h; cases h
  | some l =>
    cases right : b.basicBlocks[pc]? with
    | none => rw [left, right] at h; cases h
    | some r =>
      rw [left, right] at h
      have same : view rewriteCall l = view id r := Option.some.inj h
      have run := congrArg (fun v => v.1 s) same
      have assign : statements s l.statements = statements s r.statements :=
        congrArg (fun v => v.2.1 s) same
      have term : rewriteCall l.terminator = r.terminator :=
        congrArg (fun v => v.2.2.2) same
      refine ⟨?_, ?_⟩
      · rw [step, step, left, right]
        exact run
      intro x
      rw [resume, resume, left, right]
      change ((statements s l.statements).bind fun t => respond t l.terminator x) =
        ((statements s r.statements).bind fun t => respond t r.terminator (other x))
      rw [assign, ← term]
      cases statements s r.statements with
      | none => rfl
      | some u => exact (responds u _ x).symm

private theorem transition {a b : Body} (p : Paired a b) (pc : Nat) (s : Regs)
    (x : Action) : next a pc s x = next b pc s (mirror x) := by
  obtain ⟨stepEq, resumeEq⟩ := atBlock p pc s
  cases x with
  | advance => simp only [mirror, next, stepEq]
  | branch y => simp only [mirror, next, stepEq]
  | supply y =>
    cases y with
    | event e => simp only [mirror, other, next, stepEq]
    | core name args v => exact resumeEq (.core name args v)
    | skip i args => exact resumeEq (.skip i args)
    | release v => exact resumeEq (.release v)

private theorem replay {a b : Body} (p : Paired a b) (out : Data)
    (xs : List Action) (pc : Nat) (s : Regs) :
    Runs a out xs pc s ↔ Runs b out (xs.map mirror) pc s := by
  induction xs generalizing pc s with
  | nil => rw [List.map_nil, Runs, Runs, (atBlock p pc s).1]
  | cons x xs ih =>
    rw [List.map_cons, Runs, Runs, transition p]
    constructor
    · rintro ⟨q, move, allowed, tail⟩
      exact ⟨q, move, allowed, (ih _ _).mp tail⟩
    · rintro ⟨q, move, allowed, tail⟩
      exact ⟨q, move, allowed, (ih _ _).mpr tail⟩

private theorem scripts (xs : List Action) :
    (xs.map mirror).filterMap Action.reply = (xs.filterMap Action.reply).map other := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [List.map_cons, List.filterMap_cons, Action.reply, mirror, ih]

private theorem undo (x : Input) : other (other x) = x := by
  cases x with
  | core name args v => rw [other, other, twice]
  | _ => rfl

private theorem undoActions (xs : List Action) : (xs.map mirror).map mirror = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [List.map_cons, mirror, undo, ih]

private theorem undoInputs (xs : List Input) : (xs.map other).map other = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.map_cons, undo, ih]

private theorem same {a b : Body} (p : Paired a b) : SameRuns a b := by
  refine ⟨replay p, fun start out => ?_⟩
  constructor
  · rintro ⟨acts, inputs, run⟩
    exact ⟨acts.map mirror, (scripts acts).trans (congrArg (List.map other) inputs),
      (replay p out acts _ _).mp run⟩
  · rintro ⟨acts, inputs, run⟩
    change acts.filterMap Action.reply = start.inputs.map other at inputs
    refine ⟨acts.map mirror, ?_, (replay p out _ _ _).mpr ?_⟩
    · rw [scripts, inputs, undoInputs]
    · rw [undoActions]
      exact run

theorem transfer : Transfer := by
  refine ⟨fun byte => same (paired byte), ?_⟩
  intro byte prior d db t base a right ids rs ps frames
  have h := (same (paired byte)).2
  induction frames with
  | tip t opened key leaf _ =>
    intro ys
    cases ys with
    | nil => rfl
    | cons y ys => simp only [List.map_cons, List.map_nil, Reports, h]
  | up l r opened slot outside lower child controller _ ih =>
    intro ys
    cases ys with
    | nil => rfl
    | cons y ys => simp only [List.map_cons, Reports, h, ih]

end Update.Frame
