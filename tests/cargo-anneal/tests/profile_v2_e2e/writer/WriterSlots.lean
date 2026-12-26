-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Captured
import Anneal.MirWp.TbGetter
import Anneal.MirWp.TbFraming

/-!
Large captured functions have a quadratic cost when initializing
the MIR locals by searching all statements once per slot. Build an
index of StorageLive and StorageDead declarations in one pass. The
equivalence proof does not assume any bound or uniqueness on IDs.
-/

namespace RedbWriters.Slots
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

private def Index : Nat → Type
  | 0 => List Nat
  | n+1 => Index n × Index n

private def blank : (n : Nat) → Index n
  | 0 => ([] : List Nat)
  | n+1 => (blank n, blank n)

private def mark (k : Nat) : (n : Nat) → Index n → Index n
  | 0, t => k :: t
  | n+1, t =>
    if k.testBit n then (mark k n (Prod.fst t), Prod.snd t)
    else (Prod.fst t, mark k n (Prod.snd t))

private def read (i : Nat) : (n : Nat) → Index n → Bool
  | 0, t => List.any t (fun j => Nat.beq j i)
  | n+1, t =>
    if i.testBit n then read i n (Prod.fst t)
    else read i n (Prod.snd t)

private theorem clear (i n : Nat) : read i n (blank n) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (if i.testBit n then read i n (blank n) else read i n (blank n)) = false
    cases i.testBit n <;> exact ih

private theorem different {i k n : Nat} (diff : i.testBit n ≠ k.testBit n) :
    Nat.beq k i = false := by
  cases same : Nat.beq k i with
  | false => rfl
  | true =>
    have eq := Nat.eq_of_beq_eq_true same
    exact False.elim (diff (congrArg (fun a : Nat => a.testBit n) eq.symm))

private theorem marked (i k n : Nat) (t : Index n) :
    read i n (mark k n t) = (Nat.beq k i || read i n t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [read, mark, read]
    cases a : i.testBit n <;> cases b : k.testBit n
    · exact ih (Prod.snd t)
    · rw [different (i := i) (k := k) (n := n) (by rw [a,b]; intro h; cases h)]
      rfl
    · rw [different (i := i) (k := k) (n := n) (by rw [a,b]; intro h; cases h)]
      rfl
    · exact ih (Prod.fst t)

private def add : StatementKind → Index 8 → Index 8
  | .storageLive k, t | .storageDead k, t => mark k 8 t
  | _, t => t

private theorem statements (i : Nat) (xs : List StatementKind) (t : Index 8) :
    read i 8 (xs.foldr add t) = (xs.any (stmtHasStorageMarker i) || read i 8 t) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have one (u : Index 8) : read i 8 (add x u) =
        (stmtHasStorageMarker i x || read i 8 u) := by
      cases x <;> first | rfl | rename_i k; exact marked i k 8 u
    rw [List.foldr_cons, one, ih, List.any_cons, Bool.or_assoc]

private def gather (blocks : List BasicBlock) : Index 8 :=
  blocks.foldr (fun bb t => bb.statements.foldr add t) (blank 8)

private theorem annotation (body : Body) (i : Nat) :
    read i 8 (gather body.basicBlocks) = hasStorageAnnotation body i := by
  unfold hasStorageAnnotation gather
  induction body.basicBlocks with
  | nil => exact clear i 8
  | cons x xs ih => rw [List.foldr_cons, statements, ih, List.any_cons]

noncomputable def fast (body : Body) (args : List Val) :
    Nat → List MirTy → List LocalSlot
  | _, [] => []
  | idx, ty :: rest =>
      let slot : LocalSlot :=
        if Nat.beq idx 0 then
          liveUninitSlot ty
        else if Nat.ble idx body.argumentCount then
          match Trusted.MirSemantics.getElem? args (idx - 1) with
          | some v => .immediate (some v)
          | none => .dead
        else if read idx 8 (gather body.basicBlocks) then
          .dead
        else
          liveUninitSlot ty
      slot :: fast body args (idx + 1) rest

theorem fast_correct (b : Body) (args : List Val) (i : Nat) (ts : List MirTy) :
    fast b args i ts = initLocalsLoop b args i ts := by
  induction ts generalizing i with
  | nil => rfl
  | cons ty ts ih =>
    rw [fast, initLocalsLoop, annotation, ih]
    rfl


private def withSlots (ls : List LocalSlot) (s : StateTb) : StateTb :=
  {s with frames := s.frames.map (fun f => {f with frame := {f.frame with locals := ls}})}

noncomputable def run (p : Program) (tm : TbProgramMeta) (body : Body) (q : Query) (fuel : Nat) :
    StepResult StateTb TerminalOut :=
  match initStateTbWith p tm q with
  | .error k => .fault k
  | .ok s => runStepsLoopTb p tm fuel (withSlots (fast body q.args 0 body.locals) s)

private theorem unchanged {p : Program} {tm : TbProgramMeta} {body : Body}
    {q : Query} {s : StateTb}
    (selected : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body)
    (start : initStateTbWith p tm q = .ok s) : withSlots (fast body q.args 0 body.locals) s = s := by
  rw [fast_correct]
  unfold initStateTbWith at start
  simp only [selected] at start
  repeat' first | split at start | cases start <;> rfl

theorem run_eq {p : Program} {tm : TbProgramMeta} {body : Body}
    {q : Query} {fuel : Nat}
    (selected : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body) :
    run p tm body q fuel = runProgramTbWith p tm q fuel := by
  unfold run runProgramTbWith
  cases start : initStateTbWith p tm q with
  | error => rfl
  | ok s =>
    change runStepsLoopTb p tm fuel (withSlots (fast body q.args 0 body.locals) s) =
      runStepsLoopTb p tm fuel s
    rw [unchanged selected start]

#print axioms run_eq


end RedbWriters.Slots
