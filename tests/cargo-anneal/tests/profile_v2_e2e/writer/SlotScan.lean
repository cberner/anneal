-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EmptyEdit
import Init.Data.Nat.Bitwise.Lemmas

namespace SlotScan
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

-- Avoid scanning an entire mutator for each of its many
-- locals. Compute the union of its storage markers once, and prove
-- equivalence to the interpreter's per-local scan for any body.
private def marker : StatementKind → Nat
  | .storageLive i | .storageDead i => 2 ^ i
  | _ => 0

private def unionOf {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x ||| unionOf f xs

private theorem bitOf {α : Type} (f : α → Nat) (p : α → Bool)
    (i : Nat) (h : ∀ a, (f a).testBit i = p a) (xs : List α) :
    (unionOf f xs).testBit i = xs.any p := by
  induction xs with
  | nil => simp only [unionOf, Nat.zero_testBit, List.any_nil]
  | cons a xs ih => rw [unionOf, Nat.testBit_or, List.any_cons, h, ih]

private theorem agrees (i : Nat) (x : StatementKind) :
    (marker x).testBit i = stmtHasStorageMarker i x := by
  cases x <;> simp only [marker, stmtHasStorageMarker, Nat.zero_testBit,
    Nat.testBit_two_pow]
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Nat.beq_eq]

private def mask (b : Body) :=
  unionOf (fun block => unionOf marker block.statements) b.basicBlocks

private theorem correct (b : Body) (i : Nat) :
    (mask b).testBit i = hasStorageAnnotation b i :=
  bitOf _ _ i (fun _ => bitOf marker _ i (agrees i) _) _

private noncomputable def fill (b : Body) (vs : List Val) (bits : Nat) :
    Nat → List MirTy → List LocalSlot
  | _, [] => []
  | i, ty :: ts =>
    let slot :=
      if Nat.beq i 0 then liveUninitSlot ty
      else if Nat.ble i b.argumentCount then
        match Trusted.MirSemantics.getElem? vs (i - 1) with
        | some v => LocalSlot.immediate (some v)
        | none => LocalSlot.dead
      else if bits.testBit i then .dead else liveUninitSlot ty
    slot :: fill b vs bits (i + 1) ts

private theorem same (b : Body) (vs : List Val) (i : Nat) (ts : List MirTy) :
    initLocalsLoop b vs i ts = fill b vs (mask b) i ts := by
  induction ts generalizing i with
  | nil => rfl
  | cons ty ts ih =>
    rw [initLocalsLoop, fill, correct, ih]
    cases Trusted.MirSemantics.getElem? vs (i - 1) <;> rfl

noncomputable def start (b : Body) (args : List Val) :=
  fill b args (mask b) 0 b.locals

theorem exactStart (b : Body) (args : List Val) :
    start b args = initLocalsLoop b args 0 b.locals := (same _ _ _ _).symm

end SlotScan
