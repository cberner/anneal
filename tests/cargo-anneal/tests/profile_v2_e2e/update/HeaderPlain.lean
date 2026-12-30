-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HeaderFrameSpec
import Anneal.MirWp.V2StepShield

namespace Update.Machine.Header
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Anneal.MirWp

def Fields.image (v : Fields) : Val := .tuple [v.pageVal, v.sumVal, v.countVal]

def slot (v : Val) := LocalSlot.immediate (some v)

-- Slot zero is the return place. Temporaries four through six
-- hold copies until the aggregate moves them all at instruction six.
def copies (v : Fields) (out p s n : LocalSlot) : List LocalSlot :=
  [out, slot v.pageVal, slot v.sumVal, slot v.countVal, p, s, n]

def slots (v : Fields) (i : Nat) : List LocalSlot :=
  let u := LocalSlot.immediate none
  let a := if 7 ≤ i then slot v.image else u
  let tmp := fun first last val =>
    if first ≤ i ∧ i < last then
      if first < i ∧ i ≤ 6 then slot val else u
    else .dead
  copies v a (tmp 1 10 v.pageVal) (tmp 3 9 v.sumVal) (tmp 5 8 v.countVal)

def frame (v : Fields) (d : Option Place) (j : Option Nat) (i : Nat) : FrameState :=
  ⟨51, 0, i, slots v i, none, d, j⟩

noncomputable def steps {σ : Type} (e : Engine σ) : Nat → σ → Option σ
  | 0, s => some s
  | n + 1, s =>
    match e.tick s with
    | .step x => steps e n x
    | _ => none

theorem advance {σ : Type} {e : Engine σ} {x y z : σ} {n : Nat}
    (tick : e.tick x = .step y) (rest : steps e n y = some z) :
    steps e (n + 1) x = some z := by
  rw [steps, tick]
  exact rest

theorem image {v : Fields} (h : v.valid = true) :
    checkValV2 v.image WriteSeq.ty_2 = true := by
  simp only [Fields.valid, Bool.and_eq_true] at h
  change (checkValV2 v.pageVal WriteSeq.ty_1 &&
    (checkValV2 v.sumVal (.int .i128 false) &&
      (checkValV2 v.countVal (.int .i64 false) && true))) = true
  rw [h.1.1, h.1.2, h.2]
  rfl

private def current (v : Fields) (d : Option Place) (j : Option Nat)
    (rest : List FrameState) (cm : CallerMemory) (m : MemoryState) (i : Nat) : State :=
  ⟨frame v d j i :: rest, cm, m⟩

theorem plain (id : Nat) (v : Fields) (d j) (rest : List FrameState) (cm m)
    (ok : v.valid = true) :
    let atPc := current v d j rest cm m
    steps (sequential id) 10 (atPc 0) = some (atPc 10) := by
  let s := current v d j rest cm m
  let p := (sequential id).program
  let body := WriteSeq.body_51
  let bb := body.basicBlocks[0]'(by decide)
  have valid := image ok
  simp only [Fields.valid, Bool.and_eq_true] at ok
  have copyP : (sequential id).tick (s 1) = .step (s 2) := by
    exact evalStepV2_assign_local_callers (p := p) (body := body) (bb := bb)
      (f := frame v d j 1) (callers := rest) (m := m) (cm := cm)
      (l1 := slots v 1) (l2 := slots v 2) (m1 := m) (m2 := m)
      (lid := 4) (rv := .use (.copy ⟨1, []⟩)) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (oldOpt := none) ok.1.1 rfl rfl) rfl
  have copyS : (sequential id).tick (s 3) = .step (s 4) := by
    exact evalStepV2_assign_local_callers (p := p) (body := body) (bb := bb)
      (f := frame v d j 3) (callers := rest) (m := m) (cm := cm)
      (l1 := slots v 3) (l2 := slots v 4) (m1 := m) (m2 := m)
      (lid := 5) (rv := .use (.copy ⟨2, []⟩)) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (oldOpt := none) ok.1.2 rfl rfl) rfl
  have copyN : (sequential id).tick (s 5) = .step (s 6) := by
    exact evalStepV2_assign_local_callers (p := p) (body := body) (bb := bb)
      (f := frame v d j 5) (callers := rest) (m := m) (cm := cm)
      (l1 := slots v 5) (l2 := slots v 6) (m1 := m) (m2 := m)
      (lid := 6) (rv := .use (.copy ⟨3, []⟩)) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (oldOpt := none) ok.2 rfl rfl) rfl
  let args := [Operand.move ⟨4, []⟩, .move ⟨5, []⟩, .move ⟨6, []⟩]
  let ty := WriteSeq.ty_2
  let u := LocalSlot.immediate none
  let moved := copies v u u u u
  have build : (sequential id).tick (s 6) = .step (s 7) := by
    refine evalStepV2_assign_local_callers (p := p) (body := body) (bb := bb)
      (f := frame v d j 6) (callers := rest) (m := m) (cm := cm)
      (l1 := moved) (l2 := slots v 7) (m1 := m) (m2 := m)
      (lid := 0) (rv := .aggregateStruct ty args) rfl rfl rfl rfl ?_
      (writePlaceDestV2_immediate_ok (oldOpt := none) valid rfl rfl) rfl
    change (if false || !checkValV2 v.image WriteSeq.ty_2 then
      Except.error FaultKind.unsupported else .ok (v.image, moved, m)) = _
    rw [valid]
    rfl
  have liveP : (sequential id).tick (s 0) = .step (s 1) := by
    cases rest <;> rfl
  have liveS : (sequential id).tick (s 2) = .step (s 3) := by
    cases rest <;> rfl
  have liveN : (sequential id).tick (s 4) = .step (s 5) := by
    cases rest <;> rfl
  have dropN : (sequential id).tick (s 7) = .step (s 8) := by
    cases rest <;> rfl
  have dropS : (sequential id).tick (s 8) = .step (s 9) := by
    cases rest <;> rfl
  have dropP : (sequential id).tick (s 9) = .step (s 10) := by
    cases rest <;> rfl
  change steps (sequential id) 10 (s 0) = some (s 10)
  exact advance liveP (advance copyP (advance liveS (advance copyS
    (advance liveN (advance copyN (advance build (advance dropN
      (advance dropS (advance dropP rfl)))))))))

end Update.Machine.Header
