-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HeaderPlain
import Anneal.MirWp.TbSteps

namespace Update.Machine.Header
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.MirWp.Borrowed (Link assignAt)

def tags (p s n : TbTagVal) (i : Nat) : List TbTagVal :=
  let tmp := fun first val => if first < i ∧ i ≤ 6 then val else TbTagVal.none
  let result := if i ≤ 6 then TbTagVal.none else .seq [p, s, n]
  [result, p, s, n, tmp 1 p, tmp 3 s, tmp 5 n]

theorem tagged (id : Nat) (v : Fields) (k : Link) (st : StateTb)
    (a b c : TbTagVal) (ok : v.valid = true) :
    let atPc := fun i => k.atPc st 51 0 i (slots v i) (tags a b c i)
    steps (borrows id) 10 (atPc 0) = some (atPc 10) := by
  let ts := tags a b c
  let s := fun i => k.atPc st 51 0 i (slots v i) (ts i)
  let p := (borrows id).program
  let body := WriteMir.body_51
  let bb := body.basicBlocks[0]'(by decide)
  have valid := image ok
  simp only [Fields.valid, Bool.and_eq_true] at ok
  have copyP : (borrows id).tick (s 1) = .step (s 2) := by
    exact assignAt (p := p) (k := k) (s := st) (id := 51) (b := 0) (i := 1)
      (body := body) (bb := bb) (d := 4) (rv := .use (.copy ⟨1, []⟩))
      (ls := slots v 1) (ls₁ := slots v 1) (ls₂ := slots v 2) (ts := ts 1)
      (ts₁ := ts 1) (ts₂ := ts 2) (tag := a) (old := none)
      rfl rfl rfl rfl rfl rfl rfl ok.1.1 rfl rfl rfl rfl
  have copyS : (borrows id).tick (s 3) = .step (s 4) := by
    exact assignAt (p := p) (k := k) (s := st) (id := 51) (b := 0) (i := 3)
      (body := body) (bb := bb) (d := 5) (rv := .use (.copy ⟨2, []⟩))
      (ls := slots v 3) (ls₁ := slots v 3) (ls₂ := slots v 4) (ts := ts 3)
      (ts₁ := ts 3) (ts₂ := ts 4) (tag := b) (old := none)
      rfl rfl rfl rfl rfl rfl rfl ok.1.2 rfl rfl rfl rfl
  have copyN : (borrows id).tick (s 5) = .step (s 6) := by
    exact assignAt (p := p) (k := k) (s := st) (id := 51) (b := 0) (i := 5)
      (body := body) (bb := bb) (d := 6) (rv := .use (.copy ⟨3, []⟩))
      (ls := slots v 5) (ls₁ := slots v 5) (ls₂ := slots v 6) (ts := ts 5)
      (ts₁ := ts 5) (ts₂ := ts 6) (tag := c) (old := none)
      rfl rfl rfl rfl rfl rfl rfl ok.2 rfl rfl rfl rfl
  let args := [Operand.move ⟨4, []⟩, .move ⟨5, []⟩, .move ⟨6, []⟩]
  let ty := WriteMir.ty_2
  let u := LocalSlot.immediate none
  let moved := copies v u u u u
  have build : (borrows id).tick (s 6) = .step (s 7) := by
    refine assignAt (p := p) (k := k) (s := st) (id := 51) (b := 0) (i := 6)
      (body := body) (bb := bb) (d := 0) (rv := .aggregateStruct ty args)
      (ls := slots v 6) (ls₁ := moved) (ls₂ := slots v 7) (ts := ts 6)
      (ts₁ := ts 0) (ts₂ := ts 7) (tag := .seq [a, b, c]) (old := none)
      rfl rfl rfl rfl rfl rfl ?_ valid rfl rfl rfl rfl
    change (if false || !checkValV2 v.image WriteSeq.ty_2 then
      Except.error FaultKind.unsupported else
        .ok (v.image, TbTagVal.seq [a, b, c], moved, ts 0, s 6)) = _
    rw [valid]
    rfl
  have liveP : (borrows id).tick (s 0) = .step (s 1) := rfl
  have liveS : (borrows id).tick (s 2) = .step (s 3) := rfl
  have liveN : (borrows id).tick (s 4) = .step (s 5) := rfl
  have dropN : (borrows id).tick (s 7) = .step (s 8) := rfl
  have dropS : (borrows id).tick (s 8) = .step (s 9) := rfl
  have dropP : (borrows id).tick (s 9) = .step (s 10) := rfl
  change steps (borrows id) 10 (s 0) = some (s 10)
  exact advance liveP (advance copyP (advance liveS (advance copyS
    (advance liveN (advance copyN (advance build (advance dropN
      (advance dropS (advance dropP rfl)))))))))

end Update.Machine.Header
