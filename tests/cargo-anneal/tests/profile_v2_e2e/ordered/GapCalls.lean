-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GapSpec
import WordOrder
import Init.Data.List.Lemmas

namespace InsertRun
open Spec Dispatch Trusted.MirAst

theorem code : Code := by
  refine ⟨rfl, rfl, ?_⟩
  intro tb
  cases tb <;> exact ⟨rfl, rfl⟩

private theorem previous (tb : Bool) (s : State) :
    call (program tb) ends 0 [s.repr] =
      some (if s.descending then Point.absent
        else optional (s.buffer.getLast?.map pair)) := by
  rw [← List.getLast?_map]
  cases s with
  | mk d _ _ _ _ => cases d <;> cases tb <;> rfl

theorem peeks (tb : Bool) (s : State) : Peeks (program tb) s := by
  refine ⟨previous tb s, ?_, ?_⟩
  · rw [← List.head?_map]
    cases s with
    | mk d _ _ _ _ => cases d <;> cases tb <;> rfl
  · cases s with
    | mk d _ _ run _ => cases d <;> cases run <;> cases tb <;> rfl

theorem resume {x : Option Data} {v : Data}
    {f : Data → Option Data} {out : Option Data}
    (h : x = some v) (next : f v = out) : (x >>= f) = out := by
  rw [h]
  exact next

private theorem read (tb : Bool) (x : Bytes) (h : x.length = 8) :
    decode (program tb) 9 [.bytes x] = some (.word (readNat 8 x)) := by
  have success : primitive (.arrayTryFromSlice (.int .i8 false) 8) [.bytes x] =
      some (.tagged 0 [.bytes x]) := by
    simp only [primitive, h, ite_eq_left]
  cases tb <;> exact resume success rfl

theorem compared (tb fixed : Bool) (x y : Bytes)
    (hx : Point.typed fixed x) (hy : Point.typed fixed y) :
    services (program tb) (if fixed then 8 else 6) [.bytes x, .bytes y] =
      some (Point.comparison (cmp fixed x y)) := by
  cases fixed with
  | false => cases tb <;> rfl
  | true =>
    change _ = some (Point.comparison (compareWords x y))
    rw [WordOrder.numbers (hx rfl) (hy rfl)]
    cases tb <;> exact resume (read _ x (hx rfl)) (resume (read _ y (hy rfl)) rfl)

end InsertRun
