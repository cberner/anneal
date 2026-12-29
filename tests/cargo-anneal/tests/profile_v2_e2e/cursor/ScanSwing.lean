-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanDescend

namespace Scan
open Spec

variable {w : World} {d : Side} {x y : Focus}
variable {path : List Frame} {p : Page} {past : List Page}

private def moveTarget (out : Data) (updated : List Frame) (after : History) :
    Target := ⟨.moveLeaf, [1001, 1003], out, [.frames updated, fetcher], after⟩

private def before (d : Side) (path : List Frame) (n : Nat) :=
  pack [(1, .alias ⟨1001, []⟩), (2, side d), (3, .alias ⟨1003, []⟩),
    (10, .rev n), (1001, .frames path), (1003, fetcher)]

private def found (d : Side) (path : List Frame) (p : Page) :=
  pack [(1, .alias ⟨1001, []⟩), (2, side d), (3, .alias ⟨1003, []⟩),
    (28, .number p), (1001, .frames path), (1003, fetcher)]

private def resumeAt (w : World) (d : Side) (past : List Page)
    (a : List Frame) (p : Page) (after : History) (out : Data) (updated : List Frame) :=
  Run w (moveTarget out updated after) 15 (found d a p) (.live past)

private def finish (w : World) (d : Side) (past : List Page)
    (path : List Frame) (after : History) (out : Data) (updated : List Frame) :
    Option (List Frame × Page) → Prop
  | none => after = .live past ∧ out = ok absent ∧ updated = path
  | some (a, p) => resumeAt w d past a p after out updated

private theorem truncate (a b : List Frame) (p : Page) (i j : Nat) :
    (((a ++ [⟨p, i⟩] : List Frame) ++ b).modify a.length
      (fun f => ⟨f.page, j⟩)).take (a.length + 1) = a ++ [⟨p, j⟩] := by
  induction a with
  | nil => rfl
  | cons f a ih => exact congrArg (fun xs => f :: xs) ih

-- Prefix a is still to be visited. The vector itself remains whole
-- until IndexMut writes one child index, then truncate drops the suffix.
private theorem walk {a : List Frame} {result} {after : History} {out : Data}
    {updated : List Frame} (up : Swing w d a result)
    (depth : path.length ≤ 128)
    (continueAt : finish w d past path after out updated result)
    (b : List Frame) (eq : path = a ++ b) :
    Run w (moveTarget out updated after) 4 (before d path a.length) (.live past) := by
  induction up generalizing b with
  | root =>
    let ⟨same, reply, updates⟩ := continueAt
    subst after
    subst out
    subst updated
    exact .endRev (.done rfl)
  | @skip a p i page used ps ks result stored fields index stop up ih =>
    have atFrame : path[a.length]? = some ⟨p, i⟩ := by
      rw [eq, List.append_assoc]
      exact at_child a b _
    have n : (a ++ [⟨p, i⟩] : List Frame).length = a.length + 1 := by
      rw [List.length_append]; rfl
    have rest := ih continueAt (⟨p, i⟩ :: b) (by rw [eq, List.append_assoc]; rfl)
    exact .more n (.index atFrame
      (.call (no_sibling stored fields index stop) rfl
        (.jump rest)))
  | @found a p i page used ps ks j q stored fields index go child bytes =>
    have atFrame : path[a.length]? = some ⟨p, i⟩ := by
      rw [eq, List.append_assoc]
      exact at_child a b _
    have n : (a ++ [⟨p, i⟩] : List Frame).length = a.length + 1 := by
      rw [List.length_append]; rfl
    let ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp atFrame
    have room : ¬ 2 ^ 64 ≤ a.length + 1 :=
      Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.le_trans lt depth) (by decide))
    have replace : (path.modify a.length
        (fun f => ⟨f.page, j⟩)).take (a.length + 1) = a ++ [⟨p, j⟩] := by
      rw [eq]; exact truncate a b p i j
    refine .more n (.index atFrame
      (.call (sibling stored fields index go child bytes) rfl
        (.indexMut lt (.check room ?_))))
    exact .truncate replace rfl
      continueAt

def moveTrace (w : World) (d : Side) (path : List Frame)
    (past : List Page) (after : History) (out : Data) (updated : List Frame) :=
  Trace w .moveLeaf [.mutable (.frames path), side d, .mutable fetcher]
    (.live past) after out [.frames updated, fetcher]

private theorem move_start {result} {after : History} {out : Data}
    {updated : List Frame} (up : Swing w d path result)
    (depth : path.length ≤ 128)
    (continueAt : finish w d past path after out updated result) :
    moveTrace w d path past after out updated :=
  .jump (walk up depth continueAt [] (List.append_nil _).symm)

theorem move_end (up : Swing w d path none) (depth : path.length ≤ 128)
    (past : List Page) :
    moveTrace w d path past (.live past) (ok absent) path :=
  move_start up depth ⟨rfl, rfl, rfl⟩

private theorem enter (width : w.cfg.keyWidth = w.cfg.valueWidth)
    (down : Down w (edge d) p y) (pre : List Frame)
    (depth : (pre ++ y.path).length ≤ 128) (past : List Page) :
    PathResult w (resumeAt w d past pre p)
      (present (leafValue y.tip)) (pre ++ y.path) := by
  rw [List.length_append] at depth
  cases permit : w.allow past p with
  | false =>
    exact .inr ⟨past, p, pre, permit, .call (fetch_error permit) rfl (.done rfl)⟩
  | true =>
    let ⟨page, load⟩ := down.stored
    have fetch := fetch_page permit load
    cases descend width down pre (p :: past) depth with
    | inl ok =>
      let ⟨done, proof⟩ := ok
      left
      refine ⟨done, ?_⟩
      cases d <;> exact .call fetch rfl
        (.call (is_next _) rfl (.call proof rfl (.done rfl)))
    | inr fail =>
      let ⟨done, q, path, no, proof⟩ := fail
      right
      refine ⟨done, q, path, no, ?_⟩
      cases d <;> exact .call fetch rfl
        (.call (is_next _) rfl (.call proof rfl (.done rfl)))

theorem move_leaf (width : w.cfg.keyWidth = w.cfg.valueWidth)
    (move : Move w d x (some y)) (depth : x.path.length ≤ 128)
    (depth' : y.path.length ≤ 128) (past : List Page) :
    PathResult w (moveTrace w d x.path past) (present (leafValue y.tip)) y.path := by
  cases move with
  | @go pre p v up down =>
    cases enter width down pre depth' past with
    | inl ok =>
      let ⟨done, proof⟩ := ok
      exact .inl ⟨done, move_start up depth proof⟩
    | inr fail =>
      let ⟨done, q, path, no, proof⟩ := fail
      exact .inr ⟨done, q, path, no, move_start up depth proof⟩

end Scan
