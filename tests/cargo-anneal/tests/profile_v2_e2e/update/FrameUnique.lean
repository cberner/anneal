-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FrameExtend

namespace Update.Frame
open Dispatch Trusted.MirAst

section
variable {b : Body} {pc : Nat} {s t : Regs} {a a' : Action}
  {q q' : Next} {x y : Data} {xs ys : List Action}

-- A service cannot replace an ordinary return, computation, check
-- or branch. Conversely a frame waiting for a reply cannot skip it.
private def waiting : Block → Prop
  | none => True
  | some (_, .invoke ..) | some (_, .copy ..) | some (_, .map ..)
  | some (_, .sum ..) | some (_, .windowsAll ..) | some (_, .cursors ..) => True
  | _ => False

private theorem noInternal {op : TerminatorKind} {i : Input}
    (move : respond s op i = some q) (ok : q.guard) : finish s op = none := by
  induction op, i using respond.fun_cases with
  | case1 =>
    rw [respond] at move
    cases move
    have eq := ok.1
    cases eq
    exact ok.2.2 _ _ _ _ ok.2.1
  | case2 | case3 => rfl
  | case4 => simp only [respond, *] at move; cases move

private theorem pauses {i : Input} (move : resume b pc s i = some q)
    (ok : q.guard) : waiting (step b pc s) := by
  rw [resume] at move
  rw [step]
  cases read : b.basicBlocks[pc]? with
  | none => exact trivial
  | some block =>
    dsimp only [bind, Option.bind]
    cases eq : statements s block.statements with
    | none => exact trivial
    | some t =>
      change waiting (finish t block.terminator)
      rw [read] at move
      dsimp only [bind, Option.bind] at move
      rw [eq] at move
      rw [noInternal move ok]
      exact trivial

private theorem needed {i : Input}
    (move : next b pc s (.supply i) = some q) (ok : q.guard) :
    waiting (step b pc s) := by
  cases i with
  | event e =>
    rw [next] at move
    cases eq : step b pc s with
    | none => exact trivial
    | some z =>
      rw [eq] at move
      obtain ⟨u, v⟩ := z
      cases v <;> first | exact trivial | cases move
  | _ => exact pauses move ok

private theorem advance (move : next b pc s .advance = some q) :
    ¬waiting (step b pc s) := by
  rw [next] at move
  cases eq : step b pc s with
  | none => rw [eq] at move; cases move
  | some z =>
    rw [eq] at move
    obtain ⟨u, v⟩ := z
    cases v <;> first | exact fun h => h | cases move

private theorem chooses {bit} (move : next b pc s (.branch bit) = some q) :
    ¬waiting (step b pc s) := by
  rw [next] at move
  cases eq : step b pc s with
  | none => rw [eq] at move; cases move
  | some z =>
    rw [eq] at move
    obtain ⟨u, v⟩ := z
    cases v <;> first | exact fun h => h | cases move

theorem stopped (endAt : Dispatch.step b pc s = some (t, .done x))
    (more : next b pc s a = some q) (ok : q.guard) : False := by
  cases a with
  | advance | branch => rw [next, endAt] at more; cases more
  | supply =>
    have paused := needed more ok
    rw [endAt] at paused
    exact paused

private theorem noChoice {v} (left : next b pc s .advance = some q)
    (right : next b pc s (.branch v) = some q') : False := by
  cases h : Dispatch.step b pc s with
  | none => rw [next, h] at left; cases left
  | some z =>
    obtain ⟨t, ex⟩ := z
    rw [next, h] at left
    rw [next, h] at right
    cases ex <;> cases right <;> cases left

private theorem branchEq {v w}
    (left : next b pc s (.branch v) = some q) (yes : q.guard)
    (right : next b pc s (.branch w) = some q') (also : q'.guard) :
    v = w := by
  cases h : Dispatch.step b pc s with
  | none => rw [next, h] at left; cases left
  | some z =>
    obtain ⟨t, ex⟩ := z
    rw [next, h] at left right
    cases ex <;> cases left
    cases right
    cases v <;> cases w
    · rfl
    · exact False.elim (yes also)
    · exact False.elim (also yes)
    · rfl

-- A client can compare prefixes without choosing actions for
-- either of the unexecuted tails.
theorem action {left right : List Input}
    (l : next b pc s a = some q) (ok : q.guard)
    (r : next b pc s a' = some q') (yes : q'.guard)
    (inputs : a.reply.toList ++ left = a'.reply.toList ++ right) :
    q = q' ∧ left = right := by
  cases a <;> cases a'
  · exact ⟨Option.some.inj (l.symm.trans r), inputs⟩
  · exact False.elim (noChoice l r)
  · exact False.elim (advance l (needed r yes))
  · exact False.elim (noChoice r l)
  · cases branchEq l ok r yes
    exact ⟨Option.some.inj (l.symm.trans r), inputs⟩
  · exact False.elim (chooses l (needed r yes))
  · exact False.elim (advance r (needed l ok))
  · exact False.elim (chooses r (needed l ok))
  · obtain ⟨eq, rest⟩ := List.cons.inj inputs
    cases eq
    exact ⟨Option.some.inj (l.symm.trans r), rest⟩

theorem unique (left : Runs b x xs pc s) (right : Runs b y ys pc s)
    (inputs : xs.filterMap Action.reply = ys.filterMap Action.reply) : x = y := by
  induction xs generalizing ys pc s with
  | nil =>
    obtain ⟨t, done⟩ := left
    cases ys with
    | nil =>
      obtain ⟨_, other⟩ := right
      cases done.symm.trans other
      rfl
    | cons a ys =>
      obtain ⟨_, move, ok, _⟩ := right
      exact False.elim (stopped done move ok)
  | cons a xs ih =>
    obtain ⟨q, step, yes, tail⟩ := left
    cases ys with
    | nil =>
      obtain ⟨_, done⟩ := right
      exact False.elim (stopped done step yes)
    | cons a' ys =>
      obtain ⟨q', move, also, rest⟩ := right
      obtain ⟨same, later⟩ := action step yes move also
        (left := xs.filterMap Action.reply) (right := ys.filterMap Action.reply)
        (by cases a <;> cases a' <;> exact inputs)
      cases same
      exact ih tail rest later

theorem untrim {ids : List Nat} {es : List Input}
    (path : Determines b pc (keep s ids) es x) : Determines b pc s es x := by
  obtain ⟨acts, inputs, endValue⟩ := path
  have progress := (Extends.trim s ids).run ((endValue x).mpr rfl)
  refine ⟨acts, inputs, ?_⟩
  intro out
  exact ⟨fun ran => unique ran progress rfl, fun eq => eq.symm ▸ progress⟩

end
end Update.Frame
