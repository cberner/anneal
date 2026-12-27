-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryCheckSpec

namespace Direct
open Dispatch Spec TreeFlow PlanDelete

-- Invert one successful transfer. Only retain what determines the
-- remainder of an execution. A check has already passed, a call gets
-- its result from the next event and finish gets the checked root.
private def Next (c : Config) (b : List Block) (effect : Option Data)
    (es : List Event) (ds : List Data) (out root : Data) :
    Option (Regs × Transfer) → Prop
  | some (s, .jump j) | some (s, .check _ j) =>
    Execute c b effect j s es ds out root
  | some (s, .drop x j) =>
    ∃ tail, ds = x :: tail ∧ Execute c b effect j s es tail out root
  | some (s, .call _ _ dst j) =>
    match es with
    | .call _ _ x :: rest =>
      Execute c b effect j (set s dst (some x)) rest ds out root
    | _ => False
  | some (s, .finish _ dst j) =>
    ∃ new, effect = some new ∧
      Execute c b effect j
        (set (set s 1000 (some new)) dst (some (success unit))) es.tail ds out root
  | some (_, .done x r) => ds = [] ∧ out = x ∧ root = r
  | none => False

private theorem Execute.next {c b effect i s es xs x a}
    (actual : Execute c b effect i s es xs x a) :
    Next c b effect es xs x a (step b i s) := by
  cases actual with
  | jump h tail | check h _ tail | call h tail =>
    rw [h]
    exact tail
  | drop h tail =>
    rw [h]
    exact ⟨_, rfl, tail⟩
  | finish h result _ tail =>
    rw [h]
    exact ⟨_, result, tail⟩
  | done h =>
    rw [h]
    exact ⟨rfl, rfl, rfl⟩

theorem Execute.unique {c b effect i s es xs x a}
    (actual : Execute c b effect i s es xs x a) :
    ∀ {ys y d}, Execute c b effect i s es ys y d → ys = xs ∧ y = x ∧ d = a := by
  induction actual with
  | jump atPC _ ih | check atPC _ _ ih | call atPC _ ih =>
    intro ys y d other
    have h := other.next
    rw [atPC] at h
    exact ih h
  | drop atPC _ ih =>
    intro ys y d other
    have h := other.next
    rw [atPC] at h
    let ⟨_, eq, tail⟩ := h
    let ⟨same, value, root⟩ := ih tail
    exact ⟨eq.trans (congrArg (List.cons _) same), value, root⟩
  | finish atPC result _ _ ih =>
    intro ys y d other
    have h := other.next
    rw [atPC] at h
    let ⟨_, write, tail⟩ := h
    cases Option.some.inj (result.symm.trans write)
    exact ih tail
  | done atPC =>
    intro ys y d other
    have h := other.next
    rw [atPC] at h
    exact h

theorem returns {c b s effect es ds out root}
    (h : Execute c (Instance.code b) effect 0 s es ds out root) :
    Returns c b s effect es ds out root :=
  ⟨h, fun _ _ _ other => h.unique other⟩

end Direct
