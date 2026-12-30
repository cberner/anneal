-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ControllerEdges
import Init.Data.List.Lemmas

namespace ControllerPath
open MirView

variable {Mem : Type} {m : Machine Mem} {holds : Flow.Env → Mem → Prop}
  {x y z initial : Mem} {e : Flow.Env} {log : Trail} {b : Body}

theorem statements (model : Models m holds) {pc ss} (raw : Statements m pc x ss y)
    (env : holds e x) (past : Applies (action m holds) initial log x) :
    let endAt := execute pc e log ss
    holds endAt.1 y ∧ Applies (action m holds) initial endAt.2 y ∧
      erase endAt.2 = erase log ++ ss.map (record pc) := by
  induction raw generalizing log e with
  | nil => exact ⟨env, past, (List.append_nil _).symm⟩
  | @cons x s y ss z first _ ih =>
    obtain ⟨last, calls, items⟩ := ih (model.change _ _ _ _ _ env first)
      (log := .snoc log pc e (.change s)) (.snoc past ⟨env, first⟩)
    rw [erase, List.append_assoc] at items
    exact ⟨last, calls, items⟩

theorem blocks (model : Models m holds) {pc vs} (raw : Run b m pc x vs z)
    (env : holds e x) (past : Applies (action m holds) initial log x) :
    ∃ out state,
      Walk (advance b none) (position pc (decisions vs) e log) (.returned out state) ∧
      erase out = erase log ++ trace vs ∧
      Applies (action m holds) initial out z ∧ holds state z := by
  induction raw generalizing e log with
  | endAt => exact ⟨log, e, .nil, (List.append_nil _).symm, past, env⟩
  | @block pc code value next x y u z rest atPc body go performed tail ih =>
    have initialSteps := statements model body env past
    let stop := execute pc e log code.statements
    let endLog := Trail.snoc stop.2 pc stop.1 (.transfer code.edge (fork code.edge value))
    obtain ⟨after, transferStep⟩ := edge model initialSteps.1 go performed
    have completed : Applies (action m holds) initial endLog u :=
      .snoc initialSteps.2.1 transferStep
    obtain ⟨out, state, walk, items, applied, final⟩ := ih after completed
    refine ⟨out, state, .step ?_, ?_, applied, final⟩
    · have endPath (last : next = none) : decisions rest = [] := by
        subst next
        rw [nil tail]
        rfl
      dsimp only [position, advance, step, decisions]
      rw [atPc]
      change Walk _ (transfer pc stop.1 ((fork code.edge value).toList ++ decisions rest)
        stop.2 none code.edge) _
      rw [successor model initialSteps.1 go pc stop.2 (decisions rest) endPath]
      exact walk
    · have begin : erase stop.2 = erase log ++ code.statements.map (record pc) :=
        initialSteps.2.2
      rw [items]
      dsimp only [endLog]
      rw [erase, begin, List.append_assoc, List.append_assoc (erase log)]
      rfl

theorem returned (model : Models m holds) {vs}
    (env : holds .input x) (raw : Run b m (some 0) x vs y) :
    ∃ log state, Returned b m holds x vs y log state := by
  obtain ⟨log, state, walk, items, applied, result⟩ := blocks model raw env .start
  exact ⟨log, state, walk, items, applied, result⟩

end ControllerPath
