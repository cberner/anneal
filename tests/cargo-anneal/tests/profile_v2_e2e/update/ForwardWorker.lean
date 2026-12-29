-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ForwardSpan
import EntryRelease

namespace Update.Machine
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog

variable {σ τ : Type} {e : Engine σ} {a : Adapter σ τ}
    {db : Direct.Backend τ} {c : Config} {x y z : σ}
    {rs : List Request} {id pc : Nat} {s : Regs} {v : Data}
    {cell : Option Data}

theorem AtExit.prepend (pre : Span e a.service (e.depth x) x y)
    (same : e.depth y = e.depth x) (last : AtExit e a id y z v cell) :
    AtExit e a id x z v cell := by
  unfold AtExit at last
  rw [same] at last
  exact ⟨pre.join last.1, last.2⟩

private theorem applyPath {path depth}
    (h : Segment e a.service depth x y path) (paid : Pays a db c path) :
    Direct.Run db c (a.state x) (path.flatMap a.published) (a.state y) := by
  induction h with
  | @stop x y _ _ =>
    have step := paid (x, y) (.head _)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact step
  | @more x y z path _ _ _ ih =>
    exact (paid (x, y) (.head _)).append (ih (fun m hm => paid m (.tail _ hm)))

private theorem pay {head path depth q pending op}
    (run : Segment e a.service depth head y path)
    (paid : Settled a db c q op x head path rs pending)
    (after : Direct.Run db c (a.state y) pending (a.state z)) :
    Direct.Run db c (a.state x) rs (a.state z) := by
  obtain ⟨state, steps, charged, whole⟩ := paid
  have before := applyPath run steps
  rw [state, charged] at before
  rw [whole]
  exact before.append after

-- Even a no-op publication cannot move from the recursive edit to
-- a read of the same page.
theorem getUncharged {path q pending args dst pc}
    (paid : Settled a db c q (.call Site.getPage args dst pc)
      x z path rs pending) : path.flatMap a.published = [] ∧ rs = pending :=
  ⟨paid.2.2.1, paid.2.2.2⟩

variable {pos : σ → Nat} {post : Nat → τ → Prop}

private theorem resume {b q live es ds root t op j u tail rest}
    (rules : Controller e a db c id b q live)
    (start : live pc s es ds rs x)
    (step : Direct.step b.code pc s = some (t, op))
    (next : Take c q.effect t op es ds j u tail rest)
    (later : ∀ {pending y}, live j u tail rest pending y →
      ∃ z, AtExit e a id y z v (some root) ∧
        Direct.Run db c (a.state y) pending (a.state z) ∧ post (pos z) (a.state z)) :
    ∃ z, AtExit e a id x z v (some root) ∧
      Direct.Run db c (a.state x) rs (a.state z) ∧ post (pos z) (a.state z) := by
  obtain ⟨_, _, _, _, pre, run, _, charged, awake⟩ :=
    rules.advance _ _ _ _ _ _ _ _ _ _ _ _ start step next
  obtain ⟨last, exit, paid, keep⟩ := later awake
  obtain ⟨span, dep⟩ := pre.cross run
  exact ⟨last, exit.prepend span dep, pay run charged paid, keep⟩

-- Every block advances on the actual machine. The only changing
-- resource is the unconsumed suffix of requests. The return rule
-- forces it to be empty, so the decoded store has seen the whole log.
theorem Controller.run {b q live es ds root}
    (rules : Controller e a db c id b q live)
    (atEnd : ∀ pc s x t v root z, live pc s [] [] [] x →
      Direct.step b.code pc s = some (t, .done v root) →
      Lead e id pc 0 x z → post (pos z) (a.state x))
    (projected : Direct.Execute c b.code q.effect pc s es ds v root)
    (start : live pc s es ds rs x) :
    ∃ z, AtExit e a id x z v (some root) ∧ Direct.Run db c (a.state x) rs (a.state z) ∧ post (pos z) (a.state z) := by
  induction projected generalizing rs x with
  | jump step _ ih => exact resume rules start step .jump ih
  | check step yes _ ih => exact resume rules start step (.check yes) ih
  | drop step _ ih => exact resume rules start step .drop ih
  | call step _ ih => exact resume rules start step .call ih
  | finish step set write _ ih =>
    exact resume rules start step (.finish set write) ih
  | done step =>
    obtain ⟨z, pre, endAt, ok, result, root, rfl, store⟩ :=
      rules.close _ _ _ _ _ _ _ start step
    have reached := pre.reach a.service
    refine ⟨z, ⟨reached.1, reached.2, endAt, ok, result, root⟩, ?_⟩
    rw [store]
    exact ⟨.nil _, atEnd _ _ _ _ _ _ _ start step pre⟩

end Update.Machine
