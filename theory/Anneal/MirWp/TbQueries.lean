-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.NotationExtra
public import Trusted.Framework.Instances

@[expose] public section

/-!
Prove all possible outcomes of a read-only query client by interleaving
ordinary Tree Borrows traces and exact external answers. Existence of a
successful path alone would give no guarantee for other allowed answers.
The proofs hold for watched runs and for others (`RunWatch`).
-/

namespace Anneal.MirWp.Queries

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

variable [runs : RunWatch]

abbrev Result := StepResult StateTb TerminalOut

/-- Complete description of a transition. In particular, it is enabled. -/
def Exact (a : List MirAssumedStub) (p : Program) (s : StateTb) (r : Result) : Prop :=
  ∀ x, StepWithQueriesTb a p s x ↔ x = r

inductive Path (a : List MirAssumedStub) (p : Program) : StateTb → StateTb → Prop
  | refl (s : StateTb) : Path a p s s
  | tail {s t u : StateTb} : Path a p s t → Exact a p t (.step u) → Path a p s u

inductive Run (a : List MirAssumedStub) (p : Program) (o : TerminalOut) : StateTb → Prop
  | done {s : StateTb} : Exact a p s (.done o) → Run a p o s
  | step {s t : StateTb} : Exact a p s (.step t) → Run a p o t → Run a p o s

variable {a : List MirAssumedStub} {p : Program} {s t u : StateTb} {o : TerminalOut}
  {x : Result} {q : Query}

noncomputable abbrev ordinary (p : Program) (s : StateTb) :=
  evalStepTbWith p ({ bodyMeta := [] } : TbProgramMeta) 0 s

private theorem single (h : ordinary p s = x) (r : Result) :
    StepTbWith p ({ bodyMeta := [] } : TbProgramMeta) s r ↔ r = x := by
  constructor
  · intro step
    let ⟨c,hc,h'⟩ := step
    change c = 0 at hc
    subst c
    exact h'.symm.trans h
  · intro eq
    subst r
    exact ⟨0,rfl,h⟩

theorem Exact.step (h : ordinary p s = .step t) : Exact a p s (.step t) := by
  intro r
  unfold StepWithQueriesTb
  unfold ordinary at h
  rw [h]
  exact single h r

theorem Exact.done (h : ordinary p s = .done o) : Exact a p s (.done o) := by
  intro r
  unfold StepWithQueriesTb
  unfold ordinary at h
  rw [h]
  exact single h r

theorem Path.thenDo (h : Path a p s t) (g : Path a p t u) : Path a p s u := by
  induction g with
  | refl => exact h
  | tail _ step ih => exact .tail ih step

theorem Path.lift (h : ReachesTbWith p ({ bodyMeta := [] } : TbProgramMeta) s t) : Path a p s t := by
  induction h with
  | refl => exact .refl _
  | tail _ e ih =>
    let ⟨c,hc,r⟩ := e
    change c = 0 at hc
    subst c
    exact .tail ih (.step r)

theorem Path.run (h : Path a p s t) (e : Run a p o t) : Run a p o s := by
  induction h with
  | refl => exact e
  | tail _ step ih => exact ih (.step step e)

theorem Run.follow (h : Run a p o s) (e : StepWithQueriesTb a p s (.step t)) : Run a p o t := by
  cases h with
  | done final => cases (final _).mp e
  | step step rest =>
    cases (step _).mp e
    exact rest

theorem Run.reachable (h : Run a p o s) (via : ReachesWithQueriesTb a p s t) :
    Run a p o t := by
  induction via with
  | refl => exact h
  | tail _ edge ih => exact ih.follow edge

theorem Run.notInfinite (h : Run a p o s) (trace : Nat → StateTb)
    (start : trace 0 = s) (next : ∀ n, StepWithQueriesTb a p (trace n) (.step (trace (n+1)))) :
    False := by
  induction h generalizing trace with
  | done last =>
    have e := next 0
    rw [start] at e
    cases (last _).mp e
  | step edge _ ih =>
    have e := next 0
    rw [start] at e
    exact ih (fun n => trace (n+1)) (by injection (edge _).mp e) (fun n => next (n+1))

theorem Run.finishes (h : Run a p o s) :
    ∃ u, ReachesWithQueriesTb a p s u ∧ StepWithQueriesTb a p u (.done o) := by
  have aux : ∀ v, ReachesWithQueriesTb a p v s →
      ∃ u, ReachesWithQueriesTb a p v u ∧ StepWithQueriesTb a p u (.done o) := by
    induction h with
    | done last => exact fun _ reach => ⟨_,reach,(last _).mpr rfl⟩
    | step edge _ ih => exact fun v reach => ih v (.tail reach ((edge _).mpr rfl))
  exact aux s (.refl s)

theorem Run.complete (h : Run a p o s) (init : initStateTbWith p { bodyMeta := [] } q = .ok s) :
    WellFormedWithQueriesTb a p q ∧ ¬ DivergesWithQueriesTb a p q ∧
    ReachesQueryResultTb a p q (.done o) ∧
    ∀ out, ReachesQueryResultTb a p q (.done out) → out = o := by
  refine ⟨⟨⟨s,init,?_⟩,?_⟩,?_,?_,?_⟩
  · intro u reach
    cases h.reachable reach with
    | done e => exact ⟨_,(e _).mpr rfl⟩
    | step e _ => exact ⟨_,(e _).mpr rfl⟩
  · intro k bad
    unfold ReachesQueryResultTb at bad
    rw [init] at bad
    let ⟨t,reach,edge⟩ := bad
    cases h.reachable reach with
    | done e => cases (e _).mp edge
    | step e _ => cases (e _).mp edge
  · intro div
    let ⟨t,init',trace,start,next⟩ := div
    rw [init] at init'
    cases init'
    exact h.notInfinite trace start next
  · unfold ReachesQueryResultTb
    rw [init]
    exact h.finishes
  · intro out got
    unfold ReachesQueryResultTb at got
    rw [init] at got
    let ⟨t,reach,edge⟩ := got
    cases h.reachable reach with
    | done e => injection (e _).mp edge
    | step e _ => cases (e _).mp edge

/-- An assumed observation has a total, exact result and an explicit
read-only footprint. The result may depend on the logical handle in the
argument memory. This is a contract, not a proof of the external code. -/
def observation (id : String) (l : StructLayout) (answer : Query → Val) : MirAssumedStub :=
  { identity := id
    sig := ⟨false,.rust,[.ref .shared (.opaqueHandle l)],.int .isize false⟩
    contract := {
      effects := ⟨true,true,true⟩
      postReturn := fun q v _ => v = answer q }
    footprint := some (fun q m => m = q.callerMem) }

variable {id : String} {l : StructLayout} {answer : Query → Val}
    {b : Body} {f caller : FrameTb} {rest : List FrameTb}

theorem observation_exact (safe : b.isUnsafe = false)
    (valid : ValidEntryArgsTb b q)
    (out : ValidMirReturnValTb b (answer q) q.callerMem) (r : Result) :
    runQueryTb p b (observation id l answer) q s f caller rest r ↔
      r = returnQueryTb p b s f caller rest (answer q) := by
  let contract := observation id l answer
  let covered := ValidEntryArgsTb b q ∧
    contract.framed.effectiveBehaviorPre b.isUnsafe q ∧
    contract.framed.effects.terminates = true ∧ contract.framed.effects.noAbort = true ∧
    contract.framed.effects.noUnwind = true ∧ contract.footprint.isSome = true
  have yes : covered := by
    refine ⟨valid,⟨?_,True.intro⟩,rfl,rfl,rfl,rfl⟩
    rw [safe]
    intro he
    cases he
  constructor
  · intro h
    cases h with
    | inl no => exact False.elim (no.1 yes)
    | inr good =>
      let ⟨v,m,_,post,choices⟩ := good.2
      change m = q.callerMem ∧ v = answer q at post
      cases choices with
      | inl bad => exact False.elim (bad.1 post.1)
      | inr ret => exact ret.2.trans (congrArg _ post.2)
  · intro eq
    exact Or.inr ⟨yes,answer q,q.callerMem,out,⟨rfl,rfl⟩,Or.inr ⟨rfl,eq⟩⟩

theorem Exact.query {vs : List Val} {z : StateTb}
    (old : ordinary p s = .fault .unsupported)
    (call : startQueryTb p s = some (b,.step t))
    (frames : t.frames = f :: caller :: rest)
    (selected : stubForV2 b a = some (observation id l answer))
    (args : extractImmediateArgs ((f.frame.locals.drop 1).take b.argumentCount) = some vs)
    (safe : b.isUnsafe = false)
    (valid : ValidEntryArgsTb b ⟨vs,⟨t.mem.allocations⟩⟩)
    (out : ValidMirReturnValTb b (answer ⟨vs,⟨t.mem.allocations⟩⟩) ⟨t.mem.allocations⟩)
    (ret : returnQueryTb p b t f caller rest (answer ⟨vs,⟨t.mem.allocations⟩⟩) = .step z) :
    Exact a p s (.step z) := by
  intro r
  unfold StepWithQueriesTb
  unfold ordinary at old
  rw [old]
  dsimp only [resolveQueryTb]
  rw [call]
  dsimp only
  rw [frames,selected]
  dsimp only
  rw [args]
  dsimp only
  rw [observation_exact safe valid out,ret]

end Anneal.MirWp.Queries
