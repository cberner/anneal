-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.MirWp.Core

public section

/-!
# Runs of a program (`Anneal.EquivV2.Run`)

Without `fmt::Write::write_str`, a program takes only one step from each state.
This module counts these steps and connects a run that returns with
`AlwaysReturnsV2`.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

/-- `s` ends with the outcome `o` after `n` steps that do not end it. -/
@[expose] def Ends (p : Program) : Nat → State → TerminalOut → Prop
  | 0, s, o => evalStepV2 p s = .done o
  | n + 1, s, o => ∃ t, evalStepV2 p s = .step t ∧ Ends p n t o

/-- `s'` follows `s` after `n` steps. -/
@[expose] def StepsTo (p : Program) : Nat → State → State → Prop
  | 0, s, s' => s = s'
  | n + 1, s, s' => ∃ t, evalStepV2 p s = .step t ∧ StepsTo p n t s'

/-- No step from `s` on has undefined behavior or is unsupported. -/
@[expose] def SafeFrom (p : Program) (s : State) : Prop :=
  ∀ (n : Nat) (s' : State), StepsTo p n s s' →
    ∀ k, evalStepV2 p s' ≠ .fault k

section
variable {p : Program}

theorem SafeFrom.here {s : State} (h : SafeFrom p s) (k : FaultKind) :
    evalStepV2 p s ≠ .fault k :=
  h 0 s rfl k

theorem SafeFrom.next {s t : State} (h : SafeFrom p s)
    (ht : evalStepV2 p s = .step t) : SafeFrom p t :=
  fun n s' hs => h (n + 1) s' ⟨t, ht, hs⟩

theorem Ends.next {n : Nat} {s t : State} {o : TerminalOut}
    (h : Ends p n s o) (ht : evalStepV2 p s = .step t) :
    ∃ n', n = n' + 1 ∧ Ends p n' t o := by
  cases n with
  | zero =>
    have h' : evalStepV2 p s = .done o := h
    rw [ht] at h'
    injection h'
  | succ n' =>
    exact match h with
    | ⟨t', ht', hr⟩ => by
      rw [ht] at ht'
      injection ht' with ht'
      subst ht'
      exact ⟨n', rfl, hr⟩

/-- A run has at most one outcome. -/
theorem Ends.unique : ∀ {n n' : Nat} {s : State} {o o' : TerminalOut},
    Ends p n s o → Ends p n' s o' → o = o'
  | 0, 0, s, o, o', h, h' => by
    have h1 : evalStepV2 p s = .done o := h
    have h2 : evalStepV2 p s = .done o' := h'
    rw [h1] at h2
    injection h2
  | 0, n' + 1, s, o, o', h, h' => by
    exact match h' with
    | ⟨t, ht, _⟩ => by
      have h1 : evalStepV2 p s = .done o := h
      rw [ht] at h1
      injection h1
  | n + 1, 0, s, o, o', h, h' => by
    exact match h with
    | ⟨t, ht, _⟩ => by
      have h1 : evalStepV2 p s = .done o' := h'
      rw [ht] at h1
      injection h1
  | n + 1, n' + 1, s, o, o', h, h' => by
    exact match h, h' with
    | ⟨t, ht, hr⟩, ⟨t', ht', hr'⟩ => by
      rw [ht] at ht'
      injection ht' with ht'
      subst ht'
      exact Ends.unique hr hr'

theorem StepsTo.snoc : ∀ {n : Nat} {s s' t : State}, StepsTo p n s s' →
    evalStepV2 p s' = .step t → StepsTo p (n + 1) s t
  | 0, s, s', t, h, ht => by
    have h' : s = s' := h
    subst h'
    exact ⟨t, ht, rfl⟩
  | _ + 1, _, _, _, ⟨u, hu, hr⟩, ht => ⟨u, hu, hr.snoc ht⟩

theorem StepsTo.ends : ∀ {n : Nat} {s s' : State} {o : TerminalOut},
    StepsTo p n s s' → evalStepV2 p s' = .done o → Ends p n s o
  | 0, s, s', o, h, ho => by
    have h' : s = s' := h
    subst h'
    exact ho
  | _ + 1, _, _, _, ⟨u, hu, hr⟩, ho => ⟨u, hu, hr.ends ho⟩

/-- A transition of the relation is the one step of the evaluator. -/
theorem step_eq (hF : programHasNoFmtWriteStr p = true)
    {s : State} {r : StepResult State TerminalOut}
    (h : StepV2 p s r) : evalStepV2 p s = r := by
  exact match h with
  | ⟨c, _, he⟩ => by
    rw [evalStepV2Choice_eq_of_noFmt hF] at he
    exact he

theorem step_of_eq (hF : programHasNoFmtWriteStr p = true)
    {s : State} {r : StepResult State TerminalOut}
    (h : evalStepV2 p s = r) : StepV2 p s r :=
  ⟨0, validChoiceV2_zero p s, (evalStepV2Choice_eq_of_noFmt hF 0 s).trans h⟩

theorem stepsTo_of_reaches (hF : programHasNoFmtWriteStr p = true)
    {s s' : State} (h : ReachesV2 p s s') :
    ∃ n, StepsTo p n s s' := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hs ih =>
    exact match ih with
    | ⟨n, hn⟩ => ⟨n + 1, hn.snoc (step_eq hF hs)⟩

theorem reaches_of_ends (hF : programHasNoFmtWriteStr p = true) :
    ∀ {n : Nat} {s₀ s : State} {o : TerminalOut},
    ReachesV2 p s₀ s → Ends p n s o →
      ∃ s', ReachesV2 p s₀ s' ∧ evalStepV2 p s' = .done o
  | 0, _, s, _, h, ho => ⟨s, h, ho⟩
  | _ + 1, _, _, _, h, ⟨_, ht, hr⟩ =>
    reaches_of_ends hF (.tail h (step_of_eq hF ht)) hr

/-- An outcome of an execution is the end of its run. -/
theorem ends_of_behavior (hF : programHasNoFmtWriteStr p = true)
    {q : Query} {s₀ : State} {o : TerminalOut}
    (hi : initStateV2 p q = .ok s₀) (h : BehaviorV2 p q o) :
    ∃ n, Ends p n s₀ o := by
  unfold BehaviorV2 ReachesResultV2 at h
  rw [hi] at h
  exact match h with
  | ⟨_, hr, hs⟩ => by
    exact match stepsTo_of_reaches hF hr with
    | ⟨n, hn⟩ => ⟨n, hn.ends (step_eq hF hs)⟩

/-- A well-formed execution never faults. -/
theorem safeFrom_of_wellFormed (hF : programHasNoFmtWriteStr p = true)
    {q : Query} {s₀ : State}
    (hi : initStateV2 p q = .ok s₀) (h : WellFormedV2 p q) :
    SafeFrom p s₀ := by
  have hReach : ∀ (n : Nat) (s s' : State), ReachesV2 p s₀ s →
      StepsTo p n s s' → ReachesV2 p s₀ s' := by
    intro n
    induction n with
    | zero => exact fun s s' hs h0 => (show s = s' from h0) ▸ hs
    | succ n ih =>
      exact fun s s' hs h1 => match h1 with
      | ⟨t, ht, hr⟩ => ih t s' (.tail hs (step_of_eq hF ht)) hr
  intro n s' hs k hk
  refine h.2 k ?_
  unfold ReachesResultV2
  rw [hi]
  exact ⟨s', hReach n s₀ s' (.refl s₀) hs, step_of_eq hF hk⟩

/-- A run that ends does not continue forever. -/
theorem no_trace {o : TerminalOut} {trace : Nat → State}
    (hs : ∀ i, evalStepV2 p (trace i) = .step (trace (i + 1))) :
    ∀ {n i : Nat}, Ends p n (trace i) o → False
  | 0, i, h => by
    have h' : evalStepV2 p (trace i) = .done o := h
    rw [hs i] at h'
    injection h'
  | n + 1, i, h => by
    exact match h with
    | ⟨t, ht, hr⟩ => by
      rw [hs i] at ht
      injection ht with ht
      subst ht
      exact no_trace hs hr

/-- A well-formed execution whose run returns `out` always does so. -/
theorem alwaysReturns_of_ends (hF : programHasNoFmtWriteStr p = true)
    {q : Query} {s₀ : State} {n : Nat} {out : Out}
    (hi : initStateV2 p q = .ok s₀) (hWf : WellFormedV2 p q)
    (h : Ends p n s₀ (.returned out)) : AlwaysReturnsV2 p q out := by
  refine ⟨⟨hWf, fun o ho => ?_⟩, fun hd => ?_, ?_⟩
  · exact match ends_of_behavior hF hi ho with
    | ⟨_, hn⟩ => hn.unique h
  · exact match hd with
    | ⟨s, hs, trace, h0, hStep⟩ => by
      rw [hi] at hs
      injection hs with hs
      subst hs
      subst h0
      exact no_trace (fun i => step_eq hF (hStep i)) h
  · unfold BehaviorV2 ReachesResultV2
    rw [hi]
    exact match reaches_of_ends hF (.refl s₀) h with
    | ⟨s', hr, hs⟩ => ⟨s', hr, step_of_eq hF hs⟩

end

end Anneal.EquivV2
