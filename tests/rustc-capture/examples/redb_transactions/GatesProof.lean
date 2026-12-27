-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Gates
import CowProof

namespace MVCC.Gates
open Cow

theorem dispatch (site : Site) (own fit : Bool) :
    gate site own fit =
      some (if own && enabled site fit then Action.edit else shared site) := by
  cases site <;> cases own <;> cases fit <;> rfl

theorem fallback (site : Site) : shared site ≠ Action.edit := by
  cases site <;> intro e <;> cases e

theorem allowed (site : Site) (own fit : Bool) :
    gate site own fit = some .edit ↔ own = true ∧ enabled site fit = true := by
  rw [dispatch, Option.some.injEq]
  cases own <;> cases enabled site fit <;> simp [fallback]

variable {c : Scope} {h : Heap}

theorem decisions (ok : Safe c h) : Decisions c h := by
  intro p site eligible
  have iff : choose c h p site eligible = some .edit ↔
      p ∈ h.ledger.members ∧ enabled site eligible = true := by
    unfold choose
    rw [ok.accurate.lookup, Option.bind_some, allowed, List.contains_iff_mem]
  refine ⟨iff, fun test => ok.exclusive ((ok.owns _).mpr (iff.mp test).1), ?_⟩
  intro reach
  unfold choose
  rw [(ok.protectedPage reach).1, Option.bind_some, dispatch]
  rfl

theorem routing (ok : Safe c h) : Routing c h := by
  intro p a x fit _ _ reply space
  have iff : choose c h p .insert fit = some .edit ↔ x.CanEdit a := by
    unfold choose
    rw [reply, Option.bind_some, allowed]
    change (x.own = true ∧ fit = true) ↔ _
    rw [space]
    exact Iff.rfl
  have path := decisions ok p .insert fit
  refine ⟨iff, fun can => path.2.1 (iff.mpr can), ?_⟩
  intro reach can
  have e := (path.2.2 reach).symm.trans (iff.mpr can)
  exact fallback _ (Option.some.inj e)

theorem retirement (allow own key : Bool) (plan : DeletePlan) :
    retireGate allow own key plan =
      if allow && own && plan.fit then none
      else some (if own then Ledger.Fate.freed else Ledger.Fate.deferred) := by
  cases allow <;> cases own <;> cases key <;> cases plan <;> rfl

theorem Built.frame {p : Nat} {plan : DeletePlan} {j : Heap}
    (step : Built c h plan j) (ok : Safe c h) (live : Live h.store p) :
    Safe c j ∧ Frame c.links c.roots h.store j.store ∧
    j.ledger.retire p = h.ledger.retire p := by
  cases step with
  | delete | merge => exact ⟨ok, Frame.refl _ _ _, rfl⟩
  | rebuild q raw fresh shape =>
    let ⟨safe, keep⟩ := ok.allocate fresh shape
    have ne : p ≠ q := Ne.symm (fresh _ live).ne
    refine ⟨safe, keep, ?_⟩
    rw [Ledger.disposition, Ledger.disposition h.ledger]
    simp [reserve, Ledger.insert, ne]

theorem deletion (ok : Safe c h) : Deletion c h := by
  intro p allow key plan
  have actual : remove c h p allow key plan =
      if allow && h.ledger.members.contains p && plan.fit then none
      else h.ledger.retire p := by
    rw [remove, ok.accurate.lookup, Option.bind_some, retirement, Ledger.disposition]
  rw [actual]
  refine ⟨?_, ?_, ?_⟩
  · intro path
    let ⟨shared, later⟩ := ok.protectedPage path
    rw [ok.accurate.lookup, Option.some.injEq] at shared
    rw [shared, later]
    cases allow <;> rfl
  · intro keep
    split at keep
    · rename_i test
      let ⟨both, fit⟩ := Bool.and_eq_true_iff.mp test
      let ⟨allowed, owned⟩ := Bool.and_eq_true_iff.mp both
      exact ⟨allowed, fit, ok.exclusive ((ok.owns _).mpr
        (List.contains_iff_mem.mp owned))⟩
    · rw [Ledger.disposition] at keep
      cases keep
  · intro j live built
    let ⟨safe, frame, same⟩ := built.frame ok live
    split
    · exact ⟨fun e => (by cases e), fun e => by cases e⟩
    · constructor
      · intro hit
        have test := same.trans hit
        let ⟨after, stable⟩ := safe.free test
        exact ⟨safe.exclusive ((safe.immediate _).mp test), .free p test, after,
          frame.trans stable⟩
      · intro hit
        exact ⟨same.trans hit, .defer p (same.trans hit)⟩

theorem law : Law :=
  ⟨dispatch, fun _ _ ok => ⟨decisions ok, routing ok, deletion ok⟩⟩

end MVCC.Gates
