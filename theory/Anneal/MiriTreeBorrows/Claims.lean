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
public import Anneal.MirWp.TbFraming
public import Trusted.Framework.Instances

public section

/-!
# From a Tree Borrows run to the claims of `MirProfileV3Tb`

The claims about a program are about watched runs if one of its bodies can break
references, and about runs that are not watched if none can (`ofRunsTb`). Here
the machine of the run is the instance `runs`, and `programMayBreakRefsTb` must
agree with it.
-/

namespace Anneal.MiriTreeBorrows.Claims

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Anneal.MirWp

/-- A claim about `p` is about the runs `runs`. -/
theorem of_runs [runs : RunWatch] {p : Program}
    (h : programMayBreakRefsTb p = runs.watched) (claim : RunWatch → Prop) :
    ofRunsTb p claim = claim runs := by
  unfold ofRunsTb
  rw [h]
  cases runs with
  | mk watched => cases watched <;> rfl

/-- The claim that no run of `p` from `q` reaches a fault is about the runs
`runs`. If these are watched, it asks more of a run that never ends. -/
theorem of_well_formed [runs : RunWatch] {p : Program} {q : Query}
    (h : programMayBreakRefsTb p = runs.watched)
    (wellFormed : RunWatch → Prop)
    (step : RunWatch → StateTb → StepResult StateTb TerminalOut → Prop) :
    wellFormedRunsTb p q wellFormed step ↔ wellFormed runs ∧
      (runs.watched = true →
        EndlessRunsKeptTb (step runs) p { bodyMeta := [] } q) := by
  unfold wellFormedRunsTb
  rw [h]
  cases runs with
  | mk watched => cases watched with
    | false => exact ⟨fun h => ⟨h, fun h => nomatch h⟩, fun h => h.1⟩
    | true => exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 rfl⟩⟩

/-- A run that ends, and only in the ways that `post` permits, is well formed
and does not diverge. The model knows no other outcomes. -/
theorem of_run [runs : RunWatch] {p : Program} {q : Query} {s : StateTb}
    {fuel : Nat} {post : TerminalOut → Prop}
    (h : programMayBreakRefsTb p = runs.watched)
    (hinit : initStateTbWith p { bodyMeta := [] } q = .ok s)
    (hrun : execOutcomeStateTb p { bodyMeta := [] } post (fun _ => False) fuel
      s) :
    MirProfileV3Tb.wellFormed p q ∧ ¬ MirProfileV3Tb.diverges p q ∧
      ∀ result, MirProfileV3Tb.produces p q result →
        ∃ out, post out ∧ mapMirTerminalOut out = result := by
  let ⟨hw, hpost⟩ := wellFormed_and_post_of_execOutcomeStateTb p
    { bodyMeta := [] } q fuel post s hinit hrun
  have hends := not_diverges_of_execOutcomeStateTb p { bodyMeta := [] } q fuel
    post s hinit hrun
  refine ⟨?_, ?_, ?_⟩
  · refine (of_well_formed h
      (fun runs => WellFormedTbWith (runs := runs) p { bodyMeta := [] } q)
      fun runs => StepTbWith (runs := runs) p { bodyMeta := [] }).mpr
        ⟨hw, fun _ trace hstart hsteps _ => ?_⟩
    exact absurd ⟨trace 0, hstart, trace, rfl, hsteps⟩ hends
  · intro hdiverges
    exact hends ((of_runs h fun runs => DivergesTbWith (runs := runs) p
      { bodyMeta := [] } q).mp hdiverges)
  · intro result hresult
    let ⟨out, hout, hmap⟩ := hresult
    exact ⟨out, hpost out ((of_runs h fun runs => BehaviorTbWith (runs := runs) p
      { bodyMeta := [] } q out).mp hout), hmap⟩

end Anneal.MiriTreeBorrows.Claims

end
