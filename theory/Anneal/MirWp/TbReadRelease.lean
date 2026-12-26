-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbReadFrames
public import Anneal.MirWp.TbReadTree

@[expose] public section

namespace Anneal.MirWp.ReadState
open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp.ReadTree

variable {s : StateTb} {id : Nat} {tail : List MiriFrameProtectors}

private theorem find_same (i : Nat) (xs : List Allocation) :
    miriFindAllocation i xs = findAllocation i xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [miriFindAllocation, findAllocation, ih]

theorem release {tags : List (AllocId × Nat)}
    (h : Every (Protected s) tags) :
    ∃ u : StateTb, miriReleaseTagListForward s.mem s.tbState tags = .ok u.tbState ∧ Stable s u ∧ u.nextTag = s.nextTag := by
  induction tags generalizing s with
  | nil => exact ⟨s, rfl, .refl _, rfl⟩
  | cons p tags ih =>
    let ⟨a, r, tree, find, live, ok, tag, smaller, child⟩ := h p (.head _)
    let ⟨st, step, valid, frames, other⟩ := ReadTree.release ok tag (child rfl)
    let v := {s with tbState := st}
    have keep : Stable s v :=
      ⟨⟨fun old => transfer (u := v) find ok valid rfl (Nat.le_refl _)
          smaller (fun _ t => t) other old, Nat.le_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl,
          rfl, fun id out => other id (out.ne ok),
          moveOrigins (u := v) find ok valid other⟩, frames⟩
    let ⟨u, result, done, fresh⟩ := ih (s := v) (fun x hx => keep.tags (h x (.tail _ hx)))
    refine ⟨u, ?_, keep.trans done, fresh⟩
    unfold miriReleaseTagListForward
    rw [List.foldl]
    dsimp only
    rw [find_same, find]
    dsimp only
    rw [live]
    rw [step]
    exact result

abbrev pop (s : StateTb) (id : Nat) := {s with tbState := miriEndCall s.tbState id}

theorem exit (top : Top s id tail) :
    ∃ u : StateTb, miriExitCallFrame s.mem s.tbState id = .ok u.tbState ∧ Preserve s u ∧
      u.tbState.frames = tail ∧ u.nextTag = s.nextTag := by
  let ⟨tags, frames, _, below, protect⟩ := top
  let ⟨v, releaseOk, pres, fresh⟩ := ReadState.release protect
  have last : Preserve v (pop v id) :=
    ⟨fun tag => tags_same rfl rfl (Nat.le_refl _) tag, Nat.le_refl _, Nat.le_refl _,
      rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, Origins.same rfl⟩
  refine ⟨pop v id, ?_, pres.toPreserve.trans last, (pres.top top).pop, fresh⟩
  unfold miriExitCallFrame
  rw [frames, below.find]
  dsimp only
  rw [releaseOk]

theorem clean (top : Top s id tail) {slots : List LocalSlot}
    (plain : ∀ st : StateTb, tbRetireSlots st slots = .ok st) :
    ∃ u, tbExitFrameAndClean s id slots = .ok u ∧ Preserve s u ∧
      u.tbState.frames = tail := by
  let ⟨v, done, pres, frames, fresh⟩ := exit top
  let u := {s with tbState := v.tbState}
  have same : Preserve s u :=
    ⟨fun tag => tags_same pres.mem.symm rfl (Nat.le_of_eq fresh) (pres.tags tag),
      Nat.le_refl _, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, pres.untouched, pres.origins⟩
  refine ⟨u, ?_, same, frames⟩
  unfold tbExitFrameAndClean
  rw [done]
  exact plain _

end Anneal.MirWp.ReadState
