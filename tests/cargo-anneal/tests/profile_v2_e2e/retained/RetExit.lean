-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetOne

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

/-- Link an active mapper frame with the exact suspended sum. -/
abbrev Site.invoke (m : Site) (fid i acc : Nat) (ptr : PtrVal) (env item : TbTagVal) :
    Callback :=
  ⟨⟨fid, some m.dst, some m.target, m.frame (some (m.pending i acc)) :: m.rest⟩,
    ⟨some m.slot.allocId,0,.isize⟩, ptr, env, item⟩

theorem returnOne [UnitEntry] {a : Arguments} {id fid i acc amount : Nat} {ptr : PtrVal}
    {parent child env item t : TbTagVal} {s : StateTb} {tb : MiriTbState}
    (done : miriExitCallFrame s.mem s.tbState fid = .ok tb) :
    let m := a.site parent child id
    let c := Site.invoke m fid i acc ptr env item
    evalStepTbWithState selected {} 0 (c.exit s a.handle t amount) =
      m.resume {(c.exit s a.handle t amount) with tbState := tb} i acc amount := by
  let m := a.site parent child id
  let c := Site.invoke m fid i acc ptr env item
  let current := c.exit s a.handle t amount
  have release : tbExitFrameAndClean current fid (c.exitSlots a.handle amount) =
      .ok {current with tbState := tb} := by
    unfold tbExitFrameAndClean
    have h : miriExitCallFrame current.mem current.tbState fid = .ok tb := done
    rw [h]
    rfl
  change (match tbExitFrameAndClean current fid (c.exitSlots a.handle amount) with
    | .error e => StepResult.fault e
    | .ok u => m.resume u i acc amount) = _
  rw [release]

theorem bounded {f : Nat → Option Nat} {i j amount : Nat} {xs : List Entry}
    (all : Retained.Measures Retained.pairSize f i xs)
    (lo : i ≤ j) (hi : j < i + xs.length) (size : f j = some amount) :
    amount ≤ payloadBytes xs := by
  induction all with
  | nil i =>
    exact False.elim (Nat.not_lt_of_ge lo hi)
  | @cons i x xs first _ ih =>
    change amount ≤ Retained.pairSize x + payloadBytes xs
    cases Nat.lt_or_eq_of_le lo with
    | inl lt =>
      have bound : j < i + 1 + xs.length := by
        rw [Nat.add_assoc, Nat.add_comm 1]
        exact hi
      exact Nat.le_trans (ih lt bound) (Nat.le_add_left _ _)
    | inr eq =>
      subst j
      rw [first] at size
      cases size
      exact Nat.le_add_right _ _

end Removals
