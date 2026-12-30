-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimSettled

namespace MVCC.TrimRun
open TrimPolicy TrimCut TrimTurns FileSpace Reclaim
open ServiceOps (State)

variable {d : Disk} {s y : State} {l h : Layout} {force : Bool} {turn : Loop}

theorem stable (ready : TrimCut.Ready d s l) (none : TrimCut.reduction force s l = 0) :
    Seen d force s l s l (finish force s l) := by
  refine ⟨ready, ?_, fun _ => ⟨rfl, rfl⟩, ?_, fun _ _ hit => hit, ?_, ?_, rfl,
    fun _ _ _ _ _ _ _ _ past => past⟩
  · rw [finished, none]
    exact ⟨(fun h => by cases h), fun ne => False.elim (ne rfl)⟩
  · intro ran
    rw [finished] at ran
    cases ran
  · exact fun _ _ => ⟨fun hit => ⟨hit, (ready.inside hit).2⟩, And.left⟩
  · intro eq
    subst force
    exact minimum ready none

theorem seen (ready : TrimCut.Ready d s l) (run : Run force s l y h turn) :
    Seen d force s l y h turn := by
  induction run with
  | stop none => exact stable ready none
  | done pos change =>
    have cut := (TrimCut.law _ _ _ ready).2 false _ _ pos change
    exact ⟨cut.ready, ⟨fun _ => pos, fun _ => rfl⟩,
      (fun e => by cases e), fun _ => cut.smaller, cut.prefixOf, cut.retains,
      (fun e => by cases e), rfl, extendsBy cut.service⟩
  | @more s l a xs y h rest pos change _ ih =>
    have cut := (TrimCut.law _ _ _ ready).2 true _ _ pos change
    have tail := ih cut.ready
    refine ⟨tail.ready, ⟨fun _ => pos, fun _ => rfl⟩, (fun e => by cases e), ?_,
      fun r i b => cut.prefixOf r i (tail.prefixOf r i b),
      carry cut.retains tail.retains tail.prefixOf, tail.settled, tail.fields, ?_⟩
    · intro _
      cases flag : shrunk rest with
      | false =>
        rw [(tail.unchanged flag).2]
        exact cut.smaller
      | true => exact less cut.smaller (tail.strict flag)
    · intro c g w x i ps eq enabled past
      exact tail.service _ _ _ _ _ _ eq enabled
        (extendsBy cut.service c g w x i ps eq enabled past)

theorem law : Law :=
  ⟨fun _ _ _ _ _ _ _ ready run => ⟨seen ready run, TrimTurns.law _⟩,
    Client.disk, Client.initial, Client.finishAt, ⟨[8], rfl⟩, Client.ready,
    Client.shrink, seen Client.ready Client.shrink, TrimTurns.Client.shrank TrimTurns.law⟩

end MVCC.TrimRun
