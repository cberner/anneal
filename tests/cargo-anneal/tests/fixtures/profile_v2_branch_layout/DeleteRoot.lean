-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeletePath

namespace TreeEdit
open Spec PageLog TreeFlow TreeFlow.RemovePath

variable {c : Config} {d : Directory} {s : Store} {cmp : Compare}
  {h : Nat} {xs : List Entry} {r : Reply} {ts : List Request}
  {pick : Separator} {root : Option Child}

-- Install pending pages even when they are below the nominal fill
-- threshold. Only a returned child lowers the height. The empty case
-- can arise only when deletion emptied a leaf at the root.
theorem Returned.install (a : Returned c d [] h xs r)
    (action : Install c d r root ts) (ord : KeyOrder c cmp)
    (base : Inputs c (final d ts) s) :
    After c (final d ts) s h xs root := by
  cases action with
  | empty => exact a
  | tree q => exact ⟨h, .inl rfl, At.stored a ord base⟩
  | child x =>
    let ⟨k, eq, child⟩ := a
    exact ⟨k, .inr eq.symm, child.stored ord base⟩
  | leaf j buf _ =>
    obtain ⟨rfl, rfl, nonempty⟩ := a
    refine ⟨0, .inl rfl, ?_⟩
    exact (At.leaf (pins := []) (p := j.a.q) (here _ _ _)
      (fun m => by cases m) nonempty).stored ord base
  | branch b g space =>
    obtain ⟨k, rfl, child⟩ := a
    exact ⟨k + 1, .inl rfl,
      (child.allocate (fun _ m => by cases m) space.1).stored ord base⟩

theorem delete (pages : PageLog.DeleteLaw) (limits : FillBounds.Runs)
    (bounds : FillBounds.Erase) (paths : PathLaw) (law : RemovePath.Law)
    (ord : KeyOrder c cmp) (sep : Separates c pick) : Delete c pick := by
  intro j d s h v t hs r rs ids sum root ts init config atRoot depth
    plan finish before writes
  subst c
  have base := init.1
  let ⟨len, inside, ys, edit, result⟩ := erasePath pages limits bounds paths ord sep
    base (fun _ m => by cases m) init.safe atRoot plan
  have checked := paths _ _ _ _ _ _ _ _ base plan.plan
  let ⟨enough, size⟩ := edit.size checked.2.2.1
  have total : Count d t.p v.rows.length := by
    refine ⟨Nat.lt_trans init.short (by decide), ?_⟩
    intro xs loc
    rw [atRoot] at loc
    rw [(init.image.ofLeaf loc).2]
  let ⟨ok, calls, _, valid, kept, run, protect, _, endPage⟩ := law _ _ _ _ _ _ _ _ _ sum _ _
    base total enough (len.symm ▸ depth) plan.plan finish
  refine ⟨ok, calls, inside, endPage, valid, kept, commit base run protect ?_⟩
  intro db present
  refine ⟨ys, edit, size, ?_⟩
  unfold writes before at present ⊢
  cases delay : j.delayed with
  | false =>
    have none : j.pending = [] := ite_eq_right (by rw [delay]; decide)
    rw [none, List.append_nil] at result
    rw [none, List.append_nil, SpliceRun.finalApp] at present ⊢
    exact result.install finish ord present
  | true =>
    obtain ⟨⟨q, rfl⟩, _⟩ := retained checked.2.2.1 delay checked.2.1
    cases finish
    rw [List.append_nil] at present ⊢
    exact ⟨h, .inl rfl, At.stored result ord present⟩

end TreeEdit
