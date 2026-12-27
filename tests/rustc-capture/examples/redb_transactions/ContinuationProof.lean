-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Continuation
import ExtractionProof

namespace MVCC.Isolation.Driver
open Reclaim

variable {M : Type} {a : Api M} {x y z : World M} {w : Draft M}
  {b : Flush} {purge : Nat}

theorem failed : Chosen x purge (.installed .immediate true) :=
  ⟨fun _ _ h => (by cases h), fun h => (by cases h)⟩

theorem skipped (empty : ¬Needs x.window purge x.disk) :
    Chosen x purge (.installed .immediate false) := by
  refine ⟨fun _ _ h => (by cases h), fun _ =>
    ⟨⟨fun _ => empty, fun _ => rfl⟩, ?_⟩⟩
  exact ⟨fun ⟨_, h⟩ => (by cases h), fun h => False.elim (empty h)⟩

theorem extra (required : Needs x.window purge x.disk) (system : Root) (err : Bool) :
    Chosen x purge (.epilogue system err) := by
  refine ⟨fun _ _ _ => required, fun ok => ⟨?_, ?_⟩⟩
  · exact ⟨fun h => (by cases h), fun h => False.elim (h required)⟩
  · change err = false at ok
    subst err
    exact ⟨fun _ => required, fun _ => ⟨_, rfl⟩⟩

theorem stopped {j xs} (live : x.active w)
    (first : Publication a x w (.normal .immediate) b false y)
    (ops : PartialWork a y x.tracker.saves.horizon j xs) :
    Exit a x (b.close w) (.installed .immediate true) (interrupted y j) := by
  let ⟨present, task⟩ := ops
  exact .interrupted b present live first task

theorem completed {processed xs job} (live : x.active w)
    (first : Publication a x w (.normal .immediate) b false y)
    (room : fits (fresh y.db))
    (exactPages : xs ≠ [] ↔ Needs y.window x.tracker.saves.horizon y.disk)
    (services : Continue a y x.tracker.saves.horizon processed xs job z)
    (cfg : Outcome.Policy) :
    let e := (Outcome.Request.write cfg (select x.tracker.saves.horizon job xs)).expected
    Chosen y x.tracker.saves.horizon e ∧ Exit a x (b.close w) e z := by
  cases services with
  | idle =>
    exact ⟨skipped (fun h => (exactPages.mpr h) rfl),
      .installed .immediate b false live (fun h => by cases h) first⟩
  | error stop ops =>
    cases stop <;> exact ⟨failed, stopped live first ops⟩
  | save second pin _ ready =>
    have nonempty := ready.swept rfl
    have due := exactPages.mp nonempty
    have sel : select x.tracker.saves.horizon
        (.save second.system false second.stored.system pin) second.extracted =
        .freed (bounded x.tracker.saves.horizon) (second.extracted.headD 0)
          second.extracted.tail (.save second.system false second.stored.system pin) := by
      cases h : second.extracted with
      | nil => exact False.elim (nonempty h)
      | cons => rfl
    rw [sel]
    exact ⟨extra due _ _, .epilogue b second pin.failed live first room (.done ready)⟩

theorem postLaw : PostLaw := by
  intro M a x w b cfg sweep z live ready y room path
  have first : Publication a x w (.normal .immediate) b false y := .done ready
  cases path with
  | failed _ _ ops => exact ⟨failed, stopped live first ops⟩
  | scanned table services =>
    exact completed live first room (scanLaw _ _ _ _ table.index).2.2.1 services cfg

end MVCC.Isolation.Driver
