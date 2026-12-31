-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutStart

namespace MutCursor
open Spec
open Scan (Data)

variable {a : Profile} {i j k : Image} {h : Home} {desc b : Bool} {xs : List Entry}
  {z : Storage a} {s t : State} {out : Data} {log first tail : List Event}
  {l r u v : List Entry} {e : Entry}

theorem Offer.order (offer : Offer z i s l r desc e j h xs first log b) :
    (b = false ↔ FitsAt a.cfg l r e.1) ∧ (lookup e.1 (l ++ r) ≠ none → b = true) := by
  rw [← offer.before, ← offer.after]
  exact offer.check.2

theorem Offer.place (offer : Offer z i s l r desc e j h xs first log false)
    (ok : Added a j h desc xs e) :
    (h.live desc (extendRun desc xs e)).before = newLeft desc l e ∧
    (h.live desc (extendRun desc xs e)).after = newRight desc r e := by
  rw [ok.2.1, ok.1.1, ok.1.2.1, offer.before, offer.after]
  exact ⟨rfl, rfl⟩

theorem Put.ready (old : Ready a i s l r)
    (put : Put z i s l r desc e k t u v out log) : Ready a k t u v := by
  cases put with
  | large => exact old
  | refused offer =>
    rw [← offer.before, ← offer.after]
    exact offer.window.refused
  | added offer ok stored =>
    obtain ⟨before, after⟩ := offer.place ok
    rw [← before, ← after]
    cases stored with
    | kept small => exact .waiting (ok.2.2.2.2.2.2 small) ok.2.2.1.nonempty
    | sent _ flushed => exact .resting flushed.ready.1 flushed.ready.2

theorem Put.map (put : Put z i s l r desc e k t u v out log) :
    InsertMap a l r e u v out := by
  cases put with
  | large error =>
    rw [InsertMap, error]
    exact ⟨⟨fun h => (by cases h), fun h => (by cases h.1)⟩, fun h => (by cases h),
      fun _ => ⟨rfl, rfl⟩, fun h => (by cases h)⟩
  | refused offer =>
    refine ⟨⟨fun h => (by cases h), ?_⟩, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩,
      fun h => (by cases h)⟩
    intro ok
    cases offer.order.1.mpr ok.2
  | added offer ok _ =>
    refine ⟨⟨fun _ => ⟨offer.fits, offer.order.1.mp rfl⟩, fun _ => rfl⟩,
      fun _ found => (by cases offer.order.2 found), fun h => False.elim (h rfl), ?_⟩
    intro _
    obtain ⟨before, after⟩ := offer.place ok
    rw [← before, ← after, ok.2.1, ← offer.before, ← offer.after]
    exact ⟨ok.1.2.2.1, ok.1.2.2.2.2⟩

end MutCursor
