-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BlocksFront

namespace Update.Descent.Blocks
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine

variable {σ τ : Type}

variable {fixed : Bool} {e : Engine σ} {a : Layout σ}
    {rules : List Rule} {ys : List Data} {bills : List (List Request)}
    {xs : List Sample}

private theorem collect (path : List (σ × σ)) (entries : List Entry) :
    (scan fixed e a entries path).map Sample.id =
      (path.filterMap (capture fixed e a)).map Prod.fst ∧
    (scan fixed e a entries path).map Sample.slot =
      (path.filterMap (capture fixed e a)).map Prod.snd := by
  induction path generalizing entries with
  | nil => exact ⟨rfl, rfl⟩
  | cons edge tail ih =>
    obtain ⟨ids, vals⟩ := ih (log e edge.1 entries)
    rw [scan, List.filterMap_cons]
    cases seen : capture fixed e a edge with
    | none => exact ⟨ids, vals⟩
    | some head =>
      obtain ⟨id, slot⟩ := head
      exact ⟨congrArg (List.cons id) ids, congrArg (List.cons slot) vals⟩

theorem recorded {d : Subcall} {path : List (σ × σ)}
    (who : (samples fixed e a path).map Sample.id = d.frames.map (native fixed))
    (what : (samples fixed e a path).map Sample.slot = ys.map some) :
    Recorded fixed e a d path ys := by
  obtain ⟨ids, vals⟩ := collect (fixed := fixed) (e := e) (a := a) path []
  rw [samples, List.map_reverse, ids] at who
  rw [samples, List.map_reverse, vals] at what
  exact ⟨(List.map_reverse ..).trans who, (List.map_reverse ..).trans what⟩

-- Work from the innermost return to the root. After checking the
-- child, specialize the local rule at that very slot. The equality
-- of the bills follows from interpreting the same service inputs.
theorem Prepared.seen {actual}
    (plan : Prepared rules ys bills) (check : Inspect rules xs actual) :
    xs.map Sample.slot = ys.map some ∧ read xs = ys.head? ∧ actual = bills := by
  induction plan generalizing xs actual with
  | nil =>
    cases xs with
    | cons => cases check
    | nil =>
      cases actual with
      | cons => cases check
      | nil => exact ⟨rfl, rfl, rfl⟩
  | @cons rule rs ys bills p charge v bill _ lift ran paid ih =>
    match xs, actual with
    | [], _ => cases check
    | _ :: _, [] => cases check
    | x :: xs, debit :: tail =>
      obtain ⟨rest, entry⟩ := check
      obtain ⟨replies, delivered, rfl⟩ := ih rest
      rw [delivered] at entry
      obtain ⟨aligned, charged⟩ := entry p charge lift
      have got := (aligned.exactPath aligned ran).2.2
      rw [got] at charged
      have same := Option.some.inj (charged.symm.trans paid)
      cases same
      rw [List.map_cons, List.map_cons, got, replies]
      exact ⟨rfl, got, rfl⟩

end Update.Descent.Blocks
